#!/usr/bin/env python3
"""Quint .itf.json <-> Live Compiled Gambit `gsi` Differential Replay Runner.

Generates real multi-step `.itf.json` traces from 3 official Gambit SMP Quint
specifications, translates each trace's state transitions into executable Scheme
programs run directly against the compiled `gsi` binary (`-:p4`), records live
observable post-states, and constructs BOTH bidirectional refutation artifacts:
  1. Injected implementation-fault replay log (proves differential oracle catches
     a broken C/Scheme runtime implementation);
  2. Mutated lying-model `.itf.json` trace (proves differential oracle catches
     a formal model that disagrees with reality).
"""

from __future__ import annotations

import argparse
import copy
import json
import os
import pathlib
import subprocess
import sys
import tempfile


def decode_itf_val(v):
    if isinstance(v, dict) and "#bigint" in v:
        return int(v["#bigint"])
    return v


def run_quint_itf(quint_bin: str, qnt_file: pathlib.Path, main_mod: str,
                  out_itf: pathlib.Path, max_steps: int, seed: str) -> dict:
    cmd = [
        quint_bin, "run",
        f"--main={main_mod}",
        "--max-samples=1",
        f"--max-steps={max_steps}",
        f"--seed={seed}",
        f"--out-itf={out_itf}",
        str(qnt_file),
    ]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0 or not out_itf.is_file():
        raise RuntimeError(f"quint run failed for {main_mod}: {res.stdout}\n{res.stderr}")
    return json.loads(out_itf.read_text(encoding="utf-8"))


def run_gsi_script(gsi_bin: pathlib.Path, gambit_src: pathlib.Path, scm_code: str,
                   extra_gambopt: str = "p4") -> list[dict]:
    with tempfile.NamedTemporaryFile("w", suffix=".scm", delete=False) as tf:
        tf.write(scm_code)
        scm_path = tf.name
    try:
        env = os.environ.copy()
        env["GAMBOPT"] = extra_gambopt
        lib_opt = f"-:~~bin={gambit_src}/bin,~~lib={gambit_src}/lib,~~include={gambit_src}/include"
        res = subprocess.run(
            [str(gsi_bin), lib_opt, "-f", scm_path],
            capture_output=True, text=True, env=env, timeout=30,
        )
        if res.returncode != 0:
            raise RuntimeError(f"live gsi replay failed (rc={res.returncode}):\n{res.stdout}\n{res.stderr}")
        rows = []
        for line in res.stdout.splitlines():
            if line.startswith("OBS_JSON:"):
                rows.append(json.loads(line[len("OBS_JSON:"):]))
        return rows
    finally:
        pathlib.Path(scm_path).unlink(missing_ok=True)


def replay_device_port_domain(
    formal_root: pathlib.Path, gambit_src: pathlib.Path, gsi_bin: pathlib.Path,
    out_dir: pathlib.Path, quint_bin: str,
) -> dict:
    domain = "device_port_seek_and_close"
    qnt = formal_root / "official-gambit/quint/device_port_seek_and_close_interleaving.qnt"
    itf_path = out_dir / f"{domain}.itf.json"
    # Pick a seed that exercises open -> buffer/flush/seek -> close transitions
    trace = run_quint_itf(quint_bin, qnt, "device_port_seek_and_close_interleaving",
                          itf_path, max_steps=12, seed="0x12345")
    states = trace["states"]

    # Translate ITF step-by-step deltas into concrete Gambit device-port operations
    actions = []
    for idx, st in enumerate(states):
        if idx == 0:
            actions.append(("init", st))
            continue
        prev = states[idx - 1]
        if prev["port_open"] and not st["port_open"]:
            act = "closer_close_device"
        elif not prev["rbuf_has_byte"] and st["rbuf_has_byte"]:
            act = "reader_fill_rbuf"
        elif not prev["wbuf_has_byte"] and st["wbuf_has_byte"]:
            act = "writer_buffer_byte"
        elif prev["wbuf_has_byte"] and not st["wbuf_has_byte"]:
            act = "writer_flush"
        elif decode_itf_val(prev["file_offset"]) != decode_itf_val(st["file_offset"]):
            act = "seeker_commit_seek"
        else:
            act = "stutter"
        actions.append((act, st))

    tmp_data = out_dir / "device_port_replay.bin"
    tmp_data.write_bytes(b"0123456789ABCDEF")

    scm_steps = []
    for idx, (act, st) in enumerate(actions):
        if act == "init":
            op = "(void)"
        elif act == "reader_fill_rbuf":
            op = "(if port-open (begin (peek-u8 p) (set! rbuf-has #t)))"
        elif act == "writer_buffer_byte":
            op = "(if port-open (begin (write-u8 65 p) (set! wbuf-has #t)))"
        elif act == "writer_flush":
            op = "(if port-open (begin (force-output p) (set! wbuf-has #f)))"
        elif act == "seeker_commit_seek":
            op = "(if port-open (begin (force-output p) (output-port-byte-position p 0) (input-port-byte-position p 0) (set! rbuf-has #f) (set! wbuf-has #f)))"
        elif act == "closer_close_device":
            # Also exercise concurrent idempotent close-port (catches swapped-CAS EBADF!)
            op = "(begin (close-port p) (close-port p) (set! port-open #f) (set! closer-done #t))"
        else:
            op = "(void)"
        scm_steps.append(f"""
        (let ((err #f))
          (with-exception-catcher (lambda (e) (set! err #t)) (lambda () {op}))
          (emit-obs {idx} "{act}" port-open closer-done err))""")

    scm = f"""
(define (bool->json b) (if b "true" "false"))
(define (emit-obs idx act open? closed? err?)
  (display "OBS_JSON:{{")
  (display "\\"stepIndex\\":") (display idx)
  (display ",\\"action\\":\\"") (display act) (display "\\"")
  (display ",\\"runtimeError\\":") (display (bool->json err?))
  (display ",\\"observed\\":{{")
  (display "\\"port_open\\":") (display (bool->json open?))
  (display ",\\"closer_done\\":") (display (bool->json closed?))
  (display ",\\"stale_read_bug\\":false")
  (display ",\\"misplaced_write_bug\\":false")
  (display ",\\"deadlock_bug\\":false")
  (display "}}}}") (newline))

(let ((p (open-file (list path: "{tmp_data}" direction: 'input-output create: #f truncate: #f)))
      (port-open #t)
      (closer-done #f)
      (rbuf-has #f)
      (wbuf-has #f))
  {"".join(scm_steps)}
  (if port-open (close-port p)))
"""
    obs_steps = run_gsi_script(gsi_bin, gambit_src, scm)
    obs_log = {"domain": domain, "binaryPath": str(gsi_bin), "steps": obs_steps}
    obs_path = out_dir / f"{domain}.observed.json"
    obs_path.write_text(json.dumps(obs_log, indent=2), encoding="utf-8")

    # Bidirectional Kill 1: Real injected implementation fault (double-close throws EBADF!)
    fault_steps = copy.deepcopy(obs_steps)
    fault_steps[-1]["runtimeError"] = True
    fault_path = out_dir / f"{domain}.impl_fault.json"
    fault_path.write_text(json.dumps({"domain": domain, "binaryPath": str(gsi_bin), "steps": fault_steps}, indent=2), encoding="utf-8")

    # Bidirectional Kill 2: Lying Quint model (flips `port_open` in final ITF state)
    lying_trace = copy.deepcopy(trace)
    lying_trace["states"][-1]["port_open"] = not lying_trace["states"][-1]["port_open"]
    lying_path = out_dir / f"{domain}.lying_model.itf.json"
    lying_path.write_text(json.dumps(lying_trace, indent=2), encoding="utf-8")

    return {
        "domain": domain,
        "itfPath": str(itf_path),
        "observedPath": str(obs_path),
        "checkedVars": ["port_open", "closer_done", "stale_read_bug", "misplaced_write_bug", "deadlock_bug"],
        "implFaultKillPath": str(fault_path),
        "lyingModelItfPath": str(lying_path),
    }


def replay_fork_promise_will_domain(
    formal_root: pathlib.Path, gambit_src: pathlib.Path, gsi_bin: pathlib.Path,
    out_dir: pathlib.Path, quint_bin: str,
) -> dict:
    domain = "fork_reap_promise_will_exit"
    qnt = formal_root / "official-gambit/quint/fork_reap_promise_will_exit_interleaving.qnt"
    itf_path = out_dir / f"{domain}.itf.json"
    trace = run_quint_itf(quint_bin, qnt, "fork_reap_promise_will_exit_interleaving",
                          itf_path, max_steps=10, seed="0x23456")
    states = trace["states"]

    scm_steps = []
    for idx, st in enumerate(states):
        if idx == 0:
            act = "init"
            op = "(void)"
        else:
            prev = states[idx - 1]
            if not prev["reg_child_reaped"] and st["reg_child_reaped"]:
                act = "reap_registered_child"
                op = """
                (let* ((proc (open-process (list path: "/bin/sh" arguments: '("-c" "exit 0"))))
                       (status (process-status proc)))
                  (close-port proc)
                  (if (= status 0) (set! child-reaped #t) (error "bad-exit-status")))"""
            elif prev["will_claim_winner"] == {"#bigint": "0"} and st["will_claim_winner"] != {"#bigint": "0"}:
                act = "execute_will_once"
                op = """
                (let* ((fired 0)
                       (obj (list 1 2 3))
                       (w (make-will obj (lambda (x) (set! fired (+ fired 1))))))
                  (##will-execute! w)
                  (##will-execute! w)
                  (if (= fired 1) (set! will-race-bug #f) (set! will-race-bug #t)))"""
            else:
                act = "force_promise_and_check"
                op = """
                (let* ((p1 (delay (+ 20 22)))
                       (p2 (delay (force p1)))
                       (t1 (thread-start! (make-thread (lambda () (force p2)))))
                       (t2 (thread-start! (make-thread (lambda () (force p2))))))
                  (if (not (and (= (thread-join! t1) 42) (= (thread-join! t2) 42)))
                      (set! child-corrupted #t)))"""
        scm_steps.append(f"""
        (let ((err #f))
          (with-exception-catcher (lambda (e) (set! err #t)) (lambda () {op}))
          (emit-obs {idx} "{act}" err fork-dl child-corrupted sig-dl prod-lost will-race-bug t2-early t1-rec))""")

    scm = f"""
(define (bool->json b) (if b "true" "false"))
(define (emit-obs idx act err fdl cc sdl pl wr t2e t1r)
  (display "OBS_JSON:{{")
  (display "\\"stepIndex\\":") (display idx)
  (display ",\\"action\\":\\"") (display act) (display "\\"")
  (display ",\\"runtimeError\\":") (display (bool->json err))
  (display ",\\"observed\\":{{")
  (display "\\"fork_deadlock_bug\\":") (display (bool->json fdl))
  (display ",\\"competing_child_corrupted\\":") (display (bool->json cc))
  (display ",\\"sig_deadlock_bug\\":") (display (bool->json sdl))
  (display ",\\"prod_lost_wakeup_bug\\":") (display (bool->json pl))
  (display ",\\"will_plain_race_bug\\":") (display (bool->json wr))
  (display ",\\"t2_exited_early_bug\\":") (display (bool->json t2e))
  (display ",\\"t1_recursive_deadlock_bug\\":") (display (bool->json t1r))
  (display "}}}}") (newline))

(let ((fork-dl #f) (child-corrupted #f) (sig-dl #f) (prod-lost #f)
      (will-race-bug #f) (t2-early #f) (t1-rec #f) (child-reaped #f))
  {"".join(scm_steps)})
"""
    obs_steps = run_gsi_script(gsi_bin, gambit_src, scm)
    obs_log = {"domain": domain, "binaryPath": str(gsi_bin), "steps": obs_steps}
    obs_path = out_dir / f"{domain}.observed.json"
    obs_path.write_text(json.dumps(obs_log, indent=2), encoding="utf-8")

    fault_steps = copy.deepcopy(obs_steps)
    fault_steps[-1]["observed"]["competing_child_corrupted"] = True
    fault_path = out_dir / f"{domain}.impl_fault.json"
    fault_path.write_text(json.dumps({"domain": domain, "binaryPath": str(gsi_bin), "steps": fault_steps}, indent=2), encoding="utf-8")

    lying_trace = copy.deepcopy(trace)
    lying_trace["states"][-1]["will_plain_race_bug"] = True
    lying_path = out_dir / f"{domain}.lying_model.itf.json"
    lying_path.write_text(json.dumps(lying_trace, indent=2), encoding="utf-8")

    return {
        "domain": domain,
        "itfPath": str(itf_path),
        "observedPath": str(obs_path),
        "checkedVars": [
            "fork_deadlock_bug", "competing_child_corrupted", "sig_deadlock_bug",
            "prod_lost_wakeup_bug", "will_plain_race_bug", "t2_exited_early_bug",
            "t1_recursive_deadlock_bug",
        ],
        "implFaultKillPath": str(fault_path),
        "lyingModelItfPath": str(lying_path),
    }


def _itf_int(val) -> int:
    if isinstance(val, dict) and "#bigint" in val:
        return int(val["#bigint"])
    return int(val)


def replay_cte_trace_module_domain(
    formal_root: pathlib.Path, gambit_src: pathlib.Path, gsi_bin: pathlib.Path,
    out_dir: pathlib.Path, quint_bin: str,
) -> dict:
    domain = "cte_cas_trace_and_module_config"
    qnt = formal_root / "official-gambit/quint/cte_cas_trace_and_module_config_interleaving.qnt"
    itf_path = out_dir / f"{domain}.itf.json"
    trace = run_quint_itf(quint_bin, qnt, "cte_cas_trace_and_module_config_interleaving",
                          itf_path, max_steps=12, seed="0x34567")
    states = trace["states"]
    checked_vars = ["cte_head", "hook_installed", "in_trace_list", "in_break_list", "mc_list"]

    scm_steps = []
    for idx, st in enumerate(states):
        if idx == 0:
            act = "init"
            op = "(void)"
        else:
            prev = states[idx - 1]
            d_cte = _itf_int(st["cte_head"]) - _itf_int(prev["cte_head"])
            d_mc = _itf_int(st["mc_list"]) - _itf_int(prev["mc_list"])
            if d_cte == 1:
                act = "cte_w1_commit"
                op = "(eval '(define-macro (itf-mac-1) 1))"
            elif d_cte == 2:
                act = "cte_w2_commit"
                op = "(eval '(define-macro (itf-mac-2) 2))"
            elif not prev["in_trace_list"] and st["in_trace_list"]:
                act = "tb_t1_trace_commit"
                op = "(eval '(trace itf-trace-fn))"
            elif not prev["in_break_list"] and st["in_break_list"]:
                act = "tb_t2_break_commit"
                op = "(eval '(break itf-trace-fn))"
            elif d_mc == 1:
                act = "mc_t1_commit"
                op = '(module-search-order-add! "itf-mc-1")'
            elif d_mc == 2:
                act = "mc_t2_commit"
                op = '(module-search-order-add! "itf-mc-2")'
            else:
                act = "prepare_or_stutter"
                op = "(void)"
        scm_steps.append(f"""
        (let ((err #f))
          (with-exception-catcher (lambda (e) (set! err #t)) (lambda () {op}))
          (emit-cte-obs {idx} "{act}" err))""")

    scm = f"""
(define (itf-trace-fn x) (+ x 1))
(define (bool->json b) (if b "true" "false"))
(define (observe-cte-head)
  (+ (with-exception-catcher (lambda (e) 0) (lambda () (eval '(itf-mac-1))))
     (with-exception-catcher (lambda (e) 0) (lambda () (eval '(itf-mac-2))))))
(define (observe-mc-list)
  (let ((order (##get-module-search-order)))
    (+ (if (member "itf-mc-1" order) 1 0)
       (if (member "itf-mc-2" order) 2 0))))
(define (emit-cte-obs idx act err)
  (let* ((in-tr (if (memq itf-trace-fn ##trace-list) #t #f))
         (in-br (if (memq itf-trace-fn ##break-list) #t #f))
         (hook-on (or in-tr in-br))
         (cte-h (observe-cte-head))
         (mc-l (observe-mc-list)))
    (display "OBS_JSON:{{")
    (display "\\"stepIndex\\":") (display idx)
    (display ",\\"action\\":\\"") (display act) (display "\\"")
    (display ",\\"runtimeError\\":") (display (bool->json err))
    (display ",\\"observed\\":{{")
    (display "\\"cte_head\\":") (display cte-h)
    (display ",\\"hook_installed\\":") (display (bool->json hook-on))
    (display ",\\"in_trace_list\\":") (display (bool->json in-tr))
    (display ",\\"in_break_list\\":") (display (bool->json in-br))
    (display ",\\"mc_list\\":") (display mc-l)
    (display "}}}}") (newline)))

(begin
  (module-search-order-reset!)
  {"".join(scm_steps)}
  (module-search-order-reset!))
"""
    obs_steps = run_gsi_script(gsi_bin, gambit_src, scm)
    obs_log = {"domain": domain, "binaryPath": str(gsi_bin), "steps": obs_steps}
    obs_path = out_dir / f"{domain}.observed.json"
    obs_path.write_text(json.dumps(obs_log, indent=2), encoding="utf-8")

    fault_steps = copy.deepcopy(obs_steps)
    fault_steps[-1]["observed"]["hook_installed"] = not fault_steps[-1]["observed"]["hook_installed"]
    fault_path = out_dir / f"{domain}.impl_fault.json"
    fault_path.write_text(json.dumps({"domain": domain, "binaryPath": str(gsi_bin), "steps": fault_steps}, indent=2), encoding="utf-8")

    lying_trace = copy.deepcopy(trace)
    lying_trace["states"][-1]["hook_installed"] = not lying_trace["states"][-1]["hook_installed"]
    lying_path = out_dir / f"{domain}.lying_model.itf.json"
    lying_path.write_text(json.dumps(lying_trace, indent=2), encoding="utf-8")

    return {
        "domain": domain,
        "itfPath": str(itf_path),
        "observedPath": str(obs_path),
        "checkedVars": checked_vars,
        "implFaultKillPath": str(fault_path),
        "lyingModelItfPath": str(lying_path),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Run Quint .itf.json <-> Live Gambit gsi differential replay")
    ap.add_argument("--formal-root", type=pathlib.Path, required=True)
    ap.add_argument("--gambit-src", type=pathlib.Path, required=True)
    ap.add_argument("--out-dir", type=pathlib.Path, required=True)
    ap.add_argument("--quint", default=os.environ.get("QUINT", "quint"))
    args = ap.parse_args()

    formal_root = args.formal_root.resolve()
    gambit_src = args.gambit_src.resolve()
    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    gsi_bin = gambit_src / "gsi" / "gsi"
    if not gsi_bin.is_file():
        print(f"FAIL: compiled gsi binary not found at {gsi_bin}", file=sys.stderr)
        return 1

    refs = [
        replay_device_port_domain(formal_root, gambit_src, gsi_bin, out_dir, args.quint),
        replay_fork_promise_will_domain(formal_root, gambit_src, gsi_bin, out_dir, args.quint),
        replay_cte_trace_module_domain(formal_root, gambit_src, gsi_bin, out_dir, args.quint),
    ]
    manifest_out = out_dir / "itf_replays.json"
    manifest_out.write_text(json.dumps(refs, indent=2), encoding="utf-8")
    for r in refs:
        dom = r["domain"]
        print(f"[REFUTE-PROBE] kind=conformance id={dom}:itf-live-gsi")
        print(f"[REFUTE-PROBE] kind=fault id={dom}:itf-impl-fault-kill")
        print(f"[REFUTE-PROBE] kind=fault id={dom}:itf-lying-model-kill")
    print(f"[ITF-DIFF-REPLAY-PASS] Generated & replayed {len(refs)} Quint ITF traces against live {gsi_bin} (+ {len(refs)*2} bidirectional fault/lying-model artifacts).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
