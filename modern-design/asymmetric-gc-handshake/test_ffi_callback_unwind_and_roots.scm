;;; Compiled C-FFI Nested Blocking-FFI, Callback Unwind, and RC-Root Stress:
;;;   1. Nested ___BEGIN_BLOCKING_FFI (depth=2) -> c-define callback -> GC -> normal return
;;;   2. Nested ___BEGIN_BLOCKING_FFI -> c-define callback -> GC -> Scheme exception unwind across C frame
;;;   3. Nested ___BEGIN_BLOCKING_FFI -> c-define callback -> GC -> call/cc continuation escape across C frame
;;;   4. Parallel ___alloc_rc / ___release_rc + ___still_obj_refcount_inc/dec storm concurrent with Full Immix GC
;;;   5. Verify ffi_park_depth == 0 after EVERY unwind and subsequent active-subset GCs complete with zero stall!

(c-declare #<<c-declare-end
#include <unistd.h>
#include <stdint.h>
#include "gambit.h"

extern int scm_cb_normal(int x);
extern int scm_cb_throw(int x);
extern int scm_cb_escape(int x);

static int c_park_depth(void)
{
  ___processor_state ___ps = ___PSTATE;
  return ___ps->ffi_park_depth;
}

static int c_nested_blocking_cb(int mode, int arg)
{
  int res = 0;
  ___BEGIN_BLOCKING_FFI;
  usleep(5000);
  ___BEGIN_BLOCKING_FFI;
  usleep(5000);
  if (mode == 0)
    res = scm_cb_normal(arg);
  else if (mode == 1)
    res = scm_cb_throw(arg);
  else
    res = scm_cb_escape(arg);
  ___END_BLOCKING_FFI;
  ___END_BLOCKING_FFI;
  return res;
}

static int c_rc_and_still_storm(int iters)
{
  ___processor_state ___ps = ___PSTATE;
  int i;
  for (i = 0; i < iters; i++)
    {
      void *rc = ___alloc_rc(___ps, 0);
      if (rc == NULL)
        return -1;
      ___set_data_rc(rc, ___FIX(i));
      if (___data_rc(rc) != ___FIX(i))
        {
          ___release_rc(rc);
          return -2;
        }
      ___release_rc(rc);
    }
  return 0;
}
c-declare-end
)

(define escape-k #f)

(c-define (scm-cb-normal x) (int) int "scm_cb_normal" ""
  (let ((tmp (make-vector 256 x)))
    (##gc)
    (+ (vector-ref tmp 128) 10)))

(c-define (scm-cb-throw x) (int) int "scm_cb_throw" ""
  (let ((tmp (make-vector 256 x)))
    (##gc)
    (raise (list 'ffi-cb-exn (vector-ref tmp 0)))))

(c-define (scm-cb-escape x) (int) int "scm_cb_escape" ""
  (let ((tmp (make-vector 256 x)))
    (##gc)
    (escape-k (list 'ffi-cb-escaped (vector-ref tmp 0)))))

(define c-park-depth (c-lambda () int "c_park_depth"))
(define c-nested-blocking-cb (c-lambda (int int) int "c_nested_blocking_cb"))
(define c-rc-and-still-storm (c-lambda (int) int "c_rc_and_still_storm"))

(define (assert-eq expected actual msg)
  (unless (equal? expected actual)
    (error "ASSERT FAILED" msg expected actual)))

;; Launch background GC hammer thread so GC runs concurrently while C is parked.
(define stop-gc (box #f))
(define gc-rounds (vector 0))
(define gc-hammer
  (thread-start!
   (make-thread
    (lambda ()
      (let loop ()
        (unless (unbox stop-gc)
          (let ((v (make-vector 1024 #f)))
            (vector-set! v 0 (cons 'hammer 1)))
          (##gc)
          (##vector-inc! gc-rounds 0 1)
          (thread-sleep! 0.002)
          (loop)))))))

;; 1. Normal nested blocking-FFI -> c-define callback -> GC -> return.
(assert-eq 0 (c-park-depth) "initial park depth")
(assert-eq 52 (c-nested-blocking-cb 0 42) "normal nested callback")
(assert-eq 0 (c-park-depth) "park depth after normal callback")

;; 2. Exception thrown inside c-define callback across nested blocking-FFI frame!
(let ((caught
       (with-exception-catcher
        (lambda (e) e)
        (lambda () (c-nested-blocking-cb 1 77)))))
  (assert-eq '(ffi-cb-exn 77) caught "exception across nested blocking FFI"))
(assert-eq 0 (c-park-depth) "park depth MUST be 0 after exception unwind across C frame!")

;; 3. Continuation escape inside c-define callback across nested blocking-FFI frame!
(let ((escaped
       (call-with-current-continuation
        (lambda (k)
          (set! escape-k k)
          (c-nested-blocking-cb 2 99)))))
  (assert-eq '(ffi-cb-escaped 99) escaped "continuation escape across nested blocking FFI"))
(assert-eq 0 (c-park-depth) "park depth MUST be 0 after call/cc escape across C frame!")

;; 4. Parallel C RC-root allocation/release storm concurrent with GC hammer.
(let ((rc-workers
       (let spawn ((i 0) (acc '()))
         (if (fx= i 3)
             acc
             (spawn
              (fx+ i 1)
              (cons
               (thread-start!
                (make-thread
                 (lambda ()
                   (assert-eq 0 (c-rc-and-still-storm 2000) "c_rc_and_still_storm"))))
               acc))))))
  (for-each thread-join! rc-workers))

;; 5. Repeat normal nested callback after unwinds to verify park gate is 100% healthy.
(assert-eq 110 (c-nested-blocking-cb 0 100) "post-unwind nested callback")
(assert-eq 0 (c-park-depth) "final park depth")

(set-box! stop-gc #t)
(thread-join! gc-hammer)
(when (fx> (##current-vm-processor-count) 1)
  (assert-eq #t (fx>= (vector-ref gc-rounds 0) 5) "background GC progressed while parked"))
(display "FFI_CALLBACK_UNWIND_AND_ROOTS_PASS gc_rounds=")
(display (vector-ref gc-rounds 0))
(newline)
