// Stage M26 (Phase C79): Fused Direct Send-Recv Exchange, SPSC Frozen-Producer
// Inline Refill + Inline Wait-Bit Clear & Lazy Token-Bucket Rate Limiter

module fiber_direct_exchange_and_ratelimit_smp {
  val CAP: int = 2
  val BURST: int = 3

  // 1. SPSC frozen-producer inline refill + inline tx_wait clear
  var tail_pos: int
  var head_pos: int
  var cached_head: int
  var tx_wait: bool
  // Producer state: 0=running, 1=parked_in_txf, 2=woken_done
  var prod_state: int
  // Consumer clear-bit phase: 0=idle, 1=cleared_before_recheck
  var clear_phase: int
  var produced: int
  var consumed: int

  // 2. Fused 2-channel ping-pong exchange (c1, c2)
  // A sends on c1 and recvs on c2; B recvs on c1 and sends on c2
  var c1_rxf_b: bool
  var c2_rxf_a: bool
  var c1_ring: int
  var c2_ring: int
  var a_has_reply: bool
  var b_has_req: bool
  var pp_rounds: int

  // 3. Lazy token-bucket rate limiter
  var rl_tokens: int
  var rl_granted: int

  action init = all {
    tail_pos' = 0,
    head_pos' = 0,
    cached_head' = 0,
    tx_wait' = false,
    prod_state' = 0,
    clear_phase' = 0,
    produced' = 0,
    consumed' = 0,
    c1_rxf_b' = false,
    c2_rxf_a' = false,
    c1_ring' = 0,
    c2_ring' = 0,
    a_has_reply' = true,
    b_has_req' = false,
    pp_rounds' = 0,
    rl_tokens' = BURST,
    rl_granted' = 0,
  }

  // SPSC producer pushes when running and ring not full
  action spsc_prod_push = all {
    prod_state == 0,
    (tail_pos - head_pos) < CAP,
    produced < 6,
    tail_pos' = tail_pos + 1,
    produced' = produced + 1,
    head_pos' = head_pos,
    cached_head' = cached_head,
    tx_wait' = tx_wait,
    prod_state' = prod_state,
    clear_phase' = clear_phase,
    consumed' = consumed,
    c1_rxf_b' = c1_rxf_b,
    c2_rxf_a' = c2_rxf_a,
    c1_ring' = c1_ring,
    c2_ring' = c2_ring,
    a_has_reply' = a_has_reply,
    b_has_req' = b_has_req,
    pp_rounds' = pp_rounds,
    rl_tokens' = rl_tokens,
    rl_granted' = rl_granted,
  }

  // SPSC producer parks in txf when ring is full (sets tx_wait = true)
  action spsc_prod_park = all {
    prod_state == 0,
    (tail_pos - head_pos) == CAP,
    produced < 6,
    prod_state' = 1,
    tx_wait' = true,
    tail_pos' = tail_pos,
    head_pos' = head_pos,
    cached_head' = cached_head,
    clear_phase' = clear_phase,
    produced' = produced,
    consumed' = consumed,
    c1_rxf_b' = c1_rxf_b,
    c2_rxf_a' = c2_rxf_a,
    c1_ring' = c1_ring,
    c2_ring' = c2_ring,
    a_has_reply' = a_has_reply,
    b_has_req' = b_has_req,
    pp_rounds' = pp_rounds,
    rl_tokens' = rl_tokens,
    rl_granted' = rl_granted,
  }

  // SPSC consumer pops AND performs frozen-producer inline refill when prod_state == 1
  action spsc_cons_pop_and_inline_refill = all {
    clear_phase == 0,
    tail_pos > head_pos,
    if (tx_wait and prod_state == 1) all {
      // Exclusive ownership while producer is frozen: pop 1, push producer's 1 inline, update cached_head, wake!
      head_pos' = head_pos + 1,
      consumed' = consumed + 1,
      tail_pos' = tail_pos + 1,
      produced' = produced + 1,
      cached_head' = head_pos + 1,
      prod_state' = 0,
      tx_wait' = false,
      clear_phase' = 1, // enters Dekker re-check before returning
    } else all {
      head_pos' = head_pos + 1,
      consumed' = consumed + 1,
      tail_pos' = tail_pos,
      produced' = produced,
      cached_head' = cached_head,
      prod_state' = prod_state,
      tx_wait' = tx_wait,
      clear_phase' = clear_phase,
    },
    c1_rxf_b' = c1_rxf_b,
    c2_rxf_a' = c2_rxf_a,
    c1_ring' = c1_ring,
    c2_ring' = c2_ring,
    a_has_reply' = a_has_reply,
    b_has_req' = b_has_req,
    pp_rounds' = pp_rounds,
    rl_tokens' = rl_tokens,
    rl_granted' = rl_granted,
  }

  // Consumer Dekker re-check after inline clear of tx_wait
  action spsc_cons_clear_recheck = all {
    clear_phase == 1,
    clear_phase' = 0,
    tx_wait' = if (prod_state == 1) true else tx_wait,
    tail_pos' = tail_pos,
    head_pos' = head_pos,
    cached_head' = cached_head,
    prod_state' = prod_state,
    produced' = produced,
    consumed' = consumed,
    c1_rxf_b' = c1_rxf_b,
    c2_rxf_a' = c2_rxf_a,
    c1_ring' = c1_ring,
    c2_ring' = c2_ring,
    a_has_reply' = a_has_reply,
    b_has_req' = b_has_req,
    pp_rounds' = pp_rounds,
    rl_tokens' = rl_tokens,
    rl_granted' = rl_granted,
  }

  // Fused ping-pong: B parks on empty c1
  action pp_b_park_c1 = all {
    not(b_has_req),
    not(c1_rxf_b),
    c1_ring == 0,
    c1_rxf_b' = true,
    tail_pos' = tail_pos,
    head_pos' = head_pos,
    cached_head' = cached_head,
    tx_wait' = tx_wait,
    prod_state' = prod_state,
    clear_phase' = clear_phase,
    produced' = produced,
    consumed' = consumed,
    c2_rxf_a' = c2_rxf_a,
    c1_ring' = c1_ring,
    c2_ring' = c2_ring,
    a_has_reply' = a_has_reply,
    b_has_req' = b_has_req,
    pp_rounds' = pp_rounds,
    rl_tokens' = rl_tokens,
    rl_granted' = rl_granted,
  }

  // Fused fiber-send-recv! by A: atomically claims B from c1_rxf_b, parks A into c2_rxf_a, jumps directly to B!
  action pp_a_fused_exchange = all {
    a_has_reply,
    c1_rxf_b,
    c2_ring == 0,
    not(c2_rxf_a),
    c1_rxf_b' = false,
    b_has_req' = true,
    a_has_reply' = false,
    c2_rxf_a' = true,
    tail_pos' = tail_pos,
    head_pos' = head_pos,
    cached_head' = cached_head,
    tx_wait' = tx_wait,
    prod_state' = prod_state,
    clear_phase' = clear_phase,
    produced' = produced,
    consumed' = consumed,
    c1_ring' = c1_ring,
    c2_ring' = c2_ring,
    pp_rounds' = pp_rounds,
    rl_tokens' = rl_tokens,
    rl_granted' = rl_granted,
  }

  // Fused fiber-send-recv! by B: atomically claims A from c2_rxf_a, parks B into c1_rxf_b, jumps directly to A!
  action pp_b_fused_exchange = all {
    b_has_req,
    c2_rxf_a,
    c1_ring == 0,
    not(c1_rxf_b),
    c2_rxf_a' = false,
    a_has_reply' = true,
    b_has_req' = false,
    c1_rxf_b' = true,
    pp_rounds' = pp_rounds + 1,
    tail_pos' = tail_pos,
    head_pos' = head_pos,
    cached_head' = cached_head,
    tx_wait' = tx_wait,
    prod_state' = prod_state,
    clear_phase' = clear_phase,
    produced' = produced,
    consumed' = consumed,
    c1_ring' = c1_ring,
    c2_ring' = c2_ring,
    rl_tokens' = rl_tokens,
    rl_granted' = rl_granted,
  }

  // Rate-limiter lazy refill (+1 capped at BURST)
  action rl_refill = all {
    rl_tokens' = if (rl_tokens < BURST) rl_tokens + 1 else BURST,
    rl_granted' = rl_granted,
    tail_pos' = tail_pos,
    head_pos' = head_pos,
    cached_head' = cached_head,
    tx_wait' = tx_wait,
    prod_state' = prod_state,
    clear_phase' = clear_phase,
    produced' = produced,
    consumed' = consumed,
    c1_rxf_b' = c1_rxf_b,
    c2_rxf_a' = c2_rxf_a,
    c1_ring' = c1_ring,
    c2_ring' = c2_ring,
    a_has_reply' = a_has_reply,
    b_has_req' = b_has_req,
    pp_rounds' = pp_rounds,
  }

  // Rate-limiter acquire 1 token
  action rl_acquire = all {
    rl_tokens >= 1,
    rl_tokens' = rl_tokens - 1,
    rl_granted' = rl_granted + 1,
    tail_pos' = tail_pos,
    head_pos' = head_pos,
    cached_head' = cached_head,
    tx_wait' = tx_wait,
    prod_state' = prod_state,
    clear_phase' = clear_phase,
    produced' = produced,
    consumed' = consumed,
    c1_rxf_b' = c1_rxf_b,
    c2_rxf_a' = c2_rxf_a,
    c1_ring' = c1_ring,
    c2_ring' = c2_ring,
    a_has_reply' = a_has_reply,
    b_has_req' = b_has_req,
    pp_rounds' = pp_rounds,
  }

  action step = any {
    spsc_prod_push,
    spsc_prod_park,
    spsc_cons_pop_and_inline_refill,
    spsc_cons_clear_recheck,
    pp_b_park_c1,
    pp_a_fused_exchange,
    pp_b_fused_exchange,
    rl_refill,
    rl_acquire,
  }

  val inv_spsc =
    cached_head <= head_pos and head_pos <= tail_pos and
    (tail_pos - head_pos) <= CAP and
    produced == tail_pos and consumed == head_pos and
    (prod_state == 1 implies (tx_wait or clear_phase == 1))

  val inv_pp_token_conservation =
    not(a_has_reply and b_has_req) and
    (a_has_reply or b_has_req)

  val inv_rl_bounds =
    rl_tokens >= 0 and rl_tokens <= BURST

  val inv_all = inv_spsc and inv_pp_token_conservation and inv_rl_bounds

  run spscInlineRefillTest =
    init.then(spsc_prod_push).then(spsc_prod_push).then(spsc_prod_park)
        .then(spsc_cons_pop_and_inline_refill).then(spsc_cons_clear_recheck)
        .expect(inv_all and produced == 3 and consumed == 1 and prod_state == 0 and not(tx_wait))

  run spscInlineClearDekkerRaceTest =
    init.then(spsc_prod_push).then(spsc_prod_push).then(spsc_prod_park)
        .then(spsc_cons_pop_and_inline_refill)
        .then(spsc_prod_park)
        .then(spsc_cons_clear_recheck)
        .expect(inv_all and prod_state == 1 and tx_wait)

  run fusedPingPongExchangeTest =
    init.then(pp_b_park_c1).then(pp_a_fused_exchange).then(pp_b_fused_exchange)
        .then(pp_a_fused_exchange).then(pp_b_fused_exchange)
        .expect(inv_all and pp_rounds == 2 and a_has_reply and c1_rxf_b)

  run rateLimiterBurstCapTest =
    init.then(rl_refill).then(rl_refill)
        .then(rl_acquire).then(rl_acquire).then(rl_acquire)
        .expect(inv_all and rl_tokens == 0 and rl_granted == 3)

  run rateLimiterRefillAndAcquireTest =
    init.then(rl_acquire).then(rl_acquire).then(rl_refill).then(rl_acquire)
        .expect(inv_all and rl_tokens == 1 and rl_granted == 3)
}
