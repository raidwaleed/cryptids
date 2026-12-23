# 58-state Firoozbakht machine

This binary Turing machine has **58 states** and 115 defined transitions. It halts only in state
`50` (`C_chkB`) reading `0`, its one undefined cell. It starts in state `0` (`B0`) on the blank
tape. Lean proves that it halts if and only if Firoozbakht's conjecture is false: there exists
`n : ℕ` (0-indexed, with `p_0 = 2, p_1 = 3, p_2 = 5, …`) such that
`p_{n+1} ^ (n + 1) ≥ p_n ^ (n + 2)` (equivalently `p_{n+1} ^ (1 / (n + 2)) ≥ p_n ^ (1 / (n + 1))`).

## How it works

Everything is represented in unary. At the start of stage `n : ℕ` (with `p = p_n`, `q = p_{n+1}`),
the tape holds `B0 1^(n+2) 0 0 1^p 0 [0] B0` with the head on the rightmost `0` in state `17`
(`S_erM`).

- **Boot (`0..2`, plus free `0`-cells of `56, 57`)**: From the all-blank tape in state `0` (`B0`),
  the machine reaches stage `0` (`11 00 11 0 [0]` in state `17`) in exactly `10` steps.
- **Exponentiation (`21..39`)**: A shared `Kurepa18`-style unary multiplication core (`S1..L1_chk`)
  multiplies `v` by `x` across an untouched storage block `1^S` on the tape
  `B0 1^(n+3) 0 0 1^x 0 1^S 0 1^v 0 1^w B0`, performing `x - 1` passes of `w += v` and merging
  `1^v 0 1^w → 1^(x*v)` (`X_chk, M_mgS..M_erW`). The exponent block `1^(n+3)` tracks remaining
  rounds via a left-to-right moving hole (`M_mH..M_sk1`).
  - **Call 1 (`B = p^(n+2)`)**: writes `1 0 1` (`S = 1, v = 1`), grows `1^(n+2)` to `1^(n+3)` with
    hole at cell `2`, and runs `n + 2` rounds to obtain `1^(n+3) 0 0 1^p 0 1 0 1^B`.
- **Next-prime search (`3..20`, `40..47`)**: `F_br` reading `0` rewrites `1 0 1^B` into `1^B 0 1`,
  increments `1^p` to `1^(p+1)`, shifts `1^(n+3)` one cell left, and enters the 12-state downward
  primality core of [`Core12.lean`](../../Cryptids/Core12.lean) (`3..14`). Composite candidates are
  incremented (shifting `1^(n+3)` left by `1` each time) until the smallest prime `q = p_{n+1} > p`
  exits `Core12` at state `15` (`V`) reading `0`.
- **Call 2 (`55..57`, `21..39`)**: `Q_lM, Q_sk1, Q_sk2` open cell `3` of `1^(n+3)` and run the same
  exponentiation loop for `n + 1` rounds with `S = B` and initial `v = 1`, producing
  `1^(n+3) 0 0 1^q 0 1^B 0 1^A` with `A = q^(n+1)`.
- **Middle-out comparison (`48..54`)**: `F_br` reading `1` enters a 4-state comparison loop
  (`C_L, C_chkB, C_R, C_chkA`) erasing matching pairs from the right end of `1^B` and the left end
  of `1^A`:
  - If `B ≤ A`, `1^B` runs out first and `C_chkB` reads `0` and **halts**.
  - If `A < B`, `1^A` runs out first; `C_w0, C_wB` erase the remaining `1^(B - A)` and enter stage
    `n + 1` at state `17` (`S_erM`).

## Review entry points

- [`Core12.lean`](../../Cryptids/Core12.lean): the shared 12-state downward primality core.
- [`Firoozbakht58.lean`](../../Cryptids/Firoozbakht58.lean): `firoozbakht58`, `core : Core firoozbakht58`,
  computable choice-free `nthPrime`, stage invariants, `start_stage`, and `halts_firoozbakht58_iff`
  (axioms: `propext`, `Quot.sound` only).
- [`Semantics/Firoozbakht58.lean`](../../Cryptids/Semantics/Firoozbakht58.lean): `FiroozbakhtConjecture`,
  `nthPrime_eq_nat_nth`, `halts_firoozbakht58_iff_exists_counterexample`, and
  `halts_firoozbakht58_iff_not_firoozbakht`.

## Verification

`python3 verify.py` verifies the table SHA-256 against `Cryptids/Machines.lean` and
`Challenge.lean`, simulates the blank-tape execution through stages `k = 1, 2, 3` (`708,299` steps,
verifying `3^1 < 2^2`, `5^2 < 3^3`, `7^3 < 5^4`, and `115/115` defined transition coverage), and
checks planted comparison tests for `A < B`, `A = B`, and `A > B`. An independent C++ simulation
additionally verified stage `k = 4` (`11^4 = 14,641 < 7^5 = 16,807`) at `874,985,267` steps.
