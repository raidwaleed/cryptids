# 88-state Erdős–Straus Conjecture machine

This 2-symbol Turing machine has **88 states** and **175 defined transitions** (`175/176` cells;
SHA-256 `42de142d74b08a6cf23da32be446807469069995df1320c42ac32287bd03cff8`). It starts in state `0`
on the all-blank tape and halts only at its unique undefined cell `(50, 0) = ---`. Every one of the
175 defined transitions is executed dynamically on the blank-tape run (zero dead transitions).

Lean proves that `erdos_straus_88` halts on the blank tape if and only if the **Erdős–Straus
Conjecture (1948)** is false, i.e., if there exists an integer `n ≥ 2` with no positive integer
solution to `4 / n = 1 / x + 1 / y + 1 / z` (`4 * x * y * z = n * (y * z + x * z + x * y)`).

## Mathematical reduction

For any `n ≥ 2`:

- If `n = 2 * m` (`m ≥ 1`), then `(x, y, z) = (m, 2 * m, 2 * m)` is an explicit solution.
- If `n = 4 * k + 3`, then `(x, y, z) = (k + 1, (k + 1) * n + 1, (k + 1) * n * ((k + 1) * n + 1))`
  is an explicit solution.
- Therefore, every potential counterexample has `n = 4 * k + 5` (`k ≥ 0`, i.e. `n = 5, 9, 13, 17, …`).

For `n = 4 * k + 5`, ordering `x ≤ y ≤ z` forces `n < 4 * x ≤ 3 * n`, so `k + 2 ≤ x ≤ n`. Setting
`a = 4 * x - n` (`a ≡ 3 (mod 4)`, `3 ≤ a < n * x = b`) and `b = n * x`, a solution with smallest
denominator `x` exists iff `a / b = 1 / y + 1 / z` has positive integer solutions (`HasTwoUnit a b`).
Ordering `y ≤ z` forces `b < a * y ≤ 2 * b` and `(a * y - b) ∣ (b * y)`. Writing `b = b_rem + pos`
with `pos = a * y` before the first wrap (`a * y ≤ b`) and `pos = a * y - b` after the first wrap
(`b < a * y ≤ 2 * b`), divisibility `pos ∣ (y * b_rem)` is equivalent to `pos ∣ (b * y)` with zero
false positives (including exact hits `b_rem = 0`, where `a * y = b` or `a * y = 2 * b` both yield
valid 2-unit decompositions).

## How it works

Everything is represented in unary.

- **Zero-cost blank-tape boot (25 steps):** Starting in state `0` on the blank tape, the machine
  follows `0 -> 1 -> 11 -> 42 -> 66 -> 58 -> 74 -> 67 -> 68 -> 68 -> 68 -> 68 -> 68 -> 68 -> 69 ->
  70 -> 71 -> 72 -> 72 -> 73 -> 73 -> 73 -> 73 -> 73 -> 73 -> 74`, reaching `roundEntry 5` (tape
  `11111101`, i.e. `1^6 0 1`, head at index `0` in state `74`) in **25 steps**. All 4 boot
  transitions occupy free `0`-cells paired with main-loop `1`-only states (`0`, `1`, `11`, `42`),
  adding zero extra states.
- **Round setup (`MK3` + `MKB`):** From `roundEntry n` (`1^(n+1) 0 1` in state `74`), `MK3` builds
  `a = 3 * n` (`1^(3n+1)`) and `MKB` steps `a + 1` in triples, copying `n` into `b` `n` times to
  build `b = n^2` (`1^(n^2) 0 0 1^(n+1) 0 1^(3n+1)`), entering `abEntry n (3 * n) (n * n)` in state
  `2` (for `n = 5`, this occurs at step `1,240`).
- **Inner `y`-loop (`SHIFT`, `WRAP`, `DIV`):** For candidate `(n, a, b)` with `3 ≤ a < b`, maintains
  `[w] 0 1^(y+1) 0 1^(b_rem) 0 1^(pos) 0 1^(n+1) 0 1^(a+1)` (`b_rem + pos = b`; initially `y = 0`,
  `w` absent, `pos = 0`).
  - `SHIFT` (states `2`–`11`, `48`) shifts `a` units from `b_rem` to `pos`. On the first wrap
    (`a * y > b`), `WRAP` (states `12`–`17`) clears `w` (`1 → 0`) and resets `pos` cyclically.
  - `DIV` (states `18`–`38`) initializes `w = 1, y = 1` on iteration 1 or increments `y += 1`
    thereafter, opens a cyclic hole at `pos[0]`, and runs a 2-level hole walk (`y` passes of `b_rem`
    steps mod `pos`). If the hole ends at `pos[0]` (`pos ∣ (y * b_rem)`), it enters `PASS_N`;
    otherwise it fills the hole and returns via shared `SH_RP → SH_RN → SH_RA → SH_END → SH_SKIP`
    to state `2`.
- **`PASS_N` (states `53`, `58`, `62`–`74`):** Erases `b_rem`, `y + 1`, `w`, `pos`, and `a` (keeping
  `a`'s first `1`), adds `4` to `n`, and reaches `roundEntry (n + 4)` in state `74`.
- **`FAIL_X` (states `39`–`61`):** Triggered on the second wrap (`a * y > 2 * b`, when `w = 0`).
  Erases `y + 1`, trims the rightmost `1` of `1^(b+1)` to restore `1^b 0 0`, fills the hole in
  `a + 1`, and erases 4 ones from `a + 1`. Because `a ≡ 3 (mod 4)` always, erasing 4 ones reaches
  `0` in state `50` (**unique halting transition `(50, 0) = ---`**) if and only if `a = 3` (all
  valid `x` exhausted for `n`). Otherwise `50(1)` subtracts `n` from `b` (`SUB`, states `54`–`61`)
  and enters `abEntry n (a - 4) (b - n)`.

## Formal proof

- [`Cryptids/ErdosStraus88.lean`](../../Cryptids/ErdosStraus88.lean): loads `erdosStraus88` from
  `Cryptids/Machines.lean` (via `load_machine_rows% "artifacts/erdos_straus_88/machine.txt"`) and
  proves `halts_iff_exists_counterexample` (`[propext, Quot.sound]`, zero `Classical.choice`) and
  `halts_iff_not_erdosStraus` (`[propext, Classical.choice, Quot.sound]`).
- [`Cryptids/Semantics/ErdosStraus88.lean`](../../Cryptids/Semantics/ErdosStraus88.lean): exports
  `halts_erdosStraus88_iff_exists_counterexample` (audited in `comparator/constructive.json` with
  `["propext", "Quot.sound"]`) and `halts_erdosStraus88_iff_not_erdosStraus` (audited in
  `comparator/erdos_straus_88.json` and `comparator/all.json`).

## Empirical verification

`python3 verify.py` verifies the 25-step boot to `roundEntry 5`, round entries on the blank tape,
175/175 dynamic transition coverage, and planted halting and passing `(n, a, b)` configurations.

- **Blank-tape run (40,000,000 steps):** Reaches `roundEntry 5` at step `25`, first `abEntry 5 15 25`
  at step `1,240`, and completes 8 full rounds through `roundEntry 37` (`n = 9`: `4,845`; `n = 13`:
  `20,853`, with `FAIL_X` at `SUB_SKIP = 53` steps `564,675`, `1,042,819`, `1,486,437`; `n = 17`:
  `1,666,875`; `n = 21`: `2,779,883`; `n = 25`: `3,172,735`; `n = 29`: `14,822,425`; `n = 33`:
  `33,885,941`; `n = 37`: `36,240,501`). All `175/175` defined transitions are covered by step
  `569,188`.
- **Planted tests:** Verified halting at `(50, 0)` on `(n, a, b) = (5, 3, 7)` (1,173 steps),
  `(5, 3, 13)` (5,619), `(9, 3, 19)` (19,409), `(13, 3, 37)` (212,717), multi-`x` `(6, 7, 19)`
  (11,707), and clean advancement to `roundEntry (n + 4)` on multi-`x` `(5, 7, 15)` (4,461),
  `(5, 7, 11)` (1,947), exact hits `(5, 3, 9)` (277), `(5, 3, 6)` (209), `(5, 7, 14)` (509),
  `pos = 1` hit `(5, 3, 8)` (1,009), `pos = 2` hit `(5, 3, 10)` (1,589), and `(13, 7, 52)` (55,553),
  plus exhaustive oracle checks across 184 planted cases.
