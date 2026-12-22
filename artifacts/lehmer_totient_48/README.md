# 48-state Lehmer's Totient Problem machine (`lehmer_totient_48`)

This binary Turing machine has **48 states** (`0`–`47`), **2 symbols** (`0`, `1`), and **95 defined
transitions** (100% visited on the blank-tape run; zero dead transitions). It starts in state `0`
on the all-blank tape and halts only at the unique undefined transition `(47, 0) = ---`.

Lean 4 proves unconditionally that `lehmer_totient_48` halts on the all-blank tape if and only if
**Lehmer's totient problem** (D. H. Lehmer, *On Euler's totient function*, Bull. Amer. Math. Soc.
38, 1932; Problem B37 in Richard K. Guy's *Unsolved Problems in Number Theory*) has a
counterexample — i.e., if and only if there exists a composite integer $n > 1$ such that
$\varphi(n) \mid (n - 1)$:

$$\mathrm{Halts}(\texttt{lehmer\_totient\_48}) \iff \neg\Big(\forall n > 1,\; \varphi(n) \mid (n - 1) \implies n \text{ is prime}\Big).$$

- **Transition table:** [`machine.txt`](machine.txt) (SHA-256: `cff22f40b248ea9645c378e4af0ec6648a48b0d41a1fdd68a36f82b8a525b79f`)
- **Formal Lean 4 proofs:** [`Cryptids/LehmerTotient48.lean`](../../Cryptids/LehmerTotient48.lean), [`Cryptids/Semantics/LehmerTotient48.lean`](../../Cryptids/Semantics/LehmerTotient48.lean)
  - Constructive (`["propext", "Quot.sound"]`, zero `Classical.choice`):
    `halts_lehmerTotient48_iff_exists_totientRec : Halts lehmerTotient48 ↔ ∃ n, 1 < n ∧ totientRec n < n - 1 ∧ totientRec n ∣ n - 1`
  - Mathlib bridge (`["propext", "Classical.choice", "Quot.sound"]`):
    `halts_lehmerTotient48_iff_exists_counterexample : Halts lehmerTotient48 ↔ ∃ n, 1 < n ∧ ¬ n.Prime ∧ Nat.totient n ∣ n - 1`
    and `halts_lehmerTotient48_iff_not_lehmerTotient : Halts lehmerTotient48 ↔ ¬ LehmerTotientConjecture`

## Architecture

Everything is represented in unary on a 2-symbol tape without copying registers:

1. **16-Step Zero-State Blank-Tape Self-Boot (`state 0`, `state 43`, `states 44..46`)**:
   Started in state `0` (`BOOT`) on the all-blank tape, `(0, 0) → 1L 43` writes a single `1`, steps
   left into `state 43` (`N1_L`), and enters the 3-state minimal prefix builder (`W0..W2`, states
   `44..46`), which writes `1 0 0 0 1 0` to the left of `1` in 14 steps and enters state `1` (`B`)
   at step `16` on `1 0 [0] 0 1 0 1` — the exact initial configuration of stage `n = 3` (`n = 2` is
   prime, so skipping `n = 2` is exact).

2. **Trial-Division Coprimality Loop (`states 1..32`)**:
   Stage `n ≥ 3` loops over `k = 2, 3, ..., n - 1` (`m = n - k = n - 2, ..., 1`) and inner trial
   divisors `d = 2, ..., k` (`a = k - d = k - 2, ..., 0`), maintaining the 4-block unary tape
   `1^phi 0 1^a 0 [0 1^(d - 1)] 0 1^m` with `a + d + m = n` and
   `phi = 1 + #{j ∈ [2, k - 1] : gcd(j, n) = 1}` (since `gcd(1, n) = 1` is pre-counted):
   - **Walk-Left (`states 1..7`, `B..H`)**: advances the hole inside `F[d] = 0 1^(d - 1)` once per
     cell of `1^a`, ending with the hole at index `a mod d`. Since `a + d = k`, the hole returns to
     index `0` iff `d ∣ k`. If `d ∤ k`, `states 8..12` (`I, J, S, A, T`) refill the hole and shift
     the separator left (`a → a - 1`, `d → d + 1`).
   - **Walk-Right (`states 13..24`, `RBR, BR..HR, IR, CR2, CHK_F, CHK_POS`)**: when `d ∣ k`,
     advances the hole in `F[d]` leftward once per cell of `1^m`, returning to index `0` iff
     `d ∣ m` (equivalently `d ∣ n` since `d ∣ k` and `k + m = n`):
     - If `d ∣ m`: `d ≥ 2` divides `gcd(k, n)`, so `k` is not coprime to `n`; `CP1`/`CP2`/`M_ADV1`
       merge `1^a 0 1^d` into `1^(k + 1)` and advance `k → k + 1, m → m - 1`.
     - If `d ∤ m` and `a > 0`: reuses `S, A, T` to advance `d → d + 1`.
     - If `d ∤ m` and `a = 0` (`d = k`): no `d ∈ [2, k]` divides both `k` and `m`, so
       `gcd(k, n) = 1`; `A2, INC_PHI, INC_RET` prepend `1` to `1^phi` and advance `k → k + 1`.
   - **4-Cell `k`-Advance (`states 27, 29..32`)**: when `m ≥ 2`, rewrites `1 1 0 1 → 0 0 1 0` at
     the `k`/`m` boundary to start `(k + 1, d = 2, m - 1)`. When `m = 1`, enters end-of-`n` cleanup.

3. **Subtraction & Unified Lehmer Divisibility Test (`states 33..47`)**:
   At the end of stage `n`, `END23`/`END4` erase the trailing `1` to produce `1^phi 0 1^(n - 1)`
   with `phi = φ(n)`. Right-to-left subtraction (`SP, SR1, SR2, ADV3_SER, SL1, SL2`) preserves
   `1^phi` while subtracting `phi` from `1^(n - 1)`, landing in state `0` (`BOOT`) on the leftmost
   `1` of `1^phi` with tape `1^phi 0 1^r` where `r = (n - 1) - φ(n)`:
   - `(0, 1) → 0R 13` opens the hole `0 1^(phi - 1)` and enters `RBR` → `BR`:
     - If `r = 0` (`φ(n) = n - 1`, i.e., `n` is prime): `BR(0) → IR(0) → PR_FIX` restores `1^(n - 1)`
       and enters `N1_L → W0..W2` to start stage `n + 1`.
     - If `r > 0` (`φ(n) < n - 1`, i.e., `n` is composite): **Walk-Right** tests whether
       `φ(n) ∣ r` (equivalent to `φ(n) ∣ (n - 1)` since `φ(n) + r = n - 1`):
       - If `φ(n) ∣ r`: `CHK_POS(0) → CP1(0) → CP2(0)` **halts at the unique halting cell `(47, 0)`**.
       - If `φ(n) ∤ r`: `CHK_POS(1) → S → A(0) → A2(0) → N1_S → N1_F` erases the leftmost `1` of
         `1^phi` and fills the separator between `1^(phi - 1)` and `1^r`, producing `1^(n - 1)`
         directly (`(phi - 1) + 1 + r = n - 1`), then `N1_L → W0..W2` starts stage `n + 1`.

## Blank-Tape Milestones

| Stage `n` | `φ(n)` | `r = (n - 1) - φ(n)` | Step at `state 0` (`BOOT(1)`) |
| :---: | :---: | :---: | ---: |
| `3` | `2` | `0` (prime) | `73` |
| `4` | `2` | `1` | `222` |
| `5` | `4` | `0` (prime) | `564` |
| `6` | `2` | `3` | `981` |
| `7` | `6` | `0` (prime) | `1,921` |
| `8` | `4` | `3` | `2,908` |
| `9` | `6` | `2` | `4,764` |
| `10` | `4` | `5` | `6,722` |
| `15` | `8` | `6` | `35,340` |
| `20` | `8` | `11` | `115,384` |
| `30` | `8` | `21` | `658,606` |
| `35` | `24` | `10` | `1,372,305` |

## Verification

From the repository root:

```sh
lake build
lake comparator --config comparator/lehmer_totient_48.json
lake comparator --config comparator/constructive.json
lake comparator --config comparator/all.json
python3 verify.py
```
