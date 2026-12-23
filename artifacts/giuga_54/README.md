# Giuga's Conjecture — 54-State Turing Machine (`giuga_54`)

A 54-state, 2-symbol blank-tape Turing machine (`artifacts/giuga_54/machine.txt`) that halts on
the all-zero tape if and only if **Giuga's conjecture (1950)** is false:

$$\forall n > 1,\quad n \mid \left(1 + \sum_{k=1}^{n-1} k^{n-1}\right) \implies n \text{ is prime}.$$

## Machine Summary

| Property | Value |
|---|---|
| States / Symbols | `54` states (`0`–`53`), `2` symbols (`0`, `1`) |
| Defined transitions | `107 / 108` (`100%` dynamic coverage, `0` dead transitions) |
| Halting transition | Unique: `(29, 0) = ---` |
| Start state | `0` (all-blank tape) |
| Blank-tape self-boot | `20` steps to first trial checkpoint `(N = 2, d = 2)` |
| SHA-256 (`machine.txt`) | `486a20d68b4b227008866026297691b388eac407c644b8d986e547b2a27fd902` |

## Mathematical Basis (Giuga 1950)

Giuga (1950) proved that for every integer $n > 1$,

$$n \mid \left(1 + \sum_{k=1}^{n-1} k^{n-1}\right) \iff \forall p \text{ prime},\; p \mid n \implies p \mid \left(\frac{n}{p} - 1\right) \;\wedge\; (p - 1) \mid \left(\frac{n}{p} - 1\right).$$

(Note that $p \mid (n/p - 1)$ automatically implies $p^2 \nmid n$, so $n$ is squarefree, and
$(p - 1) \mid (n/p - 1) \iff (p - 1) \mid (n - 1)$ since $\gcd(p, p - 1) = 1$.)

Writing $a = n - d$ for each trial divisor $2 \le d \le n$:
- $d \mid n \iff d \mid a$, and when $d \mid a$ the quotient is $q = a / d = n / d - 1$.
- For $d < n$, the machine skips non-divisors ($d \nmid a$) and composite divisors ($\neg\text{Prime}(d)$), and for every prime divisor $d \mid n$ checks both $d \mid q$ and $(d - 1) \mid q$. If either fails, $n$ is rejected and the machine advances to $n + 1$.
- When $a = 0$ ($d = n$), every prime factor $p < n$ of $n$ has passed both checks. Calling the same primality test on $n$: if $n$ is prime, the machine advances to $n + 1$; if $n$ is composite, the machine **halts** at `(29, 0) = ---`.

## Architecture

At each trial checkpoint `(N, d)` ($N = a + d \ge 2$, $2 \le d \le N$), the tape is

$$\dots\, 0 \; 1^a \; 0 \; 0 \; 0 \; 1^{d-1} \; 0\,\dots$$

in state `0`, with the head on the cell immediately left of the three zeros (`1` if $a \ge 1$, `0`
if $a = 0$).

1. **Zero-cost blank-tape self-boot (`20` steps):** Started in state `0` on the all-blank tape, the
   machine executes existing transitions
   (`0 → 1 → 3 → 13 → 14 → 37 → 52 → 15 → 15 → 31 → 30 → 32 → 32 → 33 → 33 → 34 → 35 → 36 → 34 → 35 → 0`)
   and lands directly on `(N = 2, d = 2)` at step `20`.
2. **Division `div_A` (`0`–`13`):** For $a \ge 1$, walks a hole left-to-right across $1^a$,
   stepping a cyclic hole rightward across the $d$-cell field $0\,1^{d-1}$ and appending `1` to $Q$
   immediately right of $D$ on each wrap. At completion, $Q = 1^{\lfloor a/d \rfloor}$ and the hole
   in $D$ is at position $a \bmod d$.
   - If $a \bmod d \ne 0$: fills the hole in $D$, erases $Q$, and increments $d$ ($a \mapsto a - 1$,
     $d \mapsto d + 1$).
   - If $a \bmod d = 0$ (or $a = 0$): fills `D[0]` and enters state `14` of the embedded primality
     kernel with $1^d$ flanked by `0 0` on the left and `0` $1^q$ on the right.
3. **Embedded 14-state single-zero-safe primality kernel (`4, 11, 14, 16..20, 22..28`):**
   Direct embedding of the 14-state single-zero-safe trial-division kernel from `goldbach_19`,
   testing primality of $d \ge 2$ in place without disturbing $A$ or $Q$:
   - **Composite $d$** exits via `17(0) → 1R28` (`K_COMP`) to state `29` on the first cell of $Q$:
     - Reading `0` ($Q$ empty $\iff a = 0$ and $N$ composite): **HALT** at `(29, 0) = ---`.
     - Reading `1` ($Q$ nonempty $\iff d < N$ is a composite proper divisor): erases $Q$, restores
       the `0 0` buffer before $D$, and increments $d$.
   - **Prime $d$** exits via `20(0) → 0R21` (`P_PRIME`) on the first cell of $Q$:
     - Reading `0` ($Q$ empty $\iff a = 0$ and $N$ prime): merges into $1^{N+2}$ via `38` and resets
       to `(N + 1, 2)`.
     - Reading `1` ($Q$ nonempty $\iff d < N$ is a prime factor): enters `mod_Q`.
4. **Two-pass quotient divisibility `mod_Q` (`21, 39..53`):**
   Walks a hole left-to-right across $Q = 1^q$, stepping a cyclic hole leftward across $1^k$ so that
   the hole lands on position `0` iff $k \mid q$, restoring solid $1^k$ on exit into state `48`:
   - **Pass 1 ($k = d$):** Checks $d \mid q$. On pass, erases `D[0]` (leaving $1^{d-1}$ with $d - 1 \ge 1$,
     working uniformly even for $d = 2$) and re-enters state `21`.
   - **Pass 2 ($k = d - 1$):** Checks $(d - 1) \mid q$. On pass, restores `D[0]`, erases $Q$, and
     increments $d$.
   - **Fail (either pass):** Merges $A$ and $D$ into $1^{N+2}$ via states `49, 38`, erases $Q$ via
     shared `31 → 30 → 32 → 33`, detects the blank left boundary at `35(0)`, and splits $1^{N+2}$
     into `(N + 1, 2)` via `37 → 52 → 50 → 35`.

## Verification Milestones

Verified from the all-blank tape in state `0` (independent Python and C++ simulations):

| Candidate `N` | Step entering `(N, d = 2)` | Notes |
|---:|---:|---|
| `2` | `20` | Self-boot completes; prime |
| `3` | `51` | Prime |
| `4` | `122` | Composite; fails Pass 1 at `d = 2` (`2 ∤ 1`) |
| `6` | `448` | Passes `d = 2` (`2 ∣ 2`, `1 ∣ 2`), fails `d = 3` (`3 ∤ 1`) |
| `21` | `29,195` | First odd composite passing a prime (`d = 3`: `3 ∣ 6`, `2 ∣ 6`) |
| `30` | `102,340` | First weak Giuga number (`2·3·5`); passes `d = 2` (`q = 14`), fails Pass 2 at `d = 3` (`3 ∣ 9`, `2 ∤ 9`) |
| `50` | `660,154` | — |
| `65` | `1,656,979` | 731 checkpoints matched |
| `100` | `7,615,272` | 1,534 checkpoints matched |

- **Transition coverage:** `103 / 107` transitions are exercised during `N = 2..100`. The remaining 4
  transitions `(17, 0)`, `(28, 0)`, `(28, 1)`, `(29, 1)` (composite proper divisor skip) first
  trigger naturally at $N = 705 = 3 \cdot 5 \cdot 47$ (where prime factors `3` and `5` both pass
  Giuga's conditions so composite divisor `d = 15` is reached and skipped before rejection at `d = 47`,
  verified planted from `(705, 2)` to `(706, 2)` in `22,850,741` steps), giving **107 / 107 = 100%**
  coverage.
- **Planted verification:** Verified all 3,160 single-checkpoint transitions for $2 \le d \le N \le 80$,
  weak Giuga numbers $N = 30, 858$, Carmichael numbers $N = 561, 1105$, and synthetic halting runs
  including `(N = 405, d = 4)` (passes prime `d = 5` in both passes, skips 6 composite divisors, and
  halts cleanly at `(29, 0)`).

## Formal Verification (`Cryptids/Giuga54.lean`, `Cryptids/Semantics/Giuga54.lean`)

- **`halts_giuga54_iff`** (`[propext, Quot.sound]`, zero `Classical.choice`):
  `ConjectureMachines.Halts giuga54 ↔ ∃ n : ℕ, IsGiugaWitness n`.
- **`giuga_1950_iff`** (`[propext, Classical.choice, Quot.sound]`):
  Formal proof of Giuga's 1950 prime-divisor criterion via `FiniteField.sum_pow_units` over `ZMod p`.
- **`halts_giuga54_iff_exists_counterexample`** (`[propext, Classical.choice, Quot.sound]`):
  `ConjectureMachines.Halts giuga54 ↔ ∃ n : ℕ, 1 < n ∧ ¬ n.Prime ∧ n ∣ (1 + ∑ k ∈ Finset.Ioo 0 n, k ^ (n - 1))`.
- **`halts_giuga54_iff_not_giuga`** (`[propext, Classical.choice, Quot.sound]`):
  `ConjectureMachines.Halts giuga54 ↔ ¬ GiugaConjecture`.
