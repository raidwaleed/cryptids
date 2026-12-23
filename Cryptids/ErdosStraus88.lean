/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Machines
public import Cryptids.Propositions

/-!
# ErdosStraus88

The 88-state, 2-symbol blank-tape Turing machine `erdos_straus_88` halts on the blank tape if and
only if the Erdős–Straus Conjecture (1948) is false:

$$\exists n \ge 2,\quad \forall x, y, z \ge 1,\quad 4 x y z \ne n (y z + x z + x y).$$

## Mathematical Reduction

For any `n ≥ 2`:
* If `n = 2 * m` (`m ≥ 1`), then `(x, y, z) = (m, 2 * m, 2 * m)` satisfies
  `4 * x * y * z = n * (y * z + x * z + x * y)`.
* If `n = 4 * k + 3`, then `(x, y, z) = (k + 1, (k + 1) * n + 1, (k + 1) * n * ((k + 1) * n + 1))`
  satisfies `4 * x * y * z = n * (y * z + x * z + x * y)`.
* Thus every counterexample has `n = 4 * k + 5` (`k : ℕ`).

For `n = 4 * k + 5`, ordering `x ≤ y ≤ z` gives `n < 4 * x ≤ 3 * n`, hence `k + 2 ≤ x ≤ n`, and
writing `a = 4 * x - n` (`a ≡ 3 (mod 4)`, `3 ≤ a < n * x = b`) and `b = n * x`:
`HasErdosStraus n ↔ ∃ x, k + 2 ≤ x ∧ x ≤ n ∧ HasTwoUnit (4 * x - n) (n * x)`, where
`HasTwoUnit a b ↔ ∃ y z, 0 < y ∧ 0 < z ∧ a * y * z = b * (y + z)`.
Moreover, ordering `y ≤ z` gives `b < a * y ≤ 2 * b` and `(a * y - b) ∣ (b * y)`. Writing
`b = b_rem + pos` with `pos = a * y - b` (or `pos = a * y` before the first wrap) gives
`pos ∣ (b * y) ↔ pos ∣ (y * b_rem)` with zero false positives (exact hits `b_rem = 0` correspond to
`a * y = b` or `a * y = 2 * b`, both yielding valid 2-unit decompositions).

## Machine Architecture

Loaded directly from `artifacts/erdos_straus_88/machine.txt` in `Machines.lean` (88 states,
175/176 defined transitions, unique halting cell `(50, 0) = ---`, zero dead transitions):
* **Boot (`start_25`)**: from the all-blank tape in state `0`, reaches `roundEntry 5`
  (`1^6 0 1` in state `74`) in 25 steps.
* **Round Setup (`round_setup`)**: from `roundEntry n`, builds `a = 3 * n` (`1^(3n+1)`) and
  `b = n * n` (`1^(n^2) 0 0 1^(n+1) 0 1^(3n+1)`), entering `abEntry n (3 * n) (n * n)`.
* **Inner `y`-loop (`SHIFT`, `WRAP`, `DIV`)**: maintains `b = b_rem + pos`, shifting `pos += a`
  cyclically (`w = true` before the first wrap `a * y > b`, `w = false` after the first wrap),
  incrementing `y += 1`, and testing `pos ∣ (y * b_rem)`.
  * Divisibility (including exact hit `b_rem = 0`) jumps to `PASS_N` (`pass_n`), erasing the tape
    except `n + 1`, adding `4` to `n`, and reaching `roundEntry (n + 4)`.
  * Second wrap (`a * y > 2 * b`) jumps to `FAIL_X`: erases `y`, trims `1^(b+1)` to `1^b 0 0`,
    subtracts `4` from `a` (halting at the unique halting cell `(50, 0)` iff `a = 3`), subtracts
    `n` from `b`, and re-enters `abEntry n (a - 4) (b - n)`.

## Proof Structure & Axiom Hygiene

* `halts_iff_exists_counterexample` proves
  `ConjectureMachines.Halts erdosStraus88 ↔ ∃ n : ℕ, 2 ≤ n ∧ ¬ HasErdosStraus n`
  **constructively** (only `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorry`,
  zero `native_decide`).
* `halts_iff_not_erdosStraus` deduces
  `ConjectureMachines.Halts erdosStraus88 ↔ ¬ ErdosStrausConjecture`
  using `Classical.choice` solely for `¬ (∀ n, P n) → ∃ n, ¬ P n`.
-/

@[expose] public section

namespace ConjectureMachines.ErdosStraus88

open Turing (Dir)
open StateTransition

/-! ## 1. Machine Definition & Auxiliary Predicate -/

/-- The 88-state, 2-symbol blank-tape Erdős–Straus Turing machine (`erdos_straus_88`), loaded
from `artifacts/erdos_straus_88/machine.txt` in `Machines.lean`. -/
abbrev erdosStraus88 : Machine 88 2 := Machines.erdosStraus88

/-- `a / b` admits a 2-unit-fraction decomposition `a / b = 1 / y + 1 / z` in positive naturals. -/
def HasTwoUnit (a b : ℕ) : Prop :=
  ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ a * y * z = b * (y + z)

/-! ## 2. Tape, Step, and Sweep Helpers -/

/-- The all-blank half tape. -/
def B0 : ListBlank (Fin 2) := ListBlank.mk []

theorem B0_cons_zero : B0.cons 0 = B0 := ListBlank.cons_head_tail B0

/-- Head on the first cell of `L`. -/
def mkL (L R : ListBlank (Fin 2)) : Tape (Fin 2) := ⟨L.head, L.tail, R⟩

@[simp] theorem mkL_cons (a : Fin 2) (L R : ListBlank (Fin 2)) : mkL (L.cons a) R = ⟨a, L, R⟩ := by
  simp [mkL]

@[simp] theorem mk'_cons (a : Fin 2) (L R : ListBlank (Fin 2)) :
    Tape.mk' L (R.cons a) = ⟨a, L, R⟩ := by
  simp [Tape.mk']

@[simp] theorem mk'_B0 (L : ListBlank (Fin 2)) : Tape.mk' L B0 = ⟨0, L, B0⟩ := rfl

@[simp] theorem mkL_B0 (R : ListBlank (Fin 2)) : mkL B0 R = ⟨0, B0, R⟩ := rfl

/-- `n` steps of `M` from `c`, or `none` if `M` halts first. -/
def nSteps (M : Machine 88 2) (n : ℕ) : Cfg 88 2 → Option (Cfg 88 2) :=
  Nat.rec (motive := fun _ => Cfg 88 2 → Option (Cfg 88 2))
    (fun c => some c)
    (fun _ ih c => (step M c).bind ih)
    n

@[simp] theorem nSteps_zero (M : Machine 88 2) (c : Cfg 88 2) : nSteps M 0 c = some c := rfl

@[simp] theorem nSteps_succ (M : Machine 88 2) (n : ℕ) (c : Cfg 88 2) :
    nSteps M (n + 1) c = (step M c).bind (nSteps M n) := rfl

theorem nSteps_reaches {M : Machine 88 2} {n : ℕ} {c c' : Cfg 88 2}
    (h : nSteps M n c = some c') : Reaches (step M) c c' := by
  induction n generalizing c with
  | zero =>
    injection h with h'
    subst h'
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    simp only [nSteps_succ, Option.bind_eq_some_iff] at h
    obtain ⟨c₁, hstep, hrest⟩ := h
    exact Relation.ReflTransGen.head hstep (ih hrest)

theorem nSteps_add {M : Machine 88 2} (m n : ℕ) (c : Cfg 88 2) :
    nSteps M (m + n) c = (nSteps M m c).bind (nSteps M n) := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, nSteps_succ, nSteps_succ]
    cases step M c <;> simp [ih]

theorem nSteps_bind_eq {M : Machine 88 2} {m n : ℕ} {c c₁ c₂ : Cfg 88 2}
    (h₁ : nSteps M m c = some c₁) (h₂ : nSteps M n c₁ = some c₂) :
    nSteps M (m + n) c = some c₂ := by
  rw [nSteps_add, h₁, Option.bind_some, h₂]

theorem step_one {M : Machine 88 2} {c c₁ : Cfg 88 2} (h : step M c = some c₁) :
    nSteps M 1 c = some c₁ := by
  rw [nSteps_succ, h]; rfl

theorem reaches_imp_nSteps {M : Machine 88 2} {a b : Cfg 88 2}
    (h : Reaches (step M) a b) : ∃ k, nSteps M k a = some b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, nSteps_bind_eq hk (step_one hstep)⟩

theorem nSteps_eq_none_of_step_none {M : Machine 88 2} {k : ℕ} (s : ℕ) {a b : Cfg 88 2}
    (hk : nSteps M k a = some b) (hnone : step M b = none) (hks : k < s) :
    nSteps M s a = none := by
  have hs : s = k + ((s - k - 1) + 1) := by omega
  rw [hs, nSteps_add, hk, Option.bind_some, nSteps_succ, hnone, Option.bind_none]

theorem stepR {q q' : Fin 88} {a b : Fin 2}
    (h : erdosStraus88.transition q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step erdosStraus88 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

theorem stepL {q q' : Fin 88} {a b : Fin 2}
    (h : erdosStraus88.transition q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step erdosStraus88 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

/-! ## 3. Transition Table (One Lemma per Cell) -/

abbrev M := erdosStraus88

theorem s0_0 (L R) : step M ⟨0, ⟨0, L, R⟩⟩ = some ⟨1, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s0_1 (L R) : step M ⟨0, ⟨1, L, R⟩⟩ = some ⟨47, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s1_0 (L R) : step M ⟨1, ⟨0, L, R⟩⟩ = some ⟨11, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s1_1 (L R) : step M ⟨1, ⟨1, L, R⟩⟩ = some ⟨81, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s2_0 (L R) : step M ⟨2, ⟨0, L, R⟩⟩ = some ⟨18, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s2_1 (L R) : step M ⟨2, ⟨1, L, R⟩⟩ = some ⟨3, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s3_0 (L R) : step M ⟨3, ⟨0, L, R⟩⟩ = some ⟨4, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s3_1 (L R) : step M ⟨3, ⟨1, L, R⟩⟩ = some ⟨3, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s4_0 (L R) : step M ⟨4, ⟨0, L, R⟩⟩ = some ⟨5, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s4_1 (L R) : step M ⟨4, ⟨1, L, R⟩⟩ = some ⟨4, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s5_0 (L R) : step M ⟨5, ⟨0, L, R⟩⟩ = some ⟨6, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s5_1 (L R) : step M ⟨5, ⟨1, L, R⟩⟩ = some ⟨5, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s6_0 (L R) : step M ⟨6, ⟨0, L, R⟩⟩ = some ⟨12, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s6_1 (L R) : step M ⟨6, ⟨1, L, R⟩⟩ = some ⟨7, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s7_0 (L R) : step M ⟨7, ⟨0, L, R⟩⟩ = some ⟨8, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s7_1 (L R) : step M ⟨7, ⟨1, L, R⟩⟩ = some ⟨7, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s8_0 (L R) : step M ⟨8, ⟨0, L, R⟩⟩ = some ⟨9, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s8_1 (L R) : step M ⟨8, ⟨1, L, R⟩⟩ = some ⟨8, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s9_0 (L R) : step M ⟨9, ⟨0, L, R⟩⟩ = some ⟨10, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s9_1 (L R) : step M ⟨9, ⟨1, L, R⟩⟩ = some ⟨9, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s10_0 (L R) : step M ⟨10, ⟨0, L, R⟩⟩ = some ⟨1, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s10_1 (L R) : step M ⟨10, ⟨1, L, R⟩⟩ = some ⟨48, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s11_0 (L R) : step M ⟨11, ⟨0, L, R⟩⟩ = some ⟨42, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s11_1 (L R) : step M ⟨11, ⟨1, L, R⟩⟩ = some ⟨2, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s12_0 (L R) : step M ⟨12, ⟨0, L, R⟩⟩ = some ⟨13, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s12_1 (L R) : step M ⟨12, ⟨1, L, R⟩⟩ = some ⟨12, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s13_0 (L R) : step M ⟨13, ⟨0, L, R⟩⟩ = some ⟨39, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s13_1 (L R) : step M ⟨13, ⟨1, L, R⟩⟩ = some ⟨14, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s14_0 (L R) : step M ⟨14, ⟨0, L, R⟩⟩ = some ⟨14, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s14_1 (L R) : step M ⟨14, ⟨1, L, R⟩⟩ = some ⟨15, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s15_0 (L R) : step M ⟨15, ⟨0, L, R⟩⟩ = some ⟨16, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s15_1 (L R) : step M ⟨15, ⟨1, L, R⟩⟩ = some ⟨15, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s16_0 (L R) : step M ⟨16, ⟨0, L, R⟩⟩ = some ⟨17, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s16_1 (L R) : step M ⟨16, ⟨1, L, R⟩⟩ = some ⟨16, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s17_0 (L R) : step M ⟨17, ⟨0, L, R⟩⟩ = some ⟨24, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s17_1 (L R) : step M ⟨17, ⟨1, L, R⟩⟩ = some ⟨6, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s18_0 (L R) : step M ⟨18, ⟨0, L, R⟩⟩ = some ⟨19, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s18_1 (L R) : step M ⟨18, ⟨1, L, R⟩⟩ = some ⟨18, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s19_0 (L R) : step M ⟨19, ⟨0, L, R⟩⟩ = some ⟨0, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s19_1 (L R) : step M ⟨19, ⟨1, L, R⟩⟩ = some ⟨19, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s20_0 (L R) : step M ⟨20, ⟨0, L, R⟩⟩ = some ⟨21, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s20_1 (L R) : step M ⟨20, ⟨1, L, R⟩⟩ = some ⟨20, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s21_0 (L R) : step M ⟨21, ⟨0, L, R⟩⟩ = some ⟨49, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s21_1 (L R) : step M ⟨21, ⟨1, L, R⟩⟩ = some ⟨22, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s22_0 (L R) : step M ⟨22, ⟨0, L, R⟩⟩ = some ⟨23, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s22_1 (L R) : step M ⟨22, ⟨1, L, R⟩⟩ = some ⟨22, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s23_0 (L R) : step M ⟨23, ⟨0, L, R⟩⟩ = some ⟨24, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s23_1 (L R) : step M ⟨23, ⟨1, L, R⟩⟩ = some ⟨17, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s24_0 (L R) : step M ⟨24, ⟨0, L, R⟩⟩ = some ⟨24, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s24_1 (L R) : step M ⟨24, ⟨1, L, R⟩⟩ = some ⟨25, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s25_0 (L R) : step M ⟨25, ⟨0, L, R⟩⟩ = some ⟨36, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s25_1 (L R) : step M ⟨25, ⟨1, L, R⟩⟩ = some ⟨26, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s26_0 (L R) : step M ⟨26, ⟨0, L, R⟩⟩ = some ⟨29, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s26_1 (L R) : step M ⟨26, ⟨1, L, R⟩⟩ = some ⟨26, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s27_0 (L R) : step M ⟨27, ⟨0, L, R⟩⟩ = some ⟨28, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s27_1 (L R) : step M ⟨27, ⟨1, L, R⟩⟩ = some ⟨27, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s28_0 (L R) : step M ⟨28, ⟨0, L, R⟩⟩ = some ⟨25, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s28_1 (L R) : step M ⟨28, ⟨1, L, R⟩⟩ = some ⟨28, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s29_0 (L R) : step M ⟨29, ⟨0, L, R⟩⟩ = some ⟨27, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s29_1 (L R) : step M ⟨29, ⟨1, L, R⟩⟩ = some ⟨30, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s30_0 (L R) : step M ⟨30, ⟨0, L, R⟩⟩ = some ⟨31, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s30_1 (L R) : step M ⟨30, ⟨1, L, R⟩⟩ = some ⟨30, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s31_0 (L R) : step M ⟨31, ⟨0, L, R⟩⟩ = some ⟨32, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s31_1 (L R) : step M ⟨31, ⟨1, L, R⟩⟩ = some ⟨31, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s32_0 (L R) : step M ⟨32, ⟨0, L, R⟩⟩ = some ⟨33, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s32_1 (L R) : step M ⟨32, ⟨1, L, R⟩⟩ = some ⟨34, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s33_0 (L R) : step M ⟨33, ⟨0, L, R⟩⟩ = some ⟨32, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s33_1 (L R) : step M ⟨33, ⟨1, L, R⟩⟩ = some ⟨33, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s34_0 (L R) : step M ⟨34, ⟨0, L, R⟩⟩ = some ⟨35, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s34_1 (L R) : step M ⟨34, ⟨1, L, R⟩⟩ = some ⟨34, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s35_0 (L R) : step M ⟨35, ⟨0, L, R⟩⟩ = some ⟨29, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s35_1 (L R) : step M ⟨35, ⟨1, L, R⟩⟩ = some ⟨35, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s36_0 (L R) : step M ⟨36, ⟨0, L, R⟩⟩ = some ⟨37, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s36_1 (L R) : step M ⟨36, ⟨1, L, R⟩⟩ = some ⟨36, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s37_0 (L R) : step M ⟨37, ⟨0, L, R⟩⟩ = some ⟨53, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s37_1 (L R) : step M ⟨37, ⟨1, L, R⟩⟩ = some ⟨38, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s38_0 (L R) : step M ⟨38, ⟨0, L, R⟩⟩ = some ⟨7, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s38_1 (L R) : step M ⟨38, ⟨1, L, R⟩⟩ = some ⟨38, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s39_0 (L R) : step M ⟨39, ⟨0, L, R⟩⟩ = some ⟨39, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s39_1 (L R) : step M ⟨39, ⟨1, L, R⟩⟩ = some ⟨40, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s40_0 (L R) : step M ⟨40, ⟨0, L, R⟩⟩ = some ⟨41, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s40_1 (L R) : step M ⟨40, ⟨1, L, R⟩⟩ = some ⟨40, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s41_0 (L R) : step M ⟨41, ⟨0, L, R⟩⟩ = some ⟨42, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s41_1 (L R) : step M ⟨41, ⟨1, L, R⟩⟩ = some ⟨41, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s42_0 (L R) : step M ⟨42, ⟨0, L, R⟩⟩ = some ⟨66, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s42_1 (L R) : step M ⟨42, ⟨1, L, R⟩⟩ = some ⟨43, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s43_0 (L R) : step M ⟨43, ⟨0, L, R⟩⟩ = some ⟨43, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s43_1 (L R) : step M ⟨43, ⟨1, L, R⟩⟩ = some ⟨44, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s44_0 (L R) : step M ⟨44, ⟨0, L, R⟩⟩ = some ⟨45, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s44_1 (L R) : step M ⟨44, ⟨1, L, R⟩⟩ = some ⟨44, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s45_0 (L R) : step M ⟨45, ⟨0, L, R⟩⟩ = some ⟨46, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s45_1 (L R) : step M ⟨45, ⟨1, L, R⟩⟩ = some ⟨45, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s46_0 (L R) : step M ⟨46, ⟨0, L, R⟩⟩ = some ⟨0, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s46_1 (L R) : step M ⟨46, ⟨1, L, R⟩⟩ = some ⟨46, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s47_0 (L R) : step M ⟨47, ⟨0, L, R⟩⟩ = some ⟨20, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s47_1 (L R) : step M ⟨47, ⟨1, L, R⟩⟩ = some ⟨48, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s48_0 (L R) : step M ⟨48, ⟨0, L, R⟩⟩ = some ⟨2, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s48_1 (L R) : step M ⟨48, ⟨1, L, R⟩⟩ = some ⟨49, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s49_0 (L R) : step M ⟨49, ⟨0, L, R⟩⟩ = some ⟨16, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s49_1 (L R) : step M ⟨49, ⟨1, L, R⟩⟩ = some ⟨50, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s50_0 (L R : ListBlank (Fin 2)) : step M ⟨50, ⟨0, L, R⟩⟩ = none := rfl
theorem s50_1 (L R) : step M ⟨50, ⟨1, L, R⟩⟩ = some ⟨51, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s51_0 (L R) : step M ⟨51, ⟨0, L, R⟩⟩ = some ⟨52, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s51_1 (L R) : step M ⟨51, ⟨1, L, R⟩⟩ = some ⟨51, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s52_0 (L R) : step M ⟨52, ⟨0, L, R⟩⟩ = some ⟨53, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s52_1 (L R) : step M ⟨52, ⟨1, L, R⟩⟩ = some ⟨52, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s53_0 (L R) : step M ⟨53, ⟨0, L, R⟩⟩ = some ⟨62, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s53_1 (L R) : step M ⟨53, ⟨1, L, R⟩⟩ = some ⟨54, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s54_0 (L R) : step M ⟨54, ⟨0, L, R⟩⟩ = some ⟨9, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s54_1 (L R) : step M ⟨54, ⟨1, L, R⟩⟩ = some ⟨55, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s55_0 (L R) : step M ⟨55, ⟨0, L, R⟩⟩ = some ⟨56, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s55_1 (L R) : step M ⟨55, ⟨1, L, R⟩⟩ = some ⟨55, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s56_0 (L R) : step M ⟨56, ⟨0, L, R⟩⟩ = some ⟨56, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s56_1 (L R) : step M ⟨56, ⟨1, L, R⟩⟩ = some ⟨57, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s57_0 (L R) : step M ⟨57, ⟨0, L, R⟩⟩ = some ⟨58, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s57_1 (L R) : step M ⟨57, ⟨1, L, R⟩⟩ = some ⟨57, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s58_0 (L R) : step M ⟨58, ⟨0, L, R⟩⟩ = some ⟨74, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s58_1 (L R) : step M ⟨58, ⟨1, L, R⟩⟩ = some ⟨59, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s59_0 (L R) : step M ⟨59, ⟨0, L, R⟩⟩ = some ⟨60, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s59_1 (L R) : step M ⟨59, ⟨1, L, R⟩⟩ = some ⟨59, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s60_0 (L R) : step M ⟨60, ⟨0, L, R⟩⟩ = some ⟨60, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s60_1 (L R) : step M ⟨60, ⟨1, L, R⟩⟩ = some ⟨61, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s61_0 (L R) : step M ⟨61, ⟨0, L, R⟩⟩ = some ⟨54, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s61_1 (L R) : step M ⟨61, ⟨1, L, R⟩⟩ = some ⟨61, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s62_0 (L R) : step M ⟨62, ⟨0, L, R⟩⟩ = some ⟨63, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s62_1 (L R) : step M ⟨62, ⟨1, L, R⟩⟩ = some ⟨62, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s63_0 (L R) : step M ⟨63, ⟨0, L, R⟩⟩ = some ⟨64, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s63_1 (L R) : step M ⟨63, ⟨1, L, R⟩⟩ = some ⟨63, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s64_0 (L R) : step M ⟨64, ⟨0, L, R⟩⟩ = some ⟨65, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s64_1 (L R) : step M ⟨64, ⟨1, L, R⟩⟩ = some ⟨65, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s65_0 (L R) : step M ⟨65, ⟨0, L, R⟩⟩ = some ⟨65, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s65_1 (L R) : step M ⟨65, ⟨1, L, R⟩⟩ = some ⟨66, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s66_0 (L R) : step M ⟨66, ⟨0, L, R⟩⟩ = some ⟨58, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s66_1 (L R) : step M ⟨66, ⟨1, L, R⟩⟩ = some ⟨66, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s67_0 (L R) : step M ⟨67, ⟨0, L, R⟩⟩ = some ⟨68, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s67_1 (L R) : step M ⟨67, ⟨1, L, R⟩⟩ = some ⟨67, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s68_0 (L R) : step M ⟨68, ⟨0, L, R⟩⟩ = some ⟨69, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s68_1 (L R) : step M ⟨68, ⟨1, L, R⟩⟩ = some ⟨68, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s69_0 (L R) : step M ⟨69, ⟨0, L, R⟩⟩ = some ⟨87, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s69_1 (L R) : step M ⟨69, ⟨1, L, R⟩⟩ = some ⟨70, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s70_0 (L R) : step M ⟨70, ⟨0, L, R⟩⟩ = some ⟨71, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s70_1 (L R) : step M ⟨70, ⟨1, L, R⟩⟩ = some ⟨70, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s71_0 (L R) : step M ⟨71, ⟨0, L, R⟩⟩ = some ⟨71, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s71_1 (L R) : step M ⟨71, ⟨1, L, R⟩⟩ = some ⟨72, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s72_0 (L R) : step M ⟨72, ⟨0, L, R⟩⟩ = some ⟨72, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s72_1 (L R) : step M ⟨72, ⟨1, L, R⟩⟩ = some ⟨73, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s73_0 (L R) : step M ⟨73, ⟨0, L, R⟩⟩ = some ⟨74, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s73_1 (L R) : step M ⟨73, ⟨1, L, R⟩⟩ = some ⟨73, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s74_0 (L R) : step M ⟨74, ⟨0, L, R⟩⟩ = some ⟨67, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s74_1 (L R) : step M ⟨74, ⟨1, L, R⟩⟩ = some ⟨75, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s75_0 (L R) : step M ⟨75, ⟨0, L, R⟩⟩ = some ⟨80, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s75_1 (L R) : step M ⟨75, ⟨1, L, R⟩⟩ = some ⟨76, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s76_0 (L R) : step M ⟨76, ⟨0, L, R⟩⟩ = some ⟨77, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s76_1 (L R) : step M ⟨76, ⟨1, L, R⟩⟩ = some ⟨76, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s77_0 (L R) : step M ⟨77, ⟨0, L, R⟩⟩ = some ⟨80, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s77_1 (L R) : step M ⟨77, ⟨1, L, R⟩⟩ = some ⟨77, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s78_0 (L R) : step M ⟨78, ⟨0, L, R⟩⟩ = some ⟨79, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s78_1 (L R) : step M ⟨78, ⟨1, L, R⟩⟩ = some ⟨78, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s79_0 (L R) : step M ⟨79, ⟨0, L, R⟩⟩ = some ⟨75, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s79_1 (L R) : step M ⟨79, ⟨1, L, R⟩⟩ = some ⟨79, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s80_0 (L R) : step M ⟨80, ⟨0, L, R⟩⟩ = some ⟨81, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s80_1 (L R) : step M ⟨80, ⟨1, L, R⟩⟩ = some ⟨1, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s81_0 (L R) : step M ⟨81, ⟨0, L, R⟩⟩ = some ⟨78, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s81_1 (L R) : step M ⟨81, ⟨1, L, R⟩⟩ = some ⟨82, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s82_0 (L R) : step M ⟨82, ⟨0, L, R⟩⟩ = some ⟨83, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s82_1 (L R) : step M ⟨82, ⟨1, L, R⟩⟩ = some ⟨82, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s83_0 (L R) : step M ⟨83, ⟨0, L, R⟩⟩ = some ⟨84, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s83_1 (L R) : step M ⟨83, ⟨1, L, R⟩⟩ = some ⟨83, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s84_0 (L R) : step M ⟨84, ⟨0, L, R⟩⟩ = some ⟨67, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s84_1 (L R) : step M ⟨84, ⟨1, L, R⟩⟩ = some ⟨85, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s85_0 (L R) : step M ⟨85, ⟨0, L, R⟩⟩ = some ⟨77, Tape.mk' (L.cons 0) R⟩ := stepR rfl L R
theorem s85_1 (L R) : step M ⟨85, ⟨1, L, R⟩⟩ = some ⟨86, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s86_0 (L R) : step M ⟨86, ⟨0, L, R⟩⟩ = some ⟨84, mkL L (R.cons 0)⟩ := stepL rfl L R
theorem s86_1 (L R) : step M ⟨86, ⟨1, L, R⟩⟩ = some ⟨86, mkL L (R.cons 1)⟩ := stepL rfl L R
theorem s87_0 (L R) : step M ⟨87, ⟨0, L, R⟩⟩ = some ⟨85, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R
theorem s87_1 (L R) : step M ⟨87, ⟨1, L, R⟩⟩ = some ⟨87, Tape.mk' (L.cons 1) R⟩ := stepR rfl L R

/-! ## 4. Blocks of Ones & Zeros, Sweeps, and `Run` -/

/-- `k` ones in front of `L` (nearest first). -/
def ones (k : ℕ) (L : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  ListBlank.append (List.replicate k 1) L

/-- `k` zeros in front of `L` (nearest first). -/
def zeros (k : ℕ) (L : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  ListBlank.append (List.replicate k 0) L

@[simp] theorem ones_zero (L : ListBlank (Fin 2)) : ones 0 L = L := rfl
theorem ones_succ (k : ℕ) (L : ListBlank (Fin 2)) : ones (k + 1) L = (ones k L).cons 1 := rfl

theorem ones_succ' (k : ℕ) (L : ListBlank (Fin 2)) : ones (k + 1) L = ones k (L.cons 1) := by
  rw [ones, List.replicate_succ', ListBlank.append_assoc]; rfl

theorem ones_cons_one (k : ℕ) (L : ListBlank (Fin 2)) : ones k (L.cons 1) = ones (k + 1) L :=
  (ones_succ' k L).symm

theorem ones_add (j k : ℕ) (L : ListBlank (Fin 2)) : ones (j + k) L = ones j (ones k L) := by
  rw [ones, List.replicate_add, ListBlank.append_assoc]; rfl

@[simp] theorem zeros_zero (L : ListBlank (Fin 2)) : zeros 0 L = L := rfl
theorem zeros_succ (k : ℕ) (L : ListBlank (Fin 2)) : zeros (k + 1) L = (zeros k L).cons 0 := rfl

theorem zeros_succ' (k : ℕ) (L : ListBlank (Fin 2)) : zeros (k + 1) L = zeros k (L.cons 0) := by
  rw [zeros, List.replicate_succ', ListBlank.append_assoc]; rfl

theorem zeros_cons_zero (k : ℕ) (L : ListBlank (Fin 2)) : zeros k (L.cons 0) = zeros (k + 1) L :=
  (zeros_succ' k L).symm

theorem zeros_add (j k : ℕ) (L : ListBlank (Fin 2)) : zeros (j + k) L = zeros j (zeros k L) := by
  rw [zeros, List.replicate_add, ListBlank.append_assoc]; rfl

@[simp] theorem zeros_B0 (k : ℕ) : zeros k B0 = B0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [zeros_succ, ih, B0_cons_zero]

theorem sweepR {q : Fin 88}
    (h : ∀ L R, step M ⟨q, ⟨1, L, R⟩⟩ = some ⟨q, Tape.mk' (L.cons 1) R⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨q, Tape.mk' L (ones k R)⟩ = some ⟨q, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih => rw [nSteps_succ, ones_succ, mk'_cons, h, Option.bind_some, ih, ones_succ']

theorem sweepL {q : Fin 88}
    (h : ∀ L R, step M ⟨q, ⟨1, L, R⟩⟩ = some ⟨q, mkL L (R.cons 1)⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨q, mkL (ones k L) R⟩ = some ⟨q, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih => rw [nSteps_succ, ones_succ, mkL_cons, h, Option.bind_some, ih, ones_succ']

theorem eraseR {q : Fin 88}
    (h : ∀ L R, step M ⟨q, ⟨1, L, R⟩⟩ = some ⟨q, Tape.mk' (L.cons 0) R⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨q, Tape.mk' L (ones k R)⟩ = some ⟨q, Tape.mk' (zeros k L) R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih => rw [nSteps_succ, ones_succ, mk'_cons, h, Option.bind_some, ih, zeros_succ']

theorem eraseL {q : Fin 88}
    (h : ∀ L R, step M ⟨q, ⟨1, L, R⟩⟩ = some ⟨q, mkL L (R.cons 0)⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨q, mkL (ones k L) R⟩ = some ⟨q, mkL L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih => rw [nSteps_succ, ones_succ, mkL_cons, h, Option.bind_some, ih, zeros_succ']

theorem scanR0 {q : Fin 88}
    (h : ∀ L R, step M ⟨q, ⟨0, L, R⟩⟩ = some ⟨q, Tape.mk' (L.cons 0) R⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨q, Tape.mk' L (zeros k R)⟩ = some ⟨q, Tape.mk' (zeros k L) R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih => rw [nSteps_succ, zeros_succ, mk'_cons, h, Option.bind_some, ih, zeros_succ']

theorem scanL0 {q : Fin 88}
    (h : ∀ L R, step M ⟨q, ⟨0, L, R⟩⟩ = some ⟨q, mkL L (R.cons 0)⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps M k ⟨q, mkL (zeros k L) R⟩ = some ⟨q, mkL L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih => rw [nSteps_succ, zeros_succ, mkL_cons, h, Option.bind_some, ih, zeros_succ']

/-- `c` reaches `c'` in some number of steps. -/
def Run (c c' : Cfg 88 2) : Prop := ∃ k, nSteps M k c = some c'

/-- `c` reaches `c'` in at least one step. -/
def RunPos (c c' : Cfg 88 2) : Prop := ∃ k, 0 < k ∧ nSteps M k c = some c'

theorem Run.refl (c : Cfg 88 2) : Run c c := ⟨0, rfl⟩

theorem Run.trans {c c₁ c₂ : Cfg 88 2} (h₁ : Run c c₁) (h₂ : Run c₁ c₂) : Run c c₂ := by
  obtain ⟨k₁, h₁⟩ := h₁; obtain ⟨k₂, h₂⟩ := h₂
  exact ⟨k₁ + k₂, nSteps_bind_eq h₁ h₂⟩

theorem Run.step {c c₁ c₂ : Cfg 88 2} (h₁ : step M c = some c₁) (h₂ : Run c₁ c₂) : Run c c₂ :=
  Run.trans ⟨1, step_one h₁⟩ h₂

theorem Run.sweep {k : ℕ} {c c₁ c₂ : Cfg 88 2} (h₁ : nSteps M k c = some c₁)
    (h₂ : Run c₁ c₂) : Run c c₂ :=
  Run.trans ⟨k, h₁⟩ h₂

theorem Run.eq {c c₁ : Cfg 88 2} (h : c = c₁) : Run c c₁ := h ▸ Run.refl c

theorem RunPos.of_step_run {c c₁ c₂ : Cfg 88 2}
    (h₁ : step M c = some c₁) (h₂ : Run c₁ c₂) : RunPos c c₂ := by
  obtain ⟨k, hk⟩ := h₂
  exact ⟨1 + k, by omega, nSteps_bind_eq (step_one h₁) hk⟩

theorem RunPos.trans_run {c c₁ c₂ : Cfg 88 2} (h₁ : RunPos c c₁) (h₂ : Run c₁ c₂) :
    RunPos c c₂ := by
  obtain ⟨k₁, hk₁, h₁⟩ := h₁; obtain ⟨k₂, h₂⟩ := h₂
  exact ⟨k₁ + k₂, by omega, nSteps_bind_eq h₁ h₂⟩

theorem Run.trans_pos {c c₁ c₂ : Cfg 88 2} (h₁ : Run c c₁) (h₂ : RunPos c₁ c₂) :
    RunPos c c₂ := by
  obtain ⟨k₁, h₁⟩ := h₁; obtain ⟨k₂, hk₂, h₂⟩ := h₂
  exact ⟨k₁ + k₂, by omega, nSteps_bind_eq h₁ h₂⟩

theorem RunPos.toRun {c c' : Cfg 88 2} (h : RunPos c c') : Run c c' := by
  obtain ⟨k, _, hk⟩ := h
  exact ⟨k, hk⟩

/-! ## 5. Canonical Configurations & Blank-Tape Boot -/

/-- Round entry for `n`: tape `1^(n+1) 0 1`, state `74` (`MK_SKIP`), head on sentinel `1`. -/
def roundEntry (n : ℕ) : Cfg 88 2 :=
  ⟨74, Tape.mk' B0 (ones (n + 1) ((ones 1 B0).cons 0))⟩

/-- Blank-tape boot: reaches `roundEntry 5` in 25 steps. -/
theorem start_25 : nSteps M 25 init = some (roundEntry 5) := rfl

/-- Optional wrap-flag prefix left of `y+1`: `B0` if `w = false`, `1 0` if `w = true`. -/
def wPref : Bool → ListBlank (Fin 2)
  | false => B0
  | true => (ones 1 B0).cons 0

/-- Left prefix strictly left of `b_rem` during the inner `y`-loop (`y ≥ 1`). -/
def pref (w : Bool) (y : ℕ) : ListBlank (Fin 2) :=
  (ones (y + 1) (wPref w)).cons 0

/-- Everything strictly left of `a+1` (including the separator `0` before `a+1`). -/
def bPref (L0 : ListBlank (Fin 2)) (b_rem pos n : ℕ) : ListBlank (Fin 2) :=
  (ones (n + 1) ((ones pos ((ones b_rem L0).cons 0)).cons 0)).cons 0

/-- Mid-`SHIFT` configuration in state `2` (`SH_NEXT`): `a+1` has `i` active cells left of/at head
and `j` active cells plus the rightmost sentinel `1` strictly right of head. -/
def shMid (L0 : ListBlank (Fin 2)) (b_rem pos n i j : ℕ) : Cfg 88 2 :=
  ⟨2, mkL (ones i (bPref L0 b_rem pos n)) (ones (j + 1) B0)⟩

/-- Start of testing candidate `(n, a, b)` (with `b_rem = b`, `pos = 0`, `y = 0`):
tape `1^b 0 0 1^(n+1) 0 1^(a+1)`, state `2`, head on 2nd-to-last cell of `a+1`. -/
def abEntry (n a b : ℕ) : Cfg 88 2 := shMid B0 b 0 n a 0

/-- Right-side tape from `pos` onwards with a hole at cell `u` (`u` ones before hole, `v` after). -/
def posField (u v n a : ℕ) : ListBlank (Fin 2) :=
  ones u ((ones v ((ones (n + 1) ((ones (a + 1) B0).cons 0)).cons 0)).cons 0)

/-- Inner `DW` walk configuration in state `29` (`DW_B`). -/
def dwCfg (L_y : ListBlank (Fin 2)) (j k u v n a : ℕ) : Cfg 88 2 :=
  ⟨29, Tape.mk' (ones j L_y) (ones k ((posField u v n a).cons 0))⟩

/-- Outer `DY` loop configuration in state `25` (`DY_NEXT`). -/
def dyCfg (w : Bool) (y1 y2 b_rem u v n a : ℕ) : Cfg 88 2 :=
  ⟨25, Tape.mk' (ones (y1 + 1) (wPref w))
    (ones y2 ((ones b_rem ((posField u v n a).cons 0)).cons 0))⟩

/-- Unique halting configuration (state `50`, reading `0`). -/
def haltCfg (n b : ℕ) : Cfg 88 2 :=
  ⟨50, ⟨0, ones (n + 1) (((ones b B0).cons 0).cons 0), B0⟩⟩

theorem step_haltCfg (n b : ℕ) : step M (haltCfg n b) = none := s50_0 _ _

/-! ## 6. Round Setup (`MK3` + `MKB`: `roundEntry n → abEntry n (3*n) (n*n)`) -/

/-- One unit of `MK3`: appends `111` to `a` for one active cell of `n+1`. -/
theorem mk3_step (j k a : ℕ) :
    Run ⟨75, Tape.mk' (ones (j + 1) B0) (ones (k + 1) ((ones a B0).cons 0))⟩
        ⟨75, Tape.mk' (ones (j + 2) B0) (ones k ((ones (a + 3) B0).cons 0))⟩ := by
  rw [ones_succ k, mk'_cons]
  refine Run.step (s75_1 _ _) ?_
  refine Run.sweep (sweepR s76_1 k _ _) ?_
  rw [mk'_cons]
  refine Run.step (s76_0 _ _) ?_
  refine Run.sweep (sweepR s77_1 a _ _) ?_
  rw [mk'_B0]
  refine Run.step (s77_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (s80_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (s81_0 _ _) ?_
  have h1 : ((ones a ((ones k ((ones (j + 1) B0).cons 0)).cons 0)).cons 1).cons 1 =
      ones (a + 2) ((ones k ((ones (j + 1) B0).cons 0)).cons 0) := rfl
  rw [h1]
  refine Run.sweep (sweepL s78_1 (a + 2) _ _) ?_
  rw [mkL_cons]
  refine Run.step (s78_0 _ _) ?_
  refine Run.sweep (sweepL s79_1 k _ _) ?_
  rw [mkL_cons]
  refine Run.step (s79_0 _ _) ?_
  apply Run.eq
  have hL : (ones (j + 1) B0).cons 1 = ones (j + 2) B0 := rfl
  have hR : ones (a + 2) (B0.cons 1) = ones (a + 3) B0 := ones_cons_one (a + 2) B0
  rw [hL, hR]

/-- Full `MK3` loop: builds `a + 3*k` ones right of `n+1`. -/
theorem mk3_loop (j k a : ℕ) :
    Run ⟨75, Tape.mk' (ones (j + 1) B0) (ones k ((ones a B0).cons 0))⟩
        ⟨75, Tape.mk' (ones (j + k + 1) B0) ((ones (a + 3 * k) B0).cons 0)⟩ := by
  induction k generalizing j a with
  | zero => apply Run.eq; simp
  | succ k ih =>
    refine Run.trans (mk3_step j k a) ?_
    refine Run.trans (ih (j + 1) (a + 3)) ?_
    apply Run.eq
    congr 1; congr 1
    · congr 1; omega
    · congr 1; congr 1; omega

/-- One unit of `MKB` inner copy: prepends `1` to `b` for one active cell of `n+1`. -/
theorem mkb_copy_step (b j k : ℕ) (Ra : ListBlank (Fin 2)) :
    Run ⟨85, Tape.mk' (ones (j + 1) (((ones b B0).cons 0).cons 0)) (ones (k + 1) (Ra.cons 0))⟩
        ⟨85, Tape.mk' (ones (j + 2) (((ones (b + 1) B0).cons 0).cons 0)) (ones k (Ra.cons 0))⟩ := by
  rw [ones_succ k, mk'_cons]
  refine Run.step (s85_1 _ _) ?_
  refine Run.sweep (sweepL s86_1 (j + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (s86_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (s84_0 _ _) ?_
  refine Run.sweep (sweepL s67_1 b _ _) ?_
  rw [mkL_B0]
  refine Run.step (s67_0 _ _) ?_
  refine Run.sweep (sweepR s68_1 b _ _) ?_
  rw [mk'_cons]
  refine Run.step (s68_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (s69_0 _ _) ?_
  refine Run.sweep (sweepR s87_1 (j + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (s87_0 _ _) ?_
  apply Run.eq
  have hb : ones b (B0.cons 1) = ones (b + 1) B0 := ones_cons_one b B0
  have hj : (ones (j + 1) (((ones (b + 1) B0).cons 0).cons 0)).cons 1 =
      ones (j + 2) (((ones (b + 1) B0).cons 0).cons 0) := rfl
  rw [hb, hj]

/-- Full `MKB` inner copy: adds `k` ones to `b` for `k` active cells of `n+1`. -/
theorem mkb_copy_loop (b j k : ℕ) (Ra : ListBlank (Fin 2)) :
    Run ⟨85, Tape.mk' (ones (j + 1) (((ones b B0).cons 0).cons 0)) (ones k (Ra.cons 0))⟩
        ⟨85, Tape.mk' (ones (j + k + 1) (((ones (b + k) B0).cons 0).cons 0)) (Ra.cons 0)⟩ := by
  induction k generalizing b j with
  | zero => apply Run.eq; simp
  | succ k ih =>
    refine Run.trans (mkb_copy_step b j k Ra) ?_
    refine Run.trans (ih (b + 1) (j + 1)) ?_
    apply Run.eq
    congr 1; congr 1; congr 1
    · omega
    · congr 1; congr 1; congr 1; omega

/-- One outer triple of `MKB`: steps 3 cells of `a+1`, copies `n` ones into `b`. -/
theorem mkb_triple (b n u m : ℕ) :
    Run ⟨80, Tape.mk' (ones u (bPref B0 b 0 n)) (ones (3 * (m + 1) + 1) B0)⟩
        ⟨80, Tape.mk' (ones (u + 3) (bPref B0 (b + n) 0 n)) (ones (3 * m + 1) B0)⟩ := by
  have h3 : 3 * (m + 1) + 1 = ((3 * m + 1) + 1) + 1 + 1 := by omega
  rw [h3, ones_succ, mk'_cons]
  refine Run.step (s80_1 _ _) ?_
  rw [ones_succ, mk'_cons]
  refine Run.step (s1_1 _ _) ?_
  rw [ones_succ, mk'_cons]
  refine Run.step (s81_1 _ _) ?_
  have hu2 : ((ones u (bPref B0 b 0 n)).cons 1).cons 1 = ones (u + 2) (bPref B0 b 0 n) := rfl
  rw [hu2]
  refine Run.sweep (sweepL s82_1 (u + 2) _ _) ?_
  unfold bPref; simp only [ones_zero]
  rw [mkL_cons]
  refine Run.step (s82_0 _ _) ?_
  refine Run.sweep (sweepL s83_1 (n + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (s83_0 _ _) ?_
  rw [ones_succ n, mk'_cons]
  refine Run.step (s84_1 _ _) ?_
  have h1 : (((ones b B0).cons 0).cons 0).cons 1 = ones 1 (((ones b B0).cons 0).cons 0) := rfl
  rw [h1]
  refine Run.trans (mkb_copy_loop b 0 n (ones (u + 2) ((ones (3 * m + 1) B0).cons 0))) ?_
  rw [mk'_cons]
  refine Run.step (s85_0 _ _) ?_
  refine Run.sweep (sweepR s77_1 (u + 2) _ _) ?_
  rw [mk'_cons]
  refine Run.step (s77_0 _ _) ?_
  apply Run.eq
  have hn : 0 + n + 1 = n + 1 := by omega
  rw [hn]
  rfl

/-- Full `MKB` loop: `m` triples of `a+1` add `m * n` to `b`, then exit directly to `abEntry`. -/
theorem mkb_loop (b n u m : ℕ) :
    Run ⟨80, Tape.mk' (ones u (bPref B0 b 0 n)) (ones (3 * m + 1) B0)⟩
        (abEntry n (u + 3 * m) (b + m * n)) := by
  induction m generalizing b u with
  | zero =>
    rw [ones_succ 0, mk'_cons]
    refine Run.step (s80_1 _ _) ?_
    rw [ones_zero, mk'_B0]
    refine Run.step (s1_0 _ _) ?_
    rw [mkL_cons]
    refine Run.step (s11_1 _ _) ?_
    apply Run.eq
    unfold abEntry shMid
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, B0_cons_zero]
    rfl
  | succ m ih =>
    refine Run.trans (mkb_triple b n u m) ?_
    refine Run.trans (ih (b + n) (u + 3)) ?_
    apply Run.eq
    unfold abEntry shMid
    have ha : u + 3 + 3 * m = u + 3 * (m + 1) := by omega
    have hb : b + n + m * n = b + (m + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [ha, hb]

/-- Complete round setup: from `roundEntry n` (`1^(n+1) 0 1`), reaches `abEntry n (3*n) (n*n)`
in at least one step. -/
theorem round_setup (n : ℕ) : RunPos (roundEntry n) (abEntry n (3 * n) (n * n)) := by
  unfold roundEntry
  rw [ones_succ n, mk'_cons]
  refine RunPos.of_step_run (s74_1 _ _) ?_
  have h1 : B0.cons 1 = ones 1 B0 := rfl
  rw [h1]
  refine Run.trans (mk3_loop 0 n 1) ?_
  rw [mk'_cons]
  refine Run.step (s75_0 _ _) ?_
  have h0 : (ones (0 + n + 1) B0).cons 0 = ones 0 (bPref B0 0 0 n) := by
    unfold bPref; simp [B0_cons_zero]
  have ha : 1 + 3 * n = 3 * n + 1 := by omega
  rw [h0, ha]
  refine Run.trans (mkb_loop 0 n 0 n) ?_
  apply Run.eq
  simp

/-! ## 7. `SHIFT` & `WRAP` (`pos += a` with 1st-wrap and 2nd-wrap handling) -/

/-- One normal unit of `SHIFT` (`b_rem ≥ 1`): moves `1` from `b_rem` to `pos`. -/
theorem shift_unit (L0 : ListBlank (Fin 2)) (b_rem pos n i j : ℕ) :
    Run (shMid L0 (b_rem + 1) pos n (i + 1) j) (shMid L0 b_rem (pos + 1) n i (j + 1)) := by
  unfold shMid
  rw [ones_succ i, mkL_cons]
  refine Run.step (s2_1 _ _) ?_
  refine Run.sweep (sweepL s3_1 i _ _) ?_
  unfold bPref
  rw [mkL_cons]
  refine Run.step (s3_0 _ _) ?_
  refine Run.sweep (sweepL s4_1 (n + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (s4_0 _ _) ?_
  refine Run.sweep (sweepL s5_1 pos _ _) ?_
  rw [mkL_cons]
  refine Run.step (s5_0 _ _) ?_
  rw [ones_succ b_rem, mkL_cons]
  refine Run.step (s6_1 _ _) ?_
  have hp : (ones pos ((ones (n + 1)
      ((ones i ((ones (j + 1) B0).cons 0)).cons 0)).cons 0)).cons 1 =
      ones (pos + 1) ((ones (n + 1)
        ((ones i ((ones (j + 1) B0).cons 0)).cons 0)).cons 0) := rfl
  rw [hp]
  refine Run.sweep (sweepR s7_1 (pos + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (s7_0 _ _) ?_
  refine Run.sweep (sweepR s8_1 (n + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (s8_0 _ _) ?_
  refine Run.sweep (sweepR s9_1 i _ _) ?_
  rw [mk'_cons]
  refine Run.step (s9_0 _ _) ?_
  rw [ones_succ j, mk'_cons]
  refine Run.step (s10_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (s48_0 _ _) ?_
  apply Run.eq
  rfl

/-- `k` normal units of `SHIFT` (`k ≤ b_rem`). -/
theorem shift_many (L0 : ListBlank (Fin 2)) (b_rem pos n i j k : ℕ) :
    Run (shMid L0 (b_rem + k) pos n (i + k) j) (shMid L0 b_rem (pos + k) n i (j + k)) := by
  induction k generalizing b_rem pos i j with
  | zero => apply Run.eq; simp
  | succ k ih =>
    rw [show b_rem + (k + 1) = (b_rem + k) + 1 by omega,
        show i + (k + 1) = (i + k) + 1 by omega]
    refine Run.trans (shift_unit L0 (b_rem + k) pos n (i + k) j) ?_
    refine Run.trans (ih b_rem (pos + 1) i (j + 1)) ?_
    apply Run.eq
    have hp : pos + 1 + k = pos + (k + 1) := by omega
    have hj : j + 1 + k = j + (k + 1) := by omega
    rw [hp, hj]

/-- 1st-wrap single unit: when `w = true`, `b_rem = 0`, `b = pos ≥ 2` (`pos = b' + 2`),
clears `w` to `false` and turns `pos = b` into `b_rem = b - 1, pos = 1`, consuming 1 cell of `a`. -/
theorem shift_wrap1_unit (y b' n i j : ℕ) :
    Run (shMid (pref true y) 0 (b' + 2) n (i + 1) j)
        (shMid (pref false y) (b' + 1) 1 n i (j + 1)) := by
  unfold shMid
  rw [ones_succ i, mkL_cons]
  refine Run.step (s2_1 _ _) ?_
  refine Run.sweep (sweepL s3_1 i _ _) ?_
  unfold bPref
  rw [mkL_cons]
  refine Run.step (s3_0 _ _) ?_
  refine Run.sweep (sweepL s4_1 (n + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (s4_0 _ _) ?_
  refine Run.sweep (sweepL s5_1 (b' + 2) _ _) ?_
  rw [mkL_cons]
  refine Run.step (s5_0 _ _) ?_
  simp only [ones_zero]
  unfold pref wPref
  rw [mkL_cons]
  refine Run.step (s6_0 _ _) ?_
  refine Run.sweep (sweepL s12_1 (y + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (s12_0 _ _) ?_
  rw [ones_succ 0, mkL_cons]
  refine Run.step (s13_1 _ _) ?_
  simp only [ones_zero, B0_cons_zero]
  rw [mk'_cons]
  refine Run.step (s14_0 _ _) ?_
  rw [B0_cons_zero, ones_succ y, mk'_cons]
  refine Run.step (s14_1 _ _) ?_
  refine Run.sweep (sweepR s15_1 y _ _) ?_
  rw [mk'_cons]
  refine Run.step (s15_0 _ _) ?_
  have hb3 : (ones (b' + 2) ((ones (n + 1)
      ((ones i ((ones (j + 1) B0).cons 0)).cons 0)).cons 0)).cons 1 =
      ones (b' + 3) ((ones (n + 1)
        ((ones i ((ones (j + 1) B0).cons 0)).cons 0)).cons 0) := rfl
  rw [hb3]
  refine Run.sweep (sweepR s16_1 (b' + 3) _ _) ?_
  rw [mk'_cons]
  refine Run.step (s16_0 _ _) ?_
  rw [show b' + 3 = (b' + 2) + 1 by omega, ones_succ, mkL_cons]
  refine Run.step (s17_1 _ _) ?_
  rw [show b' + 2 = (b' + 1) + 1 by omega, ones_succ, mkL_cons]
  refine Run.step (s6_1 _ _) ?_
  have h1 : ((ones (n + 1) ((ones i ((ones (j + 1) B0).cons 0)).cons 0)).cons 0).cons 1 =
      ones 1 ((ones (n + 1) ((ones i ((ones (j + 1) B0).cons 0)).cons 0)).cons 0) := rfl
  rw [h1]
  refine Run.sweep (sweepR s7_1 1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (s7_0 _ _) ?_
  refine Run.sweep (sweepR s8_1 (n + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (s8_0 _ _) ?_
  refine Run.sweep (sweepR s9_1 i _ _) ?_
  rw [mk'_cons]
  refine Run.step (s9_0 _ _) ?_
  rw [ones_succ j, mk'_cons]
  refine Run.step (s10_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (s48_0 _ _) ?_
  apply Run.eq
  have hy : ones y (B0.cons 1) = ones (y + 1) B0 := ones_cons_one y B0
  rw [hy]
  rfl

/-- Complete 1st-wrap `SHIFT`: when `w = true`, `b_rem < a < b_rem + pos`, wraps once and
finishes shifting all `a` units, leaving `w = false`, `pos' = a - b_rem`, `b_rem' = b - pos'`. -/
theorem shift_wrap1 (y b_rem pos n a : ℕ)
    (h1 : b_rem < a) (h2 : a < b_rem + pos) :
    Run (shMid (pref true y) b_rem pos n a 0)
        (shMid (pref false y) (b_rem + pos - (a - b_rem)) (a - b_rem) n 0 a) := by
  have hb2 : 2 ≤ b_rem + pos := by omega
  obtain ⟨b', hb'⟩ : ∃ b', b_rem + pos = b' + 2 := ⟨b_rem + pos - 2, by omega⟩
  have hstep1 : Run (shMid (pref true y) b_rem pos n a 0)
      (shMid (pref true y) 0 (b' + 2) n (a - b_rem) b_rem) := by
    have h := shift_many (pref true y) 0 pos n (a - b_rem) 0 b_rem
    have ha1 : a - b_rem + b_rem = a := by omega
    have hp1 : pos + b_rem = b' + 2 := by omega
    simp only [Nat.zero_add, ha1, hp1] at h
    exact h
  have hstep2 : Run (shMid (pref true y) 0 (b' + 2) n (a - b_rem) b_rem)
      (shMid (pref false y) (b' + 1) 1 n (a - b_rem - 1) (b_rem + 1)) := by
    have ha2 : a - b_rem = (a - b_rem - 1) + 1 := by omega
    rw [ha2]
    exact shift_wrap1_unit y b' n (a - b_rem - 1) b_rem
  have hstep3 : Run (shMid (pref false y) (b' + 1) 1 n (a - b_rem - 1) (b_rem + 1))
      (shMid (pref false y) (b_rem + pos - (a - b_rem)) (a - b_rem) n 0 a) := by
    have h := shift_many (pref false y) (b_rem + pos - (a - b_rem)) 1 n 0 (b_rem + 1)
      (a - b_rem - 1)
    have hbr : b_rem + pos - (a - b_rem) + (a - b_rem - 1) = b' + 1 := by omega
    have hpo : 1 + (a - b_rem - 1) = a - b_rem := by omega
    have hj : b_rem + 1 + (a - b_rem - 1) = a := by omega
    simp only [Nat.zero_add, hbr, hpo, hj] at h
    exact h
  exact (hstep1.trans hstep2).trans hstep3

/-! ## 8. `DIV` (`y += 1`, `pos ∣ (y * b_rem)`, and Branch to `PASS_N` or `SHIFT`) -/

/-- `DIV` setup on iteration 1 (`L0 = B0`, `y = 0`, `pos = pos' + 1`): opens hole at `pos[0]`,
writes `w = true` and `y = 1`, enters `dyCfg true 0 1 b_rem 0 pos' n a`. -/
theorem div_setup_init (b_rem pos' n a : ℕ) :
    Run (shMid B0 b_rem (pos' + 1) n 0 a) (dyCfg true 0 1 b_rem 0 pos' n a) := by
  unfold shMid bPref
  simp only [ones_zero]
  rw [mkL_cons]
  refine Run.step (s2_0 _ _) ?_
  refine Run.sweep (sweepL s18_1 (n + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (s18_0 _ _) ?_
  refine Run.sweep (sweepL s19_1 (pos' + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (s19_0 _ _) ?_
  rw [ones_succ pos', mk'_cons]
  refine Run.step (s0_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (s47_0 _ _) ?_
  refine Run.sweep (sweepL s20_1 b_rem _ _) ?_
  rw [mkL_B0]
  refine Run.step (s20_0 _ _) ?_
  rw [mkL_B0]
  refine Run.step (s21_0 _ _) ?_
  rw [mkL_B0]
  refine Run.step (s49_0 _ _) ?_
  rw [mkL_B0]
  refine Run.step (s16_0 _ _) ?_
  rw [mkL_B0]
  refine Run.step (s17_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (s24_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (s24_1 _ _) ?_
  apply Run.eq
  unfold dyCfg wPref posField
  simp [ones]

/-- `DIV` setup on iteration `y ≥ 1` (`L0 = pref w y`, `pos = pos' + 1`): opens hole at `pos[0]`,
increments `y -> y + 1` (shifting `w` left if `w = true`). -/
theorem div_setup_step (w : Bool) (y b_rem pos' n a : ℕ) :
    Run (shMid (pref w y) b_rem (pos' + 1) n 0 a) (dyCfg w 0 (y + 1) b_rem 0 pos' n a) := by
  unfold shMid bPref
  simp only [ones_zero]
  rw [mkL_cons]
  refine Run.step (s2_0 _ _) ?_
  refine Run.sweep (sweepL s18_1 (n + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (s18_0 _ _) ?_
  refine Run.sweep (sweepL s19_1 (pos' + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (s19_0 _ _) ?_
  rw [ones_succ pos', mk'_cons]
  refine Run.step (s0_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (s47_0 _ _) ?_
  refine Run.sweep (sweepL s20_1 b_rem _ _) ?_
  unfold pref
  rw [mkL_cons]
  refine Run.step (s20_0 _ _) ?_
  rw [ones_succ y, mkL_cons]
  refine Run.step (s21_1 _ _) ?_
  refine Run.sweep (sweepL s22_1 y _ _) ?_
  cases w with
  | false =>
    unfold wPref
    rw [mkL_B0]
    refine Run.step (s22_0 _ _) ?_
    rw [mkL_B0]
    refine Run.step (s23_0 _ _) ?_
    rw [B0_cons_zero, mk'_cons]
    refine Run.step (s24_1 _ _) ?_
    apply Run.eq
    unfold dyCfg wPref posField
    rw [ones_cons_one]
    rfl
  | true =>
    unfold wPref
    rw [mkL_cons]
    refine Run.step (s22_0 _ _) ?_
    rw [ones_succ 0, mkL_cons]
    refine Run.step (s23_1 _ _) ?_
    simp only [ones_zero]
    rw [mkL_B0]
    refine Run.step (s17_0 _ _) ?_
    rw [mk'_cons]
    refine Run.step (s24_0 _ _) ?_
    rw [mk'_cons]
    refine Run.step (s24_1 _ _) ?_
    apply Run.eq
    unfold dyCfg wPref posField
    rw [ones_cons_one]
    rfl

/-- One step of the inner `DW` walk (`v ≥ 1`): moves the hole in `pos` one cell right. -/
theorem dw_mid (L_y : ListBlank (Fin 2)) (j k u v n a : ℕ) :
    Run (dwCfg L_y j (k + 1) u (v + 1) n a) (dwCfg L_y (j + 1) k (u + 1) v n a) := by
  unfold dwCfg
  rw [ones_succ k, mk'_cons]
  refine Run.step (s29_1 _ _) ?_
  refine Run.sweep (sweepR s30_1 k _ _) ?_
  rw [mk'_cons]
  refine Run.step (s30_0 _ _) ?_
  unfold posField
  refine Run.sweep (sweepR s31_1 u _ _) ?_
  rw [mk'_cons]
  refine Run.step (s31_0 _ _) ?_
  rw [ones_succ v, mk'_cons]
  refine Run.step (s32_1 _ _) ?_
  have hu : (ones u ((ones k ((ones j L_y).cons 0)).cons 0)).cons 1 =
      ones (u + 1) ((ones k ((ones j L_y).cons 0)).cons 0) := rfl
  rw [hu]
  refine Run.sweep (sweepL s34_1 (u + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (s34_0 _ _) ?_
  refine Run.sweep (sweepL s35_1 k _ _) ?_
  rw [mkL_cons]
  refine Run.step (s35_0 _ _) ?_
  apply Run.eq
  rfl

/-- One wrap step of the inner `DW` walk (`v = 0`): wraps hole from end of `pos` to cell `0`. -/
theorem dw_wrap (L_y : ListBlank (Fin 2)) (j k u n a : ℕ) :
    Run (dwCfg L_y j (k + 1) u 0 n a) (dwCfg L_y (j + 1) k 0 u n a) := by
  unfold dwCfg
  rw [ones_succ k, mk'_cons]
  refine Run.step (s29_1 _ _) ?_
  refine Run.sweep (sweepR s30_1 k _ _) ?_
  rw [mk'_cons]
  refine Run.step (s30_0 _ _) ?_
  unfold posField
  refine Run.sweep (sweepR s31_1 u _ _) ?_
  rw [mk'_cons]
  refine Run.step (s31_0 _ _) ?_
  simp only [ones_zero]
  rw [mk'_cons]
  refine Run.step (s32_0 _ _) ?_
  have hu : (ones u ((ones k ((ones j L_y).cons 0)).cons 0)).cons 1 =
      ones (u + 1) ((ones k ((ones j L_y).cons 0)).cons 0) := rfl
  rw [hu]
  refine Run.sweep (sweepL s33_1 (u + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (s33_0 _ _) ?_
  rw [ones_succ u, mk'_cons]
  refine Run.step (s32_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (s34_0 _ _) ?_
  refine Run.sweep (sweepL s35_1 k _ _) ?_
  rw [mkL_cons]
  refine Run.step (s35_0 _ _) ?_
  apply Run.eq
  rfl

/-- Full inner `DW` walk over `k` cells of `b_rem`: advances `u` by `k` mod `u + v + 1`. -/
theorem dw_all (L_y : ListBlank (Fin 2)) (j k u v n a : ℕ) :
    ∃ u' v', u' + v' = u + v ∧ u' = (u + k) % (u + v + 1) ∧
      Run (dwCfg L_y j k u v n a) (dwCfg L_y (j + k) 0 u' v' n a) := by
  induction k generalizing j u v with
  | zero =>
    refine ⟨u, v, rfl, ?_, Run.eq (by simp)⟩
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  | succ k ih =>
    cases v with
    | zero =>
      obtain ⟨u', v', huv, hmod, hrun⟩ := ih (j + 1) 0 u
      have hj : j + 1 + k = j + (k + 1) := by omega
      refine ⟨u', v', by omega, ?_, (dw_wrap L_y j k u n a).trans
        (hrun.trans (Run.eq (by rw [hj])))⟩
      rw [hmod, Nat.zero_add, show 0 + u + 1 = u + 1 by omega, show u + 0 + 1 = u + 1 by omega]
      rw [show u + (k + 1) = (u + 1) + k by omega, Nat.add_mod_left]
    | succ v =>
      obtain ⟨u', v', huv, hmod, hrun⟩ := ih (j + 1) (u + 1) v
      have hj : j + 1 + k = j + (k + 1) := by omega
      refine ⟨u', v', by omega, ?_, (dw_mid L_y j k u v n a).trans
        (hrun.trans (Run.eq (by rw [hj])))⟩
      rw [hmod, show u + 1 + v + 1 = u + (v + 1) + 1 by omega,
          show u + 1 + k = u + (k + 1) by omega]

/-- One outer pass of `DY` (`y2 ≥ 1`): runs `dw_all` across `b_rem`, returns to `DY_NEXT`. -/
theorem dy_step (w : Bool) (y1 y2 b_rem u v n a : ℕ) :
    ∃ u' v', u' + v' = u + v ∧ u' = (u + b_rem) % (u + v + 1) ∧
      Run (dyCfg w y1 (y2 + 1) b_rem u v n a) (dyCfg w (y1 + 1) y2 b_rem u' v' n a) := by
  unfold dyCfg
  rw [ones_succ y2, mk'_cons]
  have hL : step M
      ⟨25, ⟨1, ones (y1 + 1) (wPref w),
        ones y2 ((ones b_rem ((posField u v n a).cons 0)).cons 0)⟩⟩ =
      some ⟨26, Tape.mk' ((ones (y1 + 1) (wPref w)).cons 0)
        (ones y2 ((ones b_rem ((posField u v n a).cons 0)).cons 0))⟩ := s25_1 _ _
  let Ly := (ones y2 ((ones (y1 + 1) (wPref w)).cons 0)).cons 0
  obtain ⟨u', v', huv, hmod, hdw⟩ := dw_all Ly 0 b_rem u v n a
  refine ⟨u', v', huv, hmod, ?_⟩
  refine Run.step hL ?_
  refine Run.sweep (sweepR s26_1 y2 _ _) ?_
  rw [mk'_cons]
  refine Run.step (s26_0 _ _) ?_
  have hdw0 : ⟨29, Tape.mk' Ly (ones b_rem ((posField u v n a).cons 0))⟩ =
      dwCfg Ly 0 b_rem u v n a := rfl
  rw [hdw0]
  refine hdw.trans ?_
  unfold dwCfg
  simp only [Nat.zero_add, ones_zero]
  rw [mk'_cons]
  refine Run.step (s29_0 _ _) ?_
  refine Run.sweep (sweepL s27_1 b_rem _ _) ?_
  dsimp only [Ly]
  rw [mkL_cons]
  refine Run.step (s27_0 _ _) ?_
  refine Run.sweep (sweepL s28_1 y2 _ _) ?_
  rw [mkL_cons]
  refine Run.step (s28_0 _ _) ?_
  apply Run.eq
  rfl

/-- Full `DY` loop over `y2` passes: advances `u` by `y2 * b_rem` mod `u + v + 1`. -/
theorem dy_all (w : Bool) (y1 y2 b_rem u v n a : ℕ) :
    ∃ u' v', u' + v' = u + v ∧ u' = (u + y2 * b_rem) % (u + v + 1) ∧
      Run (dyCfg w y1 y2 b_rem u v n a) (dyCfg w (y1 + y2) 0 b_rem u' v' n a) := by
  induction y2 generalizing y1 u v with
  | zero =>
    refine ⟨u, v, rfl, ?_, Run.eq (by simp)⟩
    rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  | succ y2 ih =>
    obtain ⟨u₁, v₁, huv₁, hmod₁, h1⟩ := dy_step w y1 y2 b_rem u v n a
    obtain ⟨u₂, v₂, huv₂, hmod₂, h2⟩ := ih (y1 + 1) u₁ v₁
    have hy : y1 + 1 + y2 = y1 + (y2 + 1) := by omega
    refine ⟨u₂, v₂, by omega, ?_, h1.trans (h2.trans (Run.eq (by rw [hy])))⟩
    rw [hmod₂, huv₁, hmod₁, Nat.mod_add_mod]
    congr 1
    rw [Nat.succ_mul]; omega

/-- End of `DIV` when NOT divisible (`u = u' + 1`, so `pos[0] = 1`): fills hole in `pos`
and returns to `shMid (pref w y) b_rem pos n a 0`. -/
theorem div_nodiv (w : Bool) (y b_rem u' v n a : ℕ) :
    Run (dyCfg w y 0 b_rem (u' + 1) v n a)
        (shMid (pref w y) b_rem (u' + 1 + v + 1) n a 0) := by
  unfold dyCfg
  simp only [ones_zero]
  rw [mk'_cons]
  refine Run.step (s25_0 _ _) ?_
  refine Run.sweep (sweepR s36_1 b_rem _ _) ?_
  rw [mk'_cons]
  refine Run.step (s36_0 _ _) ?_
  unfold posField
  rw [ones_succ u', mk'_cons]
  refine Run.step (s37_1 _ _) ?_
  refine Run.sweep (sweepR s38_1 u' _ _) ?_
  rw [mk'_cons]
  refine Run.step (s38_0 _ _) ?_
  refine Run.sweep (sweepR s7_1 v _ _) ?_
  rw [mk'_cons]
  refine Run.step (s7_0 _ _) ?_
  refine Run.sweep (sweepR s8_1 (n + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (s8_0 _ _) ?_
  refine Run.sweep (sweepR s9_1 (a + 1) _ _) ?_
  rw [mk'_B0]
  refine Run.step (s9_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (s10_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (s1_0 _ _) ?_
  rw [ones_succ a, mkL_cons]
  refine Run.step (s11_1 _ _) ?_
  apply Run.eq
  unfold shMid bPref pref
  have hp : ∀ L, ones v ((ones u' (L.cons 1)).cons 1) = ones (u' + 1 + v + 1) L := by
    intro L
    rw [ones_cons_one u' L, ones_cons_one v (ones (u' + 1) L),
        show v + 1 = (v + 1) by rfl, ← ones_add]
    congr 1; omega
  rw [hp, B0_cons_zero, B0_cons_zero]
  rfl

/-! ## 9. `PASS_N` (`DC_PEEK` on `0` → `roundEntry (n + 4)`) -/

private theorem zeros_combine (a b : ℕ) (R : ListBlank (Fin 2)) :
    (zeros a ((zeros b (R.cons 0)).cons 0)).cons 0 = zeros (a + b + 3) R := by
  rw [zeros_cons_zero b R, zeros_cons_zero a (zeros (b + 1) R), ← zeros_add,
      show a + 1 + (b + 1) = a + b + 2 by omega]
  rfl

/-- When `pos ∣ (y * b_rem)` (`u = 0`), `PASS_N` erases `b_rem, y+1, w, pos, a+1`, adds `4` to `n`,
and reaches `roundEntry (n + 4)` in at least one step. -/
theorem pass_n (w : Bool) (y b_rem v n a : ℕ) :
    RunPos (dyCfg w y 0 b_rem 0 v n a) (roundEntry (n + 4)) := by
  unfold dyCfg
  simp only [ones_zero]
  rw [mk'_cons]
  refine RunPos.of_step_run (s25_0 _ _) ?_
  refine Run.sweep (sweepR s36_1 b_rem _ _) ?_
  rw [mk'_cons]
  refine Run.step (s36_0 _ _) ?_
  unfold posField
  simp only [ones_zero]
  rw [mk'_cons]
  refine Run.step (s37_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (s53_0 _ _) ?_
  refine Run.sweep (eraseL s62_1 b_rem _ _) ?_
  rw [mkL_cons]
  refine Run.step (s62_0 _ _) ?_
  refine Run.sweep (eraseL s63_1 (y + 1) _ _) ?_
  let Rpos := ones v ((ones (n + 1) ((ones (a + 1) B0).cons 0)).cons 0)
  have hw_step : Run
      ⟨63, mkL (wPref w) (zeros (y + 1) ((zeros b_rem ((Rpos.cons 1).cons 0)).cons 0))⟩
      ⟨65, Tape.mk' B0 (zeros (y + 1 + b_rem + 3) (Rpos.cons 1))⟩ := by
    cases w with
    | false =>
      unfold wPref
      rw [mkL_B0]
      refine Run.step (s63_0 _ _) ?_
      rw [mkL_B0]
      refine Run.step (s64_0 _ _) ?_
      apply Run.eq
      rw [B0_cons_zero, zeros_combine]
    | true =>
      unfold wPref
      rw [mkL_cons]
      refine Run.step (s63_0 _ _) ?_
      rw [ones_succ 0, mkL_cons]
      refine Run.step (s64_1 _ _) ?_
      apply Run.eq
      simp only [ones_zero, B0_cons_zero]
      rw [zeros_combine]
  refine hw_step.trans ?_
  refine Run.sweep (scanR0 s65_0 (y + 1 + b_rem + 3) _ _) ?_
  rw [zeros_B0, mk'_cons]
  refine Run.step (s65_1 _ _) ?_
  rw [B0_cons_zero]
  dsimp only [Rpos]
  refine Run.sweep (eraseR s66_1 v _ _) ?_
  rw [zeros_B0, mk'_cons]
  refine Run.step (s66_0 _ _) ?_
  rw [mkL_B0]
  refine Run.step (s58_0 _ _) ?_
  rw [mkL_B0]
  refine Run.step (s74_0 _ _) ?_
  rw [mkL_B0]
  refine Run.step (s67_0 _ _) ?_
  have hn4 : (((ones (n + 1) ((ones (a + 1) B0).cons 0)).cons 1).cons 1).cons 1 =
      ones (n + 4) ((ones (a + 1) B0).cons 0) := rfl
  rw [hn4]
  refine Run.sweep (sweepR s68_1 (n + 4) _ _) ?_
  rw [mk'_cons]
  refine Run.step (s68_0 _ _) ?_
  rw [ones_succ a, mk'_cons]
  refine Run.step (s69_1 _ _) ?_
  refine Run.sweep (eraseR s70_1 a _ _) ?_
  rw [mk'_B0]
  refine Run.step (s70_0 _ _) ?_
  refine Run.sweep (scanL0 s71_0 a _ _) ?_
  rw [B0_cons_zero, zeros_B0, mkL_cons]
  refine Run.step (s71_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (s72_0 _ _) ?_
  have hn5 : ones (n + 4) (B0.cons 1) = ones (n + 5) B0 := ones_cons_one (n + 4) B0
  rw [hn5, show n + 5 = (n + 4) + 1 by omega, ones_succ, mkL_cons]
  refine Run.step (s72_1 _ _) ?_
  refine Run.sweep (sweepL s73_1 (n + 4) _ _) ?_
  rw [mkL_B0]
  refine Run.step (s73_0 _ _) ?_
  apply Run.eq
  unfold roundEntry
  rw [B0_cons_zero, ones_cons_one (n + 4)]
  rfl

/-! ## 10. `FAIL_X` (2nd Wrap → Halt if `a = 3`, else `b -= n` and `abEntry n (a-4) (b-n)`) -/

/-- Common prefix of `FAIL_X`: from 2nd-wrap trigger (`w = false`, `b_rem < a`), erases `y+1`,
trims `1^(b+1)` to `1^b 0 0`, fills the hole in `a+1`, and lands in state `0` on rightmost `1`
of `a+1`. -/
theorem fail_x_setup (y b_rem pos n a : ℕ) (h1 : b_rem < a) :
    Run (shMid (pref false y) b_rem pos n a 0)
        ⟨0, mkL (ones (a + 1) (bPref B0 (b_rem + pos) 0 n)) B0⟩ := by
  let b := b_rem + pos
  have hstep1 : Run (shMid (pref false y) b_rem pos n a 0)
      (shMid (pref false y) 0 b n (a - b_rem) b_rem) := by
    have h := shift_many (pref false y) 0 pos n (a - b_rem) 0 b_rem
    have ha1 : a - b_rem + b_rem = a := by omega
    have hp1 : pos + b_rem = b := by omega
    simp only [Nat.zero_add, ha1, hp1] at h
    exact h
  refine hstep1.trans ?_
  let i := a - b_rem - 1
  have hai : a - b_rem = i + 1 := by omega
  rw [hai]
  unfold shMid
  rw [ones_succ i, mkL_cons]
  refine Run.step (s2_1 _ _) ?_
  refine Run.sweep (sweepL s3_1 i _ _) ?_
  unfold bPref
  rw [mkL_cons]
  refine Run.step (s3_0 _ _) ?_
  refine Run.sweep (sweepL s4_1 (n + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (s4_0 _ _) ?_
  refine Run.sweep (sweepL s5_1 b _ _) ?_
  rw [mkL_cons]
  refine Run.step (s5_0 _ _) ?_
  simp only [ones_zero]
  unfold pref wPref
  rw [mkL_cons]
  refine Run.step (s6_0 _ _) ?_
  refine Run.sweep (sweepL s12_1 (y + 1) _ _) ?_
  rw [mkL_B0]
  refine Run.step (s12_0 _ _) ?_
  rw [mkL_B0]
  refine Run.step (s13_0 _ _) ?_
  rw [B0_cons_zero, mk'_cons]
  refine Run.step (s39_0 _ _) ?_
  rw [B0_cons_zero, ones_succ y, mk'_cons]
  refine Run.step (s39_1 _ _) ?_
  rw [B0_cons_zero]
  refine Run.sweep (eraseR s40_1 y _ _) ?_
  rw [zeros_B0, mk'_cons]
  refine Run.step (s40_0 _ _) ?_
  rw [B0_cons_zero]
  have hb1 : (ones b ((ones (n + 1)
      ((ones i ((ones (b_rem + 1) B0).cons 0)).cons 0)).cons 0)).cons 1 =
      ones (b + 1) ((ones (n + 1)
        ((ones i ((ones (b_rem + 1) B0).cons 0)).cons 0)).cons 0) := rfl
  rw [hb1]
  refine Run.sweep (sweepR s41_1 (b + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (s41_0 _ _) ?_
  rw [ones_succ b, mkL_cons]
  refine Run.step (s42_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (s43_0 _ _) ?_
  rw [ones_succ n, mk'_cons]
  refine Run.step (s43_1 _ _) ?_
  refine Run.sweep (sweepR s44_1 n _ _) ?_
  rw [mk'_cons]
  refine Run.step (s44_0 _ _) ?_
  refine Run.sweep (sweepR s45_1 i _ _) ?_
  rw [mk'_cons]
  refine Run.step (s45_0 _ _) ?_
  refine Run.sweep (sweepR s46_1 (b_rem + 1) _ _) ?_
  rw [mk'_B0]
  refine Run.step (s46_0 _ _) ?_
  apply Run.eq
  rw [B0_cons_zero]
  have hn : ones n (((((ones b B0).cons 0).cons 0).cons 1)) =
      ones (n + 1) (((ones b B0).cons 0).cons 0) := ones_cons_one n _
  have ha_tot : ones (b_rem + 1)
      ((ones i ((ones (n + 1) (((ones b B0).cons 0).cons 0)).cons 0)).cons 1) =
      ones (a + 1) (bPref B0 b 0 n) := by
    rw [ones_cons_one (b_rem + 1) _, ← ones_add]
    unfold bPref; simp only [ones_zero]
    congr 1; omega
  rw [hn, ha_tot]
  rfl

/-- When `a = 3`, 2nd wrap erases all 4 ones of `a+1` and reaches `haltCfg n b`. -/
theorem fail_x_halt (y b_rem pos n : ℕ) (h1 : b_rem < 3) :
    Run (shMid (pref false y) b_rem pos n 3 0) (haltCfg n (b_rem + pos)) := by
  refine (fail_x_setup y b_rem pos n 3 h1).trans ?_
  unfold bPref; simp only [ones_zero]
  rw [show (3 + 1 : ℕ) = 3 + 1 by rfl, ones_succ 3, mkL_cons]
  refine Run.step (s0_1 _ _) ?_
  rw [ones_succ 2, mkL_cons]
  refine Run.step (s47_1 _ _) ?_
  rw [ones_succ 1, mkL_cons]
  refine Run.step (s48_1 _ _) ?_
  rw [ones_succ 0, mkL_cons]
  refine Run.step (s49_1 _ _) ?_
  apply Run.eq
  unfold haltCfg
  simp only [ones_zero, B0_cons_zero, mkL_cons]

/-- One step of `SUB` (`b -= n`): erases leftmost `1` of `b` for one active cell of `n+1`. -/
theorem sub_step (b j k : ℕ) (Ra : ListBlank (Fin 2)) :
    Run ⟨54, Tape.mk' (ones (j + 1) (((ones (b + 1) B0).cons 0).cons 0)) (ones (k + 1) (Ra.cons 0))⟩
        ⟨54, Tape.mk' (ones (j + 2) (((ones b B0).cons 0).cons 0)) (ones k (Ra.cons 0))⟩ := by
  rw [ones_succ k, mk'_cons]
  refine Run.step (s54_1 _ _) ?_
  refine Run.sweep (sweepL s55_1 (j + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (s55_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (s56_0 _ _) ?_
  rw [ones_succ b, mkL_cons]
  refine Run.step (s56_1 _ _) ?_
  refine Run.sweep (sweepL s57_1 b _ _) ?_
  rw [mkL_B0]
  refine Run.step (s57_0 _ _) ?_
  rw [B0_cons_zero, ones_cons_one b, ones_succ b, mk'_cons]
  refine Run.step (s58_1 _ _) ?_
  rw [B0_cons_zero]
  refine Run.sweep (sweepR s59_1 b _ _) ?_
  rw [mk'_cons]
  refine Run.step (s59_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (s60_0 _ _) ?_
  rw [ones_succ j, mk'_cons]
  refine Run.step (s60_1 _ _) ?_
  refine Run.sweep (sweepR s61_1 j _ _) ?_
  rw [mk'_cons]
  refine Run.step (s61_0 _ _) ?_
  apply Run.eq
  have hj : (ones j ((((ones b B0).cons 0).cons 0).cons 1)).cons 1 =
      ones (j + 2) (((ones b B0).cons 0).cons 0) := by
    rw [ones_cons_one j _]; rfl
  rw [hj]

/-- Full `SUB` loop: subtracts `k` from `b + k` across `k` active cells of `n+1`. -/
theorem sub_loop (b j k : ℕ) (Ra : ListBlank (Fin 2)) :
    Run ⟨54, Tape.mk' (ones (j + 1) (((ones (b + k) B0).cons 0).cons 0)) (ones k (Ra.cons 0))⟩
        ⟨54, Tape.mk' (ones (j + k + 1) (((ones b B0).cons 0).cons 0)) (Ra.cons 0)⟩ := by
  induction k generalizing j with
  | zero => apply Run.eq; simp
  | succ k ih =>
    rw [show b + (k + 1) = (b + k) + 1 by omega]
    refine Run.trans (sub_step (b + k) j k Ra) ?_
    refine Run.trans (ih (j + 1)) ?_
    apply Run.eq
    congr 1; congr 1; congr 1; omega

/-- When `a = a' + 4` (`a' ≥ 1`) and `n ≤ b = b_rem + pos`, 2nd wrap subtracts `4` from `a` and
`n` from `b`, reaching `abEntry n a' (b - n)` in at least one step. -/
theorem fail_x_step (y b_rem pos n a' : ℕ) (h1 : b_rem < a' + 4) (hnb : n ≤ b_rem + pos) :
    RunPos (shMid (pref false y) b_rem pos n (a' + 4) 0) (abEntry n a' (b_rem + pos - n)) := by
  let b := b_rem + pos
  refine (fail_x_setup y b_rem pos n (a' + 4) h1).trans_pos ?_
  unfold bPref; simp only [ones_zero]
  rw [show a' + 4 + 1 = (a' + 4) + 1 by omega, ones_succ (a' + 4), mkL_cons]
  refine RunPos.of_step_run (s0_1 _ _) ?_
  rw [show a' + 4 = (a' + 3) + 1 by omega, ones_succ (a' + 3), mkL_cons]
  refine Run.step (s47_1 _ _) ?_
  rw [show a' + 3 = (a' + 2) + 1 by omega, ones_succ (a' + 2), mkL_cons]
  refine Run.step (s48_1 _ _) ?_
  rw [show a' + 2 = (a' + 1) + 1 by omega, ones_succ (a' + 1), mkL_cons]
  refine Run.step (s49_1 _ _) ?_
  simp only [B0_cons_zero]
  rw [ones_succ a', mkL_cons]
  refine Run.step (s50_1 _ _) ?_
  refine Run.sweep (sweepL s51_1 a' _ _) ?_
  rw [mkL_cons]
  refine Run.step (s51_0 _ _) ?_
  refine Run.sweep (sweepL s52_1 (n + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (s52_0 _ _) ?_
  rw [ones_succ n, mk'_cons]
  refine Run.step (s53_1 _ _) ?_
  have hb : b = (b - n) + n := by omega
  have h1s : (((ones b B0).cons 0).cons 0).cons 1 =
      ones 1 (((ones ((b - n) + n) B0).cons 0).cons 0) := by
    rw [← hb]; rfl
  have ha1 : ones a' (B0.cons 1) = ones (a' + 1) B0 := ones_cons_one a' B0
  rw [h1s, ha1]
  refine Run.trans (sub_loop (b - n) 0 n (ones (a' + 1) B0)) ?_
  rw [mk'_cons]
  refine Run.step (s54_0 _ _) ?_
  refine Run.sweep (sweepR s9_1 (a' + 1) _ _) ?_
  rw [mk'_B0]
  refine Run.step (s9_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (s10_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (s1_0 _ _) ?_
  rw [ones_succ a', mkL_cons]
  refine Run.step (s11_1 _ _) ?_
  apply Run.eq
  unfold abEntry shMid bPref
  simp only [Nat.zero_add, ones_zero, B0_cons_zero]
  rfl

/-! ## 11. Pure Arithmetic Equivalence & Decidability (100% Constructive!) -/

/-- If `a ∣ b` with `0 < a` and `a < b`, then `HasTwoUnit a b` holds. -/
theorem hasTwoUnit_of_dvd {a b : ℕ} (_ha : 0 < a) (hab : a < b) (hd : a ∣ b) :
    HasTwoUnit a b := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hab
    · simp at hab
    · omega
  refine ⟨k + 1, k * (k + 1), by omega, Nat.mul_pos (by omega) (by omega), ?_⟩
  ring

/-- If `y ≥ 1`, `a * y = 2 * b`, `b > 0`, then `HasTwoUnit a b` holds. -/
theorem hasTwoUnit_of_eq_two_mul {a b y : ℕ} (hy : 0 < y) (h : a * y = 2 * b) :
    HasTwoUnit a b := by
  refine ⟨y, y, hy, hy, ?_⟩
  rw [h]; ring

/-- Soundness of the divisibility test before the first wrap (`a * y ≤ b`). -/
theorem hasTwoUnit_of_phase1_hit {a b y : ℕ} (ha : 0 < a) (hab : a < b) (hy : 0 < y)
    (hle : a * y ≤ b) (hd : (a * y) ∣ (y * (b - a * y))) : HasTwoUnit a b := by
  have hd_yb : (a * y) ∣ (y * b) := by
    have hsum : y * b = y * (b - a * y) + (a * y) * y := by
      have := Nat.mul_sub_left_distrib y b (a * y)
      have h1 : y * (a * y) ≤ y * b := Nat.mul_le_mul_left y hle
      have h2 : (a * y) * y = y * (a * y) := Nat.mul_comm _ _
      omega
    rw [hsum]
    exact dvd_add hd (dvd_mul_right _ _)
  have hd_ab : a ∣ b := by
    obtain ⟨q, hq⟩ := hd_yb
    refine ⟨q, ?_⟩
    have hq' : y * b = y * (a * q) := by
      calc y * b = a * y * q := hq
        _ = y * (a * q) := by ring
    exact Nat.eq_of_mul_eq_mul_left hy hq'
  exact hasTwoUnit_of_dvd ha hab hd_ab

private theorem nat_lt_of_mul_lt_mul_right {a b c : ℕ} (h : a * c < b * c) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · exact hlt
  · have := Nat.mul_le_mul_right c hge
    omega

/-- Soundness of the divisibility test after the first wrap (`b < a * y ≤ 2 * b`). -/
theorem hasTwoUnit_of_phase2_hit {a b y : ℕ} (hy : 0 < y)
    (hgt : b < a * y) (hle : a * y ≤ 2 * b)
    (hd : (a * y - b) ∣ (y * (2 * b - a * y))) : HasTwoUnit a b := by
  have hd_by : (a * y - b) ∣ (b * y) := by
    have hsum : b * y = y * (2 * b - a * y) + (a * y - b) * y := by
      have h1 : y * (2 * b - a * y) = y * (2 * b) - y * (a * y) :=
        Nat.mul_sub_left_distrib y (2 * b) (a * y)
      have h2 : (a * y - b) * y = a * y * y - b * y := Nat.mul_sub_right_distrib (a * y) b y
      have h3 : y * (2 * b) = 2 * (b * y) := by ring
      have h4 : y * (a * y) = a * y * y := by ring
      have h5 : b * y ≤ a * y * y := Nat.mul_le_mul_right y (by omega)
      have h6 : a * y * y ≤ 2 * (b * y) := by
        have h := Nat.mul_le_mul_right y hle
        rw [show 2 * b * y = 2 * (b * y) by ring] at h
        exact h
      omega
    rw [hsum]
    exact dvd_add hd (dvd_mul_right _ _)
  obtain ⟨z, hz⟩ := hd_by
  have hby_pos : 0 < b * y := Nat.mul_pos (by omega) hy
  have hz_pos : 0 < z := by
    cases z with
    | zero => rw [Nat.mul_zero] at hz; omega
    | succ z => exact Nat.succ_pos z
  refine ⟨y, z, hy, hz_pos, ?_⟩
  have hsub : (a * y - b) * z = a * y * z - b * z := Nat.mul_sub_right_distrib (a * y) b z
  have hle' : b * z ≤ a * y * z := Nat.mul_le_mul_right z (by omega)
  have hdist : b * (y + z) = b * y + b * z := by ring
  omega

/-- Completeness of the bounded search `b < a * y ≤ 2 * b ∧ (a * y - b) ∣ (y * (2 * b - a * y))`. -/
theorem hasTwoUnit_iff_bounded (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    HasTwoUnit a b ↔
      ∃ y : ℕ, 0 < y ∧ b < a * y ∧ a * y ≤ 2 * b ∧
        (a * y - b) ∣ (y * (2 * b - a * y)) := by
  constructor
  · rintro ⟨y, z, hy, hz, heq⟩
    have hsym : ∀ u v : ℕ, 0 < u → 0 < v → u ≤ v → a * u * v = b * (u + v) →
        0 < u ∧ b < a * u ∧ a * u ≤ 2 * b ∧ (a * u - b) ∣ (u * (2 * b - a * u)) := by
      intro u v hu hv huv h
      have hdist_uv : b * (u + v) = b * u + b * v := by ring
      have hgt : b < a * u := by
        have h1 : b * v < a * u * v := by
          have : 0 < b * u := Nat.mul_pos (by omega) hu
          omega
        exact nat_lt_of_mul_lt_mul_right h1
      have hle : a * u ≤ 2 * b := by
        have h1 : a * u * v ≤ 2 * b * v := by
          have : b * u ≤ b * v := Nat.mul_le_mul_left b huv
          have h2 : 2 * b * v = b * v + b * v := by ring
          omega
        exact Nat.le_of_mul_le_mul_right h1 hv
      have hd_bu : (a * u - b) ∣ (b * u) := by
        refine ⟨v, ?_⟩
        have hsub : (a * u - b) * v = a * u * v - b * v := Nat.mul_sub_right_distrib (a * u) b v
        have hle' : b * v ≤ a * u * v := Nat.mul_le_mul_right v (by omega)
        omega
      have hd_rem : (a * u - b) ∣ (u * (2 * b - a * u)) := by
        have hsum : u * (2 * b - a * u) + (a * u - b) * u = b * u := by
          have h1 : u * (2 * b - a * u) = u * (2 * b) - u * (a * u) :=
            Nat.mul_sub_left_distrib u (2 * b) (a * u)
          have h2 : (a * u - b) * u = a * u * u - b * u := Nat.mul_sub_right_distrib (a * u) b u
          have h3 : u * (2 * b) = 2 * (b * u) := by ring
          have h4 : u * (a * u) = a * u * u := by ring
          have h5 : b * u ≤ a * u * u := Nat.mul_le_mul_right u (by omega)
          have h6 : a * u * u ≤ 2 * (b * u) := by
            have h := Nat.mul_le_mul_right u hle
            rw [show 2 * b * u = 2 * (b * u) by ring] at h
            exact h
          omega
        exact (Nat.dvd_add_left (dvd_mul_right (a * u - b) u)).mp (hsum ▸ hd_bu)
      exact ⟨hu, hgt, hle, hd_rem⟩
    rcases Nat.le_total y z with hyz | hzy
    · exact ⟨y, hsym y z hy hz hyz heq⟩
    · refine ⟨z, hsym z y hz hy hzy ?_⟩
      rw [show a * z * y = a * y * z by ring, show z + y = y + z by ring]
      exact heq
  · rintro ⟨y, hy, hgt, hle, hd⟩
    exact hasTwoUnit_of_phase2_hit hy hgt hle hd

/-- Constructive boolean decider for `HasTwoUnit a b` (for `0 < a < b`): checks `1 ≤ y ≤ 2*b`. -/
def hasTwoUnitCheck (a b : ℕ) : ℕ → Bool
  | 0 => false
  | y + 1 =>
    (decide (b < a * (y + 1)) && decide (a * (y + 1) ≤ 2 * b) &&
      decide ((a * (y + 1) - b) ∣ ((y + 1) * (2 * b - a * (y + 1))))) ||
    hasTwoUnitCheck a b y

theorem hasTwoUnitCheck_eq_true (a b m : ℕ) :
    hasTwoUnitCheck a b m = true ↔
      ∃ y, 0 < y ∧ y ≤ m ∧ b < a * y ∧ a * y ≤ 2 * b ∧
        (a * y - b) ∣ (y * (2 * b - a * y)) := by
  induction m with
  | zero =>
    simp only [hasTwoUnitCheck, Bool.false_eq_true, false_iff, not_exists]
    intro y hy; omega
  | succ m ih =>
    simp only [hasTwoUnitCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨y, hy0, hym, h1, h2, h3⟩)
      · exact ⟨m + 1, by omega, le_rfl, h1, h2, h3⟩
      · exact ⟨y, hy0, by omega, h1, h2, h3⟩
    · rintro ⟨y, hy0, hym, h1, h2, h3⟩
      rcases Nat.lt_or_eq_of_le hym with hlt | rfl
      · exact Or.inr ⟨y, hy0, by omega, h1, h2, h3⟩
      · exact Or.inl ⟨⟨h1, h2⟩, h3⟩

/-- Constructive decidability of `HasTwoUnit a b` for `0 < a < b` (zero `Classical.choice`). -/
theorem hasTwoUnit_dec (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    HasTwoUnit a b ∨ ¬ HasTwoUnit a b := by
  cases h : hasTwoUnitCheck a b (2 * b) with
  | true =>
    left
    rw [hasTwoUnit_iff_bounded a b ha hab]
    obtain ⟨y, hy0, _, h1, h2, h3⟩ := (hasTwoUnitCheck_eq_true a b (2 * b)).mp h
    exact ⟨y, hy0, h1, h2, h3⟩
  | false =>
    right
    intro htu
    rw [hasTwoUnit_iff_bounded a b ha hab] at htu
    obtain ⟨y, hy0, h1, h2, h3⟩ := htu
    have hy_le : y ≤ 2 * b := by
      have : 1 * y ≤ a * y := Nat.mul_le_mul_right y ha
      omega
    have ht := (hasTwoUnitCheck_eq_true a b (2 * b)).mpr ⟨y, hy0, hy_le, h1, h2, h3⟩
    rw [h] at ht
    cases ht

/-- Reduction of `HasErdosStraus n` for `n = 4 * k + 5` to a finite search over `k + 2 ≤ x ≤ n`. -/
theorem hasErdosStraus_iff_exists_x (k : ℕ) :
    HasErdosStraus (4 * k + 5) ↔
      ∃ x, k + 2 ≤ x ∧ x ≤ 4 * k + 5 ∧ HasTwoUnit (4 * x - (4 * k + 5)) ((4 * k + 5) * x) := by
  let n := 4 * k + 5
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, heq⟩
    change 4 * x * y * z = n * (y * z + x * z + x * y) at heq
    have hmin : ∀ u v w : ℕ, 0 < u → 0 < v → 0 < w → u ≤ v → u ≤ w →
        4 * u * v * w = n * (v * w + u * w + u * v) →
        k + 2 ≤ u ∧ u ≤ n ∧ HasTwoUnit (4 * u - n) (n * u) := by
      intro u v w hu hv hw huv huw h
      have hvw : 0 < v * w := Nat.mul_pos hv hw
      have hgt : n < 4 * u := by
        have h1 : n * (v * w) < 4 * u * (v * w) := by
          have hpos : 0 < n * (u * w + u * v) := by
            have : 0 < u * w := Nat.mul_pos hu hw
            have : 0 < n := by omega
            exact Nat.mul_pos ‹0 < n› (by omega)
          have hmul : 4 * u * (v * w) = 4 * u * v * w := by ring
          have hdist : n * (v * w + u * w + u * v) = n * (v * w) + n * (u * w + u * v) := by ring
          omega
        exact nat_lt_of_mul_lt_mul_right h1
      have hle : 4 * u ≤ 3 * n := by
        have h1 : 4 * u * (v * w) ≤ 3 * n * (v * w) := by
          have h1a : u * w ≤ v * w := Nat.mul_le_mul_right w huv
          have h1b : u * v ≤ v * w := by
            have h' := Nat.mul_le_mul_left v huw
            rw [Nat.mul_comm v u] at h'
            exact h'
          have hsum : v * w + u * w + u * v ≤ 3 * (v * w) := by omega
          have h2 := Nat.mul_le_mul_left n hsum
          have hmul : 4 * u * (v * w) = 4 * u * v * w := by ring
          have hmul3 : n * (3 * (v * w)) = 3 * n * (v * w) := by ring
          omega
        exact Nat.le_of_mul_le_mul_right h1 hvw
      refine ⟨by omega, by omega, ⟨v, w, hv, hw, ?_⟩⟩
      have hsub : (4 * u - n) * v * w = 4 * u * v * w - n * (v * w) := by
        calc (4 * u - n) * v * w = (4 * u - n) * (v * w) := by ring
          _ = 4 * u * (v * w) - n * (v * w) := Nat.mul_sub_right_distrib (4 * u) n (v * w)
          _ = 4 * u * v * w - n * (v * w) := by rw [show 4 * u * (v * w) = 4 * u * v * w by ring]
      rw [hsub, h]
      have hlin : n * (v * w + u * w + u * v) = n * (v * w) + n * u * (v + w) := by ring
      omega
    rcases Nat.le_total x y with hxy | hyx
    · rcases Nat.le_total x z with hxz | hzx
      · exact ⟨x, hmin x y z hx hy hz hxy hxz heq⟩
      · refine ⟨z, hmin z x y hz hx hy hzx (le_trans hzx hxy) ?_⟩
        rw [show 4 * z * x * y = 4 * x * y * z by ring,
            show x * y + z * y + z * x = y * z + x * z + x * y by ring]
        exact heq
    · rcases Nat.le_total y z with hyz | hzy
      · refine ⟨y, hmin y x z hy hx hz hyx hyz ?_⟩
        rw [show 4 * y * x * z = 4 * x * y * z by ring,
            show x * z + y * z + y * x = y * z + x * z + x * y by ring]
        exact heq
      · refine ⟨z, hmin z x y hz hx hy (le_trans hzy hyx) hzy ?_⟩
        rw [show 4 * z * x * y = 4 * x * y * z by ring,
            show x * y + z * y + z * x = y * z + x * z + x * y by ring]
        exact heq
  · rintro ⟨x, hx1, _, ⟨y, z, hy, hz, h⟩⟩
    change (4 * x - n) * y * z = n * x * (y + z) at h
    refine ⟨x, y, z, by omega, hy, hz, ?_⟩
    change 4 * x * y * z = n * (y * z + x * z + x * y)
    have hgt : n ≤ 4 * x := by omega
    have hsub : (4 * x - n) * y * z = 4 * x * y * z - n * (y * z) := by
      calc (4 * x - n) * y * z = (4 * x - n) * (y * z) := by ring
        _ = 4 * x * (y * z) - n * (y * z) := Nat.mul_sub_right_distrib (4 * x) n (y * z)
        _ = 4 * x * y * z - n * (y * z) := by rw [show 4 * x * (y * z) = 4 * x * y * z by ring]
    have hle' : n * (y * z) ≤ 4 * x * y * z := by
      have h' := Nat.mul_le_mul_right (y * z) hgt
      rw [show 4 * x * (y * z) = 4 * x * y * z by ring] at h'
      exact h'
    rw [hsub] at h
    have hlin : n * (y * z + x * z + x * y) = n * (y * z) + n * x * (y + z) := by ring
    omega

/-- Explicit constructive witness for even `n = 2 * m` (`m ≥ 1`). -/
theorem hasErdosStraus_even {m : ℕ} (hm : 1 ≤ m) : HasErdosStraus (2 * m) :=
  ⟨m, 2 * m, 2 * m, by omega, by omega, by omega, by ring⟩

/-- Explicit constructive witness for `n = 4 * k + 3`. -/
theorem hasErdosStraus_mod4_three (k : ℕ) : HasErdosStraus (4 * k + 3) := by
  let x := k + 1
  let n := 4 * k + 3
  let y := x * n + 1
  let z := x * n * y
  have hx : 0 < x := by omega
  have hn : 0 < n := by omega
  have hy : 0 < y := by dsimp only [y]; omega
  have hz : 0 < z := Nat.mul_pos (Nat.mul_pos hx hn) hy
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  dsimp only [z, y, x, n]
  ring

/-- Constructive decidability of `HasErdosStraus (4 * k + 5)` (zero `Classical.choice`). -/
theorem hasErdosStraus_dec (k : ℕ) :
    HasErdosStraus (4 * k + 5) ∨ ¬ HasErdosStraus (4 * k + 5) := by
  let n := 4 * k + 5
  have haux : ∀ m : ℕ,
      (∃ x, k + 2 ≤ x ∧ x ≤ m ∧ HasTwoUnit (4 * x - n) (n * x)) ∨
      ¬ (∃ x, k + 2 ≤ x ∧ x ≤ m ∧ HasTwoUnit (4 * x - n) (n * x)) := by
    intro m
    induction m with
    | zero =>
      right; rintro ⟨x, h1, h2, _⟩; omega
    | succ m ih =>
      rcases ih with ⟨x, h1, h2, htu⟩ | hno
      · exact Or.inl ⟨x, h1, by omega, htu⟩
      · by_cases hge : k + 2 ≤ m + 1
        · have ha : 0 < 4 * (m + 1) - n := by omega
          have hab : 4 * (m + 1) - n < n * (m + 1) := by
            have : 5 * (m + 1) ≤ n * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
            omega
          rcases hasTwoUnit_dec (4 * (m + 1) - n) (n * (m + 1)) ha hab with htu | hntu
          · exact Or.inl ⟨m + 1, hge, le_rfl, htu⟩
          · right
            rintro ⟨x, h1, h2, hx⟩
            rcases Nat.lt_or_eq_of_le h2 with hlt | rfl
            · exact hno ⟨x, h1, by omega, hx⟩
            · exact hntu hx
        · right
          rintro ⟨x, h1, h2, _⟩
          omega
  rcases haux n with h | h
  · exact Or.inl ((hasErdosStraus_iff_exists_x k).mpr h)
  · exact Or.inr fun hes => h ((hasErdosStraus_iff_exists_x k).mp hes)

/-! ## 12. Inner Loop, Outer Loop, Round Outcome, and Halting Equivalence -/

/-- Outcome of the inner `y`-loop starting at `shMid (pref false y) b_rem pos n a 0`
(after the first wrap: `b < a * y ≤ 2 * b`, `pos = a * y - b`, `b_rem = 2 * b - a * y`). -/
theorem inner_phase2 (n a b : ℕ) (ha : 0 < a) (_hab : a < b) :
    ∀ fuel y : ℕ, 0 < y → b < a * y → a * y ≤ 2 * b → 2 * b - a * y ≤ fuel →
      ((∃ y', y < y' ∧ a * y' ≤ 2 * b ∧ (a * y' - b) ∣ (y' * (2 * b - a * y'))) →
        RunPos (shMid (pref false y) (2 * b - a * y) (a * y - b) n a 0) (roundEntry (n + 4))) ∧
      ((∀ y', y < y' → a * y' ≤ 2 * b → ¬ ((a * y' - b) ∣ (y' * (2 * b - a * y')))) →
        ∃ y_end, 0 < y_end ∧ b < a * y_end ∧ a * y_end ≤ 2 * b ∧ 2 * b - a * y_end < a ∧
          Run (shMid (pref false y) (2 * b - a * y) (a * y - b) n a 0)
              (shMid (pref false y_end) (2 * b - a * y_end) (a * y_end - b) n a 0)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro y hy hgt hle hfuel
    have hrem0 : 2 * b - a * y = 0 := by omega
    constructor
    · rintro ⟨y', hy', hle', _⟩
      have h : a * y + a ≤ a * y' := by
        have h' := Nat.mul_le_mul_left a (show y + 1 ≤ y' by omega)
        rw [Nat.mul_succ] at h'
        exact h'
      exfalso; omega
    · intro _
      exact ⟨y, hy, hgt, hle, by omega, Run.refl _⟩
  | succ fuel ih =>
    intro y hy hgt hle hfuel
    rcases Nat.lt_or_ge (2 * b - a * y) a with hlt | hge
    · constructor
      · rintro ⟨y', hy', hle', _⟩
        have h : a * y + a ≤ a * y' := by
          have h' := Nat.mul_le_mul_left a (show y + 1 ≤ y' by omega)
          rw [Nat.mul_succ] at h'
          exact h'
        exfalso; omega
      · intro _
        exact ⟨y, hy, hgt, hle, hlt, Run.refl _⟩
    · -- Next step y + 1 still satisfies a * (y + 1) ≤ 2 * b!
      have hle1 : a * (y + 1) ≤ 2 * b := by
        rw [Nat.mul_succ]; omega
      have hgt1 : b < a * (y + 1) := by
        rw [Nat.mul_succ]; omega
      let b_rem1 := 2 * b - a * (y + 1)
      let pos1 := a * (y + 1) - b
      have hpos1 : 0 < pos1 := by omega
      -- Run SHIFT (no wrap, since a ≤ 2 * b - a * y)
      have hshift : Run (shMid (pref false y) (2 * b - a * y) (a * y - b) n a 0)
          (shMid (pref false y) b_rem1 pos1 n 0 a) := by
        have h := shift_many (pref false y) b_rem1 (a * y - b) n 0 0 a
        have hbr : b_rem1 + a = 2 * b - a * y := by
          dsimp only [b_rem1]; rw [Nat.mul_succ]; omega
        have hpo : a * y - b + a = pos1 := by
          dsimp only [pos1]; rw [Nat.mul_succ]; omega
        simp only [Nat.zero_add, hbr, hpo] at h
        exact h
      -- Run DIV setup + dy_all
      obtain ⟨pos1', hpos1'⟩ : ∃ p', pos1 = p' + 1 := ⟨pos1 - 1, by omega⟩
      have hsetup : Run (shMid (pref false y) b_rem1 pos1 n 0 a)
          (dyCfg false 0 (y + 1) b_rem1 0 pos1' n a) := by
        rw [hpos1']; exact div_setup_step false y b_rem1 pos1' n a
      obtain ⟨u', v', huv', hmod', hdy⟩ := dy_all false 0 (y + 1) b_rem1 0 pos1' n a
      simp only [Nat.zero_add] at huv' hmod' hdy
      have hpos1_eq : pos1' + 1 = pos1 := by omega
      rw [hpos1_eq] at hmod'
      cases u' with
      | zero =>
        have hd : pos1 ∣ ((y + 1) * b_rem1) := Nat.dvd_of_mod_eq_zero hmod'.symm
        have hpass : RunPos (shMid (pref false y) (2 * b - a * y) (a * y - b) n a 0)
            (roundEntry (n + 4)) :=
          ((hshift.trans hsetup).trans hdy).trans_pos (pass_n false (y + 1) b_rem1 v' n a)
        constructor
        · intro _; exact hpass
        · intro hall
          exact absurd hd (hall (y + 1) (by omega) hle1)
      | succ u'' =>
        have hd : ¬ pos1 ∣ ((y + 1) * b_rem1) := fun h => by
          have := Nat.mod_eq_zero_of_dvd h; omega
        have hnodiv : Run (dyCfg false (y + 1) 0 b_rem1 (u'' + 1) v' n a)
            (shMid (pref false (y + 1)) b_rem1 pos1 n a 0) := by
          have h := div_nodiv false (y + 1) b_rem1 u'' v' n a
          have hp : u'' + 1 + v' + 1 = pos1 := by omega
          rw [hp] at h
          exact h
        have hstep : Run (shMid (pref false y) (2 * b - a * y) (a * y - b) n a 0)
            (shMid (pref false (y + 1)) b_rem1 pos1 n a 0) :=
          ((hshift.trans hsetup).trans hdy).trans hnodiv
        have hfuel1 : b_rem1 ≤ fuel := by
          dsimp only [b_rem1]; rw [Nat.mul_succ]; omega
        obtain ⟨ih_pass, ih_fail⟩ := ih (y + 1) (by omega) hgt1 hle1 hfuel1
        constructor
        · rintro ⟨y', hy', hle', hd'⟩
          rcases Nat.lt_or_eq_of_le (show y + 1 ≤ y' by omega) with hlt' | rfl
          · exact hstep.trans_pos (ih_pass ⟨y', hlt', hle', hd'⟩)
          · exact absurd hd' hd
        · intro hall
          obtain ⟨y_end, hy_e, hgt_e, hle_e, hlt_e, hrun_e⟩ :=
            ih_fail (fun y' hy' hle' => hall y' (by omega) hle')
          exact ⟨y_end, hy_e, hgt_e, hle_e, hlt_e, hstep.trans hrun_e⟩

/-- Outcome of Phase 1 (before the 1st wrap, `a * y ≤ b`): either hits a valid divisibility
`a * y ∣ (y * (b - a * y))` (which implies `HasTwoUnit a b`!) and jumps to `roundEntry (n + 4)`,
or wraps once cleanly into Phase 2 at the first `y_w` with `b < a * y_w ≤ b + a < 2 * b`. -/
theorem inner_phase1 (n a b : ℕ) (ha : 0 < a) (hab : a < b) :
    ∀ fuel y : ℕ, 0 < y → a * y ≤ b → b - a * y ≤ fuel →
      (HasTwoUnit a b →
        RunPos (shMid (pref true y) (b - a * y) (a * y) n a 0) (roundEntry (n + 4))) ∧
      (¬ HasTwoUnit a b →
        ∃ y_end, 0 < y_end ∧ b < a * y_end ∧ a * y_end ≤ 2 * b ∧ 2 * b - a * y_end < a ∧
          Run (shMid (pref true y) (b - a * y) (a * y) n a 0)
              (shMid (pref false y_end) (2 * b - a * y_end) (a * y_end - b) n a 0)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro y hy hle hfuel
    -- Here b - a * y = 0, so a * y = b -> a ∣ b -> HasTwoUnit a b!
    have heq : a * y = b := by omega
    have htu : HasTwoUnit a b := hasTwoUnit_of_dvd ha hab ⟨y, heq.symm⟩
    have hwrap : Run (shMid (pref true y) (b - a * y) (a * y) n a 0)
        (shMid (pref false y) (b - a) a n 0 a) := by
      have h := shift_wrap1 y (b - a * y) (a * y) n a (by omega) (by omega)
      have h1 : b - a * y + a * y - (a - (b - a * y)) = b - a := by omega
      have h2 : a - (b - a * y) = a := by omega
      rw [h1, h2] at h
      exact h
    obtain ⟨a', ha'⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have hsetup : Run (shMid (pref false y) (b - a) a n 0 a)
        (dyCfg false 0 (y + 1) (b - a) 0 a' n a) := by
      have h := div_setup_step false y (b - a) a' n a
      rwa [← ha'] at h
    obtain ⟨u', v', huv', hmod', hdy⟩ := dy_all false 0 (y + 1) (b - a) 0 a' n a
    simp only [Nat.zero_add] at huv' hmod' hdy
    have ha_eq : a' + 1 = a := by omega
    rw [ha_eq] at hmod'
    -- Since a ∣ b (a * y = b), a ∣ (b - a), so a ∣ ((y + 1) * (b - a)), so u' = 0!
    have hd : a ∣ ((y + 1) * (b - a)) := by
      have hd_ba : a ∣ (b - a) := by
        refine ⟨y - 1, ?_⟩
        have := Nat.mul_sub_left_distrib a y 1
        omega
      exact dvd_mul_of_dvd_right hd_ba (y + 1)
    have hu0 : u' = 0 := by rw [hmod']; exact Nat.mod_eq_zero_of_dvd hd
    have hpass : RunPos (shMid (pref true y) (b - a * y) (a * y) n a 0) (roundEntry (n + 4)) := by
      refine ((hwrap.trans hsetup).trans hdy).trans_pos ?_
      rw [hu0]
      exact pass_n false (y + 1) (b - a) v' n a
    exact ⟨fun _ => hpass, fun hntu => absurd htu hntu⟩
  | succ fuel ih =>
    intro y hy hle hfuel
    rcases Nat.lt_or_ge (b - a * y) a with hlt | hge
    · -- 1st wrap happens on y -> y + 1!
      have hgt1 : b < a * (y + 1) := by rw [Nat.mul_succ]; omega
      have hle1 : a * (y + 1) ≤ 2 * b := by rw [Nat.mul_succ]; omega
      let pos1 := a * (y + 1) - b
      let b_rem1 := 2 * b - a * (y + 1)
      have hwrap : Run (shMid (pref true y) (b - a * y) (a * y) n a 0)
          (shMid (pref false y) b_rem1 pos1 n 0 a) := by
        have h := shift_wrap1 y (b - a * y) (a * y) n a hlt (by omega)
        have h1 : b - a * y + a * y - (a - (b - a * y)) = b_rem1 := by
          dsimp only [b_rem1]; rw [Nat.mul_succ]; omega
        have h2 : a - (b - a * y) = pos1 := by
          dsimp only [pos1]; rw [Nat.mul_succ]; omega
        rw [h1, h2] at h
        exact h
      obtain ⟨pos1', hpos1'⟩ : ∃ p', pos1 = p' + 1 := ⟨pos1 - 1, by omega⟩
      have hsetup : Run (shMid (pref false y) b_rem1 pos1 n 0 a)
          (dyCfg false 0 (y + 1) b_rem1 0 pos1' n a) := by
        rw [hpos1']; exact div_setup_step false y b_rem1 pos1' n a
      obtain ⟨u', v', huv', hmod', hdy⟩ := dy_all false 0 (y + 1) b_rem1 0 pos1' n a
      simp only [Nat.zero_add] at huv' hmod' hdy
      have hpos1_eq : pos1' + 1 = pos1 := by omega
      rw [hpos1_eq] at hmod'
      cases u' with
      | zero =>
        have hd : pos1 ∣ ((y + 1) * b_rem1) := Nat.dvd_of_mod_eq_zero hmod'.symm
        have htu : HasTwoUnit a b := hasTwoUnit_of_phase2_hit (by omega) hgt1 hle1 hd
        have hpass : RunPos (shMid (pref true y) (b - a * y) (a * y) n a 0)
            (roundEntry (n + 4)) :=
          ((hwrap.trans hsetup).trans hdy).trans_pos (pass_n false (y + 1) b_rem1 v' n a)
        exact ⟨fun _ => hpass, fun hntu => absurd htu hntu⟩
      | succ u'' =>
        have hd : ¬ pos1 ∣ ((y + 1) * b_rem1) := fun h => by
          have := Nat.mod_eq_zero_of_dvd h; omega
        have hnodiv : Run (dyCfg false (y + 1) 0 b_rem1 (u'' + 1) v' n a)
            (shMid (pref false (y + 1)) b_rem1 pos1 n a 0) := by
          have h := div_nodiv false (y + 1) b_rem1 u'' v' n a
          have hp : u'' + 1 + v' + 1 = pos1 := by omega
          rw [hp] at h
          exact h
        have hto2 : Run (shMid (pref true y) (b - a * y) (a * y) n a 0)
            (shMid (pref false (y + 1)) b_rem1 pos1 n a 0) :=
          ((hwrap.trans hsetup).trans hdy).trans hnodiv
        obtain ⟨p2_pass, p2_fail⟩ :=
          inner_phase2 n a b ha hab b_rem1 (y + 1) (by omega) hgt1 hle1 le_rfl
        constructor
        · intro htu
          rw [hasTwoUnit_iff_bounded a b ha hab] at htu
          obtain ⟨y', hy', hgt', hle', hd'⟩ := htu
          have hy_ge : y + 1 ≤ y' := by
            rcases Nat.lt_or_ge y' (y + 1) with hlt' | hge'
            · have : a * y' ≤ a * y := Nat.mul_le_mul_left a (by omega)
              omega
            · exact hge'
          rcases Nat.lt_or_eq_of_le hy_ge with hlt' | rfl
          · exact hto2.trans_pos (p2_pass ⟨y', hlt', hle', hd'⟩)
          · exact absurd hd' hd
        · intro hntu
          have hall : ∀ y', y + 1 < y' → a * y' ≤ 2 * b →
              ¬ ((a * y' - b) ∣ (y' * (2 * b - a * y'))) := by
            intro y' hy' hle' hd'
            have hgt' : b < a * y' := by
              have := Nat.mul_le_mul_left a (show y + 1 ≤ y' by omega)
              omega
            exact hntu (hasTwoUnit_of_phase2_hit (by omega) hgt' hle' hd')
          obtain ⟨y_end, hy_e, hgt_e, hle_e, hlt_e, hrun_e⟩ := p2_fail hall
          exact ⟨y_end, hy_e, hgt_e, hle_e, hlt_e, hto2.trans hrun_e⟩
    · -- Still in Phase 1: a * (y + 1) ≤ b!
      have hle1 : a * (y + 1) ≤ b := by rw [Nat.mul_succ]; omega
      let b_rem1 := b - a * (y + 1)
      let pos1 := a * (y + 1)
      have hshift : Run (shMid (pref true y) (b - a * y) (a * y) n a 0)
          (shMid (pref true y) b_rem1 pos1 n 0 a) := by
        have h := shift_many (pref true y) b_rem1 (a * y) n 0 0 a
        have hbr : b_rem1 + a = b - a * y := by
          dsimp only [b_rem1]; rw [Nat.mul_succ]; omega
        have hpo : a * y + a = pos1 := by
          dsimp only [pos1]; rw [Nat.mul_succ]
        simp only [Nat.zero_add, hbr, hpo] at h
        exact h
      obtain ⟨pos1', hpos1'⟩ : ∃ p', pos1 = p' + 1 := ⟨pos1 - 1, by
        have := Nat.mul_pos ha (show 0 < y + 1 by omega); omega⟩
      have hsetup : Run (shMid (pref true y) b_rem1 pos1 n 0 a)
          (dyCfg true 0 (y + 1) b_rem1 0 pos1' n a) := by
        rw [hpos1']; exact div_setup_step true y b_rem1 pos1' n a
      obtain ⟨u', v', huv', hmod', hdy⟩ := dy_all true 0 (y + 1) b_rem1 0 pos1' n a
      simp only [Nat.zero_add] at huv' hmod' hdy
      have hpos1_eq : pos1' + 1 = pos1 := by omega
      rw [hpos1_eq] at hmod'
      cases u' with
      | zero =>
        have hd : pos1 ∣ ((y + 1) * b_rem1) := Nat.dvd_of_mod_eq_zero hmod'.symm
        have htu : HasTwoUnit a b := hasTwoUnit_of_phase1_hit ha hab (by omega) hle1 hd
        have hpass : RunPos (shMid (pref true y) (b - a * y) (a * y) n a 0)
            (roundEntry (n + 4)) :=
          ((hshift.trans hsetup).trans hdy).trans_pos (pass_n true (y + 1) b_rem1 v' n a)
        exact ⟨fun _ => hpass, fun hntu => absurd htu hntu⟩
      | succ u'' =>
        have hnodiv : Run (dyCfg true (y + 1) 0 b_rem1 (u'' + 1) v' n a)
            (shMid (pref true (y + 1)) b_rem1 pos1 n a 0) := by
          have h := div_nodiv true (y + 1) b_rem1 u'' v' n a
          have hp : u'' + 1 + v' + 1 = pos1 := by omega
          rw [hp] at h
          exact h
        have hstep : Run (shMid (pref true y) (b - a * y) (a * y) n a 0)
            (shMid (pref true (y + 1)) b_rem1 pos1 n a 0) :=
          ((hshift.trans hsetup).trans hdy).trans hnodiv
        have hfuel1 : b_rem1 ≤ fuel := by
          dsimp only [b_rem1]; rw [Nat.mul_succ]; omega
        obtain ⟨ih_pass, ih_fail⟩ := ih (y + 1) (by omega) hle1 hfuel1
        constructor
        · intro htu; exact hstep.trans_pos (ih_pass htu)
        · intro hntu
          obtain ⟨y_end, hy_e, hgt_e, hle_e, hlt_e, hrun_e⟩ := ih_fail hntu
          exact ⟨y_end, hy_e, hgt_e, hle_e, hlt_e, hstep.trans hrun_e⟩

/-- Complete outcome of testing candidate `(n, a, b)` from `abEntry n a b` (`0 < a < b`):
* If `HasTwoUnit a b`: reaches `roundEntry (n + 4)` in `> 0` steps.
* If `¬ HasTwoUnit a b` and `a = 3`: reaches `haltCfg n b` (where `step = none`).
* If `¬ HasTwoUnit a b` and `a = a' + 4` with `n ≤ b`: reaches `abEntry n a' (b - n)`. -/
theorem ab_outcome (n a b : ℕ) (ha : 0 < a) (hab : a < b) :
    (HasTwoUnit a b → RunPos (abEntry n a b) (roundEntry (n + 4))) ∧
    (¬ HasTwoUnit a b →
      ∃ y_end, 0 < y_end ∧ b < a * y_end ∧ a * y_end ≤ 2 * b ∧ 2 * b - a * y_end < a ∧
        Run (abEntry n a b)
            (shMid (pref false y_end) (2 * b - a * y_end) (a * y_end - b) n a 0)) := by
  -- Iteration 1: SHIFT (b_rem = b -> b - a, pos = 0 -> a), DIV init (y = 1, w = true)
  have hshift1 : Run (abEntry n a b) (shMid B0 (b - a) a n 0 a) := by
    unfold abEntry
    have h := shift_many B0 (b - a) 0 n 0 0 a
    have hbr : b - a + a = b := by omega
    simp only [Nat.zero_add, hbr] at h
    exact h
  obtain ⟨a', ha'⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hsetup1 : Run (shMid B0 (b - a) a n 0 a) (dyCfg true 0 1 (b - a) 0 a' n a) := by
    have h := div_setup_init (b - a) a' n a
    rwa [← ha'] at h
  obtain ⟨u', v', huv', hmod', hdy⟩ := dy_all true 0 1 (b - a) 0 a' n a
  simp only [Nat.zero_add, Nat.one_mul] at huv' hmod' hdy
  have ha_eq : a' + 1 = a := by omega
  rw [ha_eq] at hmod'
  cases u' with
  | zero =>
    have hd : a ∣ (b - a) := Nat.dvd_of_mod_eq_zero hmod'.symm
    have htu : HasTwoUnit a b := by
      have h1 : (a * 1) ∣ (1 * (b - a * 1)) := by simpa using hd
      exact hasTwoUnit_of_phase1_hit ha hab (by omega) (by omega) h1
    have hpass : RunPos (abEntry n a b) (roundEntry (n + 4)) :=
      ((hshift1.trans hsetup1).trans hdy).trans_pos (pass_n true 1 (b - a) v' n a)
    exact ⟨fun _ => hpass, fun hntu => absurd htu hntu⟩
  | succ u'' =>
    have hnodiv : Run (dyCfg true 1 0 (b - a) (u'' + 1) v' n a)
        (shMid (pref true 1) (b - a) a n a 0) := by
      have h := div_nodiv true 1 (b - a) u'' v' n a
      have hp : u'' + 1 + v' + 1 = a := by omega
      rw [hp] at h
      exact h
    have hto1 : Run (abEntry n a b) (shMid (pref true 1) (b - a * 1) (a * 1) n a 0) := by
      simpa [Nat.mul_one] using ((hshift1.trans hsetup1).trans hdy).trans hnodiv
    obtain ⟨p1_pass, p1_fail⟩ := inner_phase1 n a b ha hab (b - a) 1 (by omega) (by omega) (by simp)
    constructor
    · intro htu; exact hto1.trans_pos (p1_pass htu)
    · intro hntu
      obtain ⟨y_end, hy_e, hgt_e, hle_e, hlt_e, hrun_e⟩ := p1_fail hntu
      exact ⟨y_end, hy_e, hgt_e, hle_e, hlt_e, hto1.trans hrun_e⟩

/-- Outer `x`-loop descending from `x = k + 2 + d` down to `k + 2` for `n = 4 * k + 5`. -/
theorem x_loop (k : ℕ) :
    ∀ d : ℕ,
      let n := 4 * k + 5
      let x := k + 2 + d
      ((∃ x', k + 2 ≤ x' ∧ x' ≤ x ∧ HasTwoUnit (4 * x' - n) (n * x')) →
        RunPos (abEntry n (4 * x - n) (n * x)) (roundEntry (n + 4))) ∧
      ((∀ x', k + 2 ≤ x' → x' ≤ x → ¬ HasTwoUnit (4 * x' - n) (n * x')) →
        ∃ b_halt, Run (abEntry n (4 * x - n) (n * x)) (haltCfg n b_halt)) := by
  intro d
  induction d with
  | zero =>
    dsimp only
    let n := 4 * k + 5
    have ha3 : 4 * (k + 2 + 0) - n = 3 := by omega
    have hab : 3 < n * (k + 2 + 0) := by
      have : 5 * 2 ≤ n * (k + 2 + 0) := Nat.mul_le_mul (by omega) (by omega)
      omega
    obtain ⟨hpass, hfail⟩ := ab_outcome n 3 (n * (k + 2 + 0)) (by omega) hab
    rw [ha3]
    constructor
    · rintro ⟨x', h1, h2, htu⟩
      have hx' : x' = k + 2 + 0 := by omega
      subst hx'
      rw [ha3] at htu
      exact hpass htu
    · intro hall
      have hntu : ¬ HasTwoUnit 3 (n * (k + 2 + 0)) := by
        rw [← ha3]; exact hall (k + 2 + 0) (by omega) le_rfl
      obtain ⟨y_end, hy_e, hgt_e, hle_e, hlt_e, hrun_e⟩ := hfail hntu
      have hsum : 2 * (n * (k + 2 + 0)) - 3 * y_end + (3 * y_end - n * (k + 2 + 0)) =
          n * (k + 2 + 0) := by omega
      refine ⟨n * (k + 2 + 0), hrun_e.trans ?_⟩
      have hh := fail_x_halt y_end (2 * (n * (k + 2 + 0)) - 3 * y_end)
        (3 * y_end - n * (k + 2 + 0)) n hlt_e
      rw [hsum] at hh
      exact hh
  | succ d ih =>
    dsimp only
    let n := 4 * k + 5
    let x := k + 2 + (d + 1)
    let x_prev := k + 2 + d
    have ha_eq : 4 * x - n = (4 * x_prev - n) + 4 := by dsimp only [x, x_prev, n]; omega
    have ha_pos : 0 < 4 * x - n := by omega
    have hab : 4 * x - n < n * x := by
      have : 5 * x ≤ n * x := Nat.mul_le_mul_right x (by omega)
      omega
    obtain ⟨hpass, hfail⟩ := ab_outcome n (4 * x - n) (n * x) ha_pos hab
    obtain ⟨ih_pass, ih_fail⟩ := ih
    rcases hasTwoUnit_dec (4 * x - n) (n * x) ha_pos hab with htu | hntu
    · constructor
      · intro _; exact hpass htu
      · intro hall; exact absurd htu (hall x (by omega) le_rfl)
    · obtain ⟨y_end, hy_e, hgt_e, hle_e, hlt_e, hrun_e⟩ := hfail hntu
      have hsum : 2 * (n * x) - (4 * x - n) * y_end + ((4 * x - n) * y_end - n * x) = n * x := by
        omega
      have hnb : n ≤ n * x := Nat.le_mul_of_pos_right n (by omega)
      have hb_sub : n * x - n = n * x_prev := by
        have : n * x = n * x_prev + n := by dsimp only [x, x_prev]; ring
        omega
      have hnext : RunPos (abEntry n (4 * x - n) (n * x))
          (abEntry n (4 * x_prev - n) (n * x_prev)) := by
        refine hrun_e.trans_pos ?_
        have hs := fail_x_step y_end (2 * (n * x) - (4 * x - n) * y_end)
          ((4 * x - n) * y_end - n * x) n (4 * x_prev - n)
          (by rw [← ha_eq]; exact hlt_e) (by rw [hsum]; exact hnb)
        rw [← ha_eq, hsum, hb_sub] at hs
        exact hs
      constructor
      · rintro ⟨x', h1, h2, htu'⟩
        rcases Nat.lt_or_eq_of_le h2 with hlt | rfl
        · exact hnext.trans_run (ih_pass ⟨x', h1, by omega, htu'⟩).toRun
        · exact absurd htu' hntu
      · intro hall
        obtain ⟨b_halt, hrun_h⟩ := ih_fail (fun x' h1 h2 => hall x' h1 (by omega))
        exact ⟨b_halt, hnext.toRun.trans hrun_h⟩

/-- Complete single-round theorem for `n = 4 * k + 5`:
* If `HasErdosStraus n`: reaches `roundEntry (n + 4)` in `> 0` steps.
* If `¬ HasErdosStraus n`: reaches a halting configuration `haltCfg n b_halt`. -/
theorem round_outcome (k : ℕ) :
    (HasErdosStraus (4 * k + 5) → RunPos (roundEntry (4 * k + 5)) (roundEntry (4 * (k + 1) + 5))) ∧
    (¬ HasErdosStraus (4 * k + 5) →
      ∃ b_halt, Run (roundEntry (4 * k + 5)) (haltCfg (4 * k + 5) b_halt)) := by
  let n := 4 * k + 5
  have hsetup := round_setup n
  obtain ⟨hxp, hxf⟩ := x_loop k (3 * k + 3)
  have hx_eq : k + 2 + (3 * k + 3) = n := by omega
  have ha_eq : 4 * (k + 2 + (3 * k + 3)) - n = 3 * n := by omega
  have hb_eq : n * (k + 2 + (3 * k + 3)) = n * n := by rw [hx_eq]
  have hn4 : n + 4 = 4 * (k + 1) + 5 := by omega
  constructor
  · intro hes
    obtain ⟨x, hx1, hx2, htu⟩ := (hasErdosStraus_iff_exists_x k).mp hes
    have hrun := hxp ⟨x, hx1, by omega, htu⟩
    rw [ha_eq, hb_eq, hn4] at hrun
    exact hsetup.trans_run hrun.toRun
  · intro hnes
    have hall : ∀ x', k + 2 ≤ x' → x' ≤ k + 2 + (3 * k + 3) →
        ¬ HasTwoUnit (4 * x' - n) (n * x') := by
      intro x' h1 h2 htu
      exact hnes ((hasErdosStraus_iff_exists_x k).mpr ⟨x', h1, by omega, htu⟩)
    obtain ⟨b_halt, hrun⟩ := hxf hall
    rw [ha_eq, hb_eq] at hrun
    exact ⟨b_halt, hsetup.toRun.trans hrun⟩

/-- All `4 * j + 5` for `j < i` satisfy `HasErdosStraus`. -/
def Clear (i : ℕ) : Prop := ∀ j < i, HasErdosStraus (4 * j + 5)

theorem clear_or_witness (i : ℕ) :
    Clear i ∨ ∃ j < i, ¬ HasErdosStraus (4 * j + 5) := by
  induction i with
  | zero => exact Or.inl fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ i ih =>
    rcases ih with hc | ⟨j, hj, hw⟩
    · rcases hasErdosStraus_dec i with h | h
      · refine Or.inl fun j hj => ?_
        rcases Nat.lt_or_ge j i with hji | hji
        · exact hc j hji
        · rw [show j = i by omega]; exact h
      · exact Or.inr ⟨i, Nat.lt_succ_self i, h⟩
    · exact Or.inr ⟨j, by omega, hw⟩

/-- If `Clear i`, the machine reaches `roundEntry (4 * i + 5)` from the blank tape in at least
`i` steps. -/
theorem reach (i : ℕ) (hc : Clear i) :
    ∃ t, i ≤ t ∧ nSteps M t init = some (roundEntry (4 * i + 5)) := by
  induction i with
  | zero => exact ⟨25, by omega, start_25⟩
  | succ i ih =>
    obtain ⟨t, hti, ht⟩ := ih fun j hj => hc j (by omega)
    obtain ⟨s, hs_pos, hs⟩ := (round_outcome i).1 (hc i (Nat.lt_succ_self i))
    exact ⟨t + s, by omega, nSteps_bind_eq ht hs⟩

/-- Strong induction finds the least counterexample index `j` (constructively!). -/
theorem first_witness (i : ℕ) (h : ¬ HasErdosStraus (4 * i + 5)) :
    ∃ j, Clear j ∧ ¬ HasErdosStraus (4 * j + 5) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases clear_or_witness i with hc | ⟨j, hj, hw⟩
    · exact ⟨i, hc, h⟩
    · exact ih j hj hw

/-- **Constructive Halting Equivalence** (zero `Classical.choice`, only `[propext, Quot.sound]`):
`erdosStraus88` halts on the blank tape if and only if there exists an integer `n ≥ 2` violating
the Erdős–Straus Conjecture. -/
theorem halts_iff_exists_counterexample :
    ConjectureMachines.Halts erdosStraus88 ↔ ∃ n : ℕ, 2 ≤ n ∧ ¬ HasErdosStraus n := by
  unfold ConjectureMachines.Halts
  constructor
  · intro hdom
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨b, hb⟩ := hdom
    rw [mem_eval'] at hb
    obtain ⟨hreach, hnone⟩ := hb
    obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
    rcases clear_or_witness (k + 1) with hc | ⟨j, -, hw⟩
    · obtain ⟨t, hkt, ht⟩ := reach (k + 1) hc
      rw [nSteps_eq_none_of_step_none t hk hnone (by omega)] at ht
      cases ht
    · exact ⟨4 * j + 5, by omega, hw⟩
  · rintro ⟨n, hn2, hnes⟩
    -- Constructively reduce any counterexample n ≥ 2 to n = 4 * i + 5!
    have hmod1 : n % 4 = 1 := by
      have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases h4 with h0 | h1 | h2 | h3
      · exfalso; apply hnes
        rw [show n = 2 * (n / 2) by omega]
        exact hasErdosStraus_even (by omega)
      · exact h1
      · exfalso; apply hnes
        rw [show n = 2 * (n / 2) by omega]
        exact hasErdosStraus_even (by omega)
      · exfalso; apply hnes
        rw [show n = 4 * (n / 4) + 3 by omega]
        exact hasErdosStraus_mod4_three (n / 4)
    have hn5 : 5 ≤ n := by omega
    let i := (n - 5) / 4
    have hni : 4 * i + 5 = n := by omega
    have hwi : ¬ HasErdosStraus (4 * i + 5) := by rw [hni]; exact hnes
    obtain ⟨j, hc, hj⟩ := first_witness i hwi
    obtain ⟨t, -, ht⟩ := reach j hc
    obtain ⟨b_halt, s, hs⟩ := (round_outcome j).2 hj
    rw [Part.dom_iff_mem]
    exact ⟨haltCfg (4 * j + 5) b_halt,
      mem_eval'.mpr ⟨nSteps_reaches (nSteps_bind_eq ht hs), step_haltCfg _ _⟩⟩

/-- **Classical Halting Equivalence** (`[propext, Classical.choice, Quot.sound]`):
`erdosStraus88` halts on the blank tape if and only if the Erdős–Straus Conjecture is false. -/
theorem halts_iff_not_erdosStraus :
    ConjectureMachines.Halts erdosStraus88 ↔ ¬ ErdosStrausConjecture := by
  rw [halts_iff_exists_counterexample]
  unfold ErdosStrausConjecture
  push Not
  rfl

end ConjectureMachines.ErdosStraus88
