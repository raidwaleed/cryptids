/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Machines
public import Cryptids.Propositions
public import Cryptids.Goldbach21
public import Cryptids.ErdosTernary14
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Squarefree

/-!
# Giuga54

The 54-state, 2-symbol blank-tape Turing machine `giuga_54` halts on the blank tape if and only
if Giuga's conjecture (1950) is false: there exists a composite integer `n > 1` such that
`n ∣ (1 + ∑ k ∈ Finset.Ioo 0 n, k ^ (n - 1))`.

## Mathematical Criterion (Giuga 1950)

Giuga (1950) proved that for every integer `n > 1`,
`n ∣ (1 + ∑ k ∈ Finset.Ioo 0 n, k ^ (n - 1))` holds if and only if for every prime `p ∣ n`,
`p ∣ (n / p - 1)` and `(p - 1) ∣ (n / p - 1)` (note that `p ∣ (n / p - 1)` automatically implies
`p ^ 2 ∤ n`, so `n` is squarefree). Writing `a = n - d` for a trial divisor `2 ≤ d ≤ n`,
when `d ∣ a` (equivalently `d ∣ n`) the quotient is `q = a / d = n / d - 1`.

## Machine Layout

`giuga_54` has 54 states (`0`–`53`), 107 defined transitions, zero dead transitions, and a unique
halting transition `(29, 0) = ---`. Starting from state `0` on the all-blank tape, it self-boots
in exactly 20 steps to the first trial checkpoint `(N = 2, d = 2)`.

At each trial checkpoint `(N, d)` (`N = a + d ≥ 2`, `2 ≤ d ≤ N`), the tape is
`... 0 1^a 0 0 0 1^(d - 1) 0 ...` in state `0`, with the head on the cell immediately left of the
three zeros (`1` if `a ≥ 1`, `0` if `a = 0`).

1. **Division `div_A` (`0`–`13`)**: When `a ≥ 1`, walks a hole left-to-right across `1^a`, stepping
   a cyclic hole rightward across the `d`-cell field `0 1^(d - 1)` and appending a `1` to `Q`
   immediately right of `D` on each wrap, leaving `Q = 1^(a / d)` and hole position `a % d`.
   If `d ∤ a`, fills the hole, erases `Q`, and increments `d` (`a ↦ a - 1`, `d ↦ d + 1`).
2. **Embedded 14-State Single-Zero-Safe Primality Kernel (`4, 11, 14, 16..20, 22..28`)**:
   When `d ∣ a` (with `q = a / d ≥ 1`) or `a = 0` (`d = N`, `q = 0`), fills `D[0]` and runs the
   14-state single-zero-safe trial-division primality kernel from `goldbach_19` on `1^d`:
   - **Composite `d`** exits to state `28` (`K_COMP`) and checks `Q` in state `29`:
     if `Q` is empty (`a = 0`, so `N` is composite and every prime `p < N` passed), **halts** at
     `(29, 0) = ---`; if `Q` is nonempty (`d < N` composite proper divisor), erases `Q` and
     increments `d`.
   - **Prime `d`** exits to state `21` (`P_PRIME`):
     if `Q` is empty (`a = 0`, so `N` is prime), merges and resets to `(N + 1, 2)`;
     if `Q` is nonempty (`d < N` prime factor), enters `mod_Q`.
3. **Two-Pass Quotient Divisibility `mod_Q` (`21, 39..53`)**:
   Steps a cyclic hole leftward across `D` for each cell of `Q = 1^q`, landing on `D[0]` iff
   `k ∣ q`:
   - Pass 1 checks `d ∣ q`. If it passes, erases `D[0]` (`k = d - 1 ≥ 1`) and runs Pass 2.
   - Pass 2 checks `(d - 1) ∣ q` (including `d = 2`, where `k = 1`). If it passes, restores
     `D[0]`, erases `Q`, and increments `d`.
   - If either pass fails, merges `A` and `D` into `1^(N + 2)`, erases `Q`, and splits into
     `(N + 1, 2)`.

## Proof Outline

- `halts_iff_exists_witness` proves `Halts giuga54 ↔ ∃ n, IsGiugaWitness n` **constructively**,
  using only `propext` and `Quot.sound` (zero `Classical.choice`).
- `giuga_1950_iff` formalizes Giuga's 1950 prime-divisor criterion via `FiniteField.sum_pow_units`
  over `ZMod p`.
- `halts_iff_exists_counterexample` bridges to `∃ n, 1 < n ∧ ¬ n.Prime ∧ n ∣ (1 + ∑ …)`.
-/

@[expose] public section

namespace ConjectureMachines.Giuga54

open Turing (Dir)
open StateTransition
open ErdosTernary15 (B0 B0_cons_zero nSteps nSteps_zero nSteps_succ nSteps_reaches nSteps_add
  nSteps_bind_eq step_one reaches_imp_nSteps nSteps_eq_none_of_step_none)
open ErdosTernary14 (ones ones_succ' ones_add)
open Goldbach21 (NoFactorFrom IsPrime)

local notation "mkL" => ErdosTernary15.Tape.mkL

/-- The 54-state, 2-symbol blank-tape Giuga Conjecture Turing machine (`giuga_54`). -/
abbrev giuga54 : Machine 54 2 := Machines.giuga54

/-! ## Tape Helpers & Positive-Step Reachability -/

private def zeros : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, X => X
  | k + 1, X => (zeros k X).cons 0

private theorem zeros_zero (X : ListBlank (Fin 2)) : zeros 0 X = X := rfl

private theorem zeros_succ (k : ℕ) (X : ListBlank (Fin 2)) :
    zeros (k + 1) X = (zeros k X).cons 0 := rfl

private theorem zeros_add (a b : ℕ) (X : ListBlank (Fin 2)) :
    zeros (a + b) X = zeros a (zeros b X) := by
  induction a with
  | zero => simp [zeros_zero]
  | succ a ih => rw [Nat.succ_add, zeros_succ, zeros_succ, ih]

private theorem zeros_succ_right (k : ℕ) (X : ListBlank (Fin 2)) :
    zeros (k + 1) X = zeros k (X.cons 0) := by
  rw [zeros_add]; rfl

private theorem zeros_B0 (k : ℕ) : zeros k B0 = B0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [zeros_succ, ih, B0_cons_zero]

private theorem ones_zero (X : ListBlank (Fin 2)) : ones 0 X = X := rfl

private theorem ones_succ (k : ℕ) (X : ListBlank (Fin 2)) :
    ones (k + 1) X = (ones k X).cons 1 := rfl

private theorem mk'_cons (L R : ListBlank (Fin 2)) (a : Fin 2) :
    Tape.mk' L (R.cons a) = ⟨a, L, R⟩ := by
  simp only [Tape.mk', ListBlank.head_cons, ListBlank.tail_cons]

private theorem mkL_cons (L R : ListBlank (Fin 2)) (a : Fin 2) :
    mkL (L.cons a) R = ⟨a, L, R⟩ := by
  simp only [ErdosTernary15.Tape.mkL, ListBlank.head_cons, ListBlank.tail_cons]

private theorem mk'_B0 (L : ListBlank (Fin 2)) : Tape.mk' L B0 = ⟨0, L, B0⟩ := rfl

private theorem mkL_B0 (R : ListBlank (Fin 2)) : mkL B0 R = ⟨0, B0, R⟩ := rfl

private theorem stepR {q q' : Fin 54} {a b : Fin 2}
    (h : giuga54.transition q a = some (b, .right, q'))
    (L R : ListBlank (Fin 2)) :
    step giuga54 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

private theorem stepL {q q' : Fin 54} {a b : Fin 2}
    (h : giuga54.transition q a = some (b, .left, q'))
    (L R : ListBlank (Fin 2)) :
    step giuga54 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

private def Reach (c₁ c₂ : Cfg 54 2) : Prop :=
  ∃ s : ℕ, nSteps giuga54 s c₁ = some c₂

private def ReachPos (c₁ c₂ : Cfg 54 2) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ nSteps giuga54 s c₁ = some c₂

private theorem reach_refl (c : Cfg 54 2) : Reach c c := ⟨0, rfl⟩

private theorem reach_one {c₁ c₂ : Cfg 54 2} (h : step giuga54 c₁ = some c₂) :
    Reach c₁ c₂ :=
  ⟨1, step_one h⟩

private theorem reachPos_one {c₁ c₂ : Cfg 54 2} (h : step giuga54 c₁ = some c₂) :
    ReachPos c₁ c₂ :=
  ⟨1, le_rfl, step_one h⟩

private theorem reach_trans {c₁ c₂ c₃ : Cfg 54 2} (h₁ : Reach c₁ c₂) (h₂ : Reach c₂ c₃) :
    Reach c₁ c₃ := by
  obtain ⟨s₁, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, nSteps_bind_eq hs₁ hs₂⟩

private theorem reachPos_trans {c₁ c₂ c₃ : Cfg 54 2}
    (h₁ : ReachPos c₁ c₂) (h₂ : ReachPos c₂ c₃) : ReachPos c₁ c₃ := by
  obtain ⟨s₁, hs₁p, hs₁⟩ := h₁
  obtain ⟨s₂, _, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem reachPos_trans_reach {c₁ c₂ c₃ : Cfg 54 2}
    (h₁ : ReachPos c₁ c₂) (h₂ : Reach c₂ c₃) : ReachPos c₁ c₃ := by
  obtain ⟨s₁, hs₁p, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem reach_trans_reachPos {c₁ c₂ c₃ : Cfg 54 2}
    (h₁ : Reach c₁ c₂) (h₂ : ReachPos c₂ c₃) : ReachPos c₁ c₃ := by
  obtain ⟨s₁, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂p, hs₂⟩ := h₂
  exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem reachPos_to_reach {c₁ c₂ : Cfg 54 2} (h : ReachPos c₁ c₂) : Reach c₁ c₂ := by
  obtain ⟨s, _, hs⟩ := h
  exact ⟨s, hs⟩

/-! ## Generic Scanning Lemmas -/

private theorem sweepR_1 {q : Fin 54}
    (h : giuga54.transition q 1 = some (1, .right, q))
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨q, Tape.mk' L (ones k R)⟩ ⟨q, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR h L _)) (ih (L.cons 1))

private theorem sweepL_1 {q : Fin 54}
    (h : giuga54.transition q 1 = some (1, .left, q))
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨q, mkL (ones k L) R⟩ ⟨q, mkL L (ones k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, ones_succ']
    exact reach_trans (reach_one (stepL h _ R)) (ih (R.cons 1))

private theorem sweepL_1to0 {q : Fin 54}
    (h : giuga54.transition q 1 = some (0, .left, q))
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨q, mkL (ones k L) R⟩ ⟨q, mkL L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mkL_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepL h _ R)) (ih (R.cons 0))

private theorem sweepR_0to1 {q : Fin 54}
    (h : giuga54.transition q 0 = some (1, .right, q))
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨q, Tape.mk' L (zeros k R)⟩ ⟨q, Tape.mk' (ones k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [zeros_succ, mk'_cons, ones_succ']
    exact reach_trans (reach_one (stepR h L _)) (ih (L.cons 1))

private theorem sweepR_1to0 {q : Fin 54}
    (h : giuga54.transition q 1 = some (0, .right, q))
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨q, Tape.mk' L (ones k R)⟩ ⟨q, Tape.mk' (zeros k L) R⟩ := by
  induction k generalizing L with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [ones_succ, mk'_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepR h L _)) (ih (L.cons 0))

private theorem sweepL_0 {q : Fin 54}
    (h : giuga54.transition q 0 = some (0, .left, q))
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    Reach ⟨q, mkL (zeros k L) R⟩ ⟨q, mkL L (zeros k R)⟩ := by
  induction k generalizing R with
  | zero => exact reach_refl _
  | succ k ih =>
    rw [zeros_succ, mkL_cons, zeros_succ_right]
    exact reach_trans (reach_one (stepL h _ R)) (ih (R.cons 0))

/-! ## Trial Checkpoints & 20-Step Blank-Tape Bootstrap -/

/-- Canonical trial checkpoint `(N = a + d, d)` (`2 ≤ d`):
tape `... 0 1^a 0 0 0 1^(d - 1) 0 ...` in state `0`, head immediately left of the three zeros. -/
private def trialCfg (a d : ℕ) : Cfg 54 2 :=
  ⟨0, mkL (ones a B0) (zeros 3 (ones (d - 1) B0))⟩

/-- Unique halting configuration for composite `N`: state `29` reading `0` on
`... 0 1^(N + 1) 0 [29:0] 0 ...`. -/
private def haltCfg (N : ℕ) : Cfg 54 2 :=
  ⟨29, ⟨0, (ones (N + 1) B0).cons 0, B0⟩⟩

private theorem step_haltCfg (N : ℕ) : step giuga54 (haltCfg N) = none := rfl

/-- Starting from state `0` on the blank tape, `giuga54` reaches `(N = 2, d = 2)` in 20 steps. -/
private theorem boot_20 : nSteps giuga54 20 init = some (trialCfg 0 2) := by
  have h : nSteps giuga54 20 init =
      some ⟨0, ⟨0, B0, ListBlank.mk [0, 0, 0, 1]⟩⟩ := rfl
  unfold trialCfg
  rw [ones_zero, mkL_B0]
  simpa [ones, zeros, B0, ListBlank.mk] using h

/-! ## Embedded 14-State Single-Zero-Safe Primality Kernel

States `K0..K13` of `goldbach_19` are mapped to:
`K0=16, K1=18, K2=14, K3=20, K4=11, K5=23, K6=24, K7=25, K8=26, K9=4, K10=17, K11=27, K12=19,
K13=22`, with prime exit `21` and composite sweep `28`.
-/

private def stage3Cfg (a b r : ℕ) (L R : ListBlank (Fin 2)) : Cfg 54 2 :=
  ⟨20, Tape.mk' (ones b ((ones a (L.cons 0)).cons 0)) (ones r (R.cons 0))⟩

private def kernelCfg (u v m q : ℕ) (L R : ListBlank (Fin 2)) : Cfg 54 2 :=
  ⟨19, ⟨0, ones u (L.cons 0), zeros v (ones m ((ones q (R.cons 0)).cons 0))⟩⟩

private def primeExitCfg (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 54 2 :=
  ⟨21, Tape.mk' ((ones p ((L.cons 0).cons 0)).cons 0) R⟩

private def compExitCfg (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 54 2 :=
  ⟨28, ⟨0, ones (p + 1) (L.cons 0), R⟩⟩

private def kernelEntryCfg (p : ℕ) (L R : ListBlank (Fin 2)) : Cfg 54 2 :=
  ⟨14, ⟨1, ((L.cons 0).cons 0).cons 1, ones (p - 2) (R.cons 0)⟩⟩

private theorem entry_to_stage3 (p' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelEntryCfg (p' + 2) L R) (stage3Cfg 0 2 p' L R) := by
  unfold kernelEntryCfg stage3Cfg
  rw [show p' + 2 - 2 = p' by omega]
  exact reachPos_one (stepR (q := 14) (q' := 20) (a := 1) (b := 1) rfl _ _)

private theorem stage3_prime_exit (p : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (stage3Cfg 0 p 0 L R) (primeExitCfg p L R) := by
  unfold stage3Cfg primeExitCfg
  rw [ones_zero, ones_zero, mk'_cons]
  exact reachPos_one (stepR (q := 20) (q' := 21) (a := 0) (b := 0) rfl _ _)

private theorem stage3_enter_kernel (a b r' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (stage3Cfg a (b + 2) (r' + 1) L R) (kernelCfg 0 (a + b + 1) 1 r' L R) := by
  let L0 := (ones a (L.cons 0)).cons 0
  let R0 := ones r' (R.cons 0)
  have h1 : step giuga54 (stage3Cfg a (b + 2) (r' + 1) L R) =
      some ⟨11, ⟨1, ones (b + 1) L0, R0.cons 0⟩⟩ := by
    unfold stage3Cfg
    rw [ones_succ r', mk'_cons]
    have hs := stepL (q := 20) (q' := 11) (a := 1) (b := 0) rfl (ones (b + 2) L0) R0
    rw [ones_succ (b + 1), mkL_cons] at hs
    exact hs
  have h2 : step giuga54 ⟨11, ⟨1, ones (b + 1) L0, R0.cons 0⟩⟩ =
      some ⟨22, mkL (ones (b + 1) L0) ((R0.cons 0).cons 1)⟩ :=
    stepL (q := 11) (q' := 22) (a := 1) (b := 1) rfl _ _
  have h3 := sweepL_1to0 (q := 22) rfl (b + 1) L0 ((R0.cons 0).cons 1)
  have h4 : step giuga54 ⟨22, mkL L0 (zeros (b + 1) ((R0.cons 0).cons 1))⟩ =
      some ⟨18, mkL (ones a (L.cons 0)) ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0)⟩ := by
    dsimp only [L0]; rw [mkL_cons]
    exact stepL (q := 22) (q' := 18) (a := 0) (b := 0) rfl _ _
  have h5 := sweepL_1to0 (q := 18) rfl a (L.cons 0) ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0)
  have hS : zeros a ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0) =
      (zeros (a + b + 1) ((R0.cons 0).cons 1)).cons 0 := by
    rw [← zeros_succ (b + 1), ← zeros_add, show a + (b + 2) = (a + b + 1) + 1 by omega, zeros_succ]
  have h6 : step giuga54
        ⟨18, mkL (L.cons 0) (zeros a ((zeros (b + 1) ((R0.cons 0).cons 1)).cons 0))⟩ =
      some (kernelCfg 0 (a + b + 1) 1 r' L R) := by
    rw [mkL_cons, hS]
    have hs := stepR (q := 18) (q' := 19) (a := 0) (b := 0) rfl L
      ((zeros (a + b + 1) ((R0.cons 0).cons 1)).cons 0)
    rw [mk'_cons] at hs
    exact hs
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans (reach_one h2) (reach_trans h3
      (reach_trans (reach_one h4) (reach_trans h5 (reach_one h6)))))

private theorem kernel_sweep_q_succ (u v m q' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u v (m + 1) (q' + 1) L R)
      ⟨23, mkL (ones v ((ones u (L.cons 0)).cons 0))
        (ones (m + 2) ((ones q' (R.cons 0)).cons 0))⟩ := by
  let Lu := (ones u (L.cons 0)).cons 0
  let Rq := (ones q' (R.cons 0)).cons 0
  let Rq1 := ((ones q' (R.cons 0)).cons 1).cons 0
  have h1 : step giuga54 (kernelCfg u v (m + 1) (q' + 1) L R) =
      some ⟨24, Tape.mk' Lu (zeros v ((ones m Rq1).cons 1))⟩ :=
    stepR (q := 19) (q' := 24) (a := 0) (b := 0) rfl _ _
  have h2 := sweepR_0to1 (q := 24) rfl v Lu ((ones m Rq1).cons 1)
  have h3 : step giuga54 ⟨24, Tape.mk' (ones v Lu) ((ones m Rq1).cons 1)⟩ =
      some ⟨25, Tape.mk' ((ones v Lu).cons 0) (ones m Rq1)⟩ := by
    rw [mk'_cons]
    exact stepR (q := 24) (q' := 25) (a := 1) (b := 0) rfl _ _
  have h4 := sweepR_1 (q := 25) rfl m ((ones v Lu).cons 0) Rq1
  have h5 : step giuga54 ⟨25, Tape.mk' (ones m ((ones v Lu).cons 0)) Rq1⟩ =
      some ⟨26, ⟨1, (ones m ((ones v Lu).cons 0)).cons 1, ones q' (R.cons 0)⟩⟩ := by
    dsimp only [Rq1]; rw [mk'_cons]
    have hs := stepR (q := 25) (q' := 26) (a := 0) (b := 1) rfl
      (ones m ((ones v Lu).cons 0)) ((ones q' (R.cons 0)).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h6 : step giuga54
        ⟨26, ⟨1, (ones m ((ones v Lu).cons 0)).cons 1, ones q' (R.cons 0)⟩⟩ =
      some ⟨27, mkL (ones (m + 1) ((ones v Lu).cons 0)) Rq⟩ :=
    stepL (q := 26) (q' := 27) (a := 1) (b := 0) rfl _ _
  have h7 := sweepL_1 (q := 27) rfl (m + 1) ((ones v Lu).cons 0) Rq
  have h8 : step giuga54 ⟨27, mkL ((ones v Lu).cons 0) (ones (m + 1) Rq)⟩ =
      some ⟨23, mkL (ones v Lu) (ones (m + 2) Rq)⟩ := by
    rw [mkL_cons]
    exact stepL (q := 27) (q' := 23) (a := 0) (b := 1) rfl _ _
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans h4
      (reach_trans (reach_one h5) (reach_trans (reach_one h6)
        (reach_trans h7 (reach_one h8)))))))

private theorem kernel_step_v_succ (u v' m q' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u (v' + 1) (m + 1) (q' + 1) L R)
      (kernelCfg (u + 1) v' (m + 2) q' L R) := by
  let Rtail := ones (m + 2) ((ones q' (R.cons 0)).cons 0)
  have h1 := kernel_sweep_q_succ u (v' + 1) m q' L R
  have h2 := sweepL_1to0 (q := 23) rfl (v' + 1) ((ones u (L.cons 0)).cons 0) Rtail
  have h3 : step giuga54 ⟨23, mkL ((ones u (L.cons 0)).cons 0) (zeros (v' + 1) Rtail)⟩ =
      some (kernelCfg (u + 1) v' (m + 2) q' L R) := by
    rw [mkL_cons]
    have hs := stepR (q := 23) (q' := 19) (a := 0) (b := 1) rfl
      (ones u (L.cons 0)) ((zeros v' Rtail).cons 0)
    rw [mk'_cons] at hs
    exact hs
  exact reachPos_trans_reach h1 (reach_trans h2 (reach_one h3))

private theorem kernel_step_v_zero (u m q' : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u 0 (m + 1) (q' + 1) L R)
      (kernelCfg 0 u (m + 2) q' L R) := by
  let Rtail := (ones q' (R.cons 0)).cons 0
  have h1 := kernel_sweep_q_succ u 0 m q' L R
  have h2 : step giuga54 ⟨23, mkL ((ones u (L.cons 0)).cons 0) (ones (m + 2) Rtail)⟩ =
      some ⟨19, ⟨1, ones (u + 1) (L.cons 0), ones (m + 1) Rtail⟩⟩ := by
    rw [mkL_cons]
    have hs := stepR (q := 23) (q' := 19) (a := 0) (b := 1) rfl
      (ones u (L.cons 0)) ((ones (m + 1) Rtail).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h3 : step giuga54 ⟨19, ⟨1, ones (u + 1) (L.cons 0), ones (m + 1) Rtail⟩⟩ =
      some ⟨18, mkL (ones (u + 1) (L.cons 0)) (ones (m + 2) Rtail)⟩ :=
    stepL (q := 19) (q' := 18) (a := 1) (b := 1) rfl _ _
  have h4 := sweepL_1to0 (q := 18) rfl (u + 1) (L.cons 0) (ones (m + 2) Rtail)
  have h5 : step giuga54 ⟨18, mkL (L.cons 0) (zeros (u + 1) (ones (m + 2) Rtail))⟩ =
      some (kernelCfg 0 u (m + 2) q' L R) := by
    rw [mkL_cons]
    have hs := stepR (q := 18) (q' := 19) (a := 0) (b := 0) rfl
      L ((zeros u (ones (m + 2) Rtail)).cons 0)
    rw [mk'_cons] at hs
    exact hs
  exact reachPos_trans_reach h1
    (reach_trans (reach_one h2) (reach_trans (reach_one h3) (reach_trans h4 (reach_one h5))))

private theorem kernel_sweep_q_zero (u v m : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u v (m + 1) 0 L R)
      ⟨17, mkL (ones v ((ones u (L.cons 0)).cons 0)) (ones (m + 2) (R.cons 0))⟩ := by
  let Lu := (ones u (L.cons 0)).cons 0
  let R00 := (R.cons 0).cons 0
  have h1 : step giuga54 (kernelCfg u v (m + 1) 0 L R) =
      some ⟨24, Tape.mk' Lu (zeros v ((ones m R00).cons 1))⟩ :=
    stepR (q := 19) (q' := 24) (a := 0) (b := 0) rfl _ _
  have h2 := sweepR_0to1 (q := 24) rfl v Lu ((ones m R00).cons 1)
  have h3 : step giuga54 ⟨24, Tape.mk' (ones v Lu) ((ones m R00).cons 1)⟩ =
      some ⟨25, Tape.mk' ((ones v Lu).cons 0) (ones m R00)⟩ := by
    rw [mk'_cons]
    exact stepR (q := 24) (q' := 25) (a := 1) (b := 0) rfl _ _
  have h4 := sweepR_1 (q := 25) rfl m ((ones v Lu).cons 0) R00
  have h5 : step giuga54 ⟨25, Tape.mk' (ones m ((ones v Lu).cons 0)) R00⟩ =
      some ⟨26, ⟨0, (ones m ((ones v Lu).cons 0)).cons 1, R⟩⟩ := by
    dsimp only [R00]; rw [mk'_cons]
    have hs := stepR (q := 25) (q' := 26) (a := 0) (b := 1) rfl
      (ones m ((ones v Lu).cons 0)) (R.cons 0)
    rw [mk'_cons] at hs
    exact hs
  have h6 : step giuga54 ⟨26, ⟨0, (ones m ((ones v Lu).cons 0)).cons 1, R⟩⟩ =
      some ⟨16, mkL (ones (m + 1) ((ones v Lu).cons 0)) (R.cons 0)⟩ :=
    stepL (q := 26) (q' := 16) (a := 0) (b := 0) rfl _ _
  have h7 := sweepL_1 (q := 16) rfl (m + 1) ((ones v Lu).cons 0) (R.cons 0)
  have h8 : step giuga54 ⟨16, mkL ((ones v Lu).cons 0) (ones (m + 1) (R.cons 0))⟩ =
      some ⟨17, mkL (ones v Lu) (ones (m + 2) (R.cons 0))⟩ := by
    rw [mkL_cons]
    exact stepL (q := 16) (q' := 17) (a := 0) (b := 1) rfl _ _
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans h4
      (reach_trans (reach_one h5) (reach_trans (reach_one h6)
        (reach_trans h7 (reach_one h8)))))))

private theorem kernel_finish_dvd (u m : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u 0 (m + 1) 0 L R) (compExitCfg (u + m + 2) L R) := by
  have h1 := kernel_sweep_q_zero u 0 m L R
  have h2 : step giuga54 ⟨17, mkL ((ones u (L.cons 0)).cons 0) (ones (m + 2) (R.cons 0))⟩ =
      some ⟨28, Tape.mk' (ones (u + 1) (L.cons 0)) (ones (m + 2) (R.cons 0))⟩ := by
    rw [mkL_cons]
    exact stepR (q := 17) (q' := 28) (a := 0) (b := 1) rfl _ _
  have h3 := sweepR_1 (q := 28) rfl (m + 2) (ones (u + 1) (L.cons 0)) (R.cons 0)
  have hEq : (⟨28, Tape.mk' (ones (m + 2) (ones (u + 1) (L.cons 0))) (R.cons 0)⟩ : Cfg 54 2) =
      compExitCfg (u + m + 2) L R := by
    unfold compExitCfg
    rw [mk'_cons, ← ones_add, show m + 2 + (u + 1) = u + m + 2 + 1 by omega]
  rw [hEq] at h3
  exact reachPos_trans_reach h1 (reach_trans (reach_one h2) h3)

private theorem kernel_finish_not_dvd (u v' m : ℕ) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelCfg u (v' + 1) (m + 1) 0 L R) (stage3Cfg u (v' + 3) m L R) := by
  let Lu := (ones u (L.cons 0)).cons 0
  have h1 := kernel_sweep_q_zero u (v' + 1) m L R
  have h2 : step giuga54 ⟨17, mkL (ones (v' + 1) Lu) (ones (m + 2) (R.cons 0))⟩ =
      some ⟨4, ⟨1, ones (v' + 1) Lu, (ones m (R.cons 0)).cons 1⟩⟩ := by
    rw [ones_succ v', mkL_cons]
    have hs := stepR (q := 17) (q' := 4) (a := 1) (b := 1) rfl
      (ones v' Lu) (((ones m (R.cons 0)).cons 1).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h3 : step giuga54 ⟨4, ⟨1, ones (v' + 1) Lu, (ones m (R.cons 0)).cons 1⟩⟩ =
      some ⟨14, ⟨1, ones (v' + 2) Lu, ones m (R.cons 0)⟩⟩ := by
    have hs := stepR (q := 4) (q' := 14) (a := 1) (b := 1) rfl
      (ones (v' + 1) Lu) ((ones m (R.cons 0)).cons 1)
    rw [mk'_cons] at hs
    exact hs
  have h4 : step giuga54 ⟨14, ⟨1, ones (v' + 2) Lu, ones m (R.cons 0)⟩⟩ =
      some (stage3Cfg u (v' + 3) m L R) :=
    stepR (q := 14) (q' := 20) (a := 1) (b := 1) rfl _ _
  exact reachPos_trans_reach h1
    (reach_trans (reach_one h2) (reach_trans (reach_one h3) (reach_one h4)))

private theorem not_dvd_of_rem {d k r : ℕ} (hr1 : 0 < r) (hr2 : r < d) :
    ¬ (d ∣ k * d + r) := by
  intro ⟨q, hq⟩
  rcases Nat.lt_or_ge k q with hlt | hge
  · have h1 : d * (k + 1) ≤ d * q := Nat.mul_le_mul_left d hlt
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d k] at h1
    omega
  · have h2 : d * q ≤ d * k := Nat.mul_le_mul_left d hge
    rw [Nat.mul_comm d k] at h2
    omega

private theorem kernel_loop (q : ℕ) :
    ∀ (u v m k d p : ℕ) (L R : ListBlank (Fin 2)),
      u + v + 1 = d →
      m + 1 = k * d + u + 1 →
      d + (m + 1) + q = p →
      (d ∣ p → ReachPos (kernelCfg u v (m + 1) q L R) (compExitCfg p L R)) ∧
      (¬ d ∣ p →
        ∃ a b : ℕ, a + b = d + 1 ∧ 2 ≤ b ∧ (d + 1 = p → a = 0) ∧
          ReachPos (kernelCfg u v (m + 1) q L R) (stage3Cfg a b (p - (d + 1)) L R)) := by
  induction q with
  | zero =>
    intro u v m k d p L R huv hmod hsum
    cases v with
    | zero =>
      have hp : p = u + m + 2 := by omega
      have hdvd : d ∣ p := by
        refine ⟨k + 2, ?_⟩
        rw [Nat.mul_add, Nat.mul_comm d k]
        omega
      constructor
      · intro _
        rw [hp]
        exact kernel_finish_dvd u m L R
      · intro hndvd
        exact absurd hdvd hndvd
    | succ v' =>
      have hndvd : ¬ d ∣ p := by
        have hpEq : p = (k + 1) * d + (u + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [hpEq]
        exact not_dvd_of_rem (by omega) (by omega)
      constructor
      · intro hdvd
        exact absurd hdvd hndvd
      · intro _
        refine ⟨u, v' + 3, by omega, by omega, fun hdp => by omega, ?_⟩
        rw [show p - (d + 1) = m by omega]
        exact kernel_finish_not_dvd u v' m L R
  | succ q' ih =>
    intro u v m k d p L R huv hmod hsum
    cases v with
    | zero =>
      have hstep := kernel_step_v_zero u m q' L R
      have hrec := ih 0 u (m + 1) (k + 1) d p L R (by omega)
        (by rw [Nat.add_mul, Nat.one_mul]; omega) (by omega)
      constructor
      · intro hdvd
        exact reachPos_trans hstep (hrec.1 hdvd)
      · intro hndvd
        obtain ⟨a, b, hab, hb, hzero, hreach⟩ := hrec.2 hndvd
        exact ⟨a, b, hab, hb, hzero, reachPos_trans hstep hreach⟩
    | succ v' =>
      have hstep := kernel_step_v_succ u v' m q' L R
      have hrec := ih (u + 1) v' (m + 1) k d p L R (by omega) (by omega) (by omega)
      constructor
      · intro hdvd
        exact reachPos_trans hstep (hrec.1 hdvd)
      · intro hndvd
        obtain ⟨a, b, hab, hb, hzero, hreach⟩ := hrec.2 hndvd
        exact ⟨a, b, hab, hb, hzero, reachPos_trans hstep hreach⟩

private theorem stage3_loop (r : ℕ) :
    ∀ (a b d p : ℕ) (L R : ListBlank (Fin 2)),
      a + b = d →
      2 ≤ b →
      d + r = p →
      (r = 0 → a = 0) →
      (NoFactorFrom (d - 2) p → ReachPos (stage3Cfg a b r L R) (primeExitCfg p L R)) ∧
      (¬ NoFactorFrom (d - 2) p → ReachPos (stage3Cfg a b r L R) (compExitCfg p L R)) := by
  induction r with
  | zero =>
    intro a b d p L R hab hb hsum hzero
    have ha : a = 0 := hzero rfl
    have hbp : b = p := by omega
    constructor
    · intro _
      rw [ha, hbp]
      exact stage3_prime_exit p L R
    · intro hnf
      exfalso
      exact hnf (fun x hx1 hx2 _ => by omega)
  | succ r' ih =>
    intro a b d p L R hab hb hsum _
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    have henter := stage3_enter_kernel a b' r' L R
    have hker := kernel_loop r' 0 (a + b' + 1) 0 0 d p L R (by omega) (by omega) (by omega)
    constructor
    · intro hnf
      have hnd : ¬ d ∣ p := hnf d (by omega) (by omega)
      obtain ⟨a1, b1, hab1, hb1, hzero1, hnext⟩ := hker.2 hnd
      rw [show p - (d + 1) = r' by omega] at hnext
      have hrec := ih a1 b1 (d + 1) p L R hab1 hb1 (by omega) (fun hr0 => hzero1 (by omega))
      have hnf' : NoFactorFrom (d + 1 - 2) p := fun x hx1 hx2 => hnf x (by omega) hx2
      exact reachPos_trans henter (reachPos_trans hnext (hrec.1 hnf'))
    · intro hnf
      by_cases hd : d ∣ p
      · exact reachPos_trans henter (hker.1 hd)
      · obtain ⟨a1, b1, hab1, hb1, hzero1, hnext⟩ := hker.2 hd
        rw [show p - (d + 1) = r' by omega] at hnext
        have hrec := ih a1 b1 (d + 1) p L R hab1 hb1 (by omega) (fun hr0 => hzero1 (by omega))
        have hnf' : ¬ NoFactorFrom (d + 1 - 2) p := by
          intro hall
          apply hnf
          intro x hx1 hx2
          rcases Nat.eq_or_lt_of_le (show d ≤ x by omega) with rfl | hgt
          · exact hd
          · exact hall x (by omega) hx2
        exact reachPos_trans henter (reachPos_trans hnext (hrec.2 hnf'))

private theorem kernel_prime {p : ℕ} (hp : IsPrime p) (L R : ListBlank (Fin 2)) :
    ReachPos (kernelEntryCfg p L R) (primeExitCfg p L R) := by
  obtain ⟨hp2, hnf⟩ := hp
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  have h1 := entry_to_stage3 p' L R
  have h2 := (stage3_loop p' 0 2 2 (p' + 2) L R rfl (by omega) (by omega) (fun _ => rfl)).1 hnf
  exact reachPos_trans h1 h2

private theorem kernel_composite {p : ℕ} (hp2 : 2 ≤ p) (hnp : ¬ IsPrime p)
    (L R : ListBlank (Fin 2)) :
    ReachPos (kernelEntryCfg p L R) (compExitCfg p L R) := by
  have hnf : ¬ NoFactorFrom 0 p := fun h => hnp ⟨hp2, h⟩
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  have h1 := entry_to_stage3 p' L R
  have h2 := (stage3_loop p' 0 2 2 (p' + 2) L R rfl (by omega) (by omega) (fun _ => rfl)).2 hnf
  exact reachPos_trans h1 h2

/-! ## Shared `INC_D` & `RESET_N` Subroutines -/

/-- From state `31` (`INCD_F2`) on `... 0 [1^a] 0 0 [1^d] 0 [1^q] 0 ...` (`a ≥ 1`, `d ≥ 1`),
with head on `1^d` (`u` ones left, `v` ones from head on, `u + v = d`), erases `Q` and
advances to `trialCfg (a - 1) (d + 1)`. -/
private theorem incd_from_f2 (a u v q : ℕ) (ha : 1 ≤ a) (huv : 1 ≤ u + v) :
    ReachPos
      ⟨31, Tape.mk' (ones u (((ones a B0).cons 0).cons 0))
        (ones v ((ones q B0).cons 0))⟩
      (trialCfg (a - 1) (u + v + 1)) := by
  let La := ((ones a B0).cons 0).cons 0
  have h1 := sweepR_1 (q := 31) rfl v (ones u La) ((ones q B0).cons 0)
  rw [← ones_add] at h1
  have h2 : step giuga54 ⟨31, Tape.mk' (ones (v + u) La) ((ones q B0).cons 0)⟩ =
      some ⟨30, Tape.mk' ((ones (v + u) La).cons 0) (ones q B0)⟩ := by
    rw [mk'_cons]
    exact stepR (q := 31) (q' := 30) (a := 0) (b := 0) rfl _ _
  have h3 := sweepR_1to0 (q := 30) rfl q ((ones (v + u) La).cons 0) B0
  have h4 : step giuga54 ⟨30, Tape.mk' (zeros q ((ones (v + u) La).cons 0)) B0⟩ =
      some ⟨32, mkL (zeros q ((ones (v + u) La).cons 0)) B0⟩ := by
    rw [mk'_B0]
    have hs := stepL (q := 30) (q' := 32) (a := 0) (b := 0) rfl
      (zeros q ((ones (v + u) La).cons 0)) B0
    rwa [B0_cons_zero] at hs
  have h5 := sweepL_0 (q := 32) rfl q ((ones (v + u) La).cons 0) B0
  rw [zeros_B0] at h5
  have h6 : step giuga54 ⟨32, mkL ((ones (v + u) La).cons 0) B0⟩ =
      some ⟨32, mkL (ones (v + u) La) B0⟩ := by
    rw [mkL_cons]
    have hs := stepL (q := 32) (q' := 32) (a := 0) (b := 0) rfl (ones (v + u) La) B0
    rwa [B0_cons_zero] at hs
  obtain ⟨d', hd'⟩ : ∃ d', v + u = d' + 1 := ⟨v + u - 1, by omega⟩
  have h7 : step giuga54 ⟨32, mkL (ones (d' + 1) La) B0⟩ =
      some ⟨33, mkL (ones d' La) (B0.cons 1)⟩ := by
    rw [ones_succ d', mkL_cons]
    exact stepL (q := 32) (q' := 33) (a := 1) (b := 1) rfl _ _
  have h8 := sweepL_1 (q := 33) rfl d' La (B0.cons 1)
  rw [← ones_succ' d' B0] at h8
  have h9 : step giuga54 ⟨33, mkL La (ones (d' + 1) B0)⟩ =
      some ⟨34, mkL ((ones a B0).cons 0) ((ones (d' + 1) B0).cons 0)⟩ := by
    dsimp only [La]; rw [mkL_cons]
    exact stepL (q := 33) (q' := 34) (a := 0) (b := 0) rfl _ _
  have h10 : step giuga54 ⟨34, mkL ((ones a B0).cons 0) ((ones (d' + 1) B0).cons 0)⟩ =
      some ⟨35, mkL (ones a B0) (((ones (d' + 1) B0).cons 0).cons 0)⟩ := by
    rw [mkL_cons]
    exact stepL (q := 34) (q' := 35) (a := 0) (b := 0) rfl _ _
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have h11 : step giuga54 ⟨35, mkL (ones (a' + 1) B0) (((ones (d' + 1) B0).cons 0).cons 0)⟩ =
      some (trialCfg a' (u + v + 1)) := by
    rw [ones_succ a', mkL_cons]
    have hs := stepL (q := 35) (q' := 0) (a := 1) (b := 0) rfl
      (ones a' B0) (((ones (d' + 1) B0).cons 0).cons 0)
    have hEq : u + v + 1 - 1 = d' + 1 := by omega
    unfold trialCfg
    rw [hEq]
    exact hs
  rw [hd'] at h1 h2 h3 h4 h5 h6
  rw [show a' + 1 - 1 = a' by omega]
  exact reach_trans_reachPos h1 (reachPos_trans_reach (reachPos_one h2)
    (reach_trans h3 (reach_trans (reach_one h4) (reach_trans h5
      (reach_trans (reach_one h6) (reach_trans (reach_one h7)
        (reach_trans h8 (reach_trans (reach_one h9)
          (reach_trans (reach_one h10) (reach_one h11))))))))))

/-- From state `31` (`INCD_F2`) on merged `... 0 0 [1^(N + 2)] 0 [1^q] 0 ...` (`N ≥ 2`),
with head inside `1^(N + 2)` (`u + v = N + 2`), erases `Q` and resets to `trialCfg (N - 1) 2`. -/
private theorem reset_from_f2 (N u v q : ℕ) (hN : 2 ≤ N) (huv : u + v = N + 2) :
    ReachPos
      ⟨31, Tape.mk' (ones u B0) (ones v ((ones q B0).cons 0))⟩
      (trialCfg (N - 1) 2) := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have h1 := sweepR_1 (q := 31) rfl v (ones u B0) ((ones q B0).cons 0)
  rw [← ones_add, show v + u = N' + 3 by omega] at h1
  have h2 : step giuga54 ⟨31, Tape.mk' (ones (N' + 3) B0) ((ones q B0).cons 0)⟩ =
      some ⟨30, Tape.mk' ((ones (N' + 3) B0).cons 0) (ones q B0)⟩ := by
    rw [mk'_cons]
    exact stepR (q := 31) (q' := 30) (a := 0) (b := 0) rfl _ _
  have h3 := sweepR_1to0 (q := 30) rfl q ((ones (N' + 3) B0).cons 0) B0
  have h4 : step giuga54 ⟨30, Tape.mk' (zeros q ((ones (N' + 3) B0).cons 0)) B0⟩ =
      some ⟨32, mkL (zeros q ((ones (N' + 3) B0).cons 0)) B0⟩ := by
    rw [mk'_B0]
    have hs := stepL (q := 30) (q' := 32) (a := 0) (b := 0) rfl
      (zeros q ((ones (N' + 3) B0).cons 0)) B0
    rwa [B0_cons_zero] at hs
  have h5 := sweepL_0 (q := 32) rfl q ((ones (N' + 3) B0).cons 0) B0
  rw [zeros_B0] at h5
  have h6 : step giuga54 ⟨32, mkL ((ones (N' + 3) B0).cons 0) B0⟩ =
      some ⟨32, mkL (ones (N' + 3) B0) B0⟩ := by
    rw [mkL_cons]
    have hs := stepL (q := 32) (q' := 32) (a := 0) (b := 0) rfl (ones (N' + 3) B0) B0
    rwa [B0_cons_zero] at hs
  have h7 : step giuga54 ⟨32, mkL (ones (N' + 3) B0) B0⟩ =
      some ⟨33, mkL (ones (N' + 2) B0) (B0.cons 1)⟩ := by
    rw [ones_succ (N' + 2), mkL_cons]
    exact stepL (q := 32) (q' := 33) (a := 1) (b := 1) rfl _ _
  have h8 := sweepL_1 (q := 33) rfl (N' + 2) B0 (B0.cons 1)
  rw [← ones_succ' (N' + 2) B0] at h8
  have h9 : step giuga54 ⟨33, mkL B0 (ones (N' + 3) B0)⟩ =
      some ⟨34, mkL B0 ((ones (N' + 3) B0).cons 0)⟩ := by
    rw [mkL_B0]
    exact stepL (q := 33) (q' := 34) (a := 0) (b := 0) rfl B0 (ones (N' + 3) B0)
  have h10 : step giuga54 ⟨34, mkL B0 ((ones (N' + 3) B0).cons 0)⟩ =
      some ⟨35, mkL B0 (((ones (N' + 3) B0).cons 0).cons 0)⟩ := by
    rw [mkL_B0]
    exact stepL (q := 34) (q' := 35) (a := 0) (b := 0) rfl B0 ((ones (N' + 3) B0).cons 0)
  have h11 : step giuga54 ⟨35, mkL B0 (((ones (N' + 3) B0).cons 0).cons 0)⟩ =
      some ⟨36, Tape.mk' B0 (((ones (N' + 3) B0).cons 0).cons 0)⟩ := by
    rw [mkL_B0]
    have hs := stepR (q := 35) (q' := 36) (a := 0) (b := 0) rfl B0
      (((ones (N' + 3) B0).cons 0).cons 0)
    rwa [B0_cons_zero] at hs
  have h12 : step giuga54 ⟨36, Tape.mk' B0 (((ones (N' + 3) B0).cons 0).cons 0)⟩ =
      some ⟨14, Tape.mk' B0 ((ones (N' + 3) B0).cons 0)⟩ := by
    rw [mk'_cons]
    have hs := stepR (q := 36) (q' := 14) (a := 0) (b := 0) rfl B0 ((ones (N' + 3) B0).cons 0)
    rwa [B0_cons_zero] at hs
  have h13 : step giuga54 ⟨14, Tape.mk' B0 ((ones (N' + 3) B0).cons 0)⟩ =
      some ⟨37, Tape.mk' B0 (ones (N' + 3) B0)⟩ := by
    rw [mk'_cons]
    have hs := stepR (q := 14) (q' := 37) (a := 0) (b := 0) rfl B0 (ones (N' + 3) B0)
    rwa [B0_cons_zero] at hs
  have h14 := sweepR_1 (q := 37) rfl (N' + 3) B0 B0
  have h15 : step giuga54 ⟨37, Tape.mk' (ones (N' + 3) B0) B0⟩ =
      some ⟨52, mkL (ones (N' + 3) B0) (B0.cons 1)⟩ := by
    rw [mk'_B0]
    exact stepL (q := 37) (q' := 52) (a := 0) (b := 1) rfl _ _
  have h16 : step giuga54 ⟨52, mkL (ones (N' + 3) B0) (B0.cons 1)⟩ =
      some ⟨50, mkL (ones (N' + 2) B0) ((B0.cons 1).cons 0)⟩ := by
    rw [ones_succ (N' + 2), mkL_cons]
    exact stepL (q := 52) (q' := 50) (a := 1) (b := 0) rfl _ _
  have h17 : step giuga54 ⟨50, mkL (ones (N' + 2) B0) ((B0.cons 1).cons 0)⟩ =
      some ⟨35, mkL (ones (N' + 1) B0) (((B0.cons 1).cons 0).cons 0)⟩ := by
    rw [ones_succ (N' + 1), mkL_cons]
    exact stepL (q := 50) (q' := 35) (a := 1) (b := 0) rfl _ _
  have h18 : step giuga54 ⟨35, mkL (ones (N' + 1) B0) (((B0.cons 1).cons 0).cons 0)⟩ =
      some (trialCfg N' 2) := by
    rw [ones_succ N', mkL_cons]
    exact stepL (q := 35) (q' := 0) (a := 1) (b := 0) rfl _ _
  rw [show N' + 1 - 1 = N' by omega]
  exact reach_trans_reachPos h1 (reachPos_trans_reach (reachPos_one h2)
    (reach_trans h3 (reach_trans (reach_one h4) (reach_trans h5
      (reach_trans (reach_one h6) (reach_trans (reach_one h7)
        (reach_trans h8 (reach_trans (reach_one h9)
          (reach_trans (reach_one h10) (reach_trans (reach_one h11)
            (reach_trans (reach_one h12) (reach_trans (reach_one h13)
              (reach_trans h14 (reach_trans (reach_one h15)
                (reach_trans (reach_one h16) (reach_trans (reach_one h17)
                  (reach_one h18)))))))))))))))))

/-- Composite proper divisor skip: from `compExitCfg d (ones a B0) (ones (q' + 1) B0)`
(`a ≥ 1`, `d ≥ 2`), erases `Q`, restores `0 0` before `D`, and advances to
`trialCfg (a - 1) (d + 1)`. -/
private theorem comp_skip (a d q' : ℕ) (ha : 1 ≤ a) (hd : 2 ≤ d) :
    ReachPos (compExitCfg d (ones a B0) (ones (q' + 1) B0)) (trialCfg (a - 1) (d + 1)) := by
  let La := (ones a B0).cons 0
  have h1 : step giuga54 (compExitCfg d (ones a B0) (ones (q' + 1) B0)) =
      some ⟨29, ⟨1, (ones (d + 1) La).cons 0, ones q' B0⟩⟩ := by
    unfold compExitCfg
    have hs := stepR (q := 28) (q' := 29) (a := 0) (b := 0) rfl
      (ones (d + 1) La) (ones (q' + 1) B0)
    rw [ones_succ q', mk'_cons] at hs
    exact hs
  have h2 : step giuga54 ⟨29, ⟨1, (ones (d + 1) La).cons 0, ones q' B0⟩⟩ =
      some ⟨30, Tape.mk' (((ones (d + 1) La).cons 0).cons 0) (ones q' B0)⟩ :=
    stepR (q := 29) (q' := 30) (a := 1) (b := 0) rfl _ _
  have h3 := sweepR_1to0 (q := 30) rfl q' (((ones (d + 1) La).cons 0).cons 0) B0
  have h4 : step giuga54 ⟨30, Tape.mk' (zeros q' (((ones (d + 1) La).cons 0).cons 0)) B0⟩ =
      some ⟨32, mkL (zeros q' (((ones (d + 1) La).cons 0).cons 0)) B0⟩ := by
    rw [mk'_B0]
    have hs := stepL (q := 30) (q' := 32) (a := 0) (b := 0) rfl
      (zeros q' (((ones (d + 1) La).cons 0).cons 0)) B0
    rwa [B0_cons_zero] at hs
  have h5 := sweepL_0 (q := 32) rfl q' (((ones (d + 1) La).cons 0).cons 0) B0
  rw [zeros_B0] at h5
  have h6 : step giuga54 ⟨32, mkL (((ones (d + 1) La).cons 0).cons 0) B0⟩ =
      some ⟨32, mkL ((ones (d + 1) La).cons 0) B0⟩ := by
    rw [mkL_cons]
    have hs := stepL (q := 32) (q' := 32) (a := 0) (b := 0) rfl ((ones (d + 1) La).cons 0) B0
    rwa [B0_cons_zero] at hs
  have h7 : step giuga54 ⟨32, mkL ((ones (d + 1) La).cons 0) B0⟩ =
      some ⟨32, mkL (ones (d + 1) La) B0⟩ := by
    rw [mkL_cons]
    have hs := stepL (q := 32) (q' := 32) (a := 0) (b := 0) rfl (ones (d + 1) La) B0
    rwa [B0_cons_zero] at hs
  have h8 : step giuga54 ⟨32, mkL (ones (d + 1) La) B0⟩ =
      some ⟨33, mkL (ones d La) (B0.cons 1)⟩ := by
    rw [ones_succ d, mkL_cons]
    exact stepL (q := 32) (q' := 33) (a := 1) (b := 1) rfl _ _
  have h9 := sweepL_1 (q := 33) rfl d La (B0.cons 1)
  rw [← ones_succ' d B0] at h9
  have h10 : step giuga54 ⟨33, mkL La (ones (d + 1) B0)⟩ =
      some ⟨34, mkL (ones a B0) ((ones (d + 1) B0).cons 0)⟩ := by
    dsimp only [La]; rw [mkL_cons]
    exact stepL (q := 33) (q' := 34) (a := 0) (b := 0) rfl _ _
  obtain ⟨a', ha'⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [ha'] at h10
  have h11 : step giuga54 ⟨34, mkL (ones (a' + 1) B0) ((ones (d + 1) B0).cons 0)⟩ =
      some ⟨35, ⟨0, (ones (a' + 1) B0), ones (d + 1) B0⟩⟩ := by
    rw [ones_succ a', mkL_cons]
    have hs := stepR (q := 34) (q' := 35) (a := 1) (b := 1) rfl
      (ones a' B0) ((ones (d + 1) B0).cons 0)
    rw [mk'_cons] at hs
    exact hs
  have h12 : step giuga54 ⟨35, ⟨0, ones (a' + 1) B0, ones (d + 1) B0⟩⟩ =
      some ⟨36, ⟨1, (ones (a' + 1) B0).cons 0, ones d B0⟩⟩ := by
    have hs := stepR (q := 35) (q' := 36) (a := 0) (b := 0) rfl
      (ones (a' + 1) B0) (ones (d + 1) B0)
    rw [ones_succ d, mk'_cons] at hs
    exact hs
  have h13 : step giuga54 ⟨36, ⟨1, (ones (a' + 1) B0).cons 0, ones d B0⟩⟩ =
      some ⟨34, ⟨0, ones (a' + 1) B0, (ones d B0).cons 0⟩⟩ := by
    have hs := stepL (q := 36) (q' := 34) (a := 1) (b := 0) rfl
      ((ones (a' + 1) B0).cons 0) (ones d B0)
    rw [mkL_cons] at hs
    exact hs
  have h14 : step giuga54 ⟨34, ⟨0, ones (a' + 1) B0, (ones d B0).cons 0⟩⟩ =
      some ⟨35, mkL (ones (a' + 1) B0) (((ones d B0).cons 0).cons 0)⟩ :=
    stepL (q := 34) (q' := 35) (a := 0) (b := 0) rfl _ _
  have h15 : step giuga54 ⟨35, mkL (ones (a' + 1) B0) (((ones d B0).cons 0).cons 0)⟩ =
      some (trialCfg a' (d + 1)) := by
    rw [ones_succ a', mkL_cons]
    have hs := stepL (q := 35) (q' := 0) (a := 1) (b := 0) rfl
      (ones a' B0) (((ones d B0).cons 0).cons 0)
    unfold trialCfg
    rw [show d + 1 - 1 = d by omega]
    exact hs
  rw [show a - 1 = a' by omega]
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans (reach_one h2) (reach_trans h3 (reach_trans (reach_one h4)
      (reach_trans h5 (reach_trans (reach_one h6) (reach_trans (reach_one h7)
        (reach_trans (reach_one h8) (reach_trans h9 (reach_trans (reach_one h10)
          (reach_trans (reach_one h11) (reach_trans (reach_one h12)
            (reach_trans (reach_one h13) (reach_trans (reach_one h14)
              (reach_one h15))))))))))))))

/-! ## Phase 1: `div_A` (`0`–`13`) — Division of `A` by `D` -/

/-- Inside `div_A`: state `1` (`DA_NEXT`) on the `u`-th cell of `1^a` (`u` done, `v` remaining),
with `D` having hole at position `x` (`x + y + 1 = d`) and `Q` having `q` ones. -/
private def divCfg (u v x y q : ℕ) : Cfg 54 2 :=
  ⟨1, Tape.mk' (ones u B0)
    (ones v (zeros 2 (ones x ((ones y ((ones q B0).cons 0)).cons 0))))⟩

private theorem div_step_no_wrap (u v x y' q : ℕ) :
    ReachPos (divCfg u (v + 1) x (y' + 1) q) (divCfg (u + 1) v (x + 1) y' q) := by
  let Rq := (ones q B0).cons 0
  let Rtail := zeros 2 (ones x ((ones (y' + 1) Rq).cons 0))
  have h1 : step giuga54 (divCfg u (v + 1) x (y' + 1) q) =
      some ⟨2, Tape.mk' ((ones u B0).cons 0) (ones v Rtail)⟩ := by
    unfold divCfg
    rw [ones_succ v, mk'_cons]
    exact stepR (q := 1) (q' := 2) (a := 1) (b := 0) rfl _ _
  have h2 := sweepR_1 (q := 2) rfl v ((ones u B0).cons 0) Rtail
  let Lv := ones v ((ones u B0).cons 0)
  have h3 : step giuga54 ⟨2, Tape.mk' Lv Rtail⟩ =
      some ⟨4, Tape.mk' (Lv.cons 0) ((ones x ((ones (y' + 1) Rq).cons 0)).cons 0)⟩ := by
    dsimp only [Rtail, zeros]; rw [mk'_cons]
    exact stepR (q := 2) (q' := 4) (a := 0) (b := 0) rfl _ _
  have h4 : step giuga54 ⟨4, Tape.mk' (Lv.cons 0) ((ones x ((ones (y' + 1) Rq).cons 0)).cons 0)⟩ =
      some ⟨5, Tape.mk' ((Lv.cons 0).cons 0) (ones x ((ones (y' + 1) Rq).cons 0))⟩ := by
    rw [mk'_cons]
    exact stepR (q := 4) (q' := 5) (a := 0) (b := 0) rfl _ _
  have h5 := sweepR_1 (q := 5) rfl x ((Lv.cons 0).cons 0) ((ones (y' + 1) Rq).cons 0)
  have h6 : step giuga54 ⟨5, Tape.mk' (ones x ((Lv.cons 0).cons 0)) ((ones (y' + 1) Rq).cons 0)⟩ =
      some ⟨6, ⟨1, ones (x + 1) ((Lv.cons 0).cons 0), ones y' Rq⟩⟩ := by
    rw [mk'_cons]
    have hs := stepR (q := 5) (q' := 6) (a := 0) (b := 1) rfl
      (ones x ((Lv.cons 0).cons 0)) (ones (y' + 1) Rq)
    rw [ones_succ y', mk'_cons] at hs
    exact hs
  have h7 : step giuga54 ⟨6, ⟨1, ones (x + 1) ((Lv.cons 0).cons 0), ones y' Rq⟩⟩ =
      some ⟨7, mkL (ones (x + 1) ((Lv.cons 0).cons 0)) ((ones y' Rq).cons 0)⟩ :=
    stepL (q := 6) (q' := 7) (a := 1) (b := 0) rfl _ _
  have h8 := sweepL_1 (q := 7) rfl (x + 1) ((Lv.cons 0).cons 0) ((ones y' Rq).cons 0)
  have h9 : step giuga54 ⟨7, mkL ((Lv.cons 0).cons 0) (ones (x + 1) ((ones y' Rq).cons 0))⟩ =
      some ⟨11, mkL (Lv.cons 0) ((ones (x + 1) ((ones y' Rq).cons 0)).cons 0)⟩ := by
    rw [mkL_cons]
    exact stepL (q := 7) (q' := 11) (a := 0) (b := 0) rfl _ _
  have h10 : step giuga54 ⟨11, mkL (Lv.cons 0) ((ones (x + 1) ((ones y' Rq).cons 0)).cons 0)⟩ =
      some ⟨12, mkL Lv (zeros 2 (ones (x + 1) ((ones y' Rq).cons 0)))⟩ := by
    rw [mkL_cons]
    exact stepL (q := 11) (q' := 12) (a := 0) (b := 0) rfl _ _
  have h11 := sweepL_1 (q := 12) rfl v ((ones u B0).cons 0)
    (zeros 2 (ones (x + 1) ((ones y' Rq).cons 0)))
  have h12 : step giuga54
        ⟨12, mkL ((ones u B0).cons 0) (ones v (zeros 2 (ones (x + 1) ((ones y' Rq).cons 0))))⟩ =
      some (divCfg (u + 1) v (x + 1) y' q) := by
    rw [mkL_cons]
    exact stepR (q := 12) (q' := 1) (a := 0) (b := 1) rfl _ _
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans (reach_one h4)
      (reach_trans h5 (reach_trans (reach_one h6) (reach_trans (reach_one h7)
        (reach_trans h8 (reach_trans (reach_one h9) (reach_trans (reach_one h10)
          (reach_trans h11 (reach_one h12)))))))))))

private theorem div_step_wrap (u v x q : ℕ) :
    ReachPos (divCfg u (v + 1) x 0 q) (divCfg (u + 1) v 0 x (q + 1)) := by
  let Rq := (ones q B0).cons 0
  let Rtail := zeros 2 (ones x (Rq.cons 0))
  have h1 : step giuga54 (divCfg u (v + 1) x 0 q) =
      some ⟨2, Tape.mk' ((ones u B0).cons 0) (ones v Rtail)⟩ := by
    unfold divCfg
    rw [ones_succ v, mk'_cons]
    exact stepR (q := 1) (q' := 2) (a := 1) (b := 0) rfl _ _
  have h2 := sweepR_1 (q := 2) rfl v ((ones u B0).cons 0) Rtail
  let Lv := ones v ((ones u B0).cons 0)
  have h3 : step giuga54 ⟨2, Tape.mk' Lv Rtail⟩ =
      some ⟨4, Tape.mk' (Lv.cons 0) ((ones x (Rq.cons 0)).cons 0)⟩ := by
    dsimp only [Rtail, zeros]; rw [mk'_cons]
    exact stepR (q := 2) (q' := 4) (a := 0) (b := 0) rfl _ _
  have h4 : step giuga54 ⟨4, Tape.mk' (Lv.cons 0) ((ones x (Rq.cons 0)).cons 0)⟩ =
      some ⟨5, Tape.mk' ((Lv.cons 0).cons 0) (ones x (Rq.cons 0))⟩ := by
    rw [mk'_cons]
    exact stepR (q := 4) (q' := 5) (a := 0) (b := 0) rfl _ _
  have h5 := sweepR_1 (q := 5) rfl x ((Lv.cons 0).cons 0) (Rq.cons 0)
  have h6 : step giuga54 ⟨5, Tape.mk' (ones x ((Lv.cons 0).cons 0)) (Rq.cons 0)⟩ =
      some ⟨6, ⟨0, ones (x + 1) ((Lv.cons 0).cons 0), ones q B0⟩⟩ := by
    rw [mk'_cons]
    have hs := stepR (q := 5) (q' := 6) (a := 0) (b := 1) rfl
      (ones x ((Lv.cons 0).cons 0)) Rq
    dsimp only [Rq] at hs
    rw [mk'_cons] at hs
    exact hs
  have h7 : step giuga54 ⟨6, ⟨0, ones (x + 1) ((Lv.cons 0).cons 0), ones q B0⟩⟩ =
      some ⟨8, Tape.mk' ((ones (x + 1) ((Lv.cons 0).cons 0)).cons 0) (ones q B0)⟩ :=
    stepR (q := 6) (q' := 8) (a := 0) (b := 0) rfl _ _
  have h8 := sweepR_1 (q := 8) rfl q ((ones (x + 1) ((Lv.cons 0).cons 0)).cons 0) B0
  have h9 : step giuga54
        ⟨8, Tape.mk' (ones q ((ones (x + 1) ((Lv.cons 0).cons 0)).cons 0)) B0⟩ =
      some ⟨9, mkL (ones q ((ones (x + 1) ((Lv.cons 0).cons 0)).cons 0)) (B0.cons 1)⟩ := by
    rw [mk'_B0]
    exact stepL (q := 8) (q' := 9) (a := 0) (b := 1) rfl _ _
  have h10 := sweepL_1 (q := 9) rfl q ((ones (x + 1) ((Lv.cons 0).cons 0)).cons 0) (B0.cons 1)
  rw [← ones_succ' q B0] at h10
  have h11 : step giuga54
        ⟨9, mkL ((ones (x + 1) ((Lv.cons 0).cons 0)).cons 0) (ones (q + 1) B0)⟩ =
      some ⟨10, mkL (ones (x + 1) ((Lv.cons 0).cons 0)) ((ones (q + 1) B0).cons 0)⟩ := by
    rw [mkL_cons]
    exact stepL (q := 9) (q' := 10) (a := 0) (b := 0) rfl _ _
  have h12 := sweepL_1 (q := 10) rfl (x + 1) ((Lv.cons 0).cons 0) ((ones (q + 1) B0).cons 0)
  have h13 : step giuga54
        ⟨10, mkL ((Lv.cons 0).cons 0) (ones (x + 1) ((ones (q + 1) B0).cons 0))⟩ =
      some ⟨6, ⟨1, (Lv.cons 0).cons 0, ones x ((ones (q + 1) B0).cons 0)⟩⟩ := by
    rw [mkL_cons]
    have hs := stepR (q := 10) (q' := 6) (a := 0) (b := 0) rfl
      (Lv.cons 0) (ones (x + 1) ((ones (q + 1) B0).cons 0))
    rw [ones_succ x, mk'_cons] at hs
    exact hs
  let Rq' := (ones (q + 1) B0).cons 0
  have h14 : step giuga54 ⟨6, ⟨1, (Lv.cons 0).cons 0, ones x Rq'⟩⟩ =
      some ⟨7, mkL ((Lv.cons 0).cons 0) ((ones x Rq').cons 0)⟩ :=
    stepL (q := 6) (q' := 7) (a := 1) (b := 0) rfl _ _
  have h15 : step giuga54 ⟨7, mkL ((Lv.cons 0).cons 0) ((ones x Rq').cons 0)⟩ =
      some ⟨11, mkL (Lv.cons 0) (((ones x Rq').cons 0).cons 0)⟩ := by
    rw [mkL_cons]
    exact stepL (q := 7) (q' := 11) (a := 0) (b := 0) rfl _ _
  have h16 : step giuga54 ⟨11, mkL (Lv.cons 0) (((ones x Rq').cons 0).cons 0)⟩ =
      some ⟨12, mkL Lv (zeros 2 ((ones x Rq').cons 0))⟩ := by
    rw [mkL_cons]
    exact stepL (q := 11) (q' := 12) (a := 0) (b := 0) rfl _ _
  have h17 := sweepL_1 (q := 12) rfl v ((ones u B0).cons 0) (zeros 2 ((ones x Rq').cons 0))
  have h18 : step giuga54
        ⟨12, mkL ((ones u B0).cons 0) (ones v (zeros 2 ((ones x Rq').cons 0)))⟩ =
      some (divCfg (u + 1) v 0 x (q + 1)) := by
    rw [mkL_cons]
    exact stepR (q := 12) (q' := 1) (a := 0) (b := 1) rfl _ _
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans (reach_one h4)
      (reach_trans h5 (reach_trans (reach_one h6) (reach_trans (reach_one h7)
        (reach_trans h8 (reach_trans (reach_one h9) (reach_trans h10
          (reach_trans (reach_one h11) (reach_trans h12 (reach_trans (reach_one h13)
            (reach_trans (reach_one h14) (reach_trans (reach_one h15)
              (reach_trans (reach_one h16) (reach_trans h17 (reach_one h18)))))))))))))))))

private theorem div_loop (v : ℕ) :
    ∀ (u x y q d : ℕ),
      x + y + 1 = d →
      u = q * d + x →
      ∃ x' y' q', x' + y' + 1 = d ∧ u + v = q' * d + x' ∧
        Reach (divCfg u v x y q) (divCfg (u + v) 0 x' y' q') := by
  induction v with
  | zero =>
    intro u x y q d hxy hu
    exact ⟨x, y, q, hxy, by omega, reach_refl _⟩
  | succ v ih =>
    intro u x y q d hxy hu
    cases y with
    | zero =>
      have hstep := div_step_wrap u v x q
      obtain ⟨x', y', q', hxy', hu', hreach⟩ :=
        ih (u + 1) 0 x (q + 1) d (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
      refine ⟨x', y', q', hxy', by omega, ?_⟩
      rw [show u + (v + 1) = u + 1 + v by omega]
      exact reach_trans (reachPos_to_reach hstep) hreach
    | succ y' =>
      have hstep := div_step_no_wrap u v x y' q
      obtain ⟨x', y'', q', hxy', hu', hreach⟩ :=
        ih (u + 1) (x + 1) y' q d (by omega) (by omega)
      refine ⟨x', y'', q', hxy', by omega, ?_⟩
      rw [show u + (v + 1) = u + 1 + v by omega]
      exact reach_trans (reachPos_to_reach hstep) hreach

/-- Entering `div_A` from `trialCfg a d` (`a ≥ 1`, `d ≥ 2`): reaches `divCfg a 0 x y q` with
`x + y + 1 = d` and `a = q * d + x`. -/
private theorem trial_to_div_end (a d : ℕ) (ha : 1 ≤ a) (hd : 2 ≤ d) :
    ∃ x y q, x + y + 1 = d ∧ a = q * d + x ∧
      ReachPos (trialCfg a d) (divCfg a 0 x y q) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  let Rd := zeros 3 (ones (d - 1) B0)
  have h1 : step giuga54 (trialCfg (a' + 1) d) =
      some ⟨0, mkL (ones a' B0) (Rd.cons 1)⟩ := by
    unfold trialCfg; rw [ones_succ a', mkL_cons]
    exact stepL (q := 0) (q' := 0) (a := 1) (b := 1) rfl _ _
  have h2 := sweepL_1 (q := 0) rfl a' B0 (Rd.cons 1)
  rw [← ones_succ' a' Rd] at h2
  have h3 : step giuga54 ⟨0, mkL B0 (ones (a' + 1) Rd)⟩ =
      some (divCfg 0 (a' + 1) 0 (d - 1) 0) := by
    rw [mkL_B0]
    have hs := stepR (q := 0) (q' := 1) (a := 0) (b := 0) rfl B0 (ones (a' + 1) Rd)
    rw [B0_cons_zero] at hs
    unfold divCfg
    simpa [Rd, zeros, ones, B0_cons_zero] using hs
  obtain ⟨x, y, q, hxy, haq, hloop⟩ := div_loop (a' + 1) 0 0 (d - 1) 0 d (by omega) (by omega)
  rw [Nat.zero_add] at haq hloop
  exact ⟨x, y, q, hxy, haq,
    reachPos_trans_reach (reachPos_one h1) (reach_trans h2 (reach_trans (reach_one h3) hloop))⟩

/-- End of `div_A` when `x = 0` (`d ∣ a`): enters `kernelEntryCfg d (ones a B0) (ones q B0)`. -/
private theorem div_end_dvd (a d q : ℕ) (hd : 2 ≤ d) :
    ReachPos (divCfg a 0 0 (d - 1) q) (kernelEntryCfg d (ones a B0) (ones q B0)) := by
  let Rq := (ones q B0).cons 0
  have h1 : step giuga54 (divCfg a 0 0 (d - 1) q) =
      some ⟨3, Tape.mk' ((ones a B0).cons 0) (((ones (d - 1) Rq).cons 0).cons 0)⟩ := by
    unfold divCfg; rw [ones_zero, ones_zero, zeros_succ, zeros_succ, zeros_zero, mk'_cons]
    exact stepR (q := 1) (q' := 3) (a := 0) (b := 0) rfl _ _
  have h2 : step giuga54 ⟨3, Tape.mk' ((ones a B0).cons 0) (((ones (d - 1) Rq).cons 0).cons 0)⟩ =
      some ⟨13, Tape.mk' (((ones a B0).cons 0).cons 0) ((ones (d - 1) Rq).cons 0)⟩ := by
    rw [mk'_cons]
    exact stepR (q := 3) (q' := 13) (a := 0) (b := 0) rfl _ _
  have h3 : step giuga54
        ⟨13, Tape.mk' (((ones a B0).cons 0).cons 0) ((ones (d - 1) Rq).cons 0)⟩ =
      some (kernelEntryCfg d (ones a B0) (ones q B0)) := by
    rw [mk'_cons]
    obtain ⟨d', hd'⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
    rw [hd', show d' + 2 - 1 = d' + 1 by omega]
    have hs := stepR (q := 13) (q' := 14) (a := 0) (b := 1) rfl
      (((ones a B0).cons 0).cons 0) (ones (d' + 1) Rq)
    rw [ones_succ d', mk'_cons] at hs
    unfold kernelEntryCfg
    rw [show d' + 2 - 2 = d' by omega]
    exact hs
  exact reachPos_trans_reach (reachPos_one h1) (reach_trans (reach_one h2) (reach_one h3))

/-- End of `div_A` when `x ≥ 1` (`¬ d ∣ a`): fills hole in `D`, erases `Q`, and advances to
`trialCfg (a - 1) (d + 1)`. -/
private theorem div_end_not_dvd' (a x' y q d : ℕ) (ha : 1 ≤ a) (hxy : x' + 1 + y + 1 = d) :
    ReachPos (divCfg a 0 (x' + 1) y q) (trialCfg (a - 1) (d + 1)) := by
  let Rq := (ones q B0).cons 0
  let La := ((ones a B0).cons 0).cons 0
  have h1 : step giuga54 (divCfg a 0 (x' + 1) y q) =
      some ⟨3, Tape.mk' ((ones a B0).cons 0) ((ones (x' + 1) ((ones y Rq).cons 0)).cons 0)⟩ := by
    unfold divCfg; rw [ones_zero, zeros_succ, zeros_succ, zeros_zero, mk'_cons]
    exact stepR (q := 1) (q' := 3) (a := 0) (b := 0) rfl _ _
  have h2 : step giuga54
        ⟨3, Tape.mk' ((ones a B0).cons 0) ((ones (x' + 1) ((ones y Rq).cons 0)).cons 0)⟩ =
      some ⟨13, ⟨1, La, ones x' ((ones y Rq).cons 0)⟩⟩ := by
    rw [mk'_cons]
    have hs := stepR (q := 3) (q' := 13) (a := 0) (b := 0) rfl
      ((ones a B0).cons 0) (ones (x' + 1) ((ones y Rq).cons 0))
    rw [ones_succ x', mk'_cons] at hs
    exact hs
  have h3 : step giuga54 ⟨13, ⟨1, La, ones x' ((ones y Rq).cons 0)⟩⟩ =
      some ⟨15, Tape.mk' (ones 1 La) (ones x' ((ones y Rq).cons 0))⟩ :=
    stepR (q := 13) (q' := 15) (a := 1) (b := 1) rfl _ _
  have h4 := sweepR_1 (q := 15) rfl x' (ones 1 La) ((ones y Rq).cons 0)
  rw [← ones_add] at h4
  have h5 : step giuga54 ⟨15, Tape.mk' (ones (x' + 1) La) ((ones y Rq).cons 0)⟩ =
      some ⟨31, Tape.mk' (ones (x' + 2) La) (ones y Rq)⟩ := by
    rw [mk'_cons]
    exact stepR (q := 15) (q' := 31) (a := 0) (b := 1) rfl _ _
  have h6 := incd_from_f2 a (x' + 2) y q ha (by omega)
  rw [show x' + 2 + y + 1 = d + 1 by omega] at h6
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans (reach_one h2) (reach_trans (reach_one h3)
      (reach_trans h4 (reach_trans (reach_one h5) (reachPos_to_reach h6)))))

/-! ## Phase 2: `mod_Q` (`21, 39..53`) — Testing `d ∣ q` and `(d - 1) ∣ q` -/

/-- Inside `mod_Q`: state `41` (`MQ_NEXT`) on the `u`-th cell of `1^q` (`u` done, `v` remaining),
with `D` of length `k = x + y + 1 ≥ 1` having hole at position `x`, flanked on the left by `L 0`. -/
private def mqCfg (L : ListBlank (Fin 2)) (x y u v : ℕ) : Cfg 54 2 :=
  ⟨41, Tape.mk' (ones u (((ones y ((ones x (L.cons 0)).cons 0)).cons 0))) (ones v B0)⟩

private theorem mq_enter (L : ListBlank (Fin 2)) (k q' : ℕ) (hk : 1 ≤ k) :
    ReachPos
      ⟨21, Tape.mk' ((ones k (L.cons 0)).cons 0) (ones (q' + 1) B0)⟩
      (mqCfg L (k - 1) 0 1 q') := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h1 : step giuga54 ⟨21, Tape.mk' ((ones (k' + 1) (L.cons 0)).cons 0) (ones (q' + 1) B0)⟩ =
      some ⟨39, ⟨0, ones (k' + 1) (L.cons 0), (ones q' B0).cons 0⟩⟩ := by
    rw [ones_succ q', mk'_cons]
    have hs := stepL (q := 21) (q' := 39) (a := 1) (b := 0) rfl
      ((ones (k' + 1) (L.cons 0)).cons 0) (ones q' B0)
    rw [mkL_cons] at hs
    exact hs
  have h2 : step giuga54 ⟨39, ⟨0, ones (k' + 1) (L.cons 0), (ones q' B0).cons 0⟩⟩ =
      some ⟨40, ⟨1, ones k' (L.cons 0), ((ones q' B0).cons 0).cons 0⟩⟩ := by
    have hs := stepL (q := 39) (q' := 40) (a := 0) (b := 0) rfl
      (ones (k' + 1) (L.cons 0)) ((ones q' B0).cons 0)
    rw [ones_succ k', mkL_cons] at hs
    exact hs
  have h3 : step giuga54 ⟨40, ⟨1, ones k' (L.cons 0), ((ones q' B0).cons 0).cons 0⟩⟩ =
      some ⟨45, ⟨0, (ones k' (L.cons 0)).cons 0, (ones q' B0).cons 0⟩⟩ := by
    have hs := stepR (q := 40) (q' := 45) (a := 1) (b := 0) rfl
      (ones k' (L.cons 0)) (((ones q' B0).cons 0).cons 0)
    rw [mk'_cons] at hs
    exact hs
  have h4 : step giuga54 ⟨45, ⟨0, (ones k' (L.cons 0)).cons 0, (ones q' B0).cons 0⟩⟩ =
      some ⟨46, ⟨0, ((ones k' (L.cons 0)).cons 0).cons 0, ones q' B0⟩⟩ := by
    have hs := stepR (q := 45) (q' := 46) (a := 0) (b := 0) rfl
      ((ones k' (L.cons 0)).cons 0) ((ones q' B0).cons 0)
    rw [mk'_cons] at hs
    exact hs
  have h5 : step giuga54 ⟨46, ⟨0, ((ones k' (L.cons 0)).cons 0).cons 0, ones q' B0⟩⟩ =
      some (mqCfg L k' 0 1 q') := by
    have hs := stepR (q := 46) (q' := 41) (a := 0) (b := 1) rfl
      (((ones k' (L.cons 0)).cons 0).cons 0) (ones q' B0)
    exact hs
  rw [show k' + 1 - 1 = k' by omega]
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans (reach_one h2) (reach_trans (reach_one h3)
      (reach_trans (reach_one h4) (reach_one h5))))

private theorem mq_step_no_wrap (L : ListBlank (Fin 2)) (x' y u v : ℕ) :
    ReachPos (mqCfg L (x' + 1) y u (v + 1)) (mqCfg L x' (y + 1) (u + 1) v) := by
  let Ld := (ones y ((ones (x' + 1) (L.cons 0)).cons 0)).cons 0
  have h1 : step giuga54 (mqCfg L (x' + 1) y u (v + 1)) =
      some ⟨42, mkL (ones u Ld) ((ones v B0).cons 0)⟩ := by
    unfold mqCfg; rw [ones_succ v, mk'_cons]
    exact stepL (q := 41) (q' := 42) (a := 1) (b := 0) rfl _ _
  have h2 := sweepL_1 (q := 42) rfl u Ld ((ones v B0).cons 0)
  have h3 : step giuga54 ⟨42, mkL Ld (ones u ((ones v B0).cons 0))⟩ =
      some ⟨44, mkL (ones y ((ones (x' + 1) (L.cons 0)).cons 0))
        ((ones u ((ones v B0).cons 0)).cons 0)⟩ := by
    dsimp only [Ld]; rw [mkL_cons]
    exact stepL (q := 42) (q' := 44) (a := 0) (b := 0) rfl _ _
  let Rq := (ones u ((ones v B0).cons 0)).cons 0
  have h4 := sweepL_1 (q := 44) rfl y ((ones (x' + 1) (L.cons 0)).cons 0) Rq
  have h5 : step giuga54 ⟨44, mkL ((ones (x' + 1) (L.cons 0)).cons 0) (ones y Rq)⟩ =
      some ⟨40, ⟨1, ones x' (L.cons 0), ones (y + 1) Rq⟩⟩ := by
    rw [mkL_cons]
    have hs := stepL (q := 44) (q' := 40) (a := 0) (b := 1) rfl
      (ones (x' + 1) (L.cons 0)) (ones y Rq)
    rw [ones_succ x', mkL_cons] at hs
    exact hs
  have h6 : step giuga54 ⟨40, ⟨1, ones x' (L.cons 0), ones (y + 1) Rq⟩⟩ =
      some ⟨45, Tape.mk' ((ones x' (L.cons 0)).cons 0) (ones (y + 1) Rq)⟩ :=
    stepR (q := 40) (q' := 45) (a := 1) (b := 0) rfl _ _
  have h7 := sweepR_1 (q := 45) rfl (y + 1) ((ones x' (L.cons 0)).cons 0) Rq
  have h8 : step giuga54 ⟨45, Tape.mk' (ones (y + 1) ((ones x' (L.cons 0)).cons 0)) Rq⟩ =
      some ⟨46, Tape.mk' ((ones (y + 1) ((ones x' (L.cons 0)).cons 0)).cons 0)
        (ones u ((ones v B0).cons 0))⟩ := by
    dsimp only [Rq]; rw [mk'_cons]
    exact stepR (q := 45) (q' := 46) (a := 0) (b := 0) rfl _ _
  have h9 := sweepR_1 (q := 46) rfl u ((ones (y + 1) ((ones x' (L.cons 0)).cons 0)).cons 0)
    ((ones v B0).cons 0)
  have h10 : step giuga54
        ⟨46, Tape.mk' (ones u ((ones (y + 1) ((ones x' (L.cons 0)).cons 0)).cons 0))
          ((ones v B0).cons 0)⟩ =
      some (mqCfg L x' (y + 1) (u + 1) v) := by
    rw [mk'_cons]
    exact stepR (q := 46) (q' := 41) (a := 0) (b := 1) rfl _ _
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans h4
      (reach_trans (reach_one h5) (reach_trans (reach_one h6)
        (reach_trans h7 (reach_trans (reach_one h8)
          (reach_trans h9 (reach_one h10)))))))))

private theorem mq_step_wrap (L : ListBlank (Fin 2)) (y u v : ℕ) :
    ReachPos (mqCfg L 0 y u (v + 1)) (mqCfg L y 0 (u + 1) v) := by
  let Ld := (ones y ((L.cons 0).cons 0)).cons 0
  have h1 : step giuga54 (mqCfg L 0 y u (v + 1)) =
      some ⟨42, mkL (ones u Ld) ((ones v B0).cons 0)⟩ := by
    unfold mqCfg; rw [ones_succ v, mk'_cons]
    exact stepL (q := 41) (q' := 42) (a := 1) (b := 0) rfl _ _
  have h2 := sweepL_1 (q := 42) rfl u Ld ((ones v B0).cons 0)
  have h3 : step giuga54 ⟨42, mkL Ld (ones u ((ones v B0).cons 0))⟩ =
      some ⟨44, mkL (ones y ((L.cons 0).cons 0)) ((ones u ((ones v B0).cons 0)).cons 0)⟩ := by
    dsimp only [Ld]; rw [mkL_cons]
    exact stepL (q := 42) (q' := 44) (a := 0) (b := 0) rfl _ _
  let Rq := (ones u ((ones v B0).cons 0)).cons 0
  have h4 := sweepL_1 (q := 44) rfl y ((L.cons 0).cons 0) Rq
  have h5 : step giuga54 ⟨44, mkL ((L.cons 0).cons 0) (ones y Rq)⟩ =
      some ⟨40, ⟨0, L, ones (y + 1) Rq⟩⟩ := by
    rw [mkL_cons]
    have hs := stepL (q := 44) (q' := 40) (a := 0) (b := 1) rfl (L.cons 0) (ones y Rq)
    rw [mkL_cons] at hs
    exact hs
  have h6 : step giuga54 ⟨40, ⟨0, L, ones (y + 1) Rq⟩⟩ =
      some ⟨39, Tape.mk' (L.cons 0) (ones (y + 1) Rq)⟩ :=
    stepR (q := 40) (q' := 39) (a := 0) (b := 0) rfl _ _
  have h7 := sweepR_1 (q := 39) rfl (y + 1) (L.cons 0) Rq
  have h8 : step giuga54 ⟨39, Tape.mk' (ones (y + 1) (L.cons 0)) Rq⟩ =
      some ⟨40, ⟨1, ones y (L.cons 0), Rq⟩⟩ := by
    dsimp only [Rq]; rw [mk'_cons]
    have hs := stepL (q := 39) (q' := 40) (a := 0) (b := 0) rfl
      (ones (y + 1) (L.cons 0)) (ones u ((ones v B0).cons 0))
    rw [ones_succ y, mkL_cons] at hs
    exact hs
  have h9 : step giuga54 ⟨40, ⟨1, ones y (L.cons 0), Rq⟩⟩ =
      some ⟨45, Tape.mk' ((ones y (L.cons 0)).cons 0) Rq⟩ :=
    stepR (q := 40) (q' := 45) (a := 1) (b := 0) rfl _ _
  have h10 : step giuga54 ⟨45, Tape.mk' ((ones y (L.cons 0)).cons 0) Rq⟩ =
      some ⟨46, Tape.mk' (((ones y (L.cons 0)).cons 0).cons 0) (ones u ((ones v B0).cons 0))⟩ := by
    dsimp only [Rq]; rw [mk'_cons]
    exact stepR (q := 45) (q' := 46) (a := 0) (b := 0) rfl _ _
  have h11 := sweepR_1 (q := 46) rfl u (((ones y (L.cons 0)).cons 0).cons 0) ((ones v B0).cons 0)
  have h12 : step giuga54
        ⟨46, Tape.mk' (ones u (((ones y (L.cons 0)).cons 0).cons 0)) ((ones v B0).cons 0)⟩ =
      some (mqCfg L y 0 (u + 1) v) := by
    rw [mk'_cons]
    exact stepR (q := 46) (q' := 41) (a := 0) (b := 1) rfl _ _
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans h4
      (reach_trans (reach_one h5) (reach_trans (reach_one h6)
        (reach_trans h7 (reach_trans (reach_one h8) (reach_trans (reach_one h9)
          (reach_trans (reach_one h10) (reach_trans h11 (reach_one h12)))))))))))

private theorem mq_loop (L : ListBlank (Fin 2)) (v : ℕ) :
    ∀ (x y u m k : ℕ),
      x + y + 1 = k →
      u + x = m * k →
      ∃ x' y' m', x' + y' + 1 = k ∧ u + v + x' = m' * k ∧
        Reach (mqCfg L x y u v) (mqCfg L x' y' (u + v) 0) := by
  induction v with
  | zero =>
    intro x y u m k hxy hmod
    exact ⟨x, y, m, hxy, by omega, reach_refl _⟩
  | succ v ih =>
    intro x y u m k hxy hmod
    cases x with
    | zero =>
      have hstep := mq_step_wrap L y u v
      obtain ⟨x', y', m', hxy', hmod', hreach⟩ :=
        ih y 0 (u + 1) (m + 1) k (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
      refine ⟨x', y', m', hxy', by omega, ?_⟩
      rw [show u + (v + 1) = u + 1 + v by omega]
      exact reach_trans (reachPos_to_reach hstep) hreach
    | succ x' =>
      have hstep := mq_step_no_wrap L x' y u v
      obtain ⟨x'', y'', m', hxy', hmod', hreach⟩ :=
        ih x' (y + 1) (u + 1) m k (by omega) (by omega)
      refine ⟨x'', y'', m', hxy', by omega, ?_⟩
      rw [show u + (v + 1) = u + 1 + v by omega]
      exact reach_trans (reachPos_to_reach hstep) hreach

/-- End of `mod_Q`: sweeps L over `Q` and `1^y`, fills the hole in `D` (restoring solid `1^k`),
and lands in state `48` (`MQ_CHK_POS`) on cell `x - 1`. -/
private theorem mq_end (L : ListBlank (Fin 2)) (x y q : ℕ) :
    ReachPos (mqCfg L x y q 0)
      ⟨48, mkL (ones x (L.cons 0)) (ones (y + 1) ((ones q B0).cons 0))⟩ := by
  let Ld := (ones y ((ones x (L.cons 0)).cons 0)).cons 0
  have h1 : step giuga54 (mqCfg L x y q 0) = some ⟨43, mkL (ones q Ld) B0⟩ := by
    unfold mqCfg; rw [ones_zero, mk'_B0]
    have hs := stepL (q := 41) (q' := 43) (a := 0) (b := 0) rfl (ones q Ld) B0
    rwa [B0_cons_zero] at hs
  have h2 := sweepL_1 (q := 43) rfl q Ld B0
  have h3 : step giuga54 ⟨43, mkL Ld (ones q B0)⟩ =
      some ⟨47, mkL (ones y ((ones x (L.cons 0)).cons 0)) ((ones q B0).cons 0)⟩ := by
    dsimp only [Ld]; rw [mkL_cons]
    exact stepL (q := 43) (q' := 47) (a := 0) (b := 0) rfl _ _
  have h4 := sweepL_1 (q := 47) rfl y ((ones x (L.cons 0)).cons 0) ((ones q B0).cons 0)
  have h5 : step giuga54
        ⟨47, mkL ((ones x (L.cons 0)).cons 0) (ones y ((ones q B0).cons 0))⟩ =
      some ⟨48, mkL (ones x (L.cons 0)) (ones (y + 1) ((ones q B0).cons 0))⟩ := by
    rw [mkL_cons]
    exact stepL (q := 47) (q' := 48) (a := 0) (b := 1) rfl _ _
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans h4 (reach_one h5))))

/-- Full `mod_Q` pass on `L 0 [1^k] 0 [21: 1^(q' + 1)] 0`:
- if `k ∣ (q' + 1)`, lands in state `48` reading `0` on `L 0 [1^k] 0 [1^(q' + 1)]`;
- if `¬ k ∣ (q' + 1)`, lands in state `48` reading `1` on `L 0 [1^x' 1 1^y'] 0 [1^(q' + 1)]`
  with `x' + 1 + y' = k`. -/
private theorem mq_pass (L : ListBlank (Fin 2)) (k q' : ℕ) (hk : 1 ≤ k) :
    (k ∣ q' + 1 →
      ReachPos ⟨21, Tape.mk' ((ones k (L.cons 0)).cons 0) (ones (q' + 1) B0)⟩
        ⟨48, ⟨0, L, ones k ((ones (q' + 1) B0).cons 0)⟩⟩) ∧
    (¬ k ∣ q' + 1 →
      ∃ x' y', x' + 1 + y' = k ∧
        ReachPos ⟨21, Tape.mk' ((ones k (L.cons 0)).cons 0) (ones (q' + 1) B0)⟩
          ⟨48, ⟨1, ones x' (L.cons 0), ones y' ((ones (q' + 1) B0).cons 0)⟩⟩) := by
  have henter := mq_enter L k q' hk
  obtain ⟨x, y, m, hxy, hmod, hloop⟩ :=
    mq_loop L q' (k - 1) 0 1 1 k (by omega) (by rw [Nat.one_mul]; omega)
  have hend := mq_end L x y (1 + q')
  rw [show 1 + q' = q' + 1 by omega] at hmod hloop hend
  have hfull := reachPos_trans (reachPos_trans_reach henter hloop) hend
  cases x with
  | zero =>
    have hdvd : k ∣ q' + 1 := ⟨m, by rw [Nat.mul_comm]; omega⟩
    have hy : y + 1 = k := by omega
    rw [ones_zero, mkL_cons, hy] at hfull
    exact ⟨fun _ => hfull, fun hnd => absurd hdvd hnd⟩
  | succ x' =>
    have hndvd : ¬ k ∣ q' + 1 := by
      intro ⟨c, hc⟩
      have h1 : (q' + 1) + (x' + 1) = m * k := hmod
      rw [hc] at h1
      have hlt : c < m := by
        rcases Nat.lt_or_ge c m with h | h
        · exact h
        · have := Nat.mul_le_mul_right k h; rw [Nat.mul_comm k c] at h1; omega
      have hle : (c + 1) * k ≤ m * k := Nat.mul_le_mul_right k hlt
      rw [Nat.add_mul, Nat.one_mul] at hle
      rw [Nat.mul_comm k c] at h1
      omega
    rw [ones_succ x', mkL_cons] at hfull
    exact ⟨fun hd => absurd hd hndvd, fun _ => ⟨x', y + 1, by omega, hfull⟩⟩

/-- Fail from state `48` (`MQ_CHK_POS`) reading `1` in Pass 1 (`0 0` left of `D`, `a ≥ 1`)
or Pass 2 (`0 0 0` left of `D`, `a ≥ 1`): merges `A` and `D` into `1^(N + 2)` and resets to
`trialCfg (N - 1) 2`. -/
private theorem mq_fail_reset_p1 (a x' y q N : ℕ) (ha : 1 ≤ a) (hN : 2 ≤ N)
    (hsum : a + (x' + 1 + y) = N) :
    ReachPos
      ⟨48, ⟨1, ones x' (((ones a B0).cons 0).cons 0), ones y ((ones q B0).cons 0)⟩⟩
      (trialCfg (N - 1) 2) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  let Rq := (ones q B0).cons 0
  have h1 : step giuga54 ⟨48, ⟨1, ones x' (((ones (a' + 1) B0).cons 0).cons 0), ones y Rq⟩⟩ =
      some ⟨49, mkL (ones x' (((ones (a' + 1) B0).cons 0).cons 0)) (ones (y + 1) Rq)⟩ :=
    stepL (q := 48) (q' := 49) (a := 1) (b := 1) rfl _ _
  have h2 := sweepL_1 (q := 49) rfl x' (((ones (a' + 1) B0).cons 0).cons 0) (ones (y + 1) Rq)
  rw [← ones_add] at h2
  have h3 : step giuga54
        ⟨49, mkL (((ones (a' + 1) B0).cons 0).cons 0) (ones (x' + (y + 1)) Rq)⟩ =
      some ⟨38, mkL ((ones (a' + 1) B0).cons 0) (ones (x' + (y + 1) + 1) Rq)⟩ := by
    rw [mkL_cons]
    exact stepL (q := 49) (q' := 38) (a := 0) (b := 1) rfl _ _
  have h4 : step giuga54 ⟨38, mkL ((ones (a' + 1) B0).cons 0) (ones (x' + (y + 1) + 1) Rq)⟩ =
      some ⟨38, mkL (ones (a' + 1) B0) (ones (x' + (y + 1) + 2) Rq)⟩ := by
    rw [mkL_cons]
    exact stepL (q := 38) (q' := 38) (a := 0) (b := 1) rfl _ _
  have h5 : step giuga54 ⟨38, mkL (ones (a' + 1) B0) (ones (x' + (y + 1) + 2) Rq)⟩ =
      some ⟨31, Tape.mk' (ones (a' + 1) B0) (ones (x' + (y + 1) + 2) Rq)⟩ := by
    rw [ones_succ a', mkL_cons]
    exact stepR (q := 38) (q' := 31) (a := 1) (b := 1) rfl _ _
  have h6 := reset_from_f2 N (a' + 1) (x' + (y + 1) + 2) q hN (by omega)
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3)
      (reach_trans (reach_one h4) (reach_trans (reach_one h5) (reachPos_to_reach h6)))))

private theorem mq_fail_reset_p2 (a x' y q N : ℕ) (ha : 1 ≤ a) (hN : 2 ≤ N)
    (hsum : a + (x' + 1 + y) + 1 = N) :
    ReachPos
      ⟨48, ⟨1, ones x' ((((ones a B0).cons 0).cons 0).cons 0), ones y ((ones q B0).cons 0)⟩⟩
      (trialCfg (N - 1) 2) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  let Rq := (ones q B0).cons 0
  let La := ((ones (a' + 1) B0).cons 0).cons 0
  have h1 : step giuga54 ⟨48, ⟨1, ones x' (La.cons 0), ones y Rq⟩⟩ =
      some ⟨49, mkL (ones x' (La.cons 0)) (ones (y + 1) Rq)⟩ :=
    stepL (q := 48) (q' := 49) (a := 1) (b := 1) rfl _ _
  have h2 := sweepL_1 (q := 49) rfl x' (La.cons 0) (ones (y + 1) Rq)
  rw [← ones_add] at h2
  have h3 : step giuga54 ⟨49, mkL (La.cons 0) (ones (x' + (y + 1)) Rq)⟩ =
      some ⟨38, mkL La (ones (x' + (y + 1) + 1) Rq)⟩ := by
    rw [mkL_cons]
    exact stepL (q := 49) (q' := 38) (a := 0) (b := 1) rfl _ _
  have h4 : step giuga54 ⟨38, mkL La (ones (x' + (y + 1) + 1) Rq)⟩ =
      some ⟨38, mkL ((ones (a' + 1) B0).cons 0) (ones (x' + (y + 1) + 2) Rq)⟩ := by
    dsimp only [La]; rw [mkL_cons]
    exact stepL (q := 38) (q' := 38) (a := 0) (b := 1) rfl _ _
  have h5 : step giuga54 ⟨38, mkL ((ones (a' + 1) B0).cons 0) (ones (x' + (y + 1) + 2) Rq)⟩ =
      some ⟨38, mkL (ones (a' + 1) B0) (ones (x' + (y + 1) + 3) Rq)⟩ := by
    rw [mkL_cons]
    exact stepL (q := 38) (q' := 38) (a := 0) (b := 1) rfl _ _
  have h6 : step giuga54 ⟨38, mkL (ones (a' + 1) B0) (ones (x' + (y + 1) + 3) Rq)⟩ =
      some ⟨31, Tape.mk' (ones (a' + 1) B0) (ones (x' + (y + 1) + 3) Rq)⟩ := by
    rw [ones_succ a', mkL_cons]
    exact stepR (q := 38) (q' := 31) (a := 1) (b := 1) rfl _ _
  have h7 := reset_from_f2 N (a' + 1) (x' + (y + 1) + 3) q hN (by omega)
  exact reachPos_trans_reach (reachPos_one h1)
    (reach_trans h2 (reach_trans (reach_one h3) (reach_trans (reach_one h4)
      (reach_trans (reach_one h5) (reach_trans (reach_one h6) (reachPos_to_reach h7))))))

/-- Combined Pass 1 (`d ∣ q`) and Pass 2 (`(d - 1) ∣ q`) from
`primeExitCfg d (ones a B0) (ones (q' + 1) B0)` with `a ≥ 1`, `d ≥ 2`, `N = a + d`. -/
private theorem prime_divisor_test (a d q' : ℕ) (ha : 1 ≤ a) (hd : 2 ≤ d) :
    (d ∣ q' + 1 ∧ d - 1 ∣ q' + 1 →
      ReachPos (primeExitCfg d (ones a B0) (ones (q' + 1) B0)) (trialCfg (a - 1) (d + 1))) ∧
    (¬ (d ∣ q' + 1 ∧ d - 1 ∣ q' + 1) →
      ReachPos (primeExitCfg d (ones a B0) (ones (q' + 1) B0)) (trialCfg (a + d - 1) 2)) := by
  let L1 := (ones a B0).cons 0
  let L2 := ((ones a B0).cons 0).cons 0
  let Rq := (ones (q' + 1) B0).cons 0
  have hp1 := mq_pass L1 d q' (by omega)
  have hp2 := mq_pass L2 (d - 1) q' (by omega)
  -- Transition from Pass 1 pass (state 48 reading 0 on L1) to Pass 2 entry (state 21 on L2)
  have hp1_to_p2 :
      ReachPos ⟨48, ⟨0, L1, ones d Rq⟩⟩
        ⟨21, Tape.mk' ((ones (d - 1) (L2.cons 0)).cons 0) (ones (q' + 1) B0)⟩ := by
    obtain ⟨a', ha'⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have h1 : step giuga54 ⟨48, ⟨0, L1, ones d Rq⟩⟩ =
        some ⟨50, ⟨0, ones a B0, (ones d Rq).cons 0⟩⟩ := by
      dsimp only [L1]
      have hs := stepL (q := 48) (q' := 50) (a := 0) (b := 0) rfl
        ((ones a B0).cons 0) (ones d Rq)
      rw [mkL_cons] at hs
      exact hs
    have h2 : step giuga54 ⟨50, ⟨0, ones a B0, (ones d Rq).cons 0⟩⟩ =
        some ⟨51, ⟨1, ones a' B0, ((ones d Rq).cons 0).cons 0⟩⟩ := by
      rw [ha']
      have hs := stepL (q := 50) (q' := 51) (a := 0) (b := 0) rfl
        (ones (a' + 1) B0) ((ones d Rq).cons 0)
      rw [ones_succ a', mkL_cons] at hs
      exact hs
    have h3 : step giuga54 ⟨51, ⟨1, ones a' B0, ((ones d Rq).cons 0).cons 0⟩⟩ =
        some ⟨0, ⟨0, ones a B0, (ones d Rq).cons 0⟩⟩ := by
      have hs := stepR (q := 51) (q' := 0) (a := 1) (b := 1) rfl
        (ones a' B0) (((ones d Rq).cons 0).cons 0)
      rw [mk'_cons, ← ones_succ a', ← ha'] at hs
      exact hs
    have h4 : step giuga54 ⟨0, ⟨0, ones a B0, (ones d Rq).cons 0⟩⟩ =
        some ⟨1, ⟨0, L1, ones d Rq⟩⟩ := by
      have hs := stepR (q := 0) (q' := 1) (a := 0) (b := 0) rfl
        (ones a B0) ((ones d Rq).cons 0)
      rw [mk'_cons] at hs
      exact hs
    have h5 : step giuga54 ⟨1, ⟨0, L1, ones d Rq⟩⟩ =
        some ⟨3, ⟨1, L2, ones d' Rq⟩⟩ := by
      rw [hd']
      have hs := stepR (q := 1) (q' := 3) (a := 0) (b := 0) rfl L1 (ones (d' + 1) Rq)
      rw [ones_succ d', mk'_cons] at hs
      exact hs
    have h6 : step giuga54 ⟨3, ⟨1, L2, ones d' Rq⟩⟩ =
        some ⟨53, Tape.mk' (L2.cons 0) (ones d' Rq)⟩ :=
      stepR (q := 3) (q' := 53) (a := 1) (b := 0) rfl _ _
    have h7 := sweepR_1 (q := 53) rfl d' (L2.cons 0) Rq
    have h8 : step giuga54 ⟨53, Tape.mk' (ones d' (L2.cons 0)) Rq⟩ =
        some ⟨21, Tape.mk' ((ones d' (L2.cons 0)).cons 0) (ones (q' + 1) B0)⟩ := by
      dsimp only [Rq]; rw [mk'_cons]
      exact stepR (q := 53) (q' := 21) (a := 0) (b := 0) rfl _ _
    rw [show d - 1 = d' by omega]
    exact reachPos_trans_reach (reachPos_one h1)
      (reach_trans (reach_one h2) (reach_trans (reach_one h3) (reach_trans (reach_one h4)
        (reach_trans (reach_one h5) (reach_trans (reach_one h6)
          (reach_trans h7 (reach_one h8)))))))
  -- Transition from Pass 2 pass (state 48 reading 0 on L2) to trialCfg (a - 1) (d + 1)
  have hp2_to_inc :
      ReachPos ⟨48, ⟨0, L2, ones (d - 1) Rq⟩⟩ (trialCfg (a - 1) (d + 1)) := by
    have h1 : step giuga54 ⟨48, ⟨0, L2, ones (d - 1) Rq⟩⟩ =
        some ⟨50, ⟨0, L1, (ones (d - 1) Rq).cons 0⟩⟩ := by
      dsimp only [L2, L1]
      have hs := stepL (q := 48) (q' := 50) (a := 0) (b := 0) rfl
        (((ones a B0).cons 0).cons 0) (ones (d - 1) Rq)
      rw [mkL_cons] at hs
      exact hs
    have h2 : step giuga54 ⟨50, ⟨0, L1, (ones (d - 1) Rq).cons 0⟩⟩ =
        some ⟨51, ⟨0, ones a B0, ((ones (d - 1) Rq).cons 0).cons 0⟩⟩ := by
      dsimp only [L1]
      have hs := stepL (q := 50) (q' := 51) (a := 0) (b := 0) rfl
        ((ones a B0).cons 0) ((ones (d - 1) Rq).cons 0)
      rw [mkL_cons] at hs
      exact hs
    have h3 : step giuga54 ⟨51, ⟨0, ones a B0, ((ones (d - 1) Rq).cons 0).cons 0⟩⟩ =
        some ⟨52, ⟨0, L1, (ones (d - 1) Rq).cons 0⟩⟩ := by
      have hs := stepR (q := 51) (q' := 52) (a := 0) (b := 0) rfl
        (ones a B0) (((ones (d - 1) Rq).cons 0).cons 0)
      rw [mk'_cons] at hs
      exact hs
    have h4 : step giuga54 ⟨52, ⟨0, L1, (ones (d - 1) Rq).cons 0⟩⟩ =
        some ⟨15, ⟨0, L2, ones (d - 1) Rq⟩⟩ := by
      have hs := stepR (q := 52) (q' := 15) (a := 0) (b := 0) rfl
        L1 ((ones (d - 1) Rq).cons 0)
      rw [mk'_cons] at hs
      exact hs
    have h5 : step giuga54 ⟨15, ⟨0, L2, ones (d - 1) Rq⟩⟩ =
        some ⟨31, Tape.mk' (ones 1 L2) (ones (d - 1) Rq)⟩ :=
      stepR (q := 15) (q' := 31) (a := 0) (b := 1) rfl _ _
    have h6 := incd_from_f2 a 1 (d - 1) (q' + 1) ha (by omega)
    rw [show 1 + (d - 1) + 1 = d + 1 by omega] at h6
    exact reachPos_trans_reach (reachPos_one h1)
      (reach_trans (reach_one h2) (reach_trans (reach_one h3)
        (reach_trans (reach_one h4) (reach_trans (reach_one h5) (reachPos_to_reach h6)))))
  constructor
  · rintro ⟨hd1, hd2⟩
    exact reachPos_trans (hp1.1 hd1)
      (reachPos_trans hp1_to_p2 (reachPos_trans (hp2.1 hd2) hp2_to_inc))
  · intro hnot
    by_cases hd1 : d ∣ q' + 1
    · have hd2 : ¬ d - 1 ∣ q' + 1 := fun h => hnot ⟨hd1, h⟩
      obtain ⟨x', y', hxy', hfail2⟩ := hp2.2 hd2
      have hrst := mq_fail_reset_p2 a x' y' (q' + 1) (a + d) ha (by omega) (by omega)
      exact reachPos_trans (hp1.1 hd1) (reachPos_trans hp1_to_p2 (reachPos_trans hfail2 hrst))
    · obtain ⟨x', y', hxy', hfail1⟩ := hp1.2 hd1
      have hrst := mq_fail_reset_p1 a x' y' (q' + 1) (a + d) ha (by omega) (by omega)
      exact reachPos_trans hfail1 hrst

/-! ## Endpoint (`a = 0`): Prime Reset vs. Composite Halt -/

/-- From `trialCfg 0 N` (`N ≥ 2`), enters `kernelEntryCfg N B0 B0`. -/
private theorem trial_zero_to_kernel (N : ℕ) (hN : 2 ≤ N) :
    ReachPos (trialCfg 0 N) (kernelEntryCfg N B0 B0) := by
  have h1 : step giuga54 (trialCfg 0 N) =
      some ⟨1, Tape.mk' B0 (zeros 3 (ones (N - 1) B0))⟩ := by
    unfold trialCfg; rw [ones_zero, mkL_B0]
    have hs := stepR (q := 0) (q' := 1) (a := 0) (b := 0) rfl B0 (zeros 3 (ones (N - 1) B0))
    rwa [B0_cons_zero] at hs
  have h2 := div_end_dvd 0 N 0 hN
  unfold divCfg at h2
  have hEq : (⟨1, Tape.mk' B0 (zeros 3 (ones (N - 1) B0))⟩ : Cfg 54 2) =
      divCfg 0 0 0 (N - 1) 0 := by
    unfold divCfg
    simp [ones, zeros, B0_cons_zero]
  rw [hEq] at h1
  exact reachPos_trans (reachPos_one h1) h2

/-- Prime endpoint: from `trialCfg 0 N` with `IsPrime N`, resets to `trialCfg (N - 1) 2`. -/
private theorem prime_endpoint (N : ℕ) (hp : IsPrime N) :
    ReachPos (trialCfg 0 N) (trialCfg (N - 1) 2) := by
  have hN : 2 ≤ N := hp.1
  have h1 := trial_zero_to_kernel N hN
  have h2 := kernel_prime hp B0 B0
  -- From primeExitCfg N B0 B0: state 21 reads 0 -> 1L38 -> 1L38 -> 1R31!
  have h3 : step giuga54 (primeExitCfg N B0 B0) =
      some ⟨38, ⟨0, ones N B0, B0.cons 1⟩⟩ := by
    unfold primeExitCfg
    rw [B0_cons_zero, B0_cons_zero, mk'_B0]
    have hs := stepL (q := 21) (q' := 38) (a := 0) (b := 1) rfl ((ones N B0).cons 0) B0
    rw [mkL_cons] at hs
    exact hs
  obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have h4 : step giuga54 ⟨38, ⟨0, ones N B0, B0.cons 1⟩⟩ =
      some ⟨38, ⟨1, ones N' B0, ones 2 B0⟩⟩ := by
    rw [hN']
    have hs := stepL (q := 38) (q' := 38) (a := 0) (b := 1) rfl (ones (N' + 1) B0) (B0.cons 1)
    rw [ones_succ N', mkL_cons] at hs
    exact hs
  have h5 : step giuga54 ⟨38, ⟨1, ones N' B0, ones 2 B0⟩⟩ =
      some ⟨31, Tape.mk' (ones (N' + 1) B0) (ones 2 B0)⟩ :=
    stepR (q := 38) (q' := 31) (a := 1) (b := 1) rfl _ _
  have h6 := reset_from_f2 N (N' + 1) 2 0 hN (by omega)
  simp only [ones_zero, B0_cons_zero] at h6
  exact reachPos_trans h1 (reachPos_trans h2
    (reachPos_trans_reach (reachPos_one h3)
      (reach_trans (reach_one h4) (reach_trans (reach_one h5) (reachPos_to_reach h6)))))

/-- Composite endpoint: from `trialCfg 0 N` with `2 ≤ N` and `¬ IsPrime N`, halts at `haltCfg N`. -/
private theorem comp_endpoint_halt (N : ℕ) (hN : 2 ≤ N) (hnp : ¬ IsPrime N) :
    ReachPos (trialCfg 0 N) (haltCfg N) := by
  have h1 := trial_zero_to_kernel N hN
  have h2 := kernel_composite hN hnp B0 B0
  have h3 : step giuga54 (compExitCfg N B0 B0) = some (haltCfg N) := by
    unfold compExitCfg haltCfg
    rw [B0_cons_zero]
    have hs := stepR (q := 28) (q' := 29) (a := 0) (b := 0) rfl (ones (N + 1) B0) B0
    rw [mk'_B0] at hs
    exact hs
  exact reachPos_trans h1 (reachPos_trans h2 (reachPos_one h3))

/-! ## Single-Trial & Single-Number Semantics -/

/-- A single trial `d` (`2 ≤ d < N`, `a = N - d ≥ 1`) either rejects `N` (when `d` is prime,
`d ∣ N`, and `¬ (d ∣ (N - d) / d ∧ (d - 1) ∣ (N - d) / d)`), or advances to `d + 1`. -/
private def TrialFails (N d : ℕ) : Prop :=
  d ∣ N ∧ IsPrime d ∧ ¬ (d ∣ (N - d) / d ∧ (d - 1) ∣ (N - d) / d)

private def decNoFactorFrom (p : ℕ) : ∀ r d, d + r = p → Decidable (NoFactorFrom (d - 2) p) := by
  intro r
  induction r with
  | zero =>
    intro d _
    exact isTrue fun x hx1 hx2 => by omega
  | succ r ih =>
    intro d h
    letI : Decidable (NoFactorFrom (d + 1 - 2) p) := ih (d + 1) (by omega)
    by_cases h2 : 2 ≤ d
    · by_cases hd : d ∣ p
      · exact isFalse fun hall => hall d (by omega) (by omega) hd
      · by_cases hrest : NoFactorFrom (d + 1 - 2) p
        · refine isTrue fun x hx1 hx2 => ?_
          rcases Nat.eq_or_lt_of_le (show d ≤ x by omega) with rfl | hgt
          · exact hd
          · exact hrest x (by omega) hx2
        · exact isFalse fun hall => hrest fun x hx1 hx2 => hall x (by omega) hx2
    · by_cases hrest : NoFactorFrom (d + 1 - 2) p
      · exact isTrue fun x hx1 hx2 => hrest x (by omega) hx2
      · exact isFalse fun hall => hrest fun x hx1 hx2 => hall x (by omega) hx2

private instance decIsPrime (p : ℕ) : Decidable (IsPrime p) := by
  unfold IsPrime
  by_cases h2 : 2 ≤ p
  · letI : Decidable (NoFactorFrom 0 p) := decNoFactorFrom p (p - 2) 2 (by omega)
    by_cases hnf : NoFactorFrom 0 p
    · exact isTrue ⟨h2, hnf⟩
    · exact isFalse fun h => hnf h.2
  · exact isFalse fun h => h2 h.1

private theorem trial_step (a d : ℕ) (ha : 1 ≤ a) (hd : 2 ≤ d) :
    (TrialFails (a + d) d → ReachPos (trialCfg a d) (trialCfg (a + d - 1) 2)) ∧
    (¬ TrialFails (a + d) d → ReachPos (trialCfg a d) (trialCfg (a - 1) (d + 1))) := by
  obtain ⟨x, y, q, hxy, haq, hdiv⟩ := trial_to_div_end a d ha hd
  have hdvd_iff : d ∣ a + d ↔ d ∣ a := Nat.dvd_add_self_right
  cases x with
  | zero =>
    have hda : d ∣ a := ⟨q, by rw [Nat.mul_comm]; omega⟩
    have hdN : d ∣ a + d := hdvd_iff.mpr hda
    have hq_eq : (a + d - d) / d = q := by
      rw [Nat.add_sub_cancel, haq, Nat.add_zero, Nat.mul_div_cancel _ (by omega : 0 < d)]
    have hq_pos : 1 ≤ q := by
      rcases q with _ | q'
      · omega
      · omega
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have hy : y = d - 1 := by omega
    rw [hy] at hdiv
    have hker_ent := div_end_dvd a d (q' + 1) hd
    rcases Decidable.em (IsPrime d) with hpd | hnpd
    · have hkp := kernel_prime hpd (ones a B0) (ones (q' + 1) B0)
      have htest := prime_divisor_test a d q' ha hd
      constructor
      · intro hfail
        have hnot : ¬ (d ∣ q' + 1 ∧ d - 1 ∣ q' + 1) := by
          rw [← hq_eq]; exact hfail.2.2
        exact reachPos_trans hdiv (reachPos_trans hker_ent (reachPos_trans hkp (htest.2 hnot)))
      · intro hnfail
        have hok : d ∣ q' + 1 ∧ d - 1 ∣ q' + 1 := Decidable.byContradiction fun hnot => by
          apply hnfail
          refine ⟨hdN, hpd, ?_⟩
          rwa [hq_eq]
        exact reachPos_trans hdiv (reachPos_trans hker_ent (reachPos_trans hkp (htest.1 hok)))
    · have hkc := kernel_composite hd hnpd (ones a B0) (ones (q' + 1) B0)
      have hskip := comp_skip a d q' ha hd
      constructor
      · intro hfail; exact absurd hfail.2.1 hnpd
      · intro _
        exact reachPos_trans hdiv (reachPos_trans hker_ent (reachPos_trans hkc hskip))
  | succ x' =>
    have hnda : ¬ d ∣ a := by
      rw [haq]
      exact not_dvd_of_rem (by omega) (by omega)
    have hndN : ¬ d ∣ a + d := fun h => hnda (hdvd_iff.mp h)
    have hnotd := div_end_not_dvd' a x' y q d ha hxy
    constructor
    · intro hfail; exact absurd hfail.1 hndN
    · intro _; exact reachPos_trans hdiv hnotd

private theorem giugaPrime_iff_isPrime (p : ℕ) : giugaPrime p ↔ IsPrime p := by
  unfold giugaPrime IsPrime NoFactorFrom
  constructor
  · rintro ⟨h2, h⟩; exact ⟨h2, fun d hd1 hd2 => h d (by omega) hd2⟩
  · rintro ⟨h2, h⟩; exact ⟨h2, fun d hd1 hd2 => h d (by omega) hd2⟩

/-- Constructive decidability of `TrialFails N d`. -/
private instance decTrialFails (N d : ℕ) : Decidable (TrialFails N d) := by
  unfold TrialFails
  infer_instance

/-- No trial divisor in `[d, N)` fails for `N`. -/
private def NoFailFrom (N d : ℕ) : Prop :=
  ∀ x, d ≤ x → x < N → ¬ TrialFails N x

private def decNoFailFrom (N : ℕ) : ∀ a d, a + d = N → Decidable (NoFailFrom N d) := by
  intro a
  induction a with
  | zero =>
    intro d h
    exact isTrue fun x hx1 hx2 => by omega
  | succ a ih =>
    intro d h
    letI : Decidable (NoFailFrom N (d + 1)) := ih (d + 1) (by omega)
    by_cases hf : TrialFails N d
    · exact isFalse fun hall => hall d le_rfl (by omega) hf
    · by_cases hrest : NoFailFrom N (d + 1)
      · refine isTrue fun x hx1 hx2 => ?_
        rcases Nat.eq_or_lt_of_le hx1 with rfl | hgt
        · exact hf
        · exact hrest x hgt hx2
      · exact isFalse fun hall => hrest fun x hx1 hx2 => hall x (by omega) hx2

/-- Constructive decidability of `IsGiugaWitness n`. -/
private instance decIsGiugaWitness (n : ℕ) : Decidable (IsGiugaWitness n) := by
  by_cases h2 : 2 ≤ n
  · letI : Decidable (NoFailFrom n 2) := decNoFailFrom n (n - 2) 2 (by omega)
    by_cases hnp : ¬ IsPrime n
    · by_cases hnf : NoFailFrom n 2
      · refine isTrue ⟨h2, fun h => hnp ((giugaPrime_iff_isPrime n).mp h),
          fun d hd1 hd2 hdvd hpd =>
            Decidable.byContradiction fun hnot =>
              hnf d hd1 hd2 ⟨hdvd, (giugaPrime_iff_isPrime d).mp hpd, hnot⟩⟩
      · refine isFalse fun hw => hnf fun x hx1 hx2 ⟨hdvd, hpx, hnot⟩ =>
          hnot (hw.2.2 x hx1 hx2 hdvd ((giugaPrime_iff_isPrime x).mpr hpx))
    · exact isFalse fun hw =>
        hw.2.1 ((giugaPrime_iff_isPrime n).mpr (Decidable.byContradiction hnp))
  · exact isFalse fun hw => h2 hw.1

/-- Running all trial divisors from `d` up to `N` (`a + d = N`, `2 ≤ d`):
- if `NoFailFrom N d` and `¬ IsPrime N`, halts at `haltCfg N`;
- otherwise, reaches `trialCfg (N - 1) 2` (the start of `N + 1`). -/
private theorem trials_loop (a : ℕ) :
    ∀ (d N : ℕ), 2 ≤ d → a + d = N →
      (NoFailFrom N d ∧ ¬ IsPrime N → ReachPos (trialCfg a d) (haltCfg N)) ∧
      (¬ (NoFailFrom N d ∧ ¬ IsPrime N) → ReachPos (trialCfg a d) (trialCfg (N - 1) 2)) := by
  induction a with
  | zero =>
    intro d N hd hsum
    have hdN : d = N := by omega
    subst hdN
    constructor
    · rintro ⟨_, hnp⟩
      exact comp_endpoint_halt d hd hnp
    · intro hnot
      have hp : IsPrime d := Decidable.byContradiction fun hnp =>
        hnot ⟨fun x hx1 hx2 => by omega, hnp⟩
      exact prime_endpoint d hp
  | succ a' ih =>
    intro d N hd hsum
    have hstep := trial_step (a' + 1) d (by omega) hd
    rw [hsum, show a' + 1 - 1 = a' by omega] at hstep
    have hrec := ih (d + 1) N (by omega) (by omega)
    constructor
    · rintro ⟨hnf, hnp⟩
      have hnd : ¬ TrialFails N d := hnf d le_rfl (by omega)
      have hnf' : NoFailFrom N (d + 1) := fun x hx1 hx2 => hnf x (by omega) hx2
      exact reachPos_trans (hstep.2 hnd) (hrec.1 ⟨hnf', hnp⟩)
    · intro hnot
      by_cases hf : TrialFails N d
      · exact hstep.1 hf
      · have hnot' : ¬ (NoFailFrom N (d + 1) ∧ ¬ IsPrime N) := by
          rintro ⟨hnf', hnp⟩
          apply hnot
          refine ⟨fun x hx1 hx2 => ?_, hnp⟩
          rcases Nat.eq_or_lt_of_le hx1 with rfl | hgt
          · exact hf
          · exact hnf' x hgt hx2
        exact reachPos_trans (hstep.2 hf) (hrec.2 hnot')

/-- Outcome for one candidate `N ≥ 2`: from `trialCfg (N - 2) 2`,
halts at `haltCfg N` if `IsGiugaWitness N`, else reaches `trialCfg (N - 1) 2` in ≥ 1 step. -/
private theorem run_number (N : ℕ) (hN : 2 ≤ N) :
    (IsGiugaWitness N → ReachPos (trialCfg (N - 2) 2) (haltCfg N)) ∧
    (¬ IsGiugaWitness N → ReachPos (trialCfg (N - 2) 2) (trialCfg (N - 1) 2)) := by
  have h := trials_loop (N - 2) 2 N le_rfl (by omega)
  have heq : IsGiugaWitness N ↔ NoFailFrom N 2 ∧ ¬ IsPrime N := by
    constructor
    · rintro ⟨_, hnp, hall⟩
      exact ⟨fun x hx1 hx2 ⟨hdvd, hpx, hnot⟩ =>
          hnot (hall x hx1 hx2 hdvd ((giugaPrime_iff_isPrime x).mpr hpx)),
        fun hp => hnp ((giugaPrime_iff_isPrime N).mpr hp)⟩
    · rintro ⟨hnf, hnp⟩
      exact ⟨hN, fun hp => hnp ((giugaPrime_iff_isPrime N).mp hp), fun d hd1 hd2 hdvd hpd =>
        Decidable.byContradiction fun hnot =>
          hnf d hd1 hd2 ⟨hdvd, (giugaPrime_iff_isPrime d).mp hpd, hnot⟩⟩
  exact ⟨fun hw => h.1 (heq.mp hw), fun hnw => h.2 (fun hc => hnw (heq.mpr hc))⟩

/-! ## Constructive Halting Equivalence (`[propext, Quot.sound]`, zero `Classical.choice`) -/

private def Clear (i : ℕ) : Prop := ∀ j < i, ¬ IsGiugaWitness (2 + j)

private theorem clear_or_witness (i : ℕ) :
    Clear i ∨ ∃ j < i, IsGiugaWitness (2 + j) := by
  induction i with
  | zero => exact Or.inl fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ i ih =>
    rcases ih with hc | ⟨j, hj, hw⟩
    · by_cases h : IsGiugaWitness (2 + i)
      · exact Or.inr ⟨i, Nat.lt_succ_self i, h⟩
      · refine Or.inl fun j hj => ?_
        rcases Nat.lt_or_ge j i with hji | hji
        · exact hc j hji
        · rw [show j = i by omega]; exact h
    · exact Or.inr ⟨j, by omega, hw⟩

private theorem reach_stage (i : ℕ) (hc : Clear i) :
    ∃ t, i ≤ t ∧ nSteps giuga54 t init = some (trialCfg i 2) := by
  induction i with
  | zero => exact ⟨20, by omega, boot_20⟩
  | succ i ih =>
    obtain ⟨t, hti, ht⟩ := ih fun j hj => hc j (by omega)
    have hrun := (run_number (2 + i) (by omega)).2 (hc i (Nat.lt_succ_self i))
    rw [show 2 + i - 2 = i by omega, show 2 + i - 1 = i + 1 by omega] at hrun
    obtain ⟨k, hk1, hk⟩ := hrun
    exact ⟨t + k, by omega, nSteps_bind_eq ht hk⟩

private theorem first_witness (i : ℕ) (h : IsGiugaWitness (2 + i)) :
    ∃ j, Clear j ∧ IsGiugaWitness (2 + j) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases clear_or_witness i with hc | ⟨j, hj, hw⟩
    · exact ⟨i, hc, h⟩
    · exact ih j hj hw

/-- **Constructive halting equivalence**: `giuga54` halts on the blank tape if and only if
some `n ≥ 2` satisfies Giuga's 1950 prime-divisor criterion (`IsGiugaWitness n`).
Uses only `propext` and `Quot.sound` (zero `Classical.choice`). -/
theorem halts_iff_exists_witness :
    ConjectureMachines.Halts giuga54 ↔ ∃ n : ℕ, IsGiugaWitness n := by
  unfold ConjectureMachines.Halts
  constructor
  · intro hdom
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨b, hb⟩ := hdom
    rw [mem_eval'] at hb
    obtain ⟨hreach, hnone⟩ := hb
    obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
    rcases clear_or_witness (k + 1) with hc | ⟨j, -, hw⟩
    · obtain ⟨t, hkt, ht⟩ := reach_stage (k + 1) hc
      rw [nSteps_eq_none_of_step_none t hk hnone (by omega)] at ht
      cases ht
    · exact ⟨2 + j, hw⟩
  · rintro ⟨n, hw⟩
    have hn2 : 2 ≤ n := hw.1
    obtain ⟨i, rfl⟩ : ∃ i, n = 2 + i := ⟨n - 2, by omega⟩
    obtain ⟨j, hc, hj⟩ := first_witness i hw
    obtain ⟨t, -, ht⟩ := reach_stage j hc
    have hhalt := (run_number (2 + j) (by omega)).1 hj
    rw [show 2 + j - 2 = j by omega] at hhalt
    obtain ⟨k, -, hk⟩ := hhalt
    rw [Part.dom_iff_mem]
    exact ⟨haltCfg (2 + j),
      mem_eval'.mpr ⟨nSteps_reaches (nSteps_bind_eq ht hk), step_haltCfg (2 + j)⟩⟩

/-! ## Giuga's 1950 Prime-Divisor Theorem & Mathlib Bridge -/

private theorem giugaPrime_iff_natPrime (p : ℕ) : giugaPrime p ↔ p.Prime := by
  rw [Nat.prime_def_lt]
  constructor
  · rintro ⟨hp2, hnf⟩
    refine ⟨hp2, fun m hm hmp => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.pos_of_dvd_of_pos hmp (by omega)) with rfl | hm2
    · rfl
    · exact absurd hmp (hnf m (by omega) hm)
  · rintro ⟨hp2, hdiv⟩
    refine ⟨hp2, fun d hd1 hd2 hdp => ?_⟩
    have := hdiv d hd2 hdp
    omega

private theorem sum_Ioo_pow_zmod {n p e : ℕ} [Fact p.Prime] (hpn : p ∣ n) (he : 0 < e) :
    ((∑ k ∈ Finset.Ioo 0 n, k ^ e : ℕ) : ZMod p) =
      ((n / p : ℕ) : ZMod p) * ∑ x : ZMod p, x ^ e := by
  have hp : p.Prime := Fact.out
  have hrange : ∀ m, ∑ k ∈ Finset.Ioo 0 m, k ^ e = ∑ k ∈ Finset.range m, k ^ e := by
    intro m
    rcases m with _ | m'
    · simp
    · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ m'),
        Nat.zero_pow he, zero_add]
      rfl
  rw [hrange]
  obtain ⟨m, rfl⟩ := hpn
  rw [Nat.mul_div_cancel_left m hp.pos]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Nat.cast_add, ih, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    congr 1
    rw [Nat.cast_sum]
    have hshift : ∀ x ∈ Finset.range p,
        (((p * m + x : ℕ) ^ e : ℕ) : ZMod p) = ((x : ℕ) : ZMod p) ^ e := by
      intro x _
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    rw [Finset.sum_congr rfl hshift, ← Fin.sum_univ_eq_sum_range]
    rcases p with _ | p'
    · exact absurd hp Nat.not_prime_zero
    · exact Finset.sum_congr rfl fun (x : ZMod (p' + 1)) _ =>
        congrArg (· ^ e) (ZMod.natCast_zmod_val x)

private theorem sum_zmod_pow {p e : ℕ} [Fact p.Prime] (he : 0 < e) :
    (∑ x : ZMod p, x ^ e) = if p - 1 ∣ e then (-1 : ZMod p) else 0 := by
  have h0 : (0 : ZMod p) ^ e = 0 := zero_pow (by omega : e ≠ 0)
  have herase : (∑ x : ZMod p, x ^ e) = ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ e := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), h0, sub_zero]
  have hsplit : (∑ x : ZMod p, x ^ e) = ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ e) := by
    rw [herase]
    let f : (ZMod p)ˣ ≃ {x : ZMod p // x ∈ Finset.univ.erase 0} :=
      Equiv.ofBijective
        (fun u => ⟨(u : ZMod p), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩⟩)
        ⟨fun a b hab => Units.ext (congrArg Subtype.val hab),
         fun ⟨x, hx⟩ => ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Subtype.ext rfl⟩⟩
    rw [← Finset.sum_coe_sort (Finset.univ.erase (0 : ZMod p))]
    exact (Fintype.sum_equiv f (fun u => (u : ZMod p) ^ e) (fun x => (x : ZMod p) ^ e)
      (fun _ => rfl)).symm
  rw [hsplit]
  have hu := FiniteField.sum_pow_units (K := ZMod p) e
  rw [ZMod.card p] at hu
  simpa using hu

/-- **Giuga's 1950 Prime-Divisor Criterion**: for every `n > 1`,
`n ∣ (1 + ∑ k ∈ Finset.Ioo 0 n, k ^ (n - 1))` holds if and only if for every prime `p ∣ n`,
`p ∣ (n / p - 1)` and `(p - 1) ∣ (n / p - 1)`. -/
theorem giuga_1950_iff {n : ℕ} (hn : 1 < n) :
    n ∣ (1 + ∑ k ∈ Finset.Ioo 0 n, k ^ (n - 1)) ↔
      ∀ p, p.Prime → p ∣ n → p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1) := by
  have he : 0 < n - 1 := by omega
  have hdvd_sub : ∀ {p : ℕ}, p.Prime → p ∣ n → ((p - 1 ∣ n - 1) ↔ (p - 1 ∣ n / p - 1)) := by
    intro p hp hpn
    have hq : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
    have hident : n - 1 = p * (n / p - 1) + (p - 1) := by
      have h1 : p * (n / p - 1) + p = n := by
        rw [Nat.mul_sub, Nat.mul_one, hmul]
        exact Nat.sub_add_cancel (Nat.le_of_dvd (by omega) hpn)
      have hp1 : 1 ≤ p := hp.pos
      omega
    rw [hident, Nat.dvd_add_self_right]
    have hcop : Nat.Coprime (p - 1) p := by
      have h := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (p - 1))
      rwa [Nat.sub_add_cancel hp.pos] at h
    exact hcop.dvd_mul_left
  constructor
  · intro hdiv p hp hpn
    have : Fact p.Prime := ⟨hp⟩
    have hpdiv : p ∣ (1 + ∑ k ∈ Finset.Ioo 0 n, k ^ (n - 1)) := dvd_trans hpn hdiv
    have hz : ((1 + ∑ k ∈ Finset.Ioo 0 n, k ^ (n - 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hpdiv
    rw [Nat.cast_add, Nat.cast_one, sum_Ioo_pow_zmod hpn he, sum_zmod_pow he] at hz
    have hpm1 : p - 1 ∣ n - 1 := by
      by_contra hnot
      simp [hnot] at hz
    simp only [hpm1, ↓reduceIte, mul_neg_one] at hz
    have hq1 : ((n / p : ℕ) : ZMod p) = 1 := by
      have := eq_of_sub_eq_zero (show (1 : ZMod p) - ((n / p : ℕ) : ZMod p) = 0 by
        rwa [sub_eq_add_neg])
      exact this.symm
    have hqpos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
    have hqsub : ((n / p - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hqpos, hq1, Nat.cast_one, sub_self]
    exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hqsub, (hdvd_sub hp hpn).mp hpm1⟩
  · intro hall
    have hsqf : Squarefree n := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      have hpn : p ∣ n := dvd_trans (dvd_mul_left p p) hpp
      have h1 : p ∣ n / p - 1 := (hall p hp hpn).1
      have h2 : p ∣ n / p := by
        obtain ⟨k, hk⟩ := hpp
        refine ⟨k, ?_⟩
        rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      have hqpos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
      have h3 : p ∣ 1 := (Nat.dvd_sub_iff_right hqpos h2).mp h1
      exact hp.not_dvd_one h3
    have hprime_div : ∀ p, p.Prime → p ∣ n → p ∣ (1 + ∑ k ∈ Finset.Ioo 0 n, k ^ (n - 1)) := by
      intro p hp hpn
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨h1, h2⟩ := hall p hp hpn
      have hpm1 : p - 1 ∣ n - 1 := (hdvd_sub hp hpn).mpr h2
      have hqpos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
      have hq1 : ((n / p : ℕ) : ZMod p) = 1 := by
        have hz : ((n / p - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
        rw [Nat.cast_sub hqpos, Nat.cast_one, sub_eq_zero] at hz
        exact hz
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
        sum_Ioo_pow_zmod hpn he, sum_zmod_pow he]
      simp [hpm1, hq1]
    have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsqf
    have hpdvd : (∏ p ∈ n.primeFactors, p) ∣ (1 + ∑ k ∈ Finset.Ioo 0 n, k ^ (n - 1)) := by
      have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
          (∀ p ∈ s, p ∣ (1 + ∑ k ∈ Finset.Ioo 0 n, k ^ (n - 1))) →
          (∏ p ∈ s, p) ∣ (1 + ∑ k ∈ Finset.Ioo 0 n, k ^ (n - 1)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intros; simp
        | @insert a s ha ih =>
          intro hpr hd
          rw [Finset.prod_insert ha]
          have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
            Nat.Coprime.prod_right fun p hp =>
              (Nat.coprime_primes (hpr a (Finset.mem_insert_self a s))
                (hpr p (Finset.mem_insert_of_mem hp))).mpr (fun h => ha (h ▸ hp))
          exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s))
            (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
              (fun p hp => hd p (Finset.mem_insert_of_mem hp)))
      exact haux n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
        (fun p hp => hprime_div p (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp))
    rwa [hprod] at hpdvd

private theorem witness_iff_counterexample (n : ℕ) :
    IsGiugaWitness n ↔
      1 < n ∧ ¬ n.Prime ∧ n ∣ (1 + ∑ k ∈ Finset.Ioo 0 n, k ^ (n - 1)) := by
  have hsub_div : ∀ {d : ℕ}, 0 < d → d ∣ n → (n - d) / d = n / d - 1 := by
    intro d hd hdn
    obtain ⟨q, rfl⟩ := hdn
    rw [Nat.mul_div_cancel_left q hd]
    rcases q with _ | q'
    · simp
    · rw [Nat.mul_succ, Nat.add_sub_cancel, Nat.mul_div_cancel_left q' hd, Nat.add_sub_cancel]
  constructor
  · rintro ⟨hn2, hnp, hall⟩
    have hn1 : 1 < n := by omega
    have hnp' : ¬ n.Prime := fun h => hnp ((giugaPrime_iff_natPrime n).mpr h)
    refine ⟨hn1, hnp', (giuga_1950_iff hn1).mpr fun p hp hpn => ?_⟩
    have hplt : p < n := by
      have hle : p ≤ n := Nat.le_of_dvd (by omega) hpn
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact absurd hp hnp'
      · exact hlt
    have h := hall p hp.two_le hplt hpn ((giugaPrime_iff_natPrime p).mpr hp)
    rwa [hsub_div hp.pos hpn] at h
  · rintro ⟨hn1, hnp', hdiv⟩
    have hcrit := (giuga_1950_iff hn1).mp hdiv
    refine ⟨by omega, fun h => hnp' ((giugaPrime_iff_natPrime n).mp h), fun d hd1 _ hdn hpd => ?_⟩
    have hdp : d.Prime := (giugaPrime_iff_natPrime d).mp hpd
    have h := hcrit d hdp hdn
    rwa [hsub_div hdp.pos hdn]

/-- `giuga54` halts on the blank tape if and only if there exists a composite integer `n > 1`
dividing `1 + ∑_{k=1}^{n-1} k^(n-1)`. -/
theorem halts_iff_exists_counterexample :
    ConjectureMachines.Halts giuga54 ↔
      ∃ n : ℕ, 1 < n ∧ ¬ n.Prime ∧
        n ∣ (1 + ∑ k ∈ @Finset.Ioo ℕ Nat.instPreorder Nat.instLocallyFiniteOrder 0 n,
          k ^ (n - 1)) := by
  rw [halts_iff_exists_witness]
  exact exists_congr witness_iff_counterexample

end ConjectureMachines.Giuga54
