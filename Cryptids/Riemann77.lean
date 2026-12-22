/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Riemann77.VM
public import Cryptids.Riemann78

/-!
# A 77-State Riemann Hypothesis Turing Machine (`Cryptids.Riemann77`)

Combines the verified 77-state `LeftShiftArithHW` VM and 3,649-step blank-tape boot
(`Cryptids.Riemann77.VM`) with the constructive verification of Shunia's `ShuniaCounterexample`
loop (`Cryptids.Riemann80.Program`). The machine has no bootloader state: it starts in a shared
decoder state and boots into the middle of a stage, which `Riemann80.Program.rmEval_dirty_to_stage9`
carries to the clean stage boundary `M = 9` (first tested `n = 11`). The cases `n = 7, 8, 9, 10`
are discharged here (`Δ_7 = Δ_8 = Δ_9 = Δ_10 = 0`), on top of the `n ≤ 6` cases already handled by
`Riemann80.Program.rmHalts_stage5_iff_exists_counterexample`.

1. `candidate_fewer_states : candidate.states < reference.states` (`77 < 78`, zero axioms `[]`).
2. `halts_candidate_iff_counterexample`: `Halts candidate ↔ ∃ M, ShuniaCounterexample (M + 2)`
   (constructive: `[propext, Quot.sound]`).
3. `candidate_equivalent : Halts candidate ↔ Halts reference` (against `Riemann78`, constructive:
   `[propext, Quot.sound]`).

`Cryptids.Semantics.Riemann77` then supplies the unconditional equivalence to
`¬ RiemannHypothesis`.
-/

@[expose] public section

namespace ConjectureMachines.Riemann77

open ConjectureMachines.Riemann120
  (shuniaProd offsetDigits shuniaDeficit quarterClock ShuniaCounterexample)

/-- `Δ_7 = Δ_8 = Δ_9 = Δ_10 = 0`: `A_7 - 1 = 1058399` and `A_8 - 1 = 8467199` have 8 offset
digits, `A_9 - 1 = 76204799` and `A_10 - 1 = 762047999` have 9. -/
private theorem shuniaDeficit_seven_to_ten :
    shuniaDeficit 7 = 0 ∧ shuniaDeficit 8 = 0 ∧ shuniaDeficit 9 = 0 ∧ shuniaDeficit 10 = 0 := by
  have h7 : offsetDigits 7 1058399 = 8 := by
    rw [offsetDigits]; simp only [show 2 ≤ 7 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 7 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 7 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 7 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 7 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 7 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 7 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 7 by decide, ↓reduceDIte]
    simp [offsetDigits]
  have h8 : offsetDigits 8 8467199 = 8 := by
    rw [offsetDigits]; simp only [show 2 ≤ 8 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 8 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 8 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 8 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 8 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 8 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 8 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 8 by decide, ↓reduceDIte]
    simp [offsetDigits]
  have h9 : offsetDigits 9 76204799 = 9 := by
    rw [offsetDigits]; simp only [show 2 ≤ 9 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 9 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 9 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 9 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 9 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 9 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 9 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 9 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 9 by decide, ↓reduceDIte]
    simp [offsetDigits]
  have h10 : offsetDigits 10 762047999 = 9 := by
    rw [offsetDigits]; simp only [show 2 ≤ 10 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 10 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 10 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 10 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 10 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 10 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 10 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 10 by decide, ↓reduceDIte]
    rw [offsetDigits]; simp only [show 2 ≤ 10 by decide, ↓reduceDIte]
    simp [offsetDigits]
  have hp7 : shuniaProd 7 - 1 = 1058399 := by decide
  have hp8 : shuniaProd 8 - 1 = 8467199 := by decide
  have hp9 : shuniaProd 9 - 1 = 76204799 := by decide
  have hp10 : shuniaProd 10 - 1 = 762047999 := by decide
  exact ⟨by simp only [shuniaDeficit, hp7, h7], by simp only [shuniaDeficit, hp8, h8],
    by simp only [shuniaDeficit, hp9, h9], by simp only [shuniaDeficit, hp10, h10]⟩

private theorem not_counterexample_of_deficit_zero {n : ℕ} (h : shuniaDeficit n = 0) :
    ¬ ShuniaCounterexample n := by
  unfold ShuniaCounterexample
  rw [h]
  have hpos : 0 < (quarterClock (n - 1) + 1) * 2 ^ quarterClock (n - 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
  omega

/-- Complete blank-tape execution detects precisely Shunia's counterexamples
(constructive: `[propext, Quot.sound]`). -/
theorem halts_candidate_iff_counterexample :
    Halts candidate ↔ ∃ M : Nat, ShuniaCounterexample (M + 2) := by
  refine halts_candidate_iff_rmHalts.trans ((Riemann80.Program.rmHalts_stage_iff 9).trans ?_)
  refine Iff.trans ?_ ((Riemann80.Program.rmHalts_stage_iff 5).symm.trans
    Riemann80.Program.rmHalts_stage5_iff_exists_counterexample)
  obtain ⟨h7, h8, h9, h10⟩ := shuniaDeficit_seven_to_ten
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + 4, ?_⟩
    show ShuniaCounterexample (5 + (k + 4) + 2)
    rw [show 5 + (k + 4) + 2 = 9 + k + 2 by omega]
    exact hk
  · rintro ⟨k, hk⟩
    match k, hk with
    | 0, hk => exact False.elim (not_counterexample_of_deficit_zero h7 hk)
    | 1, hk => exact False.elim (not_counterexample_of_deficit_zero h8 hk)
    | 2, hk => exact False.elim (not_counterexample_of_deficit_zero h9 hk)
    | 3, hk => exact False.elim (not_counterexample_of_deficit_zero h10 hk)
    | j + 4, hk =>
      refine ⟨j, ?_⟩
      show ShuniaCounterexample (9 + j + 2)
      rw [show 9 + j + 2 = 5 + (j + 4) + 2 by omega]
      exact hk

/-- The 77-state machine is equivalent to the 78-state reference machine
(constructive: `[propext, Quot.sound]`). -/
theorem candidate_equivalent : Halts candidate ↔ Halts reference :=
  halts_candidate_iff_counterexample.trans
    ConjectureMachines.Riemann78.halts_candidate_iff_counterexample.symm

/-- The new machine has 1 fewer state than the 78-state reference (`77 < 78`, `[]`). -/
theorem candidate_fewer_states : candidate.states < reference.states := by
  decide +kernel

end ConjectureMachines.Riemann77
