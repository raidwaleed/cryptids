/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Core12
public import Cryptids.Propositions

/-!
# LehmerTotient48 (`lehmer_totient_48`)

The 48-state, 2-symbol blank-tape Turing machine `lehmer_totient_48` halts on the all-blank tape
if and only if **Lehmer's totient problem** (D. H. Lehmer, *On Euler's totient function*,
Bull. Amer. Math. Soc. 38, 1932; Problem B37 in Richard K. Guy's *Unsolved Problems in Number
Theory*) has a counterexample — i.e., if and only if there exists a composite integer `n > 1`
such that `Nat.totient n ∣ n - 1`.

## Machine Overview

- **48 states (`0`–`47`), 2 symbols (`0`, `1`)**, loaded in `Cryptids.Machines` from
  `artifacts/lehmer_totient_48/machine.txt`, with unique halting transition `(47, 0) = ---`.
- **16-Step Zero-State Blank-Tape Self-Boot (`boot_16`)**: starting in state `0` (`BOOT`) on the
  all-blank tape, the machine writes `1 0 0 0 1 0 1` and enters state `1` (`B`) on the third cell,
  which is the exact initial configuration `stageCfg 3` of stage `n = 3` (`n = 2` is prime).
- **Trial-Division Coprimality Loop (`states 1..32`)**: for each `n ≥ 3`, loops over
  `k = 2, ..., n - 1` (`m = n - k`) and trial divisors `d = 2, ..., k` (`a = k - d`) on the 4-block
  tape `1^phi 0 1^a 0 [0 1^(d - 1)] 0 1^m`.
  - **Walk-Left (`states 1..7`)** tests `d ∣ a` (`d ∣ k`); if `d ∤ k`, advances `d → d + 1`.
  - **Walk-Right (`states 13..24`)** tests `d ∣ m` (`d ∣ n`) whenever `d ∣ k`. If `d ∣ m`, `k`
    shares a factor `d ≥ 2` with `n` and is skipped; if `d ∤ m` and `a = 0` (`d = k`), `gcd k n = 1`
    and `phi` is incremented before advancing `k → k + 1`.
- **Subtraction & Lehmer Divisibility Test (`states 33..47`)**: after `k = n - 1`, we have
  `phi = totientRec n`. Right-to-left subtraction produces `1^phi 0 1^r` (`r = (n - 1) - phi`).
  - If `r = 0` (`phi = n - 1`, prime), `PR_FIX → N1_L → W0..W2` enters `stageCfg (n + 1)`.
  - If `r > 0` (`phi < n - 1`, composite), Walk-Right tests `phi ∣ r` (`↔ phi ∣ n - 1`), halting at
    `(47, 0)` iff `phi ∣ r` and otherwise restoring `1^(n - 1)` and entering `stageCfg (n + 1)`.

## Main Results

- `halts_iff_exists_totientRec`: constructive (`["propext", "Quot.sound"]`, zero `Classical.choice`)
  equivalence `ConjectureMachines.Halts lehmerTotient48 ↔ ∃ n, 1 < n ∧ totientRec n < n - 1 ∧`
  `totientRec n ∣ n - 1`.
- `halts_iff_exists_counterexample`: Mathlib bridge
  `ConjectureMachines.Halts lehmerTotient48 ↔ ∃ n, 1 < n ∧ ¬ n.Prime ∧ Nat.totient n ∣ n - 1`.
- See `Cryptids.Semantics.LehmerTotient48` for the `Challenge`-matching statements including
  `halts_lehmerTotient48_iff_not_lehmerTotient`.
-/

@[expose] public section

namespace ConjectureMachines.LehmerTotient48

open Turing (Dir)
open StateTransition
open Core12 (B0 B0_cons_zero mkL mkL_cons mk'_cons mk'_B0 mkL_B0
  nSteps nSteps_zero nSteps_succ nSteps_reaches nSteps_add nSteps_bind_eq nSteps_cons
  step_one reaches_imp_nSteps nSteps_eq_none_of_step_none
  rep rep_zero rep_succ rep_succ' rep_add sweepR sweepL Run Run1)

/-- The 48-state, 2-symbol blank-tape Turing machine `lehmer_totient_48`. -/
abbrev lehmerTotient48 : Machine 48 2 := Machines.lehmerTotient48

/-! ## Constructive Totient Recursion Helpers -/

theorem totientAux_zero (n : ℕ) : totientAux n 0 = 0 := rfl

theorem totientAux_succ (n m : ℕ) :
    totientAux n (m + 1) = totientAux n m + if Nat.gcd m n = 1 then 1 else 0 := rfl

theorem totientAux_two (n : ℕ) (hn : 2 ≤ n) : totientAux n 2 = 1 := by
  have h0 : Nat.gcd 0 n ≠ 1 := by
    rw [Nat.gcd_zero_left]
    omega
  have h1 : Nat.gcd 1 n = 1 := Nat.gcd_one_left n
  rw [totientAux_succ, totientAux_succ, totientAux_zero, ite_eq_right h0, ite_eq_left h1]

theorem totientAux_le_pred (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) : totientAux n m ≤ m - 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · have h0 : Nat.gcd 0 n ≠ 1 := by rw [Nat.gcd_zero_left]; omega
      rw [totientAux_succ, totientAux_zero, ite_eq_right h0]
    · have hih := ih (by omega)
      rw [totientAux_succ]
      by_cases hg : Nat.gcd (m + 1) n = 1
      · rw [ite_eq_left hg]; omega
      · rw [ite_eq_right hg]; omega

theorem totientAux_pos (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) : 1 ≤ totientAux n m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · omega
    · rcases m with _ | m
      · rw [totientAux_two n hn]
      · have hih := ih (by omega)
        rw [totientAux_succ]
        exact Nat.le_trans hih (Nat.le_add_right _ _)

theorem totientRec_pos (n : ℕ) (hn : 2 ≤ n) : 1 ≤ totientRec n :=
  totientAux_pos n n hn hn

theorem totientRec_le_pred (n : ℕ) (hn : 2 ≤ n) : totientRec n ≤ n - 1 :=
  totientAux_le_pred n n hn (by omega)

theorem gcd_eq_one_iff_no_common_div {k m : ℕ} (hk : 2 ≤ k) :
    Nat.gcd k m = 1 ↔ ∀ d, 2 ≤ d → d ≤ k → ¬ (d ∣ k ∧ d ∣ m) := by
  constructor
  · intro hg d hd2 _ ⟨hdk, hdm⟩
    have hd1 : d ∣ 1 := hg ▸ Nat.dvd_gcd hdk hdm
    have hle : d ≤ 1 := Nat.le_of_dvd (by omega) hd1
    omega
  · intro hno
    have hpos : 0 < Nat.gcd k m := Nat.gcd_pos_of_pos_left m (by omega)
    have hle : Nat.gcd k m ≤ k := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left k m)
    by_cases h1 : Nat.gcd k m = 1
    · exact h1
    · exfalso
      exact hno (Nat.gcd k m) (by omega) hle ⟨Nat.gcd_dvd_left k m, Nat.gcd_dvd_right k m⟩

theorem gcd_sub_eq {k n : ℕ} (hk : k ≤ n) : Nat.gcd k (n - k) = Nat.gcd k n := by
  have h : n = (n - k) + k := by omega
  conv_rhs => rw [h]
  rw [Nat.gcd_add_self_right]

/-! ## Tape Helpers & Single-Step Lemmas -/

private abbrev M : Machine 48 2 := lehmerTotient48

private abbrev ones (k : ℕ) (L : ListBlank (Fin 2)) : ListBlank (Fin 2) := rep 1 k L

private theorem ones_zero (L : ListBlank (Fin 2)) : ones 0 L = L := rfl
private theorem ones_succ (k : ℕ) (L : ListBlank (Fin 2)) :
    ones (k + 1) L = (ones k L).cons 1 := rfl
private theorem ones_succ' (k : ℕ) (L : ListBlank (Fin 2)) : ones (k + 1) L = ones k (L.cons 1) :=
  rep_succ' 1 k L
private theorem ones_add (j k : ℕ) (L : ListBlank (Fin 2)) : ones (j + k) L = ones j (ones k L) :=
  rep_add 1 j k L

private theorem stepR {q q' : Fin 48} {a b : Fin 2}
    (h : M.transition q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step M ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

private theorem stepL {q q' : Fin 48} {a b : Fin 2}
    (h : M.transition q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step M ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

private theorem s0_0 (L R) : step M ⟨0, ⟨0, L, R⟩⟩ = some ⟨43, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s0_1 (L R) : step M ⟨0, ⟨1, L, R⟩⟩ = some ⟨13, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s1_0 (L R) : step M ⟨1, ⟨0, L, R⟩⟩ = some ⟨8, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s1_1 (L R) : step M ⟨1, ⟨1, L, R⟩⟩ = some ⟨2, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s2_0 (L R) : step M ⟨2, ⟨0, L, R⟩⟩ = some ⟨3, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s2_1 (L R) : step M ⟨2, ⟨1, L, R⟩⟩ = some ⟨2, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s3_0 (L R) : step M ⟨3, ⟨0, L, R⟩⟩ = some ⟨4, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s3_1 (L R) : step M ⟨3, ⟨1, L, R⟩⟩ = some ⟨3, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s4_0 (L R) : step M ⟨4, ⟨0, L, R⟩⟩ = some ⟨5, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s4_1 (L R) : step M ⟨4, ⟨1, L, R⟩⟩ = some ⟨6, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s5_0 (L R) : step M ⟨5, ⟨0, L, R⟩⟩ = some ⟨4, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s5_1 (L R) : step M ⟨5, ⟨1, L, R⟩⟩ = some ⟨5, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s6_0 (L R) : step M ⟨6, ⟨0, L, R⟩⟩ = some ⟨7, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s6_1 (L R) : step M ⟨6, ⟨1, L, R⟩⟩ = some ⟨6, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s7_0 (L R) : step M ⟨7, ⟨0, L, R⟩⟩ = some ⟨1, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s7_1 (L R) : step M ⟨7, ⟨1, L, R⟩⟩ = some ⟨7, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s8_0 (L R) : step M ⟨8, ⟨0, L, R⟩⟩ = some ⟨13, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s8_1 (L R) : step M ⟨8, ⟨1, L, R⟩⟩ = some ⟨9, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s9_0 (L R) : step M ⟨9, ⟨0, L, R⟩⟩ = some ⟨10, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s9_1 (L R) : step M ⟨9, ⟨1, L, R⟩⟩ = some ⟨9, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s10_0 (L R) : step M ⟨10, ⟨0, L, R⟩⟩ = some ⟨11, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s10_1 (L R) : step M ⟨10, ⟨1, L, R⟩⟩ = some ⟨10, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s11_0 (L R) : step M ⟨11, ⟨0, L, R⟩⟩ = some ⟨25, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s11_1 (L R) : step M ⟨11, ⟨1, L, R⟩⟩ = some ⟨12, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s12_0 (L R) : step M ⟨12, ⟨0, L, R⟩⟩ = some ⟨1, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s12_1 (L R) : step M ⟨12, ⟨1, L, R⟩⟩ = some ⟨12, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s13_0 (L R) : step M ⟨13, ⟨0, L, R⟩⟩ = some ⟨14, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s13_1 (L R) : step M ⟨13, ⟨1, L, R⟩⟩ = some ⟨13, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s14_0 (L R) : step M ⟨14, ⟨0, L, R⟩⟩ = some ⟨21, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s14_1 (L R) : step M ⟨14, ⟨1, L, R⟩⟩ = some ⟨15, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s15_0 (L R) : step M ⟨15, ⟨0, L, R⟩⟩ = some ⟨16, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s15_1 (L R) : step M ⟨15, ⟨1, L, R⟩⟩ = some ⟨15, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s16_0 (L R) : step M ⟨16, ⟨0, L, R⟩⟩ = some ⟨17, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s16_1 (L R) : step M ⟨16, ⟨1, L, R⟩⟩ = some ⟨16, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s17_0 (L R) : step M ⟨17, ⟨0, L, R⟩⟩ = some ⟨18, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s17_1 (L R) : step M ⟨17, ⟨1, L, R⟩⟩ = some ⟨19, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s18_0 (L R) : step M ⟨18, ⟨0, L, R⟩⟩ = some ⟨17, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s18_1 (L R) : step M ⟨18, ⟨1, L, R⟩⟩ = some ⟨18, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s19_0 (L R) : step M ⟨19, ⟨0, L, R⟩⟩ = some ⟨20, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s19_1 (L R) : step M ⟨19, ⟨1, L, R⟩⟩ = some ⟨19, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s20_0 (L R) : step M ⟨20, ⟨0, L, R⟩⟩ = some ⟨14, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s20_1 (L R) : step M ⟨20, ⟨1, L, R⟩⟩ = some ⟨20, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s21_0 (L R) : step M ⟨21, ⟨0, L, R⟩⟩ = some ⟨40, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s21_1 (L R) : step M ⟨21, ⟨1, L, R⟩⟩ = some ⟨22, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s22_0 (L R) : step M ⟨22, ⟨0, L, R⟩⟩ = some ⟨23, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s22_1 (L R) : step M ⟨22, ⟨1, L, R⟩⟩ = some ⟨22, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s23_0 (L R) : step M ⟨23, ⟨0, L, R⟩⟩ = some ⟨24, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s23_1 (L R) : step M ⟨23, ⟨1, L, R⟩⟩ = some ⟨23, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s24_0 (L R) : step M ⟨24, ⟨0, L, R⟩⟩ = some ⟨28, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s24_1 (L R) : step M ⟨24, ⟨1, L, R⟩⟩ = some ⟨10, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s25_0 (L R) : step M ⟨25, ⟨0, L, R⟩⟩ = some ⟨41, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s25_1 (L R) : step M ⟨25, ⟨1, L, R⟩⟩ = some ⟨26, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s26_0 (L R) : step M ⟨26, ⟨0, L, R⟩⟩ = some ⟨27, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s26_1 (L R) : step M ⟨26, ⟨1, L, R⟩⟩ = some ⟨26, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s27_0 (L R) : step M ⟨27, ⟨0, L, R⟩⟩ = some ⟨29, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s27_1 (L R) : step M ⟨27, ⟨1, L, R⟩⟩ = some ⟨27, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s28_0 (L R) : step M ⟨28, ⟨0, L, R⟩⟩ = some ⟨47, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s28_1 (L R) : step M ⟨28, ⟨1, L, R⟩⟩ = some ⟨29, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s29_0 (L R) : step M ⟨29, ⟨0, L, R⟩⟩ = some ⟨27, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s29_1 (L R) : step M ⟨29, ⟨1, L, R⟩⟩ = some ⟨30, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s30_0 (L R) : step M ⟨30, ⟨0, L, R⟩⟩ = some ⟨33, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s30_1 (L R) : step M ⟨30, ⟨1, L, R⟩⟩ = some ⟨32, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s31_0 (L R) : step M ⟨31, ⟨0, L, R⟩⟩ = some ⟨31, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s31_1 (L R) : step M ⟨31, ⟨1, L, R⟩⟩ = some ⟨11, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s32_0 (L R) : step M ⟨32, ⟨0, L, R⟩⟩ = some ⟨31, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s32_1 (L R) : step M ⟨32, ⟨1, L, R⟩⟩ = some ⟨38, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s33_0 (L R) : step M ⟨33, ⟨0, L, R⟩⟩ = some ⟨33, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s33_1 (L R) : step M ⟨33, ⟨1, L, R⟩⟩ = some ⟨34, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s34_0 (L R) : step M ⟨34, ⟨0, L, R⟩⟩ = some ⟨35, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s34_1 (L R) : step M ⟨34, ⟨1, L, R⟩⟩ = some ⟨34, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s35_0 (L R) : step M ⟨35, ⟨0, L, R⟩⟩ = some ⟨0, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s35_1 (L R) : step M ⟨35, ⟨1, L, R⟩⟩ = some ⟨36, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s36_0 (L R) : step M ⟨36, ⟨0, L, R⟩⟩ = some ⟨37, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s36_1 (L R) : step M ⟨36, ⟨1, L, R⟩⟩ = some ⟨36, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s37_0 (L R) : step M ⟨37, ⟨0, L, R⟩⟩ = some ⟨32, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s37_1 (L R) : step M ⟨37, ⟨1, L, R⟩⟩ = some ⟨37, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s38_0 (L R) : step M ⟨38, ⟨0, L, R⟩⟩ = some ⟨39, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s38_1 (L R) : step M ⟨38, ⟨1, L, R⟩⟩ = some ⟨38, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s39_0 (L R) : step M ⟨39, ⟨0, L, R⟩⟩ = some ⟨35, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s39_1 (L R) : step M ⟨39, ⟨1, L, R⟩⟩ = some ⟨39, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s40_0 (L R) : step M ⟨40, ⟨0, L, R⟩⟩ = some ⟨43, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s40_1 (L R) : step M ⟨40, ⟨1, L, R⟩⟩ = some ⟨40, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s41_0 (L R) : step M ⟨41, ⟨0, L, R⟩⟩ = some ⟨41, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s41_1 (L R) : step M ⟨41, ⟨1, L, R⟩⟩ = some ⟨42, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s42_0 (L R) : step M ⟨42, ⟨0, L, R⟩⟩ = some ⟨43, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s42_1 (L R) : step M ⟨42, ⟨1, L, R⟩⟩ = some ⟨42, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s43_0 (L R) : step M ⟨43, ⟨0, L, R⟩⟩ = some ⟨44, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s43_1 (L R) : step M ⟨43, ⟨1, L, R⟩⟩ = some ⟨43, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s44_0 (L R) : step M ⟨44, ⟨0, L, R⟩⟩ = some ⟨45, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s44_1 (L R) : step M ⟨44, ⟨1, L, R⟩⟩ = some ⟨46, mkL L (R.cons 0)⟩ := stepL rfl L R
private theorem s45_0 (L R) : step M ⟨45, ⟨0, L, R⟩⟩ = some ⟨46, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s45_1 (L R) : step M ⟨45, ⟨1, L, R⟩⟩ = some ⟨44, mkL L (R.cons 1)⟩ := stepL rfl L R
private theorem s46_0 (L R) : step M ⟨46, ⟨0, L, R⟩⟩ = some ⟨44, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
private theorem s46_1 (L R) : step M ⟨46, ⟨1, L, R⟩⟩ = some ⟨1, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
private theorem s47_0 (L R) : step M ⟨47, ⟨0, L, R⟩⟩ = none := rfl
private theorem s47_1 (L R) : step M ⟨47, ⟨1, L, R⟩⟩ = some ⟨27, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

/-! ## Sweep Lemmas -/

private theorem sw2 (k L R) :
    nSteps M k ⟨2, Tape.mk' L (ones k R)⟩ = some ⟨2, Tape.mk' (ones k L) R⟩ :=
  sweepR s2_1 k L R
private theorem sw3 (k L R) :
    nSteps M k ⟨3, Tape.mk' L (ones k R)⟩ = some ⟨3, Tape.mk' (ones k L) R⟩ :=
  sweepR s3_1 k L R
private theorem sw5 (k L R) : nSteps M k ⟨5, mkL (ones k L) R⟩ = some ⟨5, mkL L (ones k R)⟩ :=
  sweepL s5_1 k L R
private theorem sw6 (k L R) : nSteps M k ⟨6, mkL (ones k L) R⟩ = some ⟨6, mkL L (ones k R)⟩ :=
  sweepL s6_1 k L R
private theorem sw7 (k L R) : nSteps M k ⟨7, mkL (ones k L) R⟩ = some ⟨7, mkL L (ones k R)⟩ :=
  sweepL s7_1 k L R
private theorem sw9 (k L R) :
    nSteps M k ⟨9, Tape.mk' L (ones k R)⟩ = some ⟨9, Tape.mk' (ones k L) R⟩ :=
  sweepR s9_1 k L R
private theorem sw10 (k L R) : nSteps M k ⟨10, mkL (ones k L) R⟩ = some ⟨10, mkL L (ones k R)⟩ :=
  sweepL s10_1 k L R
private theorem sw12 (k L R) : nSteps M k ⟨12, mkL (ones k L) R⟩ = some ⟨12, mkL L (ones k R)⟩ :=
  sweepL s12_1 k L R
private theorem sw13 (k L R) :
    nSteps M k ⟨13, Tape.mk' L (ones k R)⟩ = some ⟨13, Tape.mk' (ones k L) R⟩ :=
  sweepR s13_1 k L R
private theorem sw15 (k L R) : nSteps M k ⟨15, mkL (ones k L) R⟩ = some ⟨15, mkL L (ones k R)⟩ :=
  sweepL s15_1 k L R
private theorem sw16 (k L R) : nSteps M k ⟨16, mkL (ones k L) R⟩ = some ⟨16, mkL L (ones k R)⟩ :=
  sweepL s16_1 k L R
private theorem sw18 (k L R) :
    nSteps M k ⟨18, Tape.mk' L (ones k R)⟩ = some ⟨18, Tape.mk' (ones k L) R⟩ :=
  sweepR s18_1 k L R
private theorem sw19 (k L R) :
    nSteps M k ⟨19, Tape.mk' L (ones k R)⟩ = some ⟨19, Tape.mk' (ones k L) R⟩ :=
  sweepR s19_1 k L R
private theorem sw20 (k L R) :
    nSteps M k ⟨20, Tape.mk' L (ones k R)⟩ = some ⟨20, Tape.mk' (ones k L) R⟩ :=
  sweepR s20_1 k L R
private theorem sw22 (k L R) : nSteps M k ⟨22, mkL (ones k L) R⟩ = some ⟨22, mkL L (ones k R)⟩ :=
  sweepL s22_1 k L R
private theorem sw23 (k L R) : nSteps M k ⟨23, mkL (ones k L) R⟩ = some ⟨23, mkL L (ones k R)⟩ :=
  sweepL s23_1 k L R
private theorem sw26 (k L R) : nSteps M k ⟨26, mkL (ones k L) R⟩ = some ⟨26, mkL L (ones k R)⟩ :=
  sweepL s26_1 k L R
private theorem sw27 (k L R) :
    nSteps M k ⟨27, Tape.mk' L (ones k R)⟩ = some ⟨27, Tape.mk' (ones k L) R⟩ :=
  sweepR s27_1 k L R
private theorem sw34 (k L R) : nSteps M k ⟨34, mkL (ones k L) R⟩ = some ⟨34, mkL L (ones k R)⟩ :=
  sweepL s34_1 k L R
private theorem sw36 (k L R) :
    nSteps M k ⟨36, Tape.mk' L (ones k R)⟩ = some ⟨36, Tape.mk' (ones k L) R⟩ :=
  sweepR s36_1 k L R
private theorem sw37 (k L R) :
    nSteps M k ⟨37, Tape.mk' L (ones k R)⟩ = some ⟨37, Tape.mk' (ones k L) R⟩ :=
  sweepR s37_1 k L R
private theorem sw38 (k L R) : nSteps M k ⟨38, mkL (ones k L) R⟩ = some ⟨38, mkL L (ones k R)⟩ :=
  sweepL s38_1 k L R
private theorem sw39 (k L R) : nSteps M k ⟨39, mkL (ones k L) R⟩ = some ⟨39, mkL L (ones k R)⟩ :=
  sweepL s39_1 k L R
private theorem sw40 (k L R) : nSteps M k ⟨40, mkL (ones k L) R⟩ = some ⟨40, mkL L (ones k R)⟩ :=
  sweepL s40_1 k L R
private theorem sw42 (k L R) :
    nSteps M k ⟨42, Tape.mk' L (ones k R)⟩ = some ⟨42, Tape.mk' (ones k L) R⟩ :=
  sweepR s42_1 k L R
private theorem sw43 (k L R) : nSteps M k ⟨43, mkL (ones k L) R⟩ = some ⟨43, mkL L (ones k R)⟩ :=
  sweepL s43_1 k L R

/-! ## Tape Layouts & Key Configurations -/

/-- Left half-tape `0 1^phi 0 ...` immediately left of `1^a`. -/
private def leftOfA (phi : ℕ) : ListBlank (Fin 2) := (ones phi B0).cons 0

/-- Right half-tape of the cyclic field `1^u 0 1^v 0 1^m`. -/
private def fieldR (u v m : ℕ) : ListBlank (Fin 2) :=
  ones u ((ones v ((ones m B0).cons 0)).cons 0)

/-- Left half-tape of the cyclic field `1^v 0 1^u L` (nearest to right separator first). -/
private def fieldL (u v : ℕ) (L : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  ones v ((ones u L).cons 0)

/-- Trial configuration `1^phi 0 1^a 0 [1^u 0 1^v] 0 1^m`, head in state `1` (`B`) at `1^a`. -/
private def trialCfg (phi a u v m : ℕ) : Cfg 48 2 :=
  ⟨1, Tape.mk' (leftOfA phi) (ones a ((fieldR u v m).cons 0))⟩

/-- Start configuration of stage `n ≥ 3`: `1 0 [0] 0 1 0 1^(n - 2)` in state `1` (`B`). -/
private def stageCfg (n : ℕ) : Cfg 48 2 :=
  trialCfg 1 0 0 1 (n - 2)

/-- Walk-Right configuration on `L [1^u 0 1^v] 0 1^j [BR] 1^k`. -/
private def walkRCfg (L : ListBlank (Fin 2)) (u v j k : ℕ) : Cfg 48 2 :=
  ⟨14, Tape.mk' (ones j ((fieldL u v L).cons 0)) (ones k B0)⟩

/-- `ADV2` configuration after merging `1^a 0 1^d` into `1^(k + 1)` and erasing 1st `1` of `1^m`. -/
private def adv2Cfg (phi k m' : ℕ) : Cfg 48 2 :=
  ⟨30, Tape.mk' (((ones (k + 1) (leftOfA phi)).cons 0).cons 0) (ones m' B0)⟩

/-- Right-to-left subtraction configuration: `1^a [SP] 1^b 0 1^w` (`SP` at rightmost of `1^a`). -/
private def subCfg (a b w : ℕ) : Cfg 48 2 :=
  ⟨35, mkL (ones a B0) (ones b ((ones w B0).cons 0))⟩

/-- Unique halting configuration: state `47` (`CP2`) reading `0` before `0 0 1^phi 0 1^r`. -/
private def haltCfg (phi r : ℕ) : Cfg 48 2 :=
  ⟨47, ⟨0, B0, ((ones phi ((ones r B0).cons 0)).cons 0).cons 0⟩⟩

private theorem step_haltCfg (phi r : ℕ) : step M (haltCfg phi r) = none := rfl

/-! ## 3-State Prefix Builder (`W0..W2`) and 16-Step Blank-Tape Self-Boot -/

/-- The 3-state builder (`states 44..46`) writes `1 0 0 0 1 0` left of `R` in 14 steps and enters
state `1` (`B`) without ever reading or modifying `R`. -/
private theorem builder_run (R : ListBlank (Fin 2)) :
    nSteps M 14 ⟨44, ⟨0, B0, R.cons 0⟩⟩ =
      some ⟨1, ⟨0, (B0.cons 1).cons 0, ((R.cons 0).cons 1).cons 0⟩⟩ := by
  have h1 : step M ⟨44, ⟨0, B0, R.cons 0⟩⟩ = some ⟨45, ⟨0, B0, (R.cons 0).cons 0⟩⟩ := by
    rw [s44_0, mkL_B0]
  have h2 : step M ⟨45, ⟨0, B0, (R.cons 0).cons 0⟩⟩ = some ⟨46, ⟨0, B0.cons 1, R.cons 0⟩⟩ := by
    rw [s45_0, mk'_cons]
  have h3 : step M ⟨46, ⟨0, B0.cons 1, R.cons 0⟩⟩ =
      some ⟨44, ⟨0, (B0.cons 1).cons 1, R⟩⟩ := by
    rw [s46_0, mk'_cons]
  have h4 : step M ⟨44, ⟨0, (B0.cons 1).cons 1, R⟩⟩ =
      some ⟨45, ⟨1, B0.cons 1, R.cons 0⟩⟩ := by
    rw [s44_0, mkL_cons]
  have h5 : step M ⟨45, ⟨1, B0.cons 1, R.cons 0⟩⟩ =
      some ⟨44, ⟨1, B0, (R.cons 0).cons 1⟩⟩ := by
    rw [s45_1, mkL_cons]
  have h6 : step M ⟨44, ⟨1, B0, (R.cons 0).cons 1⟩⟩ =
      some ⟨46, ⟨0, B0, ((R.cons 0).cons 1).cons 0⟩⟩ := by
    rw [s44_1, mkL_B0]
  have h7 : step M ⟨46, ⟨0, B0, ((R.cons 0).cons 1).cons 0⟩⟩ =
      some ⟨44, ⟨0, B0.cons 1, (R.cons 0).cons 1⟩⟩ := by
    rw [s46_0, mk'_cons]
  have h8 : step M ⟨44, ⟨0, B0.cons 1, (R.cons 0).cons 1⟩⟩ =
      some ⟨45, ⟨1, B0, ((R.cons 0).cons 1).cons 0⟩⟩ := by
    rw [s44_0, mkL_cons]
  have h9 : step M ⟨45, ⟨1, B0, ((R.cons 0).cons 1).cons 0⟩⟩ =
      some ⟨44, ⟨0, B0, (((R.cons 0).cons 1).cons 0).cons 1⟩⟩ := by
    rw [s45_1, mkL_B0]
  have h10 : step M ⟨44, ⟨0, B0, (((R.cons 0).cons 1).cons 0).cons 1⟩⟩ =
      some ⟨45, ⟨0, B0, ((((R.cons 0).cons 1).cons 0).cons 1).cons 0⟩⟩ := by
    rw [s44_0, mkL_B0]
  have h11 : step M ⟨45, ⟨0, B0, ((((R.cons 0).cons 1).cons 0).cons 1).cons 0⟩⟩ =
      some ⟨46, ⟨0, B0.cons 1, (((R.cons 0).cons 1).cons 0).cons 1⟩⟩ := by
    rw [s45_0, mk'_cons]
  have h12 : step M ⟨46, ⟨0, B0.cons 1, (((R.cons 0).cons 1).cons 0).cons 1⟩⟩ =
      some ⟨44, ⟨1, (B0.cons 1).cons 1, ((R.cons 0).cons 1).cons 0⟩⟩ := by
    rw [s46_0, mk'_cons]
  have h13 : step M ⟨44, ⟨1, (B0.cons 1).cons 1, ((R.cons 0).cons 1).cons 0⟩⟩ =
      some ⟨46, ⟨1, B0.cons 1, (((R.cons 0).cons 1).cons 0).cons 0⟩⟩ := by
    rw [s44_1, mkL_cons]
  have h14 : step M ⟨46, ⟨1, B0.cons 1, (((R.cons 0).cons 1).cons 0).cons 0⟩⟩ =
      some ⟨1, ⟨0, (B0.cons 1).cons 0, ((R.cons 0).cons 1).cons 0⟩⟩ := by
    rw [s46_1, mk'_cons]
  exact nSteps_cons h1 <| nSteps_cons h2 <| nSteps_cons h3 <| nSteps_cons h4 <|
    nSteps_cons h5 <| nSteps_cons h6 <| nSteps_cons h7 <| nSteps_cons h8 <|
    nSteps_cons h9 <| nSteps_cons h10 <| nSteps_cons h11 <| nSteps_cons h12 <|
    nSteps_cons h13 <| step_one h14

private theorem builder_to_stage (m : ℕ) :
    Run1 M ⟨43, ⟨0, B0, ones m B0⟩⟩ (stageCfg (m + 2)) := by
  have h1 : step M ⟨43, ⟨0, B0, ones m B0⟩⟩ = some ⟨44, ⟨0, B0, (ones m B0).cons 0⟩⟩ := by
    rw [s43_0, mkL_B0]
  have h2 := builder_run (ones m B0)
  have heq : (⟨1, ⟨0, (B0.cons 1).cons 0, (((ones m B0).cons 0).cons 1).cons 0⟩⟩ : Cfg 48 2) =
      stageCfg (m + 2) := by
    simp [stageCfg, trialCfg, leftOfA, fieldR, ones_zero, ones_succ]
  rw [heq] at h2
  exact ⟨15, by omega, nSteps_cons h1 h2⟩

/-- From the all-blank tape in state `0`, the machine reaches `stageCfg 3` in exactly `16` steps. -/
private theorem boot_16 : nSteps M 16 init = some (stageCfg 3) := by
  have h0 : init = (⟨0, ⟨0, B0, B0⟩⟩ : Cfg 48 2) := rfl
  rw [h0]
  have h1 : step M ⟨0, ⟨0, B0, B0⟩⟩ = some ⟨43, ⟨0, B0, ones 1 B0⟩⟩ := by
    rw [s0_0, mkL_B0]; rfl
  have h2 : step M ⟨43, ⟨0, B0, ones 1 B0⟩⟩ = some ⟨44, ⟨0, B0, (ones 1 B0).cons 0⟩⟩ := by
    rw [s43_0, mkL_B0]
  have h3 := builder_run (ones 1 B0)
  have heq : (⟨1, ⟨0, (B0.cons 1).cons 0, (((ones 1 B0).cons 0).cons 1).cons 0⟩⟩ : Cfg 48 2) =
      stageCfg 3 := by
    simp [stageCfg, trialCfg, leftOfA, fieldR, ones_zero, ones_succ]
  rw [heq] at h3
  exact nSteps_cons h1 (nSteps_cons h2 h3)

/-! ## Walk-Left (`states 1..7`) -/

private theorem walkL_mid (L X : ListBlank (Fin 2)) (j k u v : ℕ) :
    Run M
      ⟨1, Tape.mk' (ones j L)
        (ones (k + 1) ((ones u ((ones (v + 1) (X.cons 0)).cons 0)).cons 0))⟩
      ⟨1, Tape.mk' (ones (j + 1) L)
        (ones k ((ones (u + 1) ((ones v (X.cons 0)).cons 0)).cons 0))⟩ := by
  rw [ones_succ k, mk'_cons]
  apply Run.step (s1_1 _ _)
  apply Run.sweep (sw2 k _ _)
  rw [mk'_cons]
  apply Run.step (s2_0 _ _)
  apply Run.sweep (sw3 u _ _)
  rw [mk'_cons]
  apply Run.step (s3_0 _ _)
  rw [ones_succ v, mk'_cons]
  apply Run.step (s4_1 _ _)
  rw [← ones_succ u]
  apply Run.sweep (sw6 (u + 1) _ _)
  rw [mkL_cons]
  apply Run.step (s6_0 _ _)
  apply Run.sweep (sw7 k _ _)
  rw [mkL_cons]
  apply Run.step (s7_0 _ _)
  rw [ones_succ j, ones_succ u]
  exact Run.refl _

private theorem walkL_wrap (L X : ListBlank (Fin 2)) (j k u : ℕ) :
    Run M ⟨1, Tape.mk' (ones j L) (ones (k + 1) ((ones u ((X.cons 0).cons 0)).cons 0))⟩
      ⟨1, Tape.mk' (ones (j + 1) L) (ones k (((ones u (X.cons 0)).cons 0).cons 0))⟩ := by
  rw [ones_succ k, mk'_cons]
  apply Run.step (s1_1 _ _)
  apply Run.sweep (sw2 k _ _)
  rw [mk'_cons]
  apply Run.step (s2_0 _ _)
  apply Run.sweep (sw3 u _ _)
  rw [mk'_cons]
  apply Run.step (s3_0 _ _)
  rw [mk'_cons]
  apply Run.step (s4_0 _ _)
  rw [← ones_succ u]
  apply Run.sweep (sw5 (u + 1) _ _)
  rw [mkL_cons]
  apply Run.step (s5_0 _ _)
  rw [ones_succ u, mk'_cons]
  apply Run.step (s4_1 _ _)
  rw [mkL_cons]
  apply Run.step (s6_0 _ _)
  apply Run.sweep (sw7 k _ _)
  rw [mkL_cons]
  apply Run.step (s7_0 _ _)
  rw [ones_succ j]
  exact Run.refl _

private theorem walkL_all (L X : ListBlank (Fin 2)) (d' : ℕ) :
    ∀ k j u v, u + v = d' →
      Run M ⟨1, Tape.mk' (ones j L) (ones k ((ones u ((ones v (X.cons 0)).cons 0)).cons 0))⟩
        ⟨1, ⟨0, ones (j + k) L,
          ones ((u + k) % (d' + 1)) ((ones (d' - (u + k) % (d' + 1)) (X.cons 0)).cons 0)⟩⟩ := by
  intro k
  induction k with
  | zero =>
    intro j u v huv
    have hu : u < d' + 1 := by omega
    rw [Nat.add_zero, Nat.add_zero, Nat.mod_eq_of_lt hu, show d' - u = v by omega,
      ones_zero, mk'_cons]
    exact Run.refl _
  | succ k ih =>
    intro j u v huv
    cases v with
    | zero =>
      have hu : u = d' := by omega
      subst hu
      have h1 := walkL_wrap L X j k u
      have h2 := ih (j + 1) 0 u (by omega)
      have hmod : (0 + k) % (u + 1) = (u + (k + 1)) % (u + 1) := by
        rw [Nat.zero_add, show u + (k + 1) = k + (u + 1) by omega, Nat.add_mod_right]
      rw [hmod, show j + 1 + k = j + (k + 1) by omega] at h2
      exact h1.trans h2
    | succ v =>
      have h1 := walkL_mid L X j k u v
      have h2 := ih (j + 1) (u + 1) v (by omega)
      rw [show u + 1 + k = u + (k + 1) by omega, show j + 1 + k = j + (k + 1) by omega] at h2
      exact h1.trans h2

/-! ## Walk-Left Exit (`states 8..13`) -/

private theorem walkL_nodiv (phi a' u' v m : ℕ) :
    Run M ⟨1, ⟨0, ones (a' + 1) (leftOfA phi), fieldR (u' + 1) v m⟩⟩
      (trialCfg phi a' 0 (u' + v + 2) m) := by
  unfold fieldR
  apply Run.step (s1_0 _ _)
  rw [ones_succ u', mk'_cons]
  apply Run.step (s8_1 _ _)
  apply Run.sweep (sw9 u' _ _)
  rw [mk'_cons]
  apply Run.step (s9_0 _ _)
  rw [← ones_succ' u']
  apply Run.sweep (sw10 (u' + 1) _ _)
  rw [mkL_cons]
  apply Run.step (s10_0 _ _)
  rw [ones_succ a', mkL_cons]
  apply Run.step (s11_1 _ _)
  apply Run.sweep (sw12 a' _ _)
  unfold leftOfA
  rw [mkL_cons]
  apply Run.step (s12_0 _ _)
  unfold trialCfg leftOfA fieldR
  rw [ones_zero, ← ones_succ v, ← ones_add, show u' + 1 + (v + 1) = u' + v + 2 by omega]
  exact Run.refl _

private theorem walkL_div (phi a v m : ℕ) :
    Run M ⟨1, ⟨0, ones a (leftOfA phi), fieldR 0 v m⟩⟩
      (walkRCfg ((ones a (leftOfA phi)).cons 0) 0 v 0 m) := by
  unfold fieldR
  rw [ones_zero]
  apply Run.step (s1_0 _ _)
  rw [mk'_cons]
  apply Run.step (s8_0 _ _)
  apply Run.sweep (sw13 v _ _)
  rw [mk'_cons]
  apply Run.step (s13_0 _ _)
  unfold walkRCfg fieldL
  rw [ones_zero, ones_zero]
  exact Run.refl _

/-! ## Walk-Right (`states 14..20`) -/

private theorem walkR_mid (L : ListBlank (Fin 2)) (u v j k : ℕ) :
    Run M (walkRCfg L (u + 1) v j (k + 1)) (walkRCfg L u (v + 1) (j + 1) k) := by
  unfold walkRCfg fieldL
  rw [ones_succ k, mk'_cons]
  apply Run.step (s14_1 _ _)
  apply Run.sweep (sw15 j _ _)
  rw [mkL_cons]
  apply Run.step (s15_0 _ _)
  apply Run.sweep (sw16 v _ _)
  rw [mkL_cons]
  apply Run.step (s16_0 _ _)
  rw [ones_succ u, mkL_cons]
  apply Run.step (s17_1 _ _)
  rw [← ones_succ v]
  apply Run.sweep (sw19 (v + 1) _ _)
  rw [mk'_cons]
  apply Run.step (s19_0 _ _)
  apply Run.sweep (sw20 j _ _)
  rw [mk'_cons]
  apply Run.step (s20_0 _ _)
  rw [ones_succ j, ones_succ v]
  exact Run.refl _

private theorem walkR_wrap (L₀ : ListBlank (Fin 2)) (v j k : ℕ) :
    Run M (walkRCfg (L₀.cons 0) 0 v j (k + 1)) (walkRCfg (L₀.cons 0) v 0 (j + 1) k) := by
  unfold walkRCfg fieldL
  rw [ones_succ k, mk'_cons]
  apply Run.step (s14_1 _ _)
  apply Run.sweep (sw15 j _ _)
  rw [mkL_cons]
  apply Run.step (s15_0 _ _)
  apply Run.sweep (sw16 v _ _)
  rw [ones_zero, mkL_cons]
  apply Run.step (s16_0 _ _)
  rw [mkL_cons]
  apply Run.step (s17_0 _ _)
  rw [← ones_succ v]
  apply Run.sweep (sw18 (v + 1) _ _)
  rw [mk'_cons]
  apply Run.step (s18_0 _ _)
  rw [ones_succ v, mkL_cons]
  apply Run.step (s17_1 _ _)
  rw [mk'_cons]
  apply Run.step (s19_0 _ _)
  apply Run.sweep (sw20 j _ _)
  rw [mk'_cons]
  apply Run.step (s20_0 _ _)
  rw [ones_succ j, ones_zero]
  exact Run.refl _

private theorem add_mod_succ_eq (a b d : ℕ) : (a + (b + 1)) % d = ((a + b) % d + 1) % d := by
  rw [← Nat.add_assoc, Nat.add_mod, ← Nat.mod_mod (a + b) d, ← Nat.add_mod, Nat.mod_mod]

private theorem eq_zero_of_add_mod_eq_zero {u k d : ℕ} (hu : u < d)
    (hmod : (u + k) % d = 0 % d) : u = 0 ↔ d ∣ k := by
  rw [Nat.zero_mod] at hmod
  rw [Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h; rw [h, Nat.zero_add] at hmod; exact hmod
  · intro hk
    have h1 : (u + k) % d = (u % d + k % d) % d := Nat.add_mod u k d
    rw [hmod, hk, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hu] at h1
    exact h1.symm

private theorem walkR_all (L₀ : ListBlank (Fin 2)) (w : ℕ) :
    ∀ k j u v, u + v = w →
      ∃ u' v', u' + v' = w ∧ (u' + k) % (w + 1) = u % (w + 1) ∧
        Run M (walkRCfg (L₀.cons 0) u v j k) (walkRCfg (L₀.cons 0) u' v' (j + k) 0) := by
  intro k
  induction k with
  | zero =>
    intro j u v huv
    exact ⟨u, v, huv, rfl, Run.refl _⟩
  | succ k ih =>
    intro j u v huv
    cases u with
    | zero =>
      have hv : v = w := by omega
      subst hv
      have h1 := walkR_wrap L₀ v j k
      obtain ⟨u', v', huv', hmod, h2⟩ := ih (j + 1) v 0 (by omega)
      refine ⟨u', v', huv', ?_, ?_⟩
      · rw [add_mod_succ_eq, hmod, Nat.mod_eq_of_lt (by omega : v < v + 1), Nat.mod_self,
          Nat.zero_mod]
      · rw [show j + 1 + k = j + (k + 1) by omega] at h2
        exact h1.trans h2
    | succ u =>
      have h1 := walkR_mid (L₀.cons 0) u v j k
      obtain ⟨u', v', huv', hmod, h2⟩ := ih (j + 1) u (v + 1) (by omega)
      refine ⟨u', v', huv', ?_, ?_⟩
      · rw [add_mod_succ_eq, hmod, Nat.mod_eq_of_lt (by omega : u < w + 1)]
      · rw [show j + 1 + k = j + (k + 1) by omega] at h2
        exact h1.trans h2

/-! ## Walk-Right Exit & `k`-Loop Transitions (`states 21..32`) -/

private theorem walkR_exit_pos (L : ListBlank (Fin 2)) (u v m' : ℕ) :
    Run M (walkRCfg L u v (m' + 1) 0)
      ⟨24, mkL (ones u L) (ones (v + 1) ((ones (m' + 1) B0).cons 0))⟩ := by
  unfold walkRCfg fieldL
  rw [ones_zero, mk'_B0]
  apply Run.step (s14_0 _ _)
  rw [ones_succ m', mkL_cons, B0_cons_zero]
  apply Run.step (s21_1 _ _)
  apply Run.sweep (sw22 m' _ _)
  rw [mkL_cons]
  apply Run.step (s22_0 _ _)
  apply Run.sweep (sw23 v _ _)
  rw [mkL_cons]
  apply Run.step (s23_0 _ _)
  rw [← ones_succ v, ← ones_succ' m']
  exact Run.refl _

/-- From `CHK_POS` with `u > 0` (`d ∤ m`) and `a > 0`: advance `d → d + 1`. -/
private theorem walkR_nodiv_posA (phi a' u' v m : ℕ) :
    Run M ⟨24, mkL (ones (u' + 1) ((ones (a' + 1) (leftOfA phi)).cons 0))
            (ones (v + 1) ((ones m B0).cons 0))⟩
      (trialCfg phi a' 0 (u' + v + 2) m) := by
  rw [ones_succ u', mkL_cons]
  apply Run.step (s24_1 _ _)
  apply Run.sweep (sw10 u' _ _)
  rw [mkL_cons]
  apply Run.step (s10_0 _ _)
  rw [ones_succ a', mkL_cons]
  apply Run.step (s11_1 _ _)
  apply Run.sweep (sw12 a' _ _)
  unfold leftOfA
  rw [mkL_cons]
  apply Run.step (s12_0 _ _)
  unfold trialCfg leftOfA fieldR
  rw [ones_zero]
  simp only [ones_succ', ← ones_succ, ← ones_add]
  exact Run.refl _

/-- From `CHK_POS` with `u > 0` (`d ∤ m`) and `a = 0` (`d = k`): coprime! Increment `phi` and
enter `adv2Cfg (phi + 1) k m'`. -/
private theorem walkR_nodiv_zeroA (phi' u' v m' : ℕ) :
    Run M ⟨24, mkL (ones (u' + 1) ((leftOfA (phi' + 1)).cons 0))
            (ones (v + 1) ((ones (m' + 1) B0).cons 0))⟩
      (adv2Cfg (phi' + 2) (u' + v + 2) m') := by
  rw [ones_succ u', mkL_cons]
  apply Run.step (s24_1 _ _)
  apply Run.sweep (sw10 u' _ _)
  rw [mkL_cons]
  apply Run.step (s10_0 _ _)
  unfold leftOfA
  rw [mkL_cons]
  apply Run.step (s11_0 _ _)
  rw [ones_succ phi', mkL_cons]
  apply Run.step (s25_1 _ _)
  apply Run.sweep (sw26 phi' _ _)
  rw [mkL_B0]
  apply Run.step (s26_0 _ _)
  rw [← ones_succ' phi']
  apply Run.sweep (sw27 (phi' + 1) _ _)
  rw [mk'_cons]
  apply Run.step (s27_0 _ _)
  rw [mk'_cons]
  apply Run.step (s29_0 _ _)
  have hF : ones u' ((ones (v + 1) ((ones (m' + 1) B0).cons 0)).cons 1) =
      ones (u' + v + 2) ((ones (m' + 1) B0).cons 0) := by
    rw [← ones_succ (v + 1), ← ones_add, show u' + (v + 1 + 1) = u' + v + 2 by omega]
  rw [hF]
  apply Run.sweep (sw27 (u' + v + 2) _ _)
  rw [mk'_cons]
  apply Run.step (s27_0 _ _)
  rw [ones_succ m', mk'_cons]
  apply Run.step (s29_1 _ _)
  unfold adv2Cfg leftOfA
  rw [← ones_succ' (phi' + 1), ← ones_succ' (u' + v + 2)]
  exact Run.refl _

/-- From `CHK_POS` with `u = 0` (`d ∣ m`) and `a > 0`: not coprime! Merge into `adv2Cfg`. -/
private theorem walkR_div_posA (phi a' v m' : ℕ) :
    Run M ⟨24, mkL ((ones (a' + 1) (leftOfA phi)).cons 0)
            (ones (v + 1) ((ones (m' + 1) B0).cons 0))⟩
      (adv2Cfg phi (a' + v + 2) m') := by
  rw [mkL_cons]
  apply Run.step (s24_0 _ _)
  rw [ones_succ a', mkL_cons]
  apply Run.step (s28_1 _ _)
  rw [mk'_cons]
  apply Run.step (s29_0 _ _)
  apply Run.sweep (sw27 (v + 1) _ _)
  rw [mk'_cons]
  apply Run.step (s27_0 _ _)
  rw [ones_succ m', mk'_cons]
  apply Run.step (s29_1 _ _)
  unfold adv2Cfg
  have hL : ones (v + 1) (((ones a' (leftOfA phi)).cons 1).cons 1) =
      ones (a' + v + 2 + 1) (leftOfA phi) := by
    rw [← ones_succ a', ← ones_succ (a' + 1), ← ones_add]; congr 1; omega
  rw [hL]
  exact Run.refl _

/-- From `CHK_POS` with `u = 0` (`d ∣ m`) and `a = 0`: not coprime! Merge into `adv2Cfg`. -/
private theorem walkR_div_zeroA (phi' v m' : ℕ) :
    Run M ⟨24, mkL ((leftOfA (phi' + 1)).cons 0)
            (ones (v + 1) ((ones (m' + 1) B0).cons 0))⟩
      (adv2Cfg (phi' + 1) (v + 1) m') := by
  rw [mkL_cons]
  apply Run.step (s24_0 _ _)
  unfold leftOfA
  rw [mkL_cons]
  apply Run.step (s28_0 _ _)
  rw [ones_succ phi', mkL_cons]
  apply Run.step (s47_1 _ _)
  rw [mk'_cons]
  apply Run.step (s27_0 _ _)
  rw [mk'_cons]
  apply Run.step (s29_0 _ _)
  apply Run.sweep (sw27 (v + 1) _ _)
  rw [mk'_cons]
  apply Run.step (s27_0 _ _)
  rw [ones_succ m', mk'_cons]
  apply Run.step (s29_1 _ _)
  unfold adv2Cfg leftOfA
  rw [← ones_succ phi', ← ones_succ' (v + 1)]
  exact Run.refl _

/-- `ADV2` with `m' = m'' + 1` (`m ≥ 2`): 4-cell rewrite to start `(k + 1, d = 2, m - 1)`. -/
private theorem adv2_nextK (phi k'' m'' : ℕ) :
    Run M (adv2Cfg phi (k'' + 2) (m'' + 1)) (trialCfg phi (k'' + 1) 0 1 (m'' + 1)) := by
  unfold adv2Cfg
  rw [ones_succ m'', mk'_cons]
  apply Run.step (s30_1 _ _)
  rw [mkL_cons]
  apply Run.step (s32_0 _ _)
  rw [mkL_cons]
  apply Run.step (s31_0 _ _)
  rw [show k'' + 2 + 1 = (k'' + 1) + 2 by omega, ones_succ (k'' + 2), mkL_cons]
  apply Run.step (s31_1 _ _)
  rw [ones_succ (k'' + 1), mkL_cons]
  apply Run.step (s11_1 _ _)
  apply Run.sweep (sw12 (k'' + 1) _ _)
  unfold leftOfA
  rw [mkL_cons]
  apply Run.step (s12_0 _ _)
  unfold trialCfg leftOfA fieldR
  rw [ones_zero, ones_succ 0, ones_zero, ones_succ m'']
  exact Run.refl _

/-- `ADV2` with `m' = 0` (`m = 1`, end of stage `n = k + 1`): erase last `1` of `1^n` and enter
subtraction `subCfg phi 0 k`. -/
private theorem adv2_endN (phi k : ℕ) :
    Run M (adv2Cfg phi k 0) (subCfg phi 0 k) := by
  unfold adv2Cfg
  rw [ones_zero, mk'_B0]
  apply Run.step (s30_0 _ _)
  rw [mkL_cons, B0_cons_zero]
  apply Run.step (s33_0 _ _)
  rw [mkL_cons, B0_cons_zero]
  apply Run.step (s33_0 _ _)
  rw [ones_succ k, mkL_cons, B0_cons_zero]
  apply Run.step (s33_1 _ _)
  rw [B0_cons_zero]
  apply Run.sweep (sw34 k _ _)
  unfold leftOfA
  rw [mkL_cons]
  apply Run.step (s34_0 _ _)
  unfold subCfg
  rw [ones_zero]
  exact Run.refl _

/-! ## Inner `d`-Loop and Outer `k`-Loop Induction -/

private theorem dLoop_step (phi k m : ℕ) (hphi : 1 ≤ phi) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    ∀ a d, a + d = k → 2 ≤ d →
      Run M (trialCfg phi a 0 (d - 1) m)
        (adv2Cfg (phi + if (∀ j ≤ k, d ≤ j → ¬ (j ∣ k ∧ j ∣ m)) then 1 else 0) k (m - 1)) := by
  intro a
  induction a with
  | zero =>
    intro d had hd2
    have hdk : d = k := by omega
    subst hdk
    obtain ⟨phi', rfl⟩ : ∃ phi', phi = phi' + 1 := ⟨phi - 1, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, d - 1 = v := ⟨d - 1, rfl⟩
    have hdv : d = v + 1 := by omega
    have h1 : Run M (trialCfg (phi' + 1) 0 0 (d - 1) (m' + 1))
        (walkRCfg ((leftOfA (phi' + 1)).cons 0) 0 v 0 (m' + 1)) := by
      unfold trialCfg
      rw [ones_zero, mk'_cons, hv]
      exact walkL_div (phi' + 1) 0 v (m' + 1)
    obtain ⟨u', v', huv', hmod, h2⟩ := walkR_all (leftOfA (phi' + 1)) v (m' + 1) 0 0 v (by omega)
    rw [Nat.zero_add] at h2
    have h3 := walkR_exit_pos ((leftOfA (phi' + 1)).cons 0) u' v' m'
    have hdiv_iff : u' = 0 ↔ d ∣ (m' + 1) := by
      rw [hdv]; exact eq_zero_of_add_mod_eq_zero (by omega) hmod
    cases u' with
    | zero =>
      have hdm : d ∣ m' + 1 := hdiv_iff.1 rfl
      have hno : ¬ (∀ j ≤ d, d ≤ j → ¬ (j ∣ d ∧ j ∣ m' + 1)) :=
        fun h => h d le_rfl le_rfl ⟨dvd_refl d, hdm⟩
      rw [ite_eq_right hno, Nat.add_zero, show m' + 1 - 1 = m' by omega]
      have hv' : v' = v := by omega
      rw [hv'] at h2 h3
      rw [ones_zero] at h3
      have h4 := walkR_div_zeroA phi' v m'
      have h5 := h1.trans (h2.trans (h3.trans h4))
      rw [← hdv] at h5
      exact h5
    | succ u₀ =>
      have hndm : ¬ d ∣ m' + 1 := fun h => by have := hdiv_iff.2 h; omega
      have hyes : ∀ j ≤ d, d ≤ j → ¬ (j ∣ d ∧ j ∣ m' + 1) := by
        intro j hj2 hj1 ⟨_, hjm⟩
        have hjd : j = d := by omega
        subst hjd; exact hndm hjm
      rw [ite_eq_left hyes, show m' + 1 - 1 = m' by omega]
      have h4 := walkR_nodiv_zeroA phi' u₀ v' m'
      have hsum : u₀ + v' + 2 = d := by omega
      rw [hsum] at h4
      exact h1.trans (h2.trans (h3.trans h4))
  | succ a ih =>
    intro d had hd2
    obtain ⟨v, hv⟩ : ∃ v, d - 1 = v := ⟨d - 1, rfl⟩
    have hdv : d = v + 1 := by omega
    have hW := walkL_all (leftOfA phi) (ones m B0) v (a + 1) 0 0 v (by omega)
    rw [Nat.zero_add] at hW
    have hW' : Run M (trialCfg phi (a + 1) 0 v m)
        ⟨1, ⟨0, ones (a + 1) (leftOfA phi), fieldR ((a + 1) % d) (v - (a + 1) % d) m⟩⟩ := by
      unfold trialCfg fieldR; rw [hdv]; exact hW
    have hdk_iff : (a + 1) % d = 0 ↔ d ∣ k := by
      rw [Nat.dvd_iff_mod_eq_zero, ← had, Nat.add_mod_right]
    by_cases hdk : d ∣ k
    · have hmod0 : (a + 1) % d = 0 := hdk_iff.2 hdk
      rw [hmod0, Nat.sub_zero] at hW'
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hdiv := walkL_div phi (a + 1) v (m' + 1)
      obtain ⟨u', v', huv', hmodR, hWR⟩ :=
        walkR_all (ones (a + 1) (leftOfA phi)) v (m' + 1) 0 0 v (by omega)
      rw [Nat.zero_add] at hWR
      have hEX := walkR_exit_pos ((ones (a + 1) (leftOfA phi)).cons 0) u' v' m'
      have hdm_iff : u' = 0 ↔ d ∣ m' + 1 := by
        rw [hdv]; exact eq_zero_of_add_mod_eq_zero (by omega) hmodR
      cases u' with
      | zero =>
        have hdm : d ∣ m' + 1 := hdm_iff.1 rfl
        have hno : ¬ (∀ j ≤ k, d ≤ j → ¬ (j ∣ k ∧ j ∣ m' + 1)) :=
          fun h => h d (by omega) le_rfl ⟨hdk, hdm⟩
        rw [ite_eq_right hno, Nat.add_zero, show m' + 1 - 1 = m' by omega, hv]
        have hv' : v' = v := by omega
        rw [hv'] at hWR hEX
        rw [ones_zero] at hEX
        have h4 := walkR_div_posA phi a v m'
        rw [show a + v + 2 = k by omega] at h4
        exact hW'.trans (hdiv.trans (hWR.trans (hEX.trans h4)))
      | succ u₀ =>
        have hndm : ¬ d ∣ m' + 1 := fun h => by have := hdm_iff.2 h; omega
        have heqP : (∀ j ≤ k, d ≤ j → ¬ (j ∣ k ∧ j ∣ m' + 1)) ↔
            (∀ j ≤ k, d + 1 ≤ j → ¬ (j ∣ k ∧ j ∣ m' + 1)) := by
          constructor
          · intro h j hj2 hj1; exact h j hj2 (by omega)
          · intro h j hj2 hj1 ⟨hjk, hjm⟩
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
            · exact hndm hjm
            · exact h j hj2 (by omega) ⟨hjk, hjm⟩
        have h4 := walkR_nodiv_posA phi a u₀ v' (m' + 1)
        have hsum : u₀ + v' + 2 = d := by omega
        rw [hsum] at h4
        have hnext := ih (d + 1) (by omega) (by omega)
        rw [show d + 1 - 1 = d by omega] at hnext
        rw [hv]
        have hif : (if ∀ j ≤ k, d ≤ j → ¬ (j ∣ k ∧ j ∣ m' + 1) then 1 else 0) =
            (if ∀ j ≤ k, d + 1 ≤ j → ¬ (j ∣ k ∧ j ∣ m' + 1) then 1 else 0) := by
          by_cases hp : ∀ j ≤ k, d + 1 ≤ j → ¬ (j ∣ k ∧ j ∣ m' + 1)
          · rw [ite_eq_left (heqP.2 hp), ite_eq_left hp]
          · rw [ite_eq_right (fun h => hp (heqP.1 h)), ite_eq_right hp]
        rw [hif]
        exact hW'.trans (hdiv.trans (hWR.trans (hEX.trans (h4.trans hnext))))
    · have hmodne : (a + 1) % d ≠ 0 := fun h => hdk (hdk_iff.1 h)
      obtain ⟨u₀, hu₀⟩ : ∃ u₀, (a + 1) % d = u₀ + 1 := ⟨(a + 1) % d - 1, by omega⟩
      have hlt : (a + 1) % d < d := Nat.mod_lt _ (by omega)
      rw [hu₀] at hW'
      have hnd := walkL_nodiv phi a u₀ (v - (u₀ + 1)) m
      have hsum : u₀ + (v - (u₀ + 1)) + 2 = d := by omega
      rw [hsum] at hnd
      have hnext := ih (d + 1) (by omega) (by omega)
      rw [show d + 1 - 1 = d by omega] at hnext
      have heqP : (∀ j ≤ k, d ≤ j → ¬ (j ∣ k ∧ j ∣ m)) ↔
          (∀ j ≤ k, d + 1 ≤ j → ¬ (j ∣ k ∧ j ∣ m)) := by
        constructor
        · intro h j hj2 hj1; exact h j hj2 (by omega)
        · intro h j hj2 hj1 ⟨hjk, hjm⟩
          rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt'
          · exact hdk hjk
          · exact h j hj2 (by omega) ⟨hjk, hjm⟩
      have hif : (if ∀ j ≤ k, d ≤ j → ¬ (j ∣ k ∧ j ∣ m) then 1 else 0) =
          (if ∀ j ≤ k, d + 1 ≤ j → ¬ (j ∣ k ∧ j ∣ m) then 1 else 0) := by
        by_cases hp : ∀ j ≤ k, d + 1 ≤ j → ¬ (j ∣ k ∧ j ∣ m)
        · rw [ite_eq_left (heqP.2 hp), ite_eq_left hp]
        · rw [ite_eq_right (fun h => hp (heqP.1 h)), ite_eq_right hp]
      rw [hv, hif]
      exact hW'.trans (hnd.trans hnext)

private theorem kLoop (n : ℕ) (hn : 3 ≤ n) :
    ∀ m' k, k + (m' + 1) = n → 2 ≤ k →
      Run M (trialCfg (totientAux n k) (k - 2) 0 1 (m' + 1))
        (subCfg (totientRec n) 0 (n - 1)) := by
  intro m'
  induction m' with
  | zero =>
    intro k hk hk2
    have hkn : k = n - 1 := by omega
    have hphi : 1 ≤ totientAux n k := totientAux_pos n k (by omega) hk2
    have hd := dLoop_step (totientAux n k) k 1 hphi hk2 le_rfl (k - 2) 2 (by omega) le_rfl
    have hiff : (∀ j ≤ k, 2 ≤ j → ¬ (j ∣ k ∧ j ∣ 1)) ↔ Nat.gcd k n = 1 := by
      rw [← gcd_sub_eq (by omega : k ≤ n), show n - k = 1 by omega,
        gcd_eq_one_iff_no_common_div hk2]
      exact ⟨fun h j h1 h2 => h j h2 h1, fun h j h2 h1 => h j h1 h2⟩
    have hif : (if ∀ j ≤ k, 2 ≤ j → ¬ (j ∣ k ∧ j ∣ 1) then 1 else 0) =
        (if Nat.gcd k n = 1 then 1 else 0) := by
      by_cases hg : Nat.gcd k n = 1
      · rw [ite_eq_left (hiff.2 hg), ite_eq_left hg]
      · rw [ite_eq_right (fun h => hg (hiff.1 h)), ite_eq_right hg]
    rw [hif, ← totientAux_succ, show k + 1 = n by omega, show (1 : ℕ) - 1 = 0 by rfl] at hd
    have hend := adv2_endN (totientRec n) k
    exact (hd.trans hend).trans (Run.eq (by rw [hkn]))
  | succ m' ih =>
    intro k hk hk2
    have hphi : 1 ≤ totientAux n k := totientAux_pos n k (by omega) hk2
    have hd :=
      dLoop_step (totientAux n k) k (m' + 2) hphi hk2 (by omega) (k - 2) 2 (by omega) le_rfl
    have hiff : (∀ j ≤ k, 2 ≤ j → ¬ (j ∣ k ∧ j ∣ m' + 2)) ↔ Nat.gcd k n = 1 := by
      rw [← gcd_sub_eq (by omega : k ≤ n), show n - k = m' + 2 by omega,
        gcd_eq_one_iff_no_common_div hk2]
      exact ⟨fun h j h1 h2 => h j h2 h1, fun h j h2 h1 => h j h1 h2⟩
    have hif : (if ∀ j ≤ k, 2 ≤ j → ¬ (j ∣ k ∧ j ∣ m' + 2) then 1 else 0) =
        (if Nat.gcd k n = 1 then 1 else 0) := by
      by_cases hg : Nat.gcd k n = 1
      · rw [ite_eq_left (hiff.2 hg), ite_eq_left hg]
      · rw [ite_eq_right (fun h => hg (hiff.1 h)), ite_eq_right hg]
    rw [hif, ← totientAux_succ, show m' + 2 - 1 = m' + 1 by omega] at hd
    obtain ⟨k'', rfl⟩ : ∃ k'', k = k'' + 2 := ⟨k - 2, by omega⟩
    have hadv := adv2_nextK (totientAux n (k'' + 2 + 1)) k'' m'
    have hnext := ih (k'' + 2 + 1) (by omega) (by omega)
    rw [show k'' + 2 + 1 - 2 = k'' + 1 by omega] at hnext
    exact hd.trans (hadv.trans hnext)

/-! ## Right-to-Left Subtraction & Lehmer Divisibility Test (`states 35..47`) -/

private theorem sub_step (a b w : ℕ) :
    Run M (subCfg (a + 1) b (w + 1)) (subCfg a (b + 1) w) := by
  unfold subCfg
  rw [ones_succ a, mkL_cons]
  apply Run.step (s35_1 _ _)
  apply Run.sweep (sw36 b _ _)
  rw [mk'_cons]
  apply Run.step (s36_0 _ _)
  apply Run.sweep (sw37 (w + 1) _ _)
  rw [mk'_B0]
  apply Run.step (s37_0 _ _)
  rw [ones_succ w, mkL_cons, B0_cons_zero]
  apply Run.step (s32_1 _ _)
  rw [B0_cons_zero]
  apply Run.sweep (sw38 w _ _)
  rw [mkL_cons]
  apply Run.step (s38_0 _ _)
  apply Run.sweep (sw39 b _ _)
  rw [mkL_cons]
  apply Run.step (s39_0 _ _)
  rw [ones_succ b]
  exact Run.refl _

private theorem sub_all (r : ℕ) :
    ∀ a b, Run M (subCfg a b (a + r)) (subCfg 0 (a + b) r) := by
  intro a
  induction a with
  | zero =>
    intro b
    rw [Nat.zero_add, Nat.zero_add]
    exact Run.refl _
  | succ a ih =>
    intro b
    rw [Nat.succ_add]
    have h1 := sub_step a b (a + r)
    have h2 := ih (b + 1)
    rw [show a + (b + 1) = a + 1 + b by omega] at h2
    exact h1.trans h2

private theorem sub_to_walkR (phi' r : ℕ) :
    Run M (subCfg 0 (phi' + 1) r) (walkRCfg B0 0 phi' 0 r) := by
  unfold subCfg
  rw [ones_zero, mkL_B0]
  apply Run.step (s35_0 _ _)
  rw [B0_cons_zero, ones_succ phi', mk'_cons]
  apply Run.step (s0_1 _ _)
  rw [B0_cons_zero]
  apply Run.sweep (sw13 phi' _ _)
  rw [mk'_cons]
  apply Run.step (s13_0 _ _)
  unfold walkRCfg fieldL
  rw [ones_zero, ones_zero, B0_cons_zero]
  exact Run.refl _

/-- Prime case (`r = 0`, `phi = n - 1`): restores `1^(n - 1)` and advances to `stageCfg (n + 1)`. -/
private theorem lehmer_prime (phi' : ℕ) :
    Run1 M (walkRCfg B0 0 phi' 0 0) (stageCfg (phi' + 3)) := by
  unfold walkRCfg fieldL
  rw [ones_zero, ones_zero, B0_cons_zero, mk'_B0]
  have h1 := s14_0 ((ones phi' B0).cons 0) B0
  rw [mkL_cons, B0_cons_zero] at h1
  have h2 := s21_0 (ones phi' B0) B0
  rw [B0_cons_zero] at h2
  have h3 := sw40 phi' B0 B0
  rw [mkL_B0] at h3
  have h4 := s40_0 B0 (ones phi' B0)
  rw [mkL_B0, ← ones_succ phi'] at h4
  have h5 := builder_to_stage (phi' + 1)
  exact Run1.of_step h1 (Run.step h2 (Run.sweep h3 (Run.step h4 h5.run)))

/-- Composite halting case (`r > 0`, `phi ∣ r`): reaches `haltCfg phi r` at `(47, 0)`. -/
private theorem lehmer_halt (phi' r' : ℕ) :
    Run M ⟨24, mkL B0 (ones (phi' + 1) ((ones (r' + 1) B0).cons 0))⟩
      (haltCfg (phi' + 1) (r' + 1)) := by
  rw [mkL_B0]
  apply Run.step (s24_0 _ _)
  rw [mkL_B0]
  apply Run.step (s28_0 _ _)
  rw [mkL_B0]
  exact Run.refl _

/-- Composite non-dividing case (`r > 0`, `¬ phi ∣ r`): restores `1^(phi + r)` and advances to
`stageCfg (phi + r + 2)`. -/
private theorem lehmer_nondiv (u' v' r' : ℕ) :
    Run1 M ⟨24, mkL (ones (u' + 1) B0) (ones (v' + 1) ((ones (r' + 1) B0).cons 0))⟩
      (stageCfg (u' + v' + r' + 5)) := by
  rw [ones_succ u', mkL_cons]
  apply Run1.of_step (s24_1 _ _)
  apply Run.sweep (sw10 u' _ _)
  rw [mkL_B0]
  apply Run.step (s10_0 _ _)
  rw [mkL_B0]
  apply Run.step (s11_0 _ _)
  rw [mkL_B0]
  apply Run.step (s25_0 _ _)
  rw [B0_cons_zero, mk'_cons]
  apply Run.step (s41_0 _ _)
  rw [B0_cons_zero, mk'_cons]
  apply Run.step (s41_0 _ _)
  rw [B0_cons_zero]
  have hF : ones u' ((ones (v' + 1) ((ones (r' + 1) B0).cons 0)).cons 1) =
      ones (u' + v' + 2) ((ones (r' + 1) B0).cons 0) := by
    rw [← ones_succ (v' + 1), ← ones_add, show u' + (v' + 1 + 1) = u' + v' + 2 by omega]
  rw [hF, ones_succ (u' + v' + 1), mk'_cons]
  apply Run.step (s41_1 _ _)
  rw [B0_cons_zero]
  apply Run.sweep (sw42 (u' + v' + 1) _ _)
  rw [mk'_cons]
  apply Run.step (s42_0 _ _)
  apply Run.sweep (sw43 (u' + v' + 1) _ _)
  rw [mkL_B0]
  have hR : ones (u' + v' + 1) ((ones (r' + 1) B0).cons 1) =
      ones (u' + v' + r' + 3) B0 := by
    rw [← ones_succ (r' + 1), ← ones_add,
      show u' + v' + 1 + (r' + 1 + 1) = u' + v' + r' + 3 by omega]
  rw [hR]
  exact (builder_to_stage (u' + v' + r' + 3)).run

/-! ## One Full Stage `n → Halt` or `n → n + 1` -/

/-- Predicate expressing that `n` is a Lehmer counterexample (choice-free via `totientRec`). -/
def IsLehmerCounterexampleRec (n : ℕ) : Prop :=
  1 < n ∧ totientRec n < n - 1 ∧ totientRec n ∣ n - 1

/-- Outcome of one stage `n ≥ 3` from `stageCfg n`. -/
private theorem stage_outcome (n : ℕ) (hn : 3 ≤ n) :
    (IsLehmerCounterexampleRec n →
      Run M (stageCfg n) (haltCfg (totientRec n) (n - 1 - totientRec n))) ∧
    (¬ IsLehmerCounterexampleRec n → Run1 M (stageCfg n) (stageCfg (n + 1))) := by
  have hphi_pos : 1 ≤ totientRec n := totientRec_pos n (by omega)
  have hphi_le : totientRec n ≤ n - 1 := totientRec_le_pred n (by omega)
  obtain ⟨phi', hphi'⟩ : ∃ phi', totientRec n = phi' + 1 := ⟨totientRec n - 1, by omega⟩
  have hk_run : Run M (stageCfg n) (subCfg (totientRec n) 0 (n - 1)) := by
    have hk := kLoop n hn (n - 3) 2 (by omega) le_rfl
    rw [totientAux_two n (by omega)] at hk
    unfold stageCfg
    rw [show n - 3 + 1 = n - 2 by omega] at hk
    exact hk
  have hsub : Run M (subCfg (totientRec n) 0 (n - 1))
      (walkRCfg B0 0 phi' 0 (n - 1 - totientRec n)) := by
    have hs := sub_all (n - 1 - totientRec n) (totientRec n) 0
    rw [show totientRec n + (n - 1 - totientRec n) = n - 1 by omega, Nat.add_zero] at hs
    rw [hphi'] at hs ⊢
    exact hs.trans (sub_to_walkR phi' (n - 1 - (phi' + 1)))
  have hbase : Run M (stageCfg n) (walkRCfg B0 0 phi' 0 (n - 1 - totientRec n)) :=
    hk_run.trans hsub
  rcases hrc : n - 1 - totientRec n with _ | r'
  · -- Prime case: `r = 0`, so `totientRec n = n - 1`
    have hnot : ¬ IsLehmerCounterexampleRec n := by
      rintro ⟨_, hlt, _⟩; omega
    refine ⟨fun h => absurd h hnot, fun _ => ?_⟩
    rw [hrc] at hbase
    have hp := lehmer_prime phi'
    rw [show phi' + 3 = n + 1 by omega] at hp
    exact hbase.trans_run1 hp
  · -- Composite case: `r = r' + 1 > 0`, so `totientRec n < n - 1`
    have hlt : totientRec n < n - 1 := by omega
    rw [hrc] at hbase
    have hB0 : (B0 : ListBlank (Fin 2)) = B0.cons 0 := B0_cons_zero.symm
    obtain ⟨u', v', huv', hmod, hWR⟩ :=
      walkR_all B0 phi' (r' + 1) 0 0 phi' (by omega)
    rw [Nat.zero_add, ← hB0] at hWR
    have hEX := walkR_exit_pos B0 u' v' r'
    have hdvd_iff : u' = 0 ↔ totientRec n ∣ n - 1 := by
      have hsub_dvd : totientRec n ∣ n - 1 ↔ totientRec n ∣ r' + 1 := by
        have heq : n - 1 = totientRec n + (r' + 1) := by omega
        rw [heq, Nat.dvd_add_self_left]
      rw [hsub_dvd, hphi']
      exact eq_zero_of_add_mod_eq_zero (by omega) hmod
    cases u' with
    | zero =>
      have hdvd : totientRec n ∣ n - 1 := hdvd_iff.1 rfl
      have hyes : IsLehmerCounterexampleRec n := ⟨by omega, hlt, hdvd⟩
      refine ⟨fun _ => ?_, fun h => absurd hyes h⟩
      have hv' : v' = phi' := by omega
      rw [hv'] at hWR hEX
      rw [ones_zero] at hEX
      have hh := lehmer_halt phi' r'
      rw [hphi']
      exact hbase.trans (hWR.trans (hEX.trans hh))
    | succ u₀ =>
      have hndvd : ¬ totientRec n ∣ n - 1 := fun h => by have := hdvd_iff.2 h; omega
      have hnot : ¬ IsLehmerCounterexampleRec n := fun ⟨_, _, h⟩ => hndvd h
      refine ⟨fun h => absurd h hnot, fun _ => ?_⟩
      have hnd := lehmer_nondiv u₀ v' r'
      rw [show u₀ + v' + r' + 5 = n + 1 by clear hdvd_iff; omega] at hnd
      exact (hbase.trans (hWR.trans hEX)).trans_run1 hnd

/-! ## Constructive Halting Equivalence (`["propext", "Quot.sound"]`) -/

private def ClearBelow (i : ℕ) : Prop :=
  ∀ j < i, ¬ IsLehmerCounterexampleRec (3 + j)

private def dec_isLehmer (n : ℕ) : Decidable (IsLehmerCounterexampleRec n) := by
  unfold IsLehmerCounterexampleRec
  infer_instance

private theorem clearBelow_or_witness (i : ℕ) :
    ClearBelow i ∨ ∃ j < i, IsLehmerCounterexampleRec (3 + j) := by
  induction i with
  | zero => exact Or.inl fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ i ih =>
    rcases ih with hc | ⟨j, hj, hw⟩
    · cases dec_isLehmer (3 + i) with
      | isFalse h =>
        refine Or.inl fun j hj => ?_
        rcases Nat.lt_or_ge j i with hji | hji
        · exact hc j hji
        · rw [show j = i by omega]; exact h
      | isTrue h => exact Or.inr ⟨i, Nat.lt_succ_self i, h⟩
    · exact Or.inr ⟨j, by omega, hw⟩

private theorem reach_stage (i : ℕ) (hc : ClearBelow i) :
    ∃ t, i ≤ t ∧ nSteps M t init = some (stageCfg (3 + i)) := by
  induction i with
  | zero => exact ⟨16, by omega, boot_16⟩
  | succ i ih =>
    obtain ⟨t, hti, ht⟩ := ih fun j hj => hc j (by omega)
    have hstep := (stage_outcome (3 + i) (by omega)).2 (hc i (Nat.lt_succ_self i))
    rw [show 3 + i + 1 = 3 + (i + 1) by omega] at hstep
    obtain ⟨k, hk, hrun⟩ := hstep
    exact ⟨t + k, by omega, nSteps_bind_eq ht hrun⟩

private theorem least_witness (i : ℕ) (h : IsLehmerCounterexampleRec (3 + i)) :
    ∃ j, ClearBelow j ∧ IsLehmerCounterexampleRec (3 + j) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases clearBelow_or_witness i with hc | ⟨j, hj, hw⟩
    · exact ⟨i, hc, h⟩
    · exact ih j hj hw

/-- **Constructive halting equivalence** (free of `Classical.choice`): `lehmer_totient_48` halts
on the all-blank tape if and only if some integer `n > 1` satisfies `totientRec n < n - 1` and
`totientRec n ∣ n - 1`. -/
theorem halts_iff_exists_totientRec :
    ConjectureMachines.Halts lehmerTotient48 ↔
      ∃ n : ℕ, 1 < n ∧ totientRec n < n - 1 ∧ totientRec n ∣ n - 1 := by
  unfold ConjectureMachines.Halts
  constructor
  · intro hdom
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨b, hb⟩ := hdom
    rw [mem_eval'] at hb
    obtain ⟨hreach, hnone⟩ := hb
    obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
    rcases clearBelow_or_witness (k + 1) with hc | ⟨j, -, hw⟩
    · obtain ⟨t, hkt, ht⟩ := reach_stage (k + 1) hc
      rw [nSteps_eq_none_of_step_none t hk hnone (by omega)] at ht
      cases ht
    · exact ⟨3 + j, hw⟩
  · rintro ⟨n, hn1, hlt, hdvd⟩
    have hn3 : 3 ≤ n := by
      rcases n with _ | _ | _ | n'
      · omega
      · omega
      · exfalso
        have h2 : totientRec 2 = 1 := totientAux_two 2 le_rfl
        rw [h2] at hlt
        omega
      · omega
    obtain ⟨i, rfl⟩ : ∃ i, n = 3 + i := ⟨n - 3, by omega⟩
    obtain ⟨j, hc, hw⟩ := least_witness i ⟨hn1, hlt, hdvd⟩
    obtain ⟨t, -, ht⟩ := reach_stage j hc
    obtain ⟨s, hs⟩ := (stage_outcome (3 + j) (by omega)).1 hw
    rw [Part.dom_iff_mem]
    exact ⟨haltCfg (totientRec (3 + j)) (3 + j - 1 - totientRec (3 + j)),
      mem_eval'.mpr ⟨nSteps_reaches (nSteps_bind_eq ht hs), step_haltCfg _ _⟩⟩

/-! ## Bridge to Mathlib's `Nat.totient` -/

theorem totientAux_eq_card_filter (n m : ℕ) :
    totientAux n m = ((Finset.range m).filter (fun k => Nat.Coprime n k)).card := by
  induction m with
  | zero => simp [totientAux]
  | succ m ih =>
    rw [totientAux_succ, Finset.range_add_one, Finset.filter_insert]
    have hmem : m ∉ (Finset.range m).filter (fun k => Nat.Coprime n k) := by
      simp
    have hcop : Nat.Coprime n m ↔ Nat.gcd m n = 1 := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    by_cases h : Nat.gcd m n = 1
    · rw [ite_eq_left h, ite_eq_left (hcop.2 h), Finset.card_insert_of_notMem hmem, ih]
    · rw [ite_eq_right h, ite_eq_right (fun hc => h (hcop.1 hc)), ih, Nat.add_zero]

/-- `totientRec n` agrees with Mathlib's `Nat.totient n` for every `n : ℕ`. -/
theorem totientRec_eq_totient (n : ℕ) : totientRec n = Nat.totient n := by
  unfold totientRec Nat.totient
  exact totientAux_eq_card_filter n n

/-- `lehmer_totient_48` halts on the all-blank tape if and only if there exists a composite
integer `n > 1` with `Nat.totient n ∣ n - 1`. -/
theorem halts_iff_exists_counterexample :
    ConjectureMachines.Halts lehmerTotient48 ↔
      ∃ n : ℕ, 1 < n ∧ ¬ n.Prime ∧ Nat.totient n ∣ n - 1 := by
  rw [halts_iff_exists_totientRec]
  refine exists_congr fun n => and_congr_right fun hn => ?_
  rw [totientRec_eq_totient]
  have hle : Nat.totient n ≤ n - 1 := by
    rw [← totientRec_eq_totient]
    exact totientRec_le_pred n (by omega)
  have hprime_iff : Nat.totient n = n - 1 ↔ n.Prime := Nat.totient_eq_iff_prime (by omega)
  constructor
  · rintro ⟨hlt, hdvd⟩
    exact ⟨fun hp => by have := hprime_iff.2 hp; omega, hdvd⟩
  · rintro ⟨hnp, hdvd⟩
    refine ⟨?_, hdvd⟩
    have hne : Nat.totient n ≠ n - 1 := fun heq => hnp (hprime_iff.1 heq)
    omega

end ConjectureMachines.LehmerTotient48
