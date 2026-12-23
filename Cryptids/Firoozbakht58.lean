/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Core12
public import Cryptids.Propositions

/-!
# Firoozbakht58

A 58-state, 2-symbol blank-tape Turing machine `firoozbakht_58` that halts on the blank tape if and
only if Firoozbakht's conjecture is false: there exists `n : ℕ` with
`(nthPrime n) ^ (n + 2) ≤ (nthPrime (n + 1)) ^ (n + 1)`, where `nthPrime 0 = 2, nthPrime 1 = 3, …`
is the sequence of primes.

This file proves the choice-free halting characterization `halts_firoozbakht58_iff` (depending only
on `propext` and `Quot.sound`). `Cryptids/Semantics/Firoozbakht58.lean` connects `nthPrime` to
`Nat.nth Nat.Prime` and proves `Halts firoozbakht58 ↔ ¬ FiroozbakhtConjecture`.

## Machine Layout

States `0`–`57` of `artifacts/firoozbakht_58/machine.txt` are:
- `0..2`: blank-tape self-boot (`B0, B1, B2`), reaching stage `0` in `10` steps.
- `3..14`: the 12-state downward primality core of `Cryptids/Core12.lean`
  (`M, G, H, I, L, F, B, A, K, N, D, E`), with `(K, 0)`, `(D, 0)`, `(E, 0)` used by the outer loop.
- `15..20`: next-prime search and left-shifting the exponent block `1^(n+3)`
  (`V, S_sh1, S_erM, S_addM, S_retM, S_retQ`).
- `21..30`: shared `Kurepa18`-style unary multiplication core (`S1, S2, EC, R1, L0, L1, LNa, LNb,
  L1_x, L1_chk`).
- `31..39`: merge `1^v 0 1^w → 1^(x*v)` and exponent-block loop (`X_chk, M_mgS, M_mgV, M_mgW,
  M_erW, M_mH, M_mChk, M_goM, M_sk1`).
- `40..47`: end-of-exponentiation dispatch and Call 1 → `Core12` handoff (`F_rP, F_chkS, F_br,
  F_c1B, F_e1, F_e2, F_lB, F_lP`).
- `48..54`: 4-state middle-out comparison `1^B` vs `1^A` and wipe (`C_go0, C_L, C_chkB, C_R,
  C_chkA, C_w0, C_wB`), with the unique halting transition at `(C_chkB, 0)`.
- `55..57`: prime exit → Call 2 setup (`Q_lM, Q_sk1, Q_sk2`).
-/

@[expose] public section

namespace ConjectureMachines.Firoozbakht58

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The 58-state Firoozbakht Turing machine (`firoozbakht_58`), loaded from
`artifacts/firoozbakht_58/machine.txt` in `Machines.lean`. -/
abbrev firoozbakht58 : Machine 58 2 := Machines.firoozbakht58

/-! ## State names -/

abbrev qB0 : Fin 58 := 0
abbrev qB1 : Fin 58 := 1
abbrev qB2 : Fin 58 := 2
abbrev qM : Fin 58 := 3
abbrev qG : Fin 58 := 4
abbrev qH : Fin 58 := 5
abbrev qI : Fin 58 := 6
abbrev qL : Fin 58 := 7
abbrev qF : Fin 58 := 8
abbrev qB : Fin 58 := 9
abbrev qA : Fin 58 := 10
abbrev qK : Fin 58 := 11
abbrev qN : Fin 58 := 12
abbrev qD : Fin 58 := 13
abbrev qE : Fin 58 := 14
abbrev qV : Fin 58 := 15
abbrev qS_sh1 : Fin 58 := 16
abbrev qS_erM : Fin 58 := 17
abbrev qS_addM : Fin 58 := 18
abbrev qS_retM : Fin 58 := 19
abbrev qS_retQ : Fin 58 := 20
abbrev qS1 : Fin 58 := 21
abbrev qS2 : Fin 58 := 22
abbrev qEC : Fin 58 := 23
abbrev qR1 : Fin 58 := 24
abbrev qL0 : Fin 58 := 25
abbrev qL1 : Fin 58 := 26
abbrev qLNa : Fin 58 := 27
abbrev qLNb : Fin 58 := 28
abbrev qL1_x : Fin 58 := 29
abbrev qL1_chk : Fin 58 := 30
abbrev qX_chk : Fin 58 := 31
abbrev qM_mgS : Fin 58 := 32
abbrev qM_mgV : Fin 58 := 33
abbrev qM_mgW : Fin 58 := 34
abbrev qM_erW : Fin 58 := 35
abbrev qM_mH : Fin 58 := 36
abbrev qM_mChk : Fin 58 := 37
abbrev qM_goM : Fin 58 := 38
abbrev qM_sk1 : Fin 58 := 39
abbrev qF_rP : Fin 58 := 40
abbrev qF_chkS : Fin 58 := 41
abbrev qF_br : Fin 58 := 42
abbrev qF_c1B : Fin 58 := 43
abbrev qF_e1 : Fin 58 := 44
abbrev qF_e2 : Fin 58 := 45
abbrev qF_lB : Fin 58 := 46
abbrev qF_lP : Fin 58 := 47
abbrev qC_go0 : Fin 58 := 48
abbrev qC_L : Fin 58 := 49
abbrev qC_chkB : Fin 58 := 50
abbrev qC_R : Fin 58 := 51
abbrev qC_chkA : Fin 58 := 52
abbrev qC_w0 : Fin 58 := 53
abbrev qC_wB : Fin 58 := 54
abbrev qQ_lM : Fin 58 := 55
abbrev qQ_sk1 : Fin 58 := 56
abbrev qQ_sk2 : Fin 58 := 57

/-! ## Core12 instance -/

def core : Core firoozbakht58 where
  qM := qM; qG := qG; qH := qH; qI := qI; qL := qL; qF := qF
  qB := qB; qA := qA; qK := qK; qN := qN; qD := qD; qE := qE
  cM0 := rfl; cM1 := rfl; cG0 := rfl; cG1 := rfl; cH0 := rfl; cH1 := rfl
  cI0 := rfl; cI1 := rfl; cL0 := rfl; cL1 := rfl; cF0 := rfl; cF1 := rfl
  cB0 := rfl; cB1 := rfl; cA0 := rfl; cA1 := rfl; cK1 := rfl; cN0 := rfl
  cN1 := rfl; cD1 := rfl; cE1 := rfl

/-! ## Step lemmas -/

theorem sB0_0 (L R) : step firoozbakht58 ⟨qB0, ⟨0, L, R⟩⟩ = some ⟨qB1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sB0_1 (L R) : step firoozbakht58 ⟨qB0, ⟨1, L, R⟩⟩ = some ⟨qQ_sk1, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sB1_0 (L R) : step firoozbakht58 ⟨qB1, ⟨0, L, R⟩⟩ = some ⟨qB0, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sB1_1 (L R) : step firoozbakht58 ⟨qB1, ⟨1, L, R⟩⟩ = some ⟨qB2, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sB2_0 (L R) : step firoozbakht58 ⟨qB2, ⟨0, L, R⟩⟩ = some ⟨qS_erM, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sB2_1 (L R) : step firoozbakht58 ⟨qB2, ⟨1, L, R⟩⟩ = some ⟨qB2, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

theorem sK_0 (L R) : step firoozbakht58 ⟨qK, ⟨0, L, R⟩⟩ = some ⟨qV, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sD_0 (L R) : step firoozbakht58 ⟨qD, ⟨0, L, R⟩⟩ = some ⟨qM_sk1, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sE_0 (L R) : step firoozbakht58 ⟨qE, ⟨0, L, R⟩⟩ = some ⟨qS_retQ, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R

theorem sV_0 (L R) : step firoozbakht58 ⟨qV, ⟨0, L, R⟩⟩ = some ⟨qQ_lM, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sV_1 (L R) : step firoozbakht58 ⟨qV, ⟨1, L, R⟩⟩ = some ⟨qF_chkS, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sS_sh1_0 (L R) : step firoozbakht58 ⟨qS_sh1, ⟨0, L, R⟩⟩ = some ⟨qS_erM, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sS_sh1_1 (L R) : step firoozbakht58 ⟨qS_sh1, ⟨1, L, R⟩⟩ = some ⟨qS_sh1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sS_erM_0 (L R) : step firoozbakht58 ⟨qS_erM, ⟨0, L, R⟩⟩ =
    some ⟨qF_e1, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sS_erM_1 (L R) : step firoozbakht58 ⟨qS_erM, ⟨1, L, R⟩⟩ =
    some ⟨qS_addM, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sS_addM_0 (L R) : step firoozbakht58 ⟨qS_addM, ⟨0, L, R⟩⟩ =
    some ⟨qS_retM, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sS_addM_1 (L R) : step firoozbakht58 ⟨qS_addM, ⟨1, L, R⟩⟩ =
    some ⟨qS_addM, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sS_retM_0 (L R) : step firoozbakht58 ⟨qS_retM, ⟨0, L, R⟩⟩ =
    some ⟨qE, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sS_retM_1 (L R) : step firoozbakht58 ⟨qS_retM, ⟨1, L, R⟩⟩ =
    some ⟨qS_retM, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sS_retQ_0 (L R) : step firoozbakht58 ⟨qS_retQ, ⟨0, L, R⟩⟩ = some ⟨qD, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sS_retQ_1 (L R) : step firoozbakht58 ⟨qS_retQ, ⟨1, L, R⟩⟩ =
    some ⟨qS_retQ, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

theorem sS1_0 (L R) : step firoozbakht58 ⟨qS1, ⟨0, L, R⟩⟩ = some ⟨qS2, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sS1_1 (L R) : step firoozbakht58 ⟨qS1, ⟨1, L, R⟩⟩ = some ⟨qS1, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sS2_0 (L R) : step firoozbakht58 ⟨qS2, ⟨0, L, R⟩⟩ = some ⟨qEC, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sS2_1 (L R) : step firoozbakht58 ⟨qS2, ⟨1, L, R⟩⟩ = some ⟨qS2, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sEC_0 (L R) : step firoozbakht58 ⟨qEC, ⟨0, L, R⟩⟩ = some ⟨qR1, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sEC_1 (L R) : step firoozbakht58 ⟨qEC, ⟨1, L, R⟩⟩ = some ⟨qS1, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sR1_0 (L R) : step firoozbakht58 ⟨qR1, ⟨0, L, R⟩⟩ = some ⟨qL0, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sR1_1 (L R) : step firoozbakht58 ⟨qR1, ⟨1, L, R⟩⟩ = some ⟨qLNa, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sL0_0 (L R) : step firoozbakht58 ⟨qL0, ⟨0, L, R⟩⟩ = some ⟨qL1, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sL0_1 (L R) : step firoozbakht58 ⟨qL0, ⟨1, L, R⟩⟩ = some ⟨qL0, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sL1_0 (L R) : step firoozbakht58 ⟨qL1, ⟨0, L, R⟩⟩ = some ⟨qEC, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sL1_1 (L R) : step firoozbakht58 ⟨qL1, ⟨1, L, R⟩⟩ = some ⟨qL1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sLNa_0 (L R) : step firoozbakht58 ⟨qLNa, ⟨0, L, R⟩⟩ = some ⟨qLNb, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sLNa_1 (L R) : step firoozbakht58 ⟨qLNa, ⟨1, L, R⟩⟩ = some ⟨qLNa, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sLNb_0 (L R) : step firoozbakht58 ⟨qLNb, ⟨0, L, R⟩⟩ = some ⟨qL1_x, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sLNb_1 (L R) : step firoozbakht58 ⟨qLNb, ⟨1, L, R⟩⟩ = some ⟨qLNb, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sL1_x_0 (L R) : step firoozbakht58 ⟨qL1_x, ⟨0, L, R⟩⟩ = some ⟨qL1_chk, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sL1_x_1 (L R) : step firoozbakht58 ⟨qL1_x, ⟨1, L, R⟩⟩ = some ⟨qL1_x, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sL1_chk_0 (L R) : step firoozbakht58 ⟨qL1_chk, ⟨0, L, R⟩⟩ =
    some ⟨qM_mH, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sL1_chk_1 (L R) : step firoozbakht58 ⟨qL1_chk, ⟨1, L, R⟩⟩ =
    some ⟨qM_erW, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

theorem sX_chk_0 (L R) : step firoozbakht58 ⟨qX_chk, ⟨0, L, R⟩⟩ =
    some ⟨qM_mgS, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sX_chk_1 (L R) : step firoozbakht58 ⟨qX_chk, ⟨1, L, R⟩⟩ =
    some ⟨qS1, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sM_mgS_0 (L R) : step firoozbakht58 ⟨qM_mgS, ⟨0, L, R⟩⟩ =
    some ⟨qM_mgV, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sM_mgS_1 (L R) : step firoozbakht58 ⟨qM_mgS, ⟨1, L, R⟩⟩ =
    some ⟨qM_mgS, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sM_mgV_0 (L R) : step firoozbakht58 ⟨qM_mgV, ⟨0, L, R⟩⟩ =
    some ⟨qM_mgW, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sM_mgV_1 (L R) : step firoozbakht58 ⟨qM_mgV, ⟨1, L, R⟩⟩ =
    some ⟨qM_mgV, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sM_mgW_0 (L R) : step firoozbakht58 ⟨qM_mgW, ⟨0, L, R⟩⟩ = some ⟨qM_erW, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sM_mgW_1 (L R) : step firoozbakht58 ⟨qM_mgW, ⟨1, L, R⟩⟩ =
    some ⟨qM_mgW, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sM_erW_0 (L R) : step firoozbakht58 ⟨qM_erW, ⟨0, L, R⟩⟩ =
    some ⟨qX_chk, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sM_erW_1 (L R) : step firoozbakht58 ⟨qM_erW, ⟨1, L, R⟩⟩ = some ⟨qLNa, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sM_mH_0 (L R) : step firoozbakht58 ⟨qM_mH, ⟨0, L, R⟩⟩ =
    some ⟨qM_mChk, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sM_mH_1 (L R) : step firoozbakht58 ⟨qM_mH, ⟨1, L, R⟩⟩ = some ⟨qM_mH, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sM_mChk_0 (L R) : step firoozbakht58 ⟨qM_mChk, ⟨0, L, R⟩⟩ =
    some ⟨qM_sk1, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sM_mChk_1 (L R) : step firoozbakht58 ⟨qM_mChk, ⟨1, L, R⟩⟩ =
    some ⟨qM_goM, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sM_goM_0 (L R) : step firoozbakht58 ⟨qM_goM, ⟨0, L, R⟩⟩ =
    some ⟨qD, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sM_goM_1 (L R) : step firoozbakht58 ⟨qM_goM, ⟨1, L, R⟩⟩ =
    some ⟨qM_goM, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sM_sk1_0 (L R) : step firoozbakht58 ⟨qM_sk1, ⟨0, L, R⟩⟩ =
    some ⟨qF_rP, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sM_sk1_1 (L R) : step firoozbakht58 ⟨qM_sk1, ⟨1, L, R⟩⟩ =
    some ⟨qX_chk, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

theorem sF_rP_0 (L R) : step firoozbakht58 ⟨qF_rP, ⟨0, L, R⟩⟩ =
    some ⟨qF_chkS, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sF_rP_1 (L R) : step firoozbakht58 ⟨qF_rP, ⟨1, L, R⟩⟩ =
    some ⟨qF_rP, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sF_chkS_0 (L R) : step firoozbakht58 ⟨qF_chkS, ⟨0, L, R⟩⟩ =
    some ⟨qS_sh1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sF_chkS_1 (L R) : step firoozbakht58 ⟨qF_chkS, ⟨1, L, R⟩⟩ =
    some ⟨qF_br, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sF_br_0 (L R) : step firoozbakht58 ⟨qF_br, ⟨0, L, R⟩⟩ =
    some ⟨qF_c1B, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sF_br_1 (L R) : step firoozbakht58 ⟨qF_br, ⟨1, L, R⟩⟩ =
    some ⟨qC_go0, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sF_c1B_0 (L R) : step firoozbakht58 ⟨qF_c1B, ⟨0, L, R⟩⟩ = some ⟨qF_e1, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sF_c1B_1 (L R) : step firoozbakht58 ⟨qF_c1B, ⟨1, L, R⟩⟩ =
    some ⟨qF_c1B, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sF_e1_0 (L R) : step firoozbakht58 ⟨qF_e1, ⟨0, L, R⟩⟩ =
    some ⟨qF_e2, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sF_e1_1 (L R) : step firoozbakht58 ⟨qF_e1, ⟨1, L, R⟩⟩ = some ⟨qF_e2, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sF_e2_0 (L R) : step firoozbakht58 ⟨qF_e2, ⟨0, L, R⟩⟩ = some ⟨qLNa, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sF_e2_1 (L R) : step firoozbakht58 ⟨qF_e2, ⟨1, L, R⟩⟩ = some ⟨qF_lB, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sF_lB_0 (L R) : step firoozbakht58 ⟨qF_lB, ⟨0, L, R⟩⟩ = some ⟨qF_lP, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sF_lB_1 (L R) : step firoozbakht58 ⟨qF_lB, ⟨1, L, R⟩⟩ = some ⟨qF_lB, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sF_lP_0 (L R) : step firoozbakht58 ⟨qF_lP, ⟨0, L, R⟩⟩ = some ⟨qS_sh1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sF_lP_1 (L R) : step firoozbakht58 ⟨qF_lP, ⟨1, L, R⟩⟩ = some ⟨qF_lP, mkL L (R.cons 1)⟩ :=
  stepL rfl L R

theorem sC_go0_0 (L R) : step firoozbakht58 ⟨qC_go0, ⟨0, L, R⟩⟩ = some ⟨qC_L, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sC_go0_1 (L R) : step firoozbakht58 ⟨qC_go0, ⟨1, L, R⟩⟩ =
    some ⟨qC_go0, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sC_L_0 (L R) : step firoozbakht58 ⟨qC_L, ⟨0, L, R⟩⟩ = some ⟨qC_L, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sC_L_1 (L R) : step firoozbakht58 ⟨qC_L, ⟨1, L, R⟩⟩ = some ⟨qC_chkB, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sC_chkB_0 (L R : ListBlank (Fin 2)) : step firoozbakht58 ⟨qC_chkB, ⟨0, L, R⟩⟩ = none :=
  stepN rfl L R
theorem sC_chkB_1 (L R) : step firoozbakht58 ⟨qC_chkB, ⟨1, L, R⟩⟩ =
    some ⟨qC_R, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sC_R_0 (L R) : step firoozbakht58 ⟨qC_R, ⟨0, L, R⟩⟩ = some ⟨qC_R, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sC_R_1 (L R) : step firoozbakht58 ⟨qC_R, ⟨1, L, R⟩⟩ =
    some ⟨qC_chkA, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sC_chkA_0 (L R) : step firoozbakht58 ⟨qC_chkA, ⟨0, L, R⟩⟩ =
    some ⟨qC_w0, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sC_chkA_1 (L R) : step firoozbakht58 ⟨qC_chkA, ⟨1, L, R⟩⟩ = some ⟨qC_L, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sC_w0_0 (L R) : step firoozbakht58 ⟨qC_w0, ⟨0, L, R⟩⟩ = some ⟨qC_w0, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sC_w0_1 (L R) : step firoozbakht58 ⟨qC_w0, ⟨1, L, R⟩⟩ = some ⟨qC_wB, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sC_wB_0 (L R) : step firoozbakht58 ⟨qC_wB, ⟨0, L, R⟩⟩ =
    some ⟨qS_erM, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sC_wB_1 (L R) : step firoozbakht58 ⟨qC_wB, ⟨1, L, R⟩⟩ = some ⟨qC_wB, mkL L (R.cons 0)⟩ :=
  stepL rfl L R

theorem sQ_lM_0 (L R) : step firoozbakht58 ⟨qQ_lM, ⟨0, L, R⟩⟩ =
    some ⟨qQ_sk1, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sQ_lM_1 (L R) : step firoozbakht58 ⟨qQ_lM, ⟨1, L, R⟩⟩ = some ⟨qQ_lM, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sQ_sk1_0 (L R) : step firoozbakht58 ⟨qQ_sk1, ⟨0, L, R⟩⟩ =
    some ⟨qQ_sk2, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sQ_sk1_1 (L R) : step firoozbakht58 ⟨qQ_sk1, ⟨1, L, R⟩⟩ =
    some ⟨qQ_sk2, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sQ_sk2_0 (L R) : step firoozbakht58 ⟨qQ_sk2, ⟨0, L, R⟩⟩ =
    some ⟨qB1, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sQ_sk2_1 (L R) : step firoozbakht58 ⟨qQ_sk2, ⟨1, L, R⟩⟩ =
    some ⟨qM_mChk, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

/-! ## Sweep lemmas -/

theorem swS_sh1 (k L R) :
    nSteps firoozbakht58 k ⟨qS_sh1, mkL (rep 1 k L) R⟩ = some ⟨qS_sh1, mkL L (rep 1 k R)⟩ :=
  sweepL sS_sh1_1 k L R
theorem swS_addM (k L R) :
    nSteps firoozbakht58 k ⟨qS_addM, mkL (rep 1 k L) R⟩ = some ⟨qS_addM, mkL L (rep 1 k R)⟩ :=
  sweepL sS_addM_1 k L R
theorem swS_retM (k L R) :
    nSteps firoozbakht58 k ⟨qS_retM, Tape.mk' L (rep 1 k R)⟩ =
    some ⟨qS_retM, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sS_retM_1 k L R
theorem swS_retQ (k L R) :
    nSteps firoozbakht58 k ⟨qS_retQ, Tape.mk' L (rep 1 k R)⟩ =
    some ⟨qS_retQ, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sS_retQ_1 k L R
theorem swS1 (k L R) :
    nSteps firoozbakht58 k ⟨qS1, Tape.mk' L (rep 1 k R)⟩ = some ⟨qS1, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sS1_1 k L R
theorem swS2 (k L R) :
    nSteps firoozbakht58 k ⟨qS2, Tape.mk' L (rep 1 k R)⟩ = some ⟨qS2, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sS2_1 k L R
theorem swL0 (k L R) :
    nSteps firoozbakht58 k ⟨qL0, mkL (rep 1 k L) R⟩ = some ⟨qL0, mkL L (rep 1 k R)⟩ :=
  sweepL sL0_1 k L R
theorem swL1 (k L R) :
    nSteps firoozbakht58 k ⟨qL1, mkL (rep 1 k L) R⟩ = some ⟨qL1, mkL L (rep 1 k R)⟩ :=
  sweepL sL1_1 k L R
theorem swLNa (k L R) :
    nSteps firoozbakht58 k ⟨qLNa, mkL (rep 1 k L) R⟩ = some ⟨qLNa, mkL L (rep 1 k R)⟩ :=
  sweepL sLNa_1 k L R
theorem swLNb (k L R) :
    nSteps firoozbakht58 k ⟨qLNb, mkL (rep 1 k L) R⟩ = some ⟨qLNb, mkL L (rep 1 k R)⟩ :=
  sweepL sLNb_1 k L R
theorem swL1_x (k L R) :
    nSteps firoozbakht58 k ⟨qL1_x, mkL (rep 1 k L) R⟩ = some ⟨qL1_x, mkL L (rep 1 k R)⟩ :=
  sweepL sL1_x_1 k L R
theorem swM_mgS (k L R) :
    nSteps firoozbakht58 k ⟨qM_mgS, Tape.mk' L (rep 1 k R)⟩ =
    some ⟨qM_mgS, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sM_mgS_1 k L R
theorem swM_mgV (k L R) :
    nSteps firoozbakht58 k ⟨qM_mgV, Tape.mk' L (rep 1 k R)⟩ =
    some ⟨qM_mgV, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sM_mgV_1 k L R
theorem swM_mgW (k L R) :
    nSteps firoozbakht58 k ⟨qM_mgW, Tape.mk' L (rep 1 k R)⟩ =
    some ⟨qM_mgW, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sM_mgW_1 k L R
theorem swM_mH (k L R) :
    nSteps firoozbakht58 k ⟨qM_mH, mkL (rep 1 k L) R⟩ = some ⟨qM_mH, mkL L (rep 1 k R)⟩ :=
  sweepL sM_mH_1 k L R
theorem swM_goM (k L R) :
    nSteps firoozbakht58 k ⟨qM_goM, Tape.mk' L (rep 1 k R)⟩ =
    some ⟨qM_goM, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sM_goM_1 k L R
theorem swF_rP (k L R) :
    nSteps firoozbakht58 k ⟨qF_rP, Tape.mk' L (rep 1 k R)⟩ = some ⟨qF_rP, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sF_rP_1 k L R
theorem swF_c1B (k L R) :
    nSteps firoozbakht58 k ⟨qF_c1B, Tape.mk' L (rep 1 k R)⟩ =
    some ⟨qF_c1B, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sF_c1B_1 k L R
theorem swF_lB (k L R) :
    nSteps firoozbakht58 k ⟨qF_lB, mkL (rep 1 k L) R⟩ = some ⟨qF_lB, mkL L (rep 1 k R)⟩ :=
  sweepL sF_lB_1 k L R
theorem swF_lP (k L R) :
    nSteps firoozbakht58 k ⟨qF_lP, mkL (rep 1 k L) R⟩ = some ⟨qF_lP, mkL L (rep 1 k R)⟩ :=
  sweepL sF_lP_1 k L R
theorem swC_go0 (k L R) :
    nSteps firoozbakht58 k ⟨qC_go0, Tape.mk' L (rep 1 k R)⟩ =
    some ⟨qC_go0, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sC_go0_1 k L R
theorem swC_L (k L R) :
    nSteps firoozbakht58 k ⟨qC_L, mkL (rep 0 k L) R⟩ = some ⟨qC_L, mkL L (rep 0 k R)⟩ :=
  sweepL sC_L_0 k L R
theorem swC_R (k L R) :
    nSteps firoozbakht58 k ⟨qC_R, Tape.mk' L (rep 0 k R)⟩ = some ⟨qC_R, Tape.mk' (rep 0 k L) R⟩ :=
  sweepR sC_R_0 k L R
theorem swC_w0 (k L R) :
    nSteps firoozbakht58 k ⟨qC_w0, mkL (rep 0 k L) R⟩ = some ⟨qC_w0, mkL L (rep 0 k R)⟩ :=
  sweepL sC_w0_0 k L R
theorem swC_wB (k L R) :
    nSteps firoozbakht58 k ⟨qC_wB, mkL (rep 1 k L) R⟩ = some ⟨qC_wB, mkL L (rep 0 k R)⟩ :=
  sweepL sC_wB_1 k L R
theorem swQ_lM (k L R) :
    nSteps firoozbakht58 k ⟨qQ_lM, mkL (rep 1 k L) R⟩ = some ⟨qQ_lM, mkL L (rep 1 k R)⟩ :=
  sweepL sQ_lM_1 k L R

theorem rep_zero_B0 (k : ℕ) : rep 0 k B0 = B0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep_succ, ih, B0_cons_zero]

/-! ## Constructive prime enumeration (choice-free) -/

open scoped ConjectureMachines.Core12

private theorem hasDivisorBelow_eq_true_iff (p k : ℕ) :
    hasDivisorBelow p k = true ↔ ∃ d, 2 ≤ d ∧ d < k ∧ d ∣ p := by
  induction k with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨d, _, hlt, _⟩; exact False.elim (Nat.not_lt_zero d hlt)
  | succ k ih =>
    cases k with
    | zero =>
      constructor
      · intro h; cases h
      · rintro ⟨d, h2, hlt, _⟩; exact False.elim (by omega)
    | succ k' =>
      cases k' with
      | zero =>
        constructor
        · intro h; cases h
        · rintro ⟨d, h2, hlt, _⟩; exact False.elim (by omega)
      | succ k'' =>
        change (if (p % (k'' + 2) == 0) = true then true else hasDivisorBelow p (k'' + 2)) =
            true ↔ ∃ d, 2 ≤ d ∧ d < k'' + 3 ∧ d ∣ p
        cases hmod : (p % (k'' + 2) == 0) with
        | true =>
          simp only [↓reduceIte, true_iff]
          have hdvd : (k'' + 2) ∣ p := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
          exact ⟨k'' + 2, by omega, by omega, hdvd⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ih]
          constructor
          · rintro ⟨d, h2, hlt, hdvd⟩
            exact ⟨d, h2, Nat.lt_succ_of_lt hlt, hdvd⟩
          · rintro ⟨d, h2, hlt, hdvd⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
            · exact ⟨d, h2, hlt', hdvd⟩
            · have hm0 : p % (k'' + 2) = 0 := Nat.mod_eq_zero_of_dvd hdvd
              have htrue : (p % (k'' + 2) == 0) = true := beq_iff_eq.mpr hm0
              rw [hmod] at htrue
              cases htrue

private theorem isPrimeBool_eq_true_iff (p : ℕ) : isPrimeBool p = true ↔ p.Prime := by
  unfold isPrimeBool
  rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Nat.prime_def_lt]
  constructor
  · rintro ⟨h2, hnd⟩
    refine ⟨h2, fun m hm hdvd => ?_⟩
    cases Nat.lt_or_ge m 2 with
    | inl hlt2 =>
      have hm0 : m ≠ 0 := by
        rintro rfl
        have := Nat.eq_zero_of_zero_dvd hdvd
        omega
      omega
    | inr hge2 =>
      have htrue : hasDivisorBelow p p = true :=
        (hasDivisorBelow_eq_true_iff p p).mpr ⟨m, hge2, hm, hdvd⟩
      rw [hnd] at htrue
      cases htrue
  · rintro ⟨h2, hall⟩
    refine ⟨h2, ?_⟩
    cases h : hasDivisorBelow p p with
    | false => rfl
    | true =>
      obtain ⟨d, hge2, hlt, hdvd⟩ := (hasDivisorBelow_eq_true_iff p p).mp h
      have hd1 : d = 1 := hall d hlt hdvd
      exact False.elim (by omega)

private theorem exists_proper_dvd (N k : ℕ) :
    (∀ m, m < k → m ∣ N → m = 1) ∨ ∃ m, m < k ∧ m ∣ N ∧ m ≠ 1 := by
  induction k with
  | zero => exact Or.inl fun m hm => absurd hm (Nat.not_lt_zero m)
  | succ k ih =>
    rcases ih with hall | hex
    · cases (inferInstance : Decidable (k ∣ N ∧ k ≠ 1)) with
      | isFalse h =>
        refine Or.inl fun m hm hdvd => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact hall m hlt hdvd
        · exact Decidable.of_not_not fun hne => h ⟨hdvd, hne⟩
      | isTrue h => exact Or.inr ⟨k, Nat.lt_succ_self k, h.1, h.2⟩
    · obtain ⟨m, h1, h2, h3⟩ := hex
      exact Or.inr ⟨m, Nat.lt_succ_of_lt h1, h2, h3⟩

private theorem exists_prime_dvd (N : ℕ) (hN : 2 ≤ N) : ∃ q, q.Prime ∧ q ∣ N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    cases decPrime N with
    | isFalse hp =>
      rcases exists_proper_dvd N N with hall | ⟨m, hlt, hdvd, hne⟩
      · exact absurd (Nat.prime_def_lt.mpr ⟨hN, hall⟩) hp
      · have hm0 : m ≠ 0 := by
          rintro rfl
          have := Nat.eq_zero_of_zero_dvd hdvd
          omega
        obtain ⟨q, hqp, hqm⟩ := ih m hlt (by omega)
        exact ⟨q, hqp, dvd_trans hqm hdvd⟩
    | isTrue hp => exact ⟨N, hp, dvd_refl N⟩

theorem exists_prime_gt_le_fact (p : ℕ) : ∃ q, p < q ∧ q ≤ p.factorial + 1 ∧ q.Prime := by
  set N := p.factorial + 1
  have hN : 2 ≤ N := by
    have hpos : 0 < p.factorial := Nat.factorial_pos p
    omega
  obtain ⟨q, hqp, hqdvd⟩ := exists_prime_dvd N hN
  refine ⟨q, ?_, Nat.le_of_dvd (by omega) hqdvd, hqp⟩
  refine Nat.lt_of_not_ge fun hle' => ?_
  have hge2 : 2 ≤ q := hqp.two_le
  have hdvd1 : q ∣ p.factorial := Nat.dvd_factorial (by omega) hle'
  have hdvd3 : q ∣ 1 := (Nat.dvd_add_right hdvd1).mp hqdvd
  have hle1 : q ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd3
  omega

private theorem nextPrimeAux_spec (k fuel : ℕ) (h : ∃ q, k ≤ q ∧ q < k + fuel ∧ q.Prime) :
    k ≤ nextPrimeAux k fuel ∧ (nextPrimeAux k fuel).Prime ∧
      ∀ m, k ≤ m → m < nextPrimeAux k fuel → ¬ m.Prime := by
  induction fuel generalizing k with
  | zero =>
    obtain ⟨q, h1, h2, _⟩ := h
    exact False.elim (Nat.not_lt_of_ge h1 h2)
  | succ fuel ih =>
    unfold nextPrimeAux
    cases hb : isPrimeBool k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hp : ¬ k.Prime := fun hkp => by
        have ht := (isPrimeBool_eq_true_iff k).mpr hkp
        rw [hb] at ht; cases ht
      have h' : ∃ q, k + 1 ≤ q ∧ q < (k + 1) + fuel ∧ q.Prime := by
        obtain ⟨q, h1, h2, h3⟩ := h
        have hne : q ≠ k := fun heq => hp (heq ▸ h3)
        have hlt : k < q := Nat.lt_of_le_of_ne h1 (Ne.symm hne)
        have h2' : q < (k + 1) + fuel := by rwa [Nat.add_right_comm]
        exact ⟨q, hlt, h2', h3⟩
      obtain ⟨h1, h2, h3⟩ := ih (k + 1) h'
      refine ⟨Nat.le_trans (Nat.le_succ k) h1, h2, fun m hm1 hm2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hm1 with rfl | hlt
      · exact hp
      · exact h3 m hlt hm2
    | true =>
      simp only [↓reduceIte]
      have hp : k.Prime := (isPrimeBool_eq_true_iff k).mp hb
      exact ⟨Nat.le_refl k, hp, fun m h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2)⟩

theorem nextPrime_gt (p : ℕ) : p < nextPrime p := by
  unfold nextPrime
  obtain ⟨q, h1, h2, h3⟩ := exists_prime_gt_le_fact p
  have hs := nextPrimeAux_spec (p + 1) (p.factorial + 1) ⟨q, by omega, by omega, h3⟩
  omega

theorem nextPrime_prime (p : ℕ) : (nextPrime p).Prime := by
  unfold nextPrime
  obtain ⟨q, h1, h2, h3⟩ := exists_prime_gt_le_fact p
  exact (nextPrimeAux_spec (p + 1) (p.factorial + 1) ⟨q, by omega, by omega, h3⟩).2.1

theorem nextPrime_minimal (p m : ℕ) (h1 : p < m) (h2 : m < nextPrime p) : ¬ m.Prime := by
  unfold nextPrime at h2
  obtain ⟨q, hq1, hq2, hq3⟩ := exists_prime_gt_le_fact p
  exact (nextPrimeAux_spec (p + 1) (p.factorial + 1)
    ⟨q, by omega, by omega, hq3⟩).2.2 m (by omega) h2

theorem nthPrime_prime (n : ℕ) : (nthPrime n).Prime := by
  cases n with
  | zero => decide
  | succ n => exact nextPrime_prime (nthPrime n)

theorem nthPrime_ge_two (n : ℕ) : 2 ≤ nthPrime n :=
  (nthPrime_prime n).two_le

/-! ## Phase 2: Next-prime finder (`Core12` + left shift of `1^m`) -/

/-- From `S_sh1` with `j` ones to the left and `s + 2` ones to the right (separated from
`1^(m' + 1)` by a single `0`), shifts `1^(m' + 1)` one cell left to restore `0 0` and enters
`Core12` on the block of `j + s + 2` ones. -/
theorem shift_to_D (m' j s : ℕ) (R : ListBlank (Fin 2)) :
    Run firoozbakht58
      ⟨qS_sh1, mkL (rep 1 j ((rep 1 (m' + 1) B0).cons 0)) (rep 1 (s + 2) (R.cons 0))⟩
      (core.roundCfg 0 (j + s) 0 (rep 1 (m' + 1) B0) R) := by
  refine Run.sweep (swS_sh1 j _ _) ?_
  rw [mkL_cons]
  refine Run.step (sS_sh1_0 _ _) ?_
  rw [rep_succ 1 m' B0, mkL_cons]
  refine Run.step (sS_erM_1 _ _) ?_
  refine Run.sweep (swS_addM m' B0 _) ?_
  rw [mkL_B0]
  refine Run.step (sS_addM_0 _ _) ?_
  refine Run.sweep (swS_retM m' (B0.cons 1) _) ?_
  rw [mk'_cons]
  refine Run.step (sS_retM_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sE_0 _ _) ?_
  rw [← rep_add 1 j (s + 2) (R.cons 0)]
  refine Run.sweep (swS_retQ (j + (s + 2)) _ _) ?_
  rw [mk'_cons]
  refine Run.step (sS_retQ_0 _ _) ?_
  rw [core.roundCfg_entry]
  have hL : rep 1 m' (B0.cons 1) = (rep 1 m' B0).cons 1 := by
    rw [← rep_succ' 1 m' B0, rep_succ]
  have hR : rep 1 (j + (s + 2)) (((rep 1 m' B0).cons 1 |>.cons 0).cons 0) =
      (rep 1 (j + s + 1) (((rep 1 m' B0).cons 1 |>.cons 0).cons 0)).cons 1 := by
    have heq : j + (s + 2) = (j + s + 1) + 1 := by omega
    rw [heq, rep_succ]
  rw [hL, hR, mkL_cons]
  exact Run.eq rfl

/-- One composite step: from `Core12` entry on composite `b + 2`, fills the hole and shifts
`1^(m' + 1)` left to enter `Core12` on `b + 3`. -/
theorem core_step_composite (m' b : ℕ) (R : ListBlank (Fin 2)) (hnp : ¬ (b + 2).Prime) :
    Run firoozbakht58
      (core.roundCfg 0 b 0 (rep 1 (m' + 1) B0) R)
      (core.roundCfg 0 (b + 1) 0 (rep 1 (m' + 1) B0) R) := by
  obtain ⟨j, s, hjs, hrun⟩ := core.test_composite b hnp (rep 1 (m' + 1) B0) R
  refine Run.trans hrun ?_
  unfold Core.exitCfg
  refine Run.step (sK_0 _ _) ?_
  rw [rep_succ 1 j _, mkL_cons]
  refine Run.step (sV_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sF_chkS_0 _ _) ?_
  have h1 : (rep 1 (s + 1) (R.cons 0)).cons 1 = rep 1 (s + 2) (R.cons 0) := rfl
  have h2 : (rep 1 j ((rep 1 (m' + 1) B0).cons 0)).cons 1 =
      rep 1 (j + 1) ((rep 1 (m' + 1) B0).cons 0) := rfl
  rw [h1, h2]
  have hsh := shift_to_D m' (j + 1) s R
  have heq : j + 1 + s = b + 1 := by omega
  rw [heq] at hsh
  exact hsh

/-- Iterates composite steps `d` times: if `b + 2, …, b + 2 + d - 1` are all composite, advances
from `b + 2` to `b + 2 + d`. -/
theorem core_skip_composites (m' d : ℕ) (R : ListBlank (Fin 2)) :
    ∀ b : ℕ, (∀ i, i < d → ¬ (b + 2 + i).Prime) →
      Run firoozbakht58
        (core.roundCfg 0 b 0 (rep 1 (m' + 1) B0) R)
        (core.roundCfg 0 (b + d) 0 (rep 1 (m' + 1) B0) R) := by
  induction d with
  | zero => intro b _; exact Run.refl _
  | succ d ih =>
    intro b hnp
    have h1 := core_step_composite m' b R (hnp 0 (Nat.succ_pos d))
    have h2 := ih (b + 1) (fun i hi => by
      have := hnp (i + 1) (by omega)
      have heq : b + 1 + 2 + i = b + 2 + (i + 1) := by omega
      rw [heq]; exact this)
    have heq : b + 1 + d = b + (d + 1) := by omega
    rw [heq] at h2
    exact Run.trans h1 h2

/-- From `Core12` entry on `p + 1` (with `2 ≤ p`), finds `q = nextPrime p` and exits at `V`
reading `0` on cell `-1` (immediately right of `1^(m' + 1)`). -/
theorem core_find_next_prime (m' p : ℕ) (hp : 2 ≤ p) (R : ListBlank (Fin 2)) :
    Run firoozbakht58
      (core.roundCfg 0 (p - 1) 0 (rep 1 (m' + 1) B0) R)
      ⟨qV, ⟨0, rep 1 (m' + 1) B0, (rep 1 (nextPrime p) (R.cons 0)).cons 0⟩⟩ := by
  set q := nextPrime p
  have hlt : p < q := nextPrime_gt p
  have hqp : q.Prime := nextPrime_prime p
  set d := q - (p + 1)
  have hskip := core_skip_composites m' d R (p - 1) (fun i hi => by
    have h1 : p < p - 1 + 2 + i := by omega
    have h2 : p - 1 + 2 + i < q := by omega
    exact nextPrime_minimal p _ h1 h2)
  have hprime := core.test_prime (p - 1 + d) (by
    have heq : p - 1 + d + 2 = q := by omega
    rw [heq]; exact hqp) (rep 1 (m' + 1) B0) R
  refine Run.trans (Run.trans hskip hprime) ?_
  unfold Core.exitCfg
  rw [rep_zero]
  refine Run.step (sK_0 _ _) ?_
  rw [mkL_cons]
  have heq : p - 1 + d + 1 + 1 = q := by omega
  rw [heq]
  exact Run.eq rfl

/-! ## Phase 1 / 3: Shared multiplication core (`Kurepa18`-style) -/

/-- One inner unit of `w += v`: moves the cursor hole one cell right through `1^v` and appends a
`1` to `1^w`. -/
theorem copy_unit (u v w : ℕ) (L0 : ListBlank (Fin 2)) :
    Run firoozbakht58
      ⟨qEC, Tape.mk' (rep 1 u (L0.cons 0)) (rep 1 (v + 1) ((rep 1 w B0).cons 0))⟩
      ⟨qEC, Tape.mk' (rep 1 (u + 1) (L0.cons 0)) (rep 1 v ((rep 1 (w + 1) B0).cons 0))⟩ := by
  rw [rep_succ 1 v _, mk'_cons]
  refine Run.step (sEC_1 _ _) ?_
  refine Run.sweep (swS1 v _ _) ?_
  rw [mk'_cons]
  refine Run.step (sS1_0 _ _) ?_
  refine Run.sweep (swS2 w _ _) ?_
  rw [mk'_B0]
  refine Run.step (sS2_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sEC_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sR1_0 _ _) ?_
  rw [B0_cons_zero]
  refine Run.sweep (swL0 w _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL0_0 _ _) ?_
  refine Run.sweep (swL1 v _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL1_0 _ _) ?_
  have h1 : (rep 1 u (L0.cons 0)).cons 1 = rep 1 (u + 1) (L0.cons 0) := rfl
  have h2 : rep 1 w (B0.cons 1) = rep 1 (w + 1) B0 := (rep_succ' 1 w B0).symm
  rw [h1, h2]
  exact Run.eq rfl

/-- Iterates `copy_unit` `v` times, adding `v` ones to `1^w`. -/
theorem copy_units (v : ℕ) : ∀ u w (L0 : ListBlank (Fin 2)),
    Run firoozbakht58
      ⟨qEC, Tape.mk' (rep 1 u (L0.cons 0)) (rep 1 v ((rep 1 w B0).cons 0))⟩
      ⟨qEC, Tape.mk' (rep 1 (u + v) (L0.cons 0)) ((rep 1 (w + v) B0).cons 0)⟩ := by
  induction v with
  | zero => intro u w L0; exact Run.eq rfl
  | succ v ih =>
    intro u w L0
    refine Run.trans (copy_unit u v w L0) ?_
    have h := ih (u + 1) (w + 1) L0
    have e1 : u + 1 + v = u + (v + 1) := by omega
    have e2 : w + 1 + v = w + (v + 1) := by omega
    rw [e1, e2] at h
    exact h

/-- One outer pass of `w += v + 1`: advances the cursor hole in `1^x` one cell right (at position
`a + 2` with `a + 1` ones to its left and `b` ones to its right). -/
theorem mul_pass (a b S v w : ℕ) (L0 : ListBlank (Fin 2)) :
    Run firoozbakht58
      ⟨qX_chk, Tape.mk' (rep 1 (a + 1) (L0.cons 0))
        (rep 1 (b + 1) ((rep 1 (S + 1) ((rep 1 (v + 1) ((rep 1 w B0).cons 0)).cons 0)).cons 0))⟩
      ⟨qX_chk, Tape.mk' (rep 1 (a + 2) (L0.cons 0))
        (rep 1 b ((rep 1 (S + 1)
          ((rep 1 (v + 1) ((rep 1 (w + (v + 1)) B0).cons 0)).cons 0)).cons 0))⟩ := by
  rw [rep_succ 1 b _, mk'_cons]
  refine Run.step (sX_chk_1 _ _) ?_
  refine Run.sweep (swS1 b _ _) ?_
  rw [mk'_cons]
  refine Run.step (sS1_0 _ _) ?_
  refine Run.sweep (swS2 (S + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (sS2_0 _ _) ?_
  have hcopy := copy_units (v + 1) 0 w
    (rep 1 (S + 1) ((rep 1 b ((rep 1 (a + 1) (L0.cons 0)).cons 0)).cons 0))
  rw [rep_zero, Nat.zero_add] at hcopy
  refine Run.trans hcopy ?_
  rw [mk'_cons]
  refine Run.step (sEC_0 _ _) ?_
  rw [rep_succ 1 v _, mkL_cons]
  refine Run.step (sR1_1 _ _) ?_
  refine Run.sweep (swLNa v _ _) ?_
  rw [mkL_cons]
  refine Run.step (sLNa_0 _ _) ?_
  refine Run.sweep (swLNb (S + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sLNb_0 _ _) ?_
  refine Run.sweep (swL1_x b _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL1_x_0 _ _) ?_
  rw [rep_succ 1 a _, mkL_cons]
  refine Run.step (sL1_chk_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sM_erW_0 _ _) ?_
  have e1 : rep 1 v ((rep 1 (w + (v + 1)) B0).cons 0 |>.cons 1) =
      rep 1 (v + 1) ((rep 1 (w + (v + 1)) B0).cons 0) := (rep_succ' 1 v _).symm
  have e2 : ((rep 1 a (L0.cons 0)).cons 1).cons 1 = rep 1 (a + 2) (L0.cons 0) := rfl
  rw [e1, e2]
  exact Run.eq rfl

/-- Iterates `mul_pass` `b` times, adding `b * (v + 1)` ones to `1^w`. -/
theorem mul_passes (b : ℕ) : ∀ a S v w (L0 : ListBlank (Fin 2)),
    Run firoozbakht58
      ⟨qX_chk, Tape.mk' (rep 1 (a + 1) (L0.cons 0))
        (rep 1 b ((rep 1 (S + 1) ((rep 1 (v + 1) ((rep 1 w B0).cons 0)).cons 0)).cons 0))⟩
      ⟨qX_chk, Tape.mk' (rep 1 (a + 1 + b) (L0.cons 0))
        ((rep 1 (S + 1)
          ((rep 1 (v + 1) ((rep 1 (w + b * (v + 1)) B0).cons 0)).cons 0)).cons 0)⟩ := by
  induction b with
  | zero =>
    intro a S v w L0
    simp only [Nat.add_zero, Nat.zero_mul, rep_zero]
    exact Run.eq rfl
  | succ b ih =>
    intro a S v w L0
    refine Run.trans (mul_pass a b S v w L0) ?_
    have h := ih (a + 1) S v (w + (v + 1)) L0
    have e1 : a + 1 + 1 + b = a + 1 + (b + 1) := by omega
    have e2 : w + (v + 1) + b * (v + 1) = w + (b + 1) * (v + 1) := by ring
    rw [e1, e2] at h
    exact h

/-! ## Merge `1^v 0 1^w → 1^(x*v)` and exponent loop -/

/-- From `X_chk` reading `0` right of `1^(x' + 2)`, merges `1^(v + 1) 0 1^((x' + 1) * (v + 1))`
into `1^((x' + 2) * (v + 1))` and returns to `M_mH` at the left of `0 0`. -/
theorem merge_vw (x' S v : ℕ) (Lm : ListBlank (Fin 2)) :
    Run firoozbakht58
      ⟨qX_chk, ⟨0, rep 1 (x' + 2) ((Lm.cons 0).cons 0),
        rep 1 (S + 1) ((rep 1 (v + 1) ((rep 1 ((x' + 1) * (v + 1)) B0).cons 0)).cons 0)⟩⟩
      ⟨qM_mH, mkL Lm ((rep 1 (x' + 2)
        ((rep 1 (S + 1) ((rep 1 ((x' + 2) * (v + 1)) B0).cons 0)).cons 0)).cons 0 |>.cons 0)⟩ := by
  have hprod : ∃ w', (x' + 1) * (v + 1) = w' + 1 :=
    ⟨(x' + 1) * (v + 1) - 1, by
      have h1 : 1 ≤ (x' + 1) * (v + 1) := Nat.mul_pos (Nat.succ_pos x') (Nat.succ_pos v)
      exact (Nat.sub_add_cancel h1).symm⟩
  obtain ⟨w', hw'⟩ := hprod
  rw [hw']
  refine Run.step (sX_chk_0 _ _) ?_
  refine Run.sweep (swM_mgS (S + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (sM_mgS_0 _ _) ?_
  refine Run.sweep (swM_mgV (v + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (sM_mgV_0 _ _) ?_
  refine Run.sweep (swM_mgW (w' + 1) _ _) ?_
  rw [mk'_B0]
  refine Run.step (sM_mgW_0 _ _) ?_
  rw [rep_succ 1 w' _, mkL_cons]
  refine Run.step (sM_erW_1 _ _) ?_
  rw [B0_cons_zero]
  have hmerge : rep 1 w' ((rep 1 (v + 1) ((rep 1 (S + 1)
      ((rep 1 (x' + 2) ((Lm.cons 0).cons 0)).cons 0)).cons 0)).cons 1) =
      rep 1 ((x' + 2) * (v + 1))
        ((rep 1 (S + 1) ((rep 1 (x' + 2) ((Lm.cons 0).cons 0)).cons 0)).cons 0) := by
    rw [← rep_succ' 1 w', ← rep_add 1 (w' + 1) (v + 1)]
    congr 1
    have : w' + 1 + (v + 1) = (x' + 2) * (v + 1) := by
      have : (x' + 2) * (v + 1) = (x' + 1) * (v + 1) + (v + 1) := by ring
      omega
    exact this
  rw [hmerge]
  refine Run.sweep (swLNa ((x' + 2) * (v + 1)) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sLNa_0 _ _) ?_
  refine Run.sweep (swLNb (S + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sLNb_0 _ _) ?_
  refine Run.sweep (swL1_x (x' + 2) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL1_x_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL1_chk_0 _ _) ?_
  exact Run.eq rfl

/-- One exponentiation round: from `M_mChk` reading `1` (with `m1` ones left and `m2` ones right
in the exponent block), multiplies `v + 1` by `x' + 2` and advances `M_mChk` one cell right. -/
theorem pow_round (m1 m2 x' S v : ℕ) :
    Run firoozbakht58
      ⟨qM_mChk, Tape.mk' (rep 1 m1 B0)
        (rep 1 (m2 + 1) (((rep 1 (x' + 2)
          ((rep 1 (S + 1) ((rep 1 (v + 1) B0).cons 0)).cons 0)).cons 0).cons 0))⟩
      ⟨qM_mChk, Tape.mk' (rep 1 (m1 + 1) B0)
        (rep 1 m2 (((rep 1 (x' + 2)
          ((rep 1 (S + 1) ((rep 1 ((x' + 2) * (v + 1)) B0).cons 0)).cons 0)).cons 0).cons 0))⟩ := by
  rw [rep_succ 1 m2 _, mk'_cons]
  refine Run.step (sM_mChk_1 _ _) ?_
  refine Run.sweep (swM_goM m2 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sM_goM_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sD_0 _ _) ?_
  rw [rep_succ 1 (x' + 1) _, mk'_cons]
  refine Run.step (sM_sk1_1 _ _) ?_
  have hmul := mul_passes (x' + 1) 0 S v 0 ((rep 1 m2 ((rep 1 m1 B0).cons 0)).cons 0)
  rw [Nat.zero_add, Nat.zero_add] at hmul
  have hmul_start :
      rep 1 (v + 1) B0 = rep 1 (v + 1) ((rep 1 0 B0).cons 0) := by
    rw [rep_zero, B0_cons_zero]
  rw [hmul_start]
  refine Run.trans hmul ?_
  rw [mk'_cons]
  have hx : 1 + (x' + 1) = x' + 2 := by omega
  rw [hx]
  have hmg := merge_vw x' S v (rep 1 m2 ((rep 1 m1 B0).cons 0))
  refine Run.trans hmg ?_
  refine Run.sweep (swM_mH m2 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sM_mH_0 _ _) ?_
  have e1 : (rep 1 m1 B0).cons 1 = rep 1 (m1 + 1) B0 := rfl
  rw [e1]
  exact Run.eq rfl

/-- Iterates `pow_round` `r` times, multiplying `v + 1` by `(x' + 2) ^ r`. -/
theorem pow_rounds (r : ℕ) : ∀ m1 x' S v,
    Run firoozbakht58
      ⟨qM_mChk, Tape.mk' (rep 1 m1 B0)
        (rep 1 r (((rep 1 (x' + 2)
          ((rep 1 (S + 1) ((rep 1 (v + 1) B0).cons 0)).cons 0)).cons 0).cons 0))⟩
      ⟨qM_mChk, Tape.mk' (rep 1 (m1 + r) B0)
        (((rep 1 (x' + 2)
          ((rep 1 (S + 1)
            ((rep 1 ((v + 1) * (x' + 2) ^ r) B0).cons 0)).cons 0)).cons 0).cons 0)⟩ := by
  induction r with
  | zero =>
    intro m1 x' S v
    simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one, rep_zero]
    exact Run.eq rfl
  | succ r ih =>
    intro m1 x' S v
    refine Run.trans (pow_round m1 r x' S v) ?_
    have hpos : ∃ v', (x' + 2) * (v + 1) = v' + 1 :=
      ⟨(x' + 2) * (v + 1) - 1, by
        have h1 : 1 ≤ (x' + 2) * (v + 1) := Nat.mul_pos (Nat.succ_pos (x' + 1)) (Nat.succ_pos v)
        exact (Nat.sub_add_cancel h1).symm⟩
    obtain ⟨v', hv'⟩ := hpos
    rw [hv']
    have h := ih (m1 + 1) x' S v'
    have e1 : m1 + 1 + r = m1 + (r + 1) := by omega
    have e2 : (v' + 1) * (x' + 2) ^ r = (v + 1) * (x' + 2) ^ (r + 1) := by
      rw [← hv']; ring
    rw [e1, e2] at h
    exact h

/-- From `M_mChk` reading `0` (right of `1^m`), walks across `0 1^x 0` to `F_br` on cell `2` of
`1^(S + 1)`. -/
theorem pow_to_F_br (m x' S V : ℕ) :
    Run firoozbakht58
      ⟨qM_mChk, ⟨0, rep 1 m B0,
        (rep 1 (x' + 2) ((rep 1 (S + 1) ((rep 1 V B0).cons 0)).cons 0)).cons 0⟩⟩
      ⟨qF_br, Tape.mk' ((rep 1 (x' + 2) (((rep 1 m B0).cons 0).cons 0)).cons 0 |>.cons 1)
        (rep 1 S ((rep 1 V B0).cons 0))⟩ := by
  refine Run.step (sM_mChk_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sM_sk1_0 _ _) ?_
  refine Run.sweep (swF_rP (x' + 2) _ _) ?_
  rw [mk'_cons]
  refine Run.step (sF_rP_0 _ _) ?_
  rw [rep_succ 1 S _, mk'_cons]
  refine Run.step (sF_chkS_1 _ _) ?_
  exact Run.eq rfl

/-! ## Call 1 → `Core12` handoff and Prime exit → Call 2 setup -/

/-- From `F_br` reading `0` (end of Call 1 with `S = 0`, i.e., `1^1 0 1^(B' + 2)`), rewrites
`1 0 1^(B' + 2)` to `1^(B' + 2) 0 1`, increments `1^p` to `1^(p + 1)` shifting `1^(m' + 1)` left,
and enters `Core12` on `p + 1`. -/
theorem call1_to_core (m' p' B' : ℕ) :
    Run firoozbakht58
      ⟨qF_br, ⟨0, ((rep 1 (p' + 2) (((rep 1 (m' + 1) B0).cons 0).cons 0)).cons 0).cons 1,
        rep 1 (B' + 2) B0⟩⟩
      (core.roundCfg 0 (p' + 1) 0 (rep 1 (m' + 1) B0) (rep 1 (B' + 2) ((rep 1 1 B0).cons 0))) := by
  refine Run.step (sF_br_0 _ _) ?_
  refine Run.sweep (swF_c1B (B' + 2) _ _) ?_
  rw [mk'_B0]
  refine Run.step (sF_c1B_0 _ _) ?_
  rw [rep_succ 1 (B' + 1) _, mkL_cons]
  refine Run.step (sF_e1_1 _ _) ?_
  rw [rep_succ 1 B' _, mkL_cons]
  refine Run.step (sF_e2_1 _ _) ?_
  rw [B0_cons_zero]
  have hL : rep 1 B' ((((rep 1 (p' + 2)
      (((rep 1 (m' + 1) B0).cons 0).cons 0)).cons 0).cons 1).cons 1) =
      rep 1 (B' + 2) ((rep 1 (p' + 2) (((rep 1 (m' + 1) B0).cons 0).cons 0)).cons 0) := by
    rw [← rep_succ' 1 B', ← rep_succ' 1 (B' + 1)]
  rw [hL]
  refine Run.sweep (swF_lB (B' + 2) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sF_lB_0 _ _) ?_
  refine Run.sweep (swF_lP (p' + 2) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sF_lP_0 _ _) ?_
  have hsh := shift_to_D m' 0 (p' + 1) (rep 1 (B' + 2) ((rep 1 1 B0).cons 0))
  rw [Nat.zero_add, rep_zero] at hsh
  have hR : (rep 1 (p' + 2) ((rep 1 (B' + 2) ((B0.cons 1).cons 0)).cons 0)).cons 1 =
      rep 1 (p' + 3) ((rep 1 (B' + 2) ((rep 1 1 B0).cons 0)).cons 0) := rfl
  rw [hR]
  exact hsh

/-- From `V` reading `0` after `Core12` finds prime `q` (with `m = n + 3`), opens cell `3` of
`1^(n + 3)` and runs `n + 1` rounds of Call 2, computing `A = q ^ (n + 1)` and exiting at `F_br`
reading `1` (since `B ≥ 2`). -/
theorem prime_to_call2_end (n q' B' : ℕ) :
    Run firoozbakht58
      ⟨qV, ⟨0, rep 1 (n + 3) B0,
        (rep 1 (q' + 2) ((rep 1 (B' + 2) ((rep 1 1 B0).cons 0)).cons 0)).cons 0⟩⟩
      ⟨qF_br, ⟨1, ((rep 1 (q' + 2) (((rep 1 (n + 3) B0).cons 0).cons 0)).cons 0).cons 1,
        rep 1 B' ((rep 1 ((q' + 2) ^ (n + 1)) B0).cons 0)⟩⟩ := by
  refine Run.step (sV_0 _ _) ?_
  refine Run.sweep (swQ_lM (n + 3) B0 _) ?_
  rw [mkL_B0]
  refine Run.step (sQ_lM_0 _ _) ?_
  rw [B0_cons_zero, rep_succ 1 (n + 2) _, mk'_cons]
  refine Run.step (sQ_sk1_1 _ _) ?_
  rw [rep_succ 1 (n + 1) _, mk'_cons]
  refine Run.step (sQ_sk2_1 _ _) ?_
  have hpow := pow_rounds (n + 1) 2 q' (B' + 1) 0
  have hL2 : (B0.cons 1).cons 1 = rep 1 2 B0 := rfl
  rw [hL2]
  refine Run.trans hpow ?_
  rw [Nat.one_mul]
  have heq : 2 + (n + 1) = n + 3 := by omega
  rw [heq, mk'_cons]
  have hf := pow_to_F_br (n + 3) q' (B' + 1) ((q' + 2) ^ (n + 1))
  refine Run.trans hf ?_
  rw [rep_succ 1 B' _, mk'_cons]
  exact Run.eq rfl

/-! ## Middle-out comparison `1^B` vs `1^A` -/

/-- Configuration of `C_L` on the rightmost `1` of `1^(b + 1)`, with `g + 1` zeros separating it
from `1^(a + 1)`. -/
def cmpCfg (L_base : ListBlank (Fin 2)) (b g a : ℕ) : Cfg 58 2 :=
  ⟨qC_L, mkL (rep 1 (b + 1) (L_base.cons 0)) (rep 0 (g + 1) (rep 1 (a + 1) B0))⟩

/-- From `F_br` reading `1` on `1^(B' + 2) 0 1^(A' + 1)`, enters `cmpCfg` at
`b = B' + 1, g = 0, a = A'`. -/
theorem F_br_to_cmp (L_base : ListBlank (Fin 2)) (B' A' : ℕ) :
    Run firoozbakht58
      ⟨qF_br, ⟨1, (L_base.cons 0).cons 1, rep 1 B' ((rep 1 (A' + 1) B0).cons 0)⟩⟩
      (cmpCfg L_base (B' + 1) 0 A') := by
  refine Run.step (sF_br_1 _ _) ?_
  refine Run.sweep (swC_go0 B' _ _) ?_
  rw [mk'_cons]
  refine Run.step (sC_go0_0 _ _) ?_
  unfold cmpCfg
  have hL : rep 1 B' (((L_base.cons 0).cons 1).cons 1) = rep 1 (B' + 2) (L_base.cons 0) := by
    rw [← rep_succ' 1 B', ← rep_succ' 1 (B' + 1)]
  rw [hL]
  exact Run.eq rfl

/-- One matching pair erased when both `b ≥ 1` and `a ≥ 1`. -/
theorem cmp_step (L_base : ListBlank (Fin 2)) (b g a : ℕ) :
    Run firoozbakht58 (cmpCfg L_base (b + 1) g (a + 1)) (cmpCfg L_base b (g + 2) a) := by
  unfold cmpCfg
  rw [rep_succ 1 (b + 1) _, mkL_cons]
  refine Run.step (sC_L_1 _ _) ?_
  rw [rep_succ 1 b _, mkL_cons]
  refine Run.step (sC_chkB_1 _ _) ?_
  have hR1 : (rep 0 (g + 1) (rep 1 (a + 2) B0)).cons 0 = rep 0 (g + 2) (rep 1 (a + 2) B0) := rfl
  rw [hR1]
  refine Run.sweep (swC_R (g + 2) _ _) ?_
  rw [rep_succ 1 (a + 1) _, mk'_cons]
  refine Run.step (sC_R_1 _ _) ?_
  rw [rep_succ 1 a _, mk'_cons]
  refine Run.step (sC_chkA_1 _ _) ?_
  have hL1 : (rep 0 (g + 2) ((rep 1 b (L_base.cons 0)).cons 1)).cons 0 =
      rep 0 (g + 3) (rep 1 (b + 1) (L_base.cons 0)) := rfl
  rw [hL1]
  refine Run.sweep (swC_L (g + 3) _ _) ?_
  have hR2 : rep 0 (g + 3) ((rep 1 a B0).cons 1) = rep 0 (g + 3) (rep 1 (a + 1) B0) := rfl
  rw [hR2]
  exact Run.eq rfl

/-- When `b = 0` (`1` one left in `B`, `a + 1 ≥ 1` ones left in `A`), the machine halts at
`(C_chkB, 0)`. -/
theorem cmp_halt_zero (L_base : ListBlank (Fin 2)) (g a : ℕ) :
    ∃ c, Run firoozbakht58 (cmpCfg L_base 0 g a) c ∧ step firoozbakht58 c = none := by
  unfold cmpCfg
  rw [rep_succ 1 0 _, rep_zero, mkL_cons]
  refine ⟨⟨qC_chkB, ⟨0, L_base, (rep 0 (g + 1) (rep 1 (a + 1) B0)).cons 0⟩⟩, ?_, sC_chkB_0 _ _⟩
  refine Run.step (sC_L_1 _ _) ?_
  rw [mkL_cons]
  exact Run.eq rfl

/-- When `b ≥ 1` and `a = 0` (`b + 1 ≥ 2` ones left in `B`, `1` one left in `A`), erases all
remaining `1`s and lands `S_erM` on `0` right of `L_base 0`. -/
theorem cmp_cont_zero (L_base : ListBlank (Fin 2)) (b g : ℕ) :
    Run firoozbakht58 (cmpCfg L_base (b + 1) g 0) ⟨qS_erM, ⟨0, L_base.cons 0, B0⟩⟩ := by
  unfold cmpCfg
  rw [rep_succ 1 (b + 1) _, mkL_cons]
  refine Run.step (sC_L_1 _ _) ?_
  rw [rep_succ 1 b _, mkL_cons]
  refine Run.step (sC_chkB_1 _ _) ?_
  have hR1 : (rep 0 (g + 1) (rep 1 1 B0)).cons 0 = rep 0 (g + 2) (rep 1 1 B0) := rfl
  rw [hR1]
  refine Run.sweep (swC_R (g + 2) _ _) ?_
  rw [rep_succ 1 0 _, rep_zero, mk'_cons]
  refine Run.step (sC_R_1 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sC_chkA_0 _ _) ?_
  rw [B0_cons_zero]
  have hL1 : (rep 0 (g + 2) ((rep 1 b (L_base.cons 0)).cons 1)).cons 0 =
      rep 0 (g + 3) (rep 1 (b + 1) (L_base.cons 0)) := rfl
  rw [hL1]
  refine Run.sweep (swC_w0 (g + 3) _ _) ?_
  rw [rep_zero_B0, rep_succ 1 b _, mkL_cons]
  refine Run.step (sC_w0_1 _ _) ?_
  rw [B0_cons_zero]
  refine Run.sweep (swC_wB b _ _) ?_
  rw [rep_zero_B0, mkL_cons]
  refine Run.step (sC_wB_0 _ _) ?_
  rw [mk'_B0]
  exact Run.eq rfl

/-- If `b ≤ a`, comparison halts. -/
theorem cmp_halt (L_base : ListBlank (Fin 2)) : ∀ b g a, b ≤ a →
    ∃ c, Run firoozbakht58 (cmpCfg L_base b g a) c ∧ step firoozbakht58 c = none := by
  intro b
  induction b with
  | zero => intro g a _; exact cmp_halt_zero L_base g a
  | succ b ih =>
    intro g a hba
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨c, hc, hnone⟩ := ih (g + 2) a' (by omega)
    exact ⟨c, Run.trans (cmp_step L_base b g a') hc, hnone⟩

/-- If `a < b`, comparison erases both blocks and lands `S_erM` on `0` right of `L_base 0`. -/
theorem cmp_cont (L_base : ListBlank (Fin 2)) : ∀ a b g, a < b →
    Run firoozbakht58 (cmpCfg L_base b g a) ⟨qS_erM, ⟨0, L_base.cons 0, B0⟩⟩ := by
  intro a
  induction a with
  | zero =>
    intro b g hlt
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    exact cmp_cont_zero L_base b' g
  | succ a ih =>
    intro b g hlt
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    exact Run.trans (cmp_step L_base b' g a) (ih b' (g + 2) (by omega))

/-! ## Stages, boot, and main halting equivalence -/

/-- Start configuration of stage `n : ℕ`: `S_erM` reading `0` on
`B0 1^(n + 2) 0 0 1^(nthPrime n) 0 [0] B0`. -/
def stageCfg (n : ℕ) : Cfg 58 2 :=
  ⟨qS_erM, ⟨0, (rep 1 (nthPrime n) (((rep 1 (n + 2) B0).cons 0).cons 0)).cons 0, B0⟩⟩

/-- From `stageCfg n`, executes Call 1 (`B = p ^ (n + 2)`), `Core12` (`q = nextPrime p`), and
Call 2 (`A = q ^ (n + 1)`), arriving at `cmpCfg` comparing `B` against `A`. -/
theorem stage_to_cmp (n : ℕ) :
    Run1 firoozbakht58 (stageCfg n)
      (cmpCfg (rep 1 (nthPrime (n + 1)) (((rep 1 (n + 3) B0).cons 0).cons 0))
        ((nthPrime n) ^ (n + 2) - 1) 0 ((nthPrime (n + 1)) ^ (n + 1) - 1)) := by
  set p := nthPrime n
  set q := nthPrime (n + 1)
  have hp2 : 2 ≤ p := nthPrime_ge_two n
  have hq2 : 2 ≤ q := nthPrime_ge_two (n + 1)
  obtain ⟨p', hp'⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  obtain ⟨q', hq'⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
  have hB2 : 2 ≤ p ^ (n + 2) := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (Nat.pow_one p).symm
      _ ≤ p ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hA1 : 1 ≤ q ^ (n + 1) := Nat.one_le_pow (n + 1) q (by omega)
  obtain ⟨B', hB'⟩ : ∃ B', p ^ (n + 2) = B' + 2 := ⟨p ^ (n + 2) - 2, by omega⟩
  obtain ⟨A', hA'⟩ : ∃ A', q ^ (n + 1) = A' + 1 := ⟨q ^ (n + 1) - 1, by omega⟩
  -- Step 1: Write `1 0 1` and return via LNa → LNb → L1_x → L1_chk → M_mH
  unfold stageCfg
  refine Run1.of_step (sS_erM_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sF_e1_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sF_e2_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sLNa_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sLNb_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sLNb_0 _ _) ?_
  refine Run.sweep (swL1_x p _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL1_x_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL1_chk_0 _ _) ?_
  refine Run.sweep (swM_mH (n + 2) B0 _) ?_
  rw [mkL_B0]
  refine Run.step (sM_mH_0 _ _) ?_
  -- Now M_mChk is at cell 2 of `1^(n+3)` with `1` on left (`rep 1 1 B0`) and `n + 2` ones on right!
  have hR_init : rep 1 (n + 2) (((rep 1 p ((((rep 1 1 B0).cons 0).cons 1).cons 0)).cons 0).cons 0) =
      rep 1 (n + 2) (((rep 1 (p' + 2)
        ((rep 1 1 ((rep 1 1 B0).cons 0)).cons 0)).cons 0).cons 0) := by
    rw [hp']; rfl
  have hL1 : B0.cons 1 = rep 1 1 B0 := rfl
  rw [hL1, hR_init]
  -- Step 2: Call 1 (`n + 2` rounds of `pow_rounds` with `S = 0, v = 0`)
  have hcall1 := pow_rounds (n + 2) 1 p' 0 0
  refine Run.trans hcall1 ?_
  rw [Nat.one_mul, ← hp', hB']
  have heq_m : 1 + (n + 2) = n + 3 := by omega
  rw [heq_m, mk'_cons]
  have hbr1 := pow_to_F_br (n + 3) p' 0 (B' + 2)
  rw [hp']
  refine Run.trans hbr1 ?_
  rw [rep_zero, mk'_cons]
  -- Step 3: Call 1 → Core12 (`1 0 1^B → 1^B 0 1`, increment `p → p + 1`, enter `D`)
  refine Run.trans (call1_to_core (n + 2) p' B') ?_
  -- Step 4: Core12 finds `q = nextPrime p = nthPrime (n + 1)`
  have hcore := core_find_next_prime (n + 2) p hp2 (rep 1 (B' + 2) ((rep 1 1 B0).cons 0))
  have hp_sub : p - 1 = p' + 1 := by omega
  rw [hp_sub] at hcore
  refine Run.trans hcore ?_
  -- Step 5: Prime exit → Call 2 (`n + 1` rounds, `A = q ^ (n + 1)`)
  have hq_next : nextPrime p = q' + 2 := by
    change nthPrime (n + 1) = q' + 2
    exact hq'
  rw [hq_next]
  refine Run.trans (prime_to_call2_end n q' B') ?_
  -- Step 6: F_br(1) → cmpCfg
  have hA_eq : (q' + 2) ^ (n + 1) = A' + 1 := by rw [← hq']; exact hA'
  rw [hA_eq]
  have hcmp := F_br_to_cmp (rep 1 (q' + 2) (((rep 1 (n + 3) B0).cons 0).cons 0)) B' A'
  refine Run.trans hcmp ?_
  have eB : B' + 1 = B' + 2 - 1 := by omega
  have eA : A' = q ^ (n + 1) - 1 := by omega
  rw [eB, eA, ← hq']
  exact Run.eq rfl

/-- Firoozbakht holds at index `n`: `p_{n+1} ^ (n + 1) < p_n ^ (n + 2)`. -/
def StageOK (n : ℕ) : Prop :=
  (nthPrime (n + 1)) ^ (n + 1) < (nthPrime n) ^ (n + 2)

instance decStageOK (n : ℕ) : Decidable (StageOK n) :=
  inferInstanceAs (Decidable ((nthPrime (n + 1)) ^ (n + 1) < (nthPrime n) ^ (n + 2)))

theorem stage_advance (n : ℕ) (h : StageOK n) :
    Run1 firoozbakht58 (stageCfg n) (stageCfg (n + 1)) := by
  have hA1 : 1 ≤ (nthPrime (n + 1)) ^ (n + 1) :=
    Nat.one_le_pow (n + 1) (nthPrime (n + 1)) (by have := nthPrime_ge_two (n + 1); omega)
  have hlt : (nthPrime (n + 1)) ^ (n + 1) - 1 < (nthPrime n) ^ (n + 2) - 1 := by
    unfold StageOK at h; omega
  exact Run1.trans_run (stage_to_cmp n) (cmp_cont _ _ _ 0 hlt)

theorem stage_halt (n : ℕ) (h : ¬ StageOK n) :
    ∃ c, Run firoozbakht58 (stageCfg n) c ∧ step firoozbakht58 c = none := by
  have hle : (nthPrime n) ^ (n + 2) - 1 ≤ (nthPrime (n + 1)) ^ (n + 1) - 1 := by
    unfold StageOK at h; omega
  obtain ⟨c, hc, hnone⟩ := cmp_halt _ _ 0 _ hle
  exact ⟨c, Run.trans (stage_to_cmp n).run hc, hnone⟩

/-- From the blank tape (`init`), the machine reaches `stageCfg 0` in exactly `10` steps. -/
theorem start_stage : nSteps firoozbakht58 10 init = some (stageCfg 0) := by
  unfold init stageCfg
  change nSteps firoozbakht58 10 ⟨qB0, ⟨0, B0, B0⟩⟩ =
    some ⟨qS_erM, ⟨0, (rep 1 2 (((rep 1 2 B0).cons 0).cons 0)).cons 0, B0⟩⟩
  refine nSteps_cons (sB0_0 B0 B0) ?_
  rw [mkL_B0]
  refine nSteps_cons (sB1_0 B0 (B0.cons 1)) ?_
  rw [mk'_cons]
  refine nSteps_cons (sB0_1 (B0.cons 1) B0) ?_
  rw [mk'_B0]
  refine nSteps_cons (sQ_sk1_0 ((B0.cons 1).cons 1) B0) ?_
  rw [mk'_B0]
  refine nSteps_cons (sQ_sk2_0 (((B0.cons 1).cons 1).cons 0) B0) ?_
  rw [mk'_B0]
  refine nSteps_cons (sB1_0 ((((B0.cons 1).cons 1).cons 0).cons 0) B0) ?_
  rw [mk'_B0]
  refine nSteps_cons (sB0_0 (((((B0.cons 1).cons 1).cons 0).cons 0).cons 1) B0) ?_
  rw [mkL_cons]
  refine nSteps_cons (sB1_1 ((((B0.cons 1).cons 1).cons 0).cons 0) (B0.cons 1)) ?_
  rw [mk'_cons]
  refine nSteps_cons (sB2_1 (((((B0.cons 1).cons 1).cons 0).cons 0).cons 1) B0) ?_
  rw [mk'_B0]
  refine nSteps_cons (sB2_0 ((((((B0.cons 1).cons 1).cons 0).cons 0).cons 1).cons 1) B0) ?_
  rw [mk'_B0]
  rfl

private theorem fail_or_all (N : ℕ) : (∃ n, ¬ StageOK n) ∨ ∀ n, n < N → StageOK n := by
  induction N with
  | zero => exact Or.inr (fun n hn => absurd hn (Nat.not_lt_zero n))
  | succ N ih =>
    rcases ih with hce | hall
    · exact Or.inl hce
    · cases decStageOK N with
      | isTrue hN =>
        refine Or.inr (fun n hn => ?_)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h | h
        · exact hall n h
        · subst h; exact hN
      | isFalse hN => exact Or.inl ⟨N, hN⟩

private theorem stage_iter_bounded (N : ℕ) (hall : ∀ n, n < N → StageOK n) :
    ∃ s, N ≤ s ∧ nSteps firoozbakht58 s (stageCfg 0) = some (stageCfg N) := by
  induction N with
  | zero => exact ⟨0, Nat.le_refl 0, rfl⟩
  | succ N ih =>
    obtain ⟨s₁, _, hs₁⟩ := ih (fun n hn => hall n (Nat.lt_succ_of_lt hn))
    obtain ⟨s₂, _, hs₂⟩ := stage_advance N (hall N (Nat.lt_succ_self N))
    exact ⟨s₁ + s₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

private theorem stage_reach_or_halt (n : ℕ) :
    Run firoozbakht58 (stageCfg 0) (stageCfg n) ∨
      ∃ c, Run firoozbakht58 (stageCfg 0) c ∧ step firoozbakht58 c = none := by
  induction n with
  | zero => exact Or.inl (Run.refl _)
  | succ n ih =>
    rcases ih with h1 | hhalt
    · cases decStageOK n with
      | isTrue hn => exact Or.inl (Run.trans h1 (stage_advance n hn).run)
      | isFalse hn =>
        obtain ⟨c, h2, hnone⟩ := stage_halt n hn
        exact Or.inr ⟨c, Run.trans h1 h2, hnone⟩
    · exact Or.inr hhalt

/-- Choice-free halting equivalence for `firoozbakht_58`: it halts on the blank tape if and only
if some `n : ℕ` violates `(nthPrime (n + 1)) ^ (n + 1) < (nthPrime n) ^ (n + 2)`. -/
theorem halts_firoozbakht58_iff :
    ConjectureMachines.Halts firoozbakht58 ↔
      ∃ n : ℕ, (nthPrime n) ^ (n + 2) ≤ (nthPrime (n + 1)) ^ (n + 1) := by
  have hiff : (∃ n : ℕ, ¬ StageOK n) ↔
      ∃ n : ℕ, (nthPrime n) ^ (n + 2) ≤ (nthPrime (n + 1)) ^ (n + 1) := by
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, Nat.le_of_not_lt hn⟩
    · rintro ⟨n, hn⟩; exact ⟨n, Nat.not_lt_of_ge hn⟩
  rw [← hiff]
  unfold ConjectureMachines.Halts
  constructor
  · intro hdom
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨b, hb⟩ := hdom
    rw [mem_eval'] at hb
    obtain ⟨hreach, hnone⟩ := hb
    obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
    rcases fail_or_all (k + 1) with hce | hall
    · exact hce
    · obtain ⟨s, hks, hs⟩ := stage_iter_bounded (k + 1) hall
      have h2 := nSteps_bind_eq start_stage hs
      rw [nSteps_eq_none_of_step_none (10 + s) hk hnone (by omega)] at h2
      cases h2
  · rintro ⟨n, hn⟩
    have h_halt : ∃ c, Run firoozbakht58 (stageCfg 0) c ∧ step firoozbakht58 c = none := by
      rcases stage_reach_or_halt n with h1 | hhalt
      · obtain ⟨c, h2, hnone⟩ := stage_halt n hn
        exact ⟨c, Run.trans h1 h2, hnone⟩
      · exact hhalt
    obtain ⟨c, ⟨s, hs⟩, hnone⟩ := h_halt
    rw [Part.dom_iff_mem]
    exact ⟨c, mem_eval'.mpr ⟨nSteps_reaches (nSteps_bind_eq start_stage hs), hnone⟩⟩

end ConjectureMachines.Firoozbakht58
