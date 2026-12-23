/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Riemann77Definition
public import Cryptids.Riemann80.VM
public import Cryptids.Riemann80.Program

/-!
# 77-State Riemann Hypothesis VM Verification & Blank-Tape Boot (`Cryptids.Riemann77.VM`)

Verifies the 77-state binary Turing machine `artifacts/riemann_77/machine.txt` against the
unchanged 91-site 5-register `DAGTree 5` program of `Cryptids.Riemann80.VM` (`shuniaDAG`,
`shuniaPhysProg`, `shuniaSitePath`, `physReg`) using `ZfThirdParty`'s parametric
`LeftShiftArithHW` checkers and `Bootloader.FastBoot`:

1. `riemann77HW_valid`: kernel-checked `checkArithHW` for the 26-state backend.
2. `riemann77Sites_valid`: kernel-checked `checkTreeSite` across all 91/91 sites.
3. `riemann77TM_boot`: pure-kernel `FastBoot` (`3,245` macro-steps = `3,649` raw TM steps)
   from the all-blank tape to canonical `frameZConfigExtra` at `pc = 5`,
   `lregs = [2, 5, 0, 2, 2]`, `pad = 0`, with an 8-cell `extra` file. There is no bootloader
   state: the machine starts directly in a shared decoder state.
4. `boot_to_stage9`: the boot frame is mid-stage (the zero exit of a product-phase `divide`
   loop with junk registers); `Riemann80.Program.rmEval_dirty_to_stage9` carries it to the clean
   stage boundary `(pc = 90, [0, 0, 0, 9, 0])` (`M = 9`, `n = 11`).
5. `halts_candidate_iff_rmHalts`: constructive (`[propext, Quot.sound]`, zero `Classical.choice`)
   equivalence `ConjectureMachines.Halts candidate ↔ RMHalts shuniaLogicalProg (stageState 9)`.
-/

@[expose] public section

namespace ConjectureMachines.Riemann77

open ConjectureMachines
open ZfcIndependentTm
open ZfcIndependentTm.Bootloader
open ZfcIndependentTm.VMCorrectness
open ConjectureMachines.Riemann80.ExtraFrame

/-! ## 1. Balanced-BST Machine Loader & Hardware Specification -/

abbrev numStates : ℕ := 77

instance : NeZero numStates := ⟨by decide⟩

open scoped ZfcIndependentTm.MachineLoader in
/-- 77-state Riemann Hypothesis TM loaded into a balanced `O(log 77)` BST. -/
def riemann77TM : TM numStates :=
  load_tm_bst% "artifacts/riemann_77/machine.txt"

def fin77 (n : ℕ) (h : n < 77 := by decide) : Fin numStates := ⟨n, h⟩

/-- Concrete `LeftShiftArithHW 77 5` hardware state assignment (`W = 15`, `GUARD = 01111`):
`riemann78HW` with states `29..77` of `riemann_78` shifted down by one (state `28` becomes the
start state `0`, and the bootloader state is gone). -/
def riemann77HW : LeftShiftArithHW numStates Riemann80.numRegs where
  winWidth := 15
  homeGuard := [false, true, true, true, true]
  root := fin77 1
  copy0 := fin77 14
  copy1 := fin77 15
  delBegin := fin77 16
  delTest := fin77 17
  gateArith := fin77 18
  retS := fin77 74
  retZ := fin77 75
  readSuccess := fin77 72
  readZero := fin77 73
  chainI := fun j =>
    match j with
    | 0 => fin77 14
    | 1 => fin77 8
    | 2 => fin77 9
    | 3 => fin77 10
    | 4 => fin77 11
    | 5 => fin77 12
    | _ => fin77 13
  chainD := fun j =>
    match j with
    | 0 => fin77 16
    | 1 => fin77 2
    | 2 => fin77 3
    | 3 => fin77 4
    | 4 => fin77 5
    | 5 => fin77 6
    | _ => fin77 7

/-! ## 2. Kernel-Checked Hardware & All-91-Sites Verification -/

theorem riemann77HW_valid : riemann77HW.checkArithHW riemann77TM = true := by
  decide +kernel

theorem riemann77Sites_valid (pc : Fin Riemann80.progLen) :
    riemann77HW.checkTreeSite riemann77TM Riemann80.windowFuel Riemann80.shuniaPhysProg
      Riemann80.shuniaSitePath pc = true := by
  have hall : (List.finRange Riemann80.progLen).all (fun p =>
      riemann77HW.checkTreeSite riemann77TM Riemann80.windowFuel Riemann80.shuniaPhysProg
        Riemann80.shuniaSitePath p) = true := by
    decide +kernel
  exact List.all_eq_true.mp hall pc (List.mem_finRange pc)

/-! ## 3. Pure-Kernel 5,104-Macro-Step Blank-Tape Boot & 113-Step RM Warm-Up -/
/-! ## 3. Pure-Kernel 3,245-Macro-Step Blank-Tape Boot into a Mid-Product Frame -/

abbrev bootBase : ℤ := -85
def bootRho : List Bool := [true, true, true, true, false, false, false, false, true, true, true,
  false, true, true, true, true, false, false, true, true, true, true, false, true, true, false,
    false, false, true, false, false, true, true, true, false, false, true, true, true, true,
      false, true, true, false, false, true, false, true, true, true, true, false, true, true,
        false, true, false, true, true, true, false, false, false, true, true, true, false, true,
          true, true, true, true, false, false, true, false, false, true, true, true]
def bootExtra : List ℕ := [2, 2, 8, 2, 3, 2, 3, 1]
abbrev bootPad : ℕ := 0

/-- The boot lands mid-stage, at the zero exit of a product-phase `divide` loop. -/
def bootLogicalState : RMState Riemann80.numRegs Riemann80.progLen :=
  Riemann80.Program.mkS 5 2 5 0 2 2

def bootLogicalRegs : Fin Riemann80.numRegs → ℕ :=
  bootLogicalState.regs

def bootPhysRegs : Fin Riemann80.numRegs → ℕ :=
  fun r => bootLogicalRegs (Riemann80.invPhysReg r)

def bootPhysState : RMState Riemann80.numRegs Riemann80.progLen :=
  ⟨⟨5, by decide⟩, bootPhysRegs⟩

/-- Canonical Zipper frame reached by `riemann77TM` from the all-`false` tape. -/
def bootTargetZConfig : ZConfig numStates :=
  frameZConfigExtra riemann77HW Riemann80.shuniaSitePath bootBase bootRho bootExtra
    bootPhysState.pc bootPhysState.regs bootPad

private def bootCkpt0 : ZConfig numStates :=
  ⟨some ⟨18, by decide⟩, (-42 : ℤ),
    ⟨[false, false, true, true, true, false],
      false,
      [true, false, false, true, true, false, false, true, false, true, true, true, true, false,
        true, true, false, true, false, true, true, true, false, false, false, true, true, true,
          false, true, true, true, true, true, false, false, true, false, false, true, true, true,
            false]⟩⟩

private def bootCkpt1 : ZConfig numStates :=
  ⟨some ⟨22, by decide⟩, (-80 : ℤ),
    ⟨[true, true, true, false, true, true, false, false, false, true, false, false, true],
      true,
      [true, true, true, true, false, false, false, false, true, true, true, false, true, true,
        true, true, false, false, true, true, true, true, false, true, true, false, false, false,
          true, false, false, true, true, true, false, false, true, true, true, true, false, true,
            true, false, false, true, false, true, true, true, true, false, true, true, false,
              true, false, true, true, true, false, false, false, true, true, true, false, true,
                true, true, true, true, false, false, true, false, false, true, true, true, false]⟩⟩

private def bootCkpt2 : ZConfig numStates :=
  ⟨some ⟨20, by decide⟩, (-120 : ℤ),
    ⟨[true, false, false, false, true, false, true, true, true, true, true, true, false],
      false,
      [true, true, true, false, true, true, true, false, true, true, true, false, true, true, true,
        false, true, true, true, true, true, false, true, true, true, true, false, false, false,
          false, true, false, true, true, true, false, true, true, true, true, true, true, true,
            true, false, false, false, false, true, true, true, false, true, true, true, true,
              false, false, true, true, true, true, false, true, true, false, false, false, true,
                false, false, true, true, true, false, false, true, true, true, true, false, true,
                  true, false, false, true, false, true, true, true, true, false, true, true,
                    false, true, false, true, true, true, false, false, false, true, true, true,
                      false, true, true, true, true, true, false, false, true, false, false, true,
                        true, true, false]⟩⟩

private def bootCkpt3 : ZConfig numStates :=
  ⟨some ⟨17, by decide⟩, (-110 : ℤ),
    ⟨[true, true, false, true, true, true, false, true, true, true, false, true, true, true, false,
      true, true, true, true, true, true, true, true, true, false, true, true, true, false, true,
        true, true, true, false, true, true, true, false, true, true, true, true, false, true,
          true],
      true,
      [true, false, true, true, true, false, true, true, true, true, true, false, true, true, true,
        true, false, false, false, false, true, false, true, true, true, false, true, true, true,
          true, true, true, true, true, false, false, false, false, true, true, true, false, true,
            true, true, true, false, false, true, true, true, true, false, true, true, false,
              false, false, true, false, false, true, true, true, false, false, true, true, true,
                true, false, true, true, false, false, true, false, true, true, true, true, false,
                  true, true, false, true, false, true, true, true, false, false, false, true,
                    true, true, false, true, true, true, true, true, false, false, true, false,
                      false, true, true, true, false]⟩⟩

private def bootCkpt4 : ZConfig numStates :=
  ⟨some ⟨17, by decide⟩, (-98 : ℤ),
    ⟨[true, true, true, false, true, true, true, true, false, true, true, true, true, false, true,
      true, true, false, true, true, false, true, true, true, false, true, true, true, false, true,
        true, true, true, true, true, true, true, true, false, true, true, true, false, true, true,
          true, true, false, true, true, true, false, true, true, true, true, false, true, true],
      true,
      [false, false, true, false, true, false, false, false, true, false, true, true, true, false,
        true, true, true, true, true, true, true, true, false, false, false, false, true, true,
          true, false, true, true, true, true, false, false, true, true, true, true, false, true,
            true, false, false, false, true, false, false, true, true, true, false, false, true,
              true, true, true, false, true, true, false, false, true, false, true, true, true,
                true, false, true, true, false, true, false, true, true, true, false, false, false,
                  true, true, true, false, true, true, true, true, true, false, false, true, false,
                    false, true, true, true, false]⟩⟩

private def bootCkpt5 : ZConfig numStates :=
  ⟨some ⟨14, by decide⟩, (-141 : ℤ),
    ⟨[true, false, true, true, true, true, false, true, true, true, false, true, true, true, true,
      false, true, true],
      true,
      [false, true, true, true, true, true, true, true, true, true, false, true, true, true, false,
        true, true, true, false, true, false, true, true, true, false, true, true, true, true,
          true, true, false, true, true, true, false, true, true, true, false, false, true, true,
            true, true, true, true, true, true, false, false, true, false, true, true, true, false,
              true, true, true, true, true, true, true, true, false, false, false, false, true,
                true, true, false, true, true, true, true, false, false, true, true, true, true,
                  false, true, true, false, false, false, true, false, false, true, true, true,
                    false, false, true, true, true, true, false, true, true, false, false, true,
                      false, true, true, true, true, false, true, true, false, true, false, true,
                        true, true, false, false, false, true, true, true, false, true, true, true,
                          true, true, false, false, true, false, false, true, true, true, false]⟩⟩

private theorem bootSeg0 : zstepsFast riemann77TM 500 ZConfig.init = bootCkpt0 := by
  decide +kernel

private theorem bootSeg1 : zstepsFast riemann77TM 500 bootCkpt0 = bootCkpt1 := by
  decide +kernel

private theorem bootSeg2 : zstepsFast riemann77TM 500 bootCkpt1 = bootCkpt2 := by
  decide +kernel

private theorem bootSeg3 : zstepsFast riemann77TM 500 bootCkpt2 = bootCkpt3 := by
  decide +kernel

private theorem bootSeg4 : zstepsFast riemann77TM 500 bootCkpt3 = bootCkpt4 := by
  decide +kernel

private theorem bootSeg5 : zstepsFast riemann77TM 500 bootCkpt4 = bootCkpt5 := by
  decide +kernel

private theorem bootSeg6 :
    (zstepsFast riemann77TM 245 bootCkpt5).trim = bootTargetZConfig.trim := by
  decide +kernel

/-- **Concrete Blank-Tape Boot**: from the all-`false` tape in state `0`, `riemann77TM` reaches
canonical `frameZConfigExtra` at `pc = 5`, `lregs = [2, 5, 0, 2, 2]`, `pad = 0` in `3,245`
accelerated macro-steps (`3,649` raw TM steps). -/
theorem riemann77TM_boot :
    riemann77TM.Reaches Config.init bootTargetZConfig.toConfig := by
  rw [← ZConfig.init_toConfig]
  exact (reaches_of_zstepsFast bootSeg0)
    |>.trans (reaches_of_zstepsFast bootSeg1)
    |>.trans (reaches_of_zstepsFast bootSeg2)
    |>.trans (reaches_of_zstepsFast bootSeg3)
    |>.trans (reaches_of_zstepsFast bootSeg4)
    |>.trans (reaches_of_zstepsFast bootSeg5)
    |>.trans (reaches_of_zstepsFast_trim bootSeg6)

/-! ## 4. Dirty-Stage RM Bridge -/

/-- From the mid-product boot frame `(pc = 5, [2, 5, 0, 2, 2])`, `shuniaLogicalProg` reaches the
clean stage boundary `stageState 9` (`M = 9`, `n = 11`) without halting
(`Riemann80.Program.rmEval_dirty_to_stage9`, `153,459,256` RM steps). -/
theorem boot_to_stage9 :
    RMHalts Riemann80.shuniaLogicalProg bootLogicalState ↔
      RMHalts Riemann80.shuniaLogicalProg (Riemann80.stageState 9) :=
  Riemann80.Program.rmHalts_dirty_iff_stage9

/-- Complete VM bisimulation for `riemann77TM`: halts from blank tape iff `shuniaLogicalProg`
halts from `stageState 9` (`M = 9`, `n = 11`). -/
theorem riemann77TM_halts_iff :
    riemann77TM.Halts ↔ RMHalts Riemann80.shuniaLogicalProg (Riemann80.stageState 9) := by
  have htm : riemann77TM.Halts ↔ RMHalts Riemann80.shuniaPhysProg bootPhysState := by
    rw [TM.halts_iff_haltsFrom_of_reaches riemann77TM_boot]
    exact haltsFrom_iff_terminates_extra riemann77TM riemann77HW Riemann80.windowFuel
      Riemann80.shuniaPhysProg Riemann80.shuniaSitePath bootBase bootRho bootExtra
      riemann77HW_valid riemann77Sites_valid bootPhysState bootPad
  have hperm : RMHalts Riemann80.shuniaPhysProg bootPhysState ↔
      RMHalts Riemann80.shuniaLogicalProg bootLogicalState := by
    rw [rmHalts_congr_prog Riemann80.shuniaPhysProg
      (fun pc => mapRMInstr Riemann80.physReg (Riemann80.shuniaLogicalProg pc))
      Riemann80.shuniaProg_perm_eq]
    exact rmHalts_perm_iff Riemann80.physReg Riemann80.invPhysReg Riemann80.physReg_inv1
      Riemann80.physReg_inv2 Riemann80.shuniaLogicalProg bootLogicalState
  exact htm.trans (hperm.trans boot_to_stage9)

/-! ## 5. Constructive Bridge (`ConjectureMachines.Halts candidate ↔ riemann77TM.Halts`) -/

private def checkTransEq77 (q : Fin numStates) (s : Fin 2) : Bool :=
  let t := riemann77TM.trans q (Zf173.fin2ToBool s)
  match Machines.riemann77.transition q s with
  | none => t.next.isNone
  | some (w, d, q') =>
    (t.write == Zf173.fin2ToBool w) && (t.dir == Zf173.turingToDir d) && (t.next == some q')

private theorem riemann77_trans_eq_all :
    ((List.finRange numStates).all fun q =>
      checkTransEq77 q ⟨0, by decide⟩ && checkTransEq77 q ⟨1, by decide⟩) = true := by
  decide +kernel

private theorem riemann77_trans_eq (q : Fin numStates) (s : Fin 2) :
    checkTransEq77 q s = true := by
  have hall := List.all_eq_true.mp riemann77_trans_eq_all q (List.mem_finRange q)
  simp only [Bool.and_eq_true] at hall
  rcases s with ⟨v, hv⟩
  match v with
  | 0 => exact hall.1
  | 1 => exact hall.2

private theorem listBlank_head_fin2 (l : ConjectureMachines.ListBlank (Fin 2)) :
    Zf173.fin2ToBool l.head = (l.toList.map Zf173.fin2ToBool).getD 0 false := by
  rcases l with ⟨_ | ⟨a, xs⟩, _⟩ <;> rfl

private theorem listBlank_tail_getD (l : ConjectureMachines.ListBlank (Fin 2)) (k : ℕ) :
    (l.tail.toList.map Zf173.fin2ToBool).getD k false =
      (l.toList.map Zf173.fin2ToBool).getD (k + 1) false := by
  rcases l with ⟨_ | ⟨a, xs⟩, _⟩ <;> rfl

private theorem listBlank_cons_getD (a : Fin 2) (l : ConjectureMachines.ListBlank (Fin 2))
    (k : ℕ) :
    ((l.cons a).toList.map Zf173.fin2ToBool).getD k false =
      (Zf173.fin2ToBool a :: l.toList.map Zf173.fin2ToBool).getD k false := by
  rcases l with ⟨_ | ⟨b, xs⟩, _⟩
  · rcases a with ⟨v, hv⟩
    match v with
    | 0 =>
      have h0 : (⟨0, hv⟩ : Fin 2) = default := rfl
      change ((if (⟨0, hv⟩ : Fin 2) = default then [] else [⟨0, hv⟩]).map
          Zf173.fin2ToBool).getD k false = (false :: []).getD k false
      rw [ite_eq_left h0]
      cases k <;> rfl
    | 1 =>
      have h1 : (⟨1, hv⟩ : Fin 2) ≠ default := fun h => by cases h
      change ((if (⟨1, hv⟩ : Fin 2) = default then [] else [⟨1, hv⟩]).map
          Zf173.fin2ToBool).getD k false = (true :: []).getD k false
      rw [ite_eq_right h1]
      rfl
  · rfl

private theorem tapeToZipper_write_move (T : ConjectureMachines.Tape (Fin 2))
    (w : Fin 2) (d : Turing.Dir) (pos : ℤ) :
    (Zf173.tapeToZipper ((T.write w).move d)).toTape (pos + (Zf173.turingToDir d).delta) =
      ZfcIndependentTm.Tape.write ((Zf173.tapeToZipper T).toTape pos) pos
        (Zf173.fin2ToBool w) := by
  funext i
  cases d with
  | left =>
    have hdelta : (Zf173.turingToDir Turing.Dir.left).delta = -1 := rfl
    rw [hdelta]
    unfold ZfcIndependentTm.Tape.write ZfcIndependentTm.Zipper.toTape Zf173.tapeToZipper
      ConjectureMachines.Tape.move ConjectureMachines.Tape.write
    dsimp only
    by_cases h1 : i = pos + -1
    · subst h1
      have hne : pos + -1 ≠ pos := by omega
      have hnlt : ¬ (pos < pos + -1) := by omega
      have hidx : (pos - (pos + -1) - 1).toNat = 0 := by omega
      simp only [↓reduceIte, hne, hnlt, hidx]
      exact listBlank_head_fin2 T.left
    · by_cases h2 : pos + -1 < i
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : i = pos
        · rw [h3]
          have hidx : (pos - (pos + -1) - 1).toNat = 0 := by omega
          simp only [↓reduceIte, hidx]
          simpa using listBlank_cons_getD w T.right 0
        · have hlt : pos < i := by omega
          have hidx : (i - (pos + -1) - 1).toNat = (i - pos - 1).toNat + 1 := by omega
          simp only [h3, hlt, ↓reduceIte, hidx]
          simpa using listBlank_cons_getD w T.right ((i - pos - 1).toNat + 1)
      · have hne : i ≠ pos := by omega
        have hnlt : ¬ (pos < i) := by omega
        have hidx : (pos - i - 1).toNat = (pos + -1 - i - 1).toNat + 1 := by omega
        simp only [h1, h2, hne, hnlt, ↓reduceIte, hidx]
        exact listBlank_tail_getD T.left (pos + -1 - i - 1).toNat
  | right =>
    have hdelta : (Zf173.turingToDir Turing.Dir.right).delta = 1 := rfl
    rw [hdelta]
    unfold ZfcIndependentTm.Tape.write ZfcIndependentTm.Zipper.toTape Zf173.tapeToZipper
      ConjectureMachines.Tape.move ConjectureMachines.Tape.write
    dsimp only
    by_cases h1 : i = pos + 1
    · subst h1
      have hne : pos + 1 ≠ pos := by omega
      have hlt : pos < pos + 1 := by omega
      have hidx : (pos + 1 - pos - 1).toNat = 0 := by omega
      simp only [↓reduceIte, hne, hlt, hidx]
      exact listBlank_head_fin2 T.right
    · by_cases h2 : pos + 1 < i
      · have hne : i ≠ pos := by omega
        have hlt : pos < i := by omega
        have hidx : (i - pos - 1).toNat = (i - (pos + 1) - 1).toNat + 1 := by omega
        simp only [h1, h2, hne, hlt, ↓reduceIte, hidx]
        exact listBlank_tail_getD T.right (i - (pos + 1) - 1).toNat
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : i = pos
        · rw [h3]
          have hidx : (pos + 1 - pos - 1).toNat = 0 := by omega
          simp only [↓reduceIte, hidx]
          simpa using listBlank_cons_getD w T.left 0
        · have hnlt : ¬ (pos < i) := by omega
          have hidx : (pos + 1 - i - 1).toNat = (pos - i - 1).toNat + 1 := by omega
          simp only [h3, hnlt, ↓reduceIte, hidx]
          simpa using listBlank_cons_getD w T.left ((pos - i - 1).toNat + 1)

private def CfgRep77 (c : ConjectureMachines.Cfg numStates 2)
    (cfg : ZfcIndependentTm.Config numStates) : Prop :=
  ∃ pos : ℤ,
    cfg = { state := some c.state, head := pos, tape := (Zf173.tapeToZipper c.tape).toTape pos }

theorem halts_candidate_iff_riemann77TM_halts :
    Halts candidate ↔ riemann77TM.Halts := by
  have hinit : CfgRep77 (ConjectureMachines.init : ConjectureMachines.Cfg numStates 2)
      (ZfcIndependentTm.Config.init : ZfcIndependentTm.Config numStates) := by
    refine ⟨0, ?_⟩
    change ({ state := some ⟨0, by decide⟩, head := 0, tape := ZfcIndependentTm.Tape.blank } :
        ZfcIndependentTm.Config numStates) =
      { state := some 0, head := 0,
        tape := (Zf173.tapeToZipper (ConjectureMachines.Tape.mk₁ [])).toTape 0 }
    have ht : (Zf173.tapeToZipper (ConjectureMachines.Tape.mk₁ [])).toTape 0 =
        ZfcIndependentTm.Tape.blank :=
      ZfcIndependentTm.Zipper.toTape_blank 0
    rw [ht]
    rfl
  have hsim := ZfcIndependentTm.TM.haltsFrom_iff_terminates
    riemann77TM
    (ConjectureMachines.step Machines.riemann77)
    CfgRep77
    (fun s cfg ⟨pos, hcfg⟩ => by
      subst hcfg
      simp [ZfcIndependentTm.Config.IsHalted])
    (fun s cfg ⟨pos, hcfg⟩ hnone => by
      subst hcfg
      rcases s with ⟨q, T⟩
      refine ⟨1, ?_⟩
      have htr := riemann77_trans_eq q T.head
      unfold ConjectureMachines.step at hnone
      dsimp only at hnone
      cases hq : Machines.riemann77.transition q T.head with
      | none =>
        simp only [checkTransEq77, hq, Option.isNone_iff_eq_none] at htr
        simp only [ZfcIndependentTm.TM.steps, ZfcIndependentTm.TM.step,
          ZfcIndependentTm.Config.IsHalted, ZfcIndependentTm.Zipper.toTape_self]
        exact htr
      | some val =>
        rw [hq] at hnone
        cases hnone)
    (fun s s' cfg ⟨pos, hcfg⟩ hsome => by
      subst hcfg
      rcases s with ⟨q, T⟩
      have htr := riemann77_trans_eq q T.head
      unfold ConjectureMachines.step at hsome
      dsimp only at hsome
      cases hq : Machines.riemann77.transition q T.head with
      | none => rw [hq] at hsome; cases hsome
      | some val =>
        rcases val with ⟨w, d, q'⟩
        rw [hq] at hsome
        simp only [Option.map_some, Option.some.injEq] at hsome
        subst hsome
        simp only [checkTransEq77, hq, Bool.and_eq_true, beq_iff_eq] at htr
        rcases htr with ⟨⟨hw, hd⟩, hnx⟩
        refine ⟨1, Nat.zero_lt_one, pos + (Zf173.turingToDir d).delta, ?_⟩
        simp only [ZfcIndependentTm.TM.steps, ZfcIndependentTm.TM.step,
          ZfcIndependentTm.Zipper.toTape_self]
        have hstep_eq :
            riemann77TM.trans q (Zf173.fin2ToBool T.head) =
              ⟨Zf173.fin2ToBool w, Zf173.turingToDir d, some q'⟩ := by
          cases ht : riemann77TM.trans q (Zf173.fin2ToBool T.head) with
          | mk tw td tnx =>
            rw [ht] at hw hd hnx
            dsimp only at hw hd hnx
            rw [hw, hd, hnx]
        have hcur : (Zf173.tapeToZipper T).cur = Zf173.fin2ToBool T.head := rfl
        rw [hcur, hstep_eq]
        dsimp only
        rw [tapeToZipper_write_move])
    hinit
  exact Zf173.eval_dom_iff_terminates.trans hsim.symm

/-- Constructive end-to-end VM reduction: `riemann77` halts from the blank tape iff
`shuniaLogicalProg` halts from `stageState 9` (`M = 9`, `n = 11`). -/
theorem halts_candidate_iff_rmHalts :
    Halts candidate ↔ RMHalts Riemann80.shuniaLogicalProg (Riemann80.stageState 9) :=
  halts_candidate_iff_riemann77TM_halts.trans riemann77TM_halts_iff

end ConjectureMachines.Riemann77
