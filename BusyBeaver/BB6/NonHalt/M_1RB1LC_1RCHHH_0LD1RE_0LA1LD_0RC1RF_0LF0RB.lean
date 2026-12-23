/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BusyBeaver.Basic
public import BusyBeaver.Bridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Busy Beaver Holdout `1RB1LC_1RC---_0LD1RE_0LA1LD_0RC1RF_0LF0RB`

`IsNotHalt` proof for the 6-state, 2-symbol Dekaheptoid holdout
`1RB1LC_1RC---_0LD1RE_0LA1LD_0RC1RF_0LF0RB`.

Right-turnaround configurations have the lossless gap-list encoding
`cfgC [a₀, ..., aₖ] = 0^∞ (10)^{a₀} 1 (10)^{a₁} 1 ... 1 (10)^{aₖ} C> 0^∞`.
Each turnaround cycle executes a reflected Gray-code counter step:
odd-length lists count down (`b ↦ b - 1`) and even-length lists count up (`b ↦ b + 1`),
incrementing `a_{idx - 1}` where `idx` is the rightmost odd entry and decrementing (or dropping)
the rightmost entry `aₖ`.

On all-even odd-length configurations `2 · c` of length `L = 2m + 1 ≥ 5` with `c[1] ≥ 1`,
one full 3-phase epoch (`DOWN → UP → DOWN`) induces a componentwise monotone operator `T_odd`
satisfying:
1. `c_start L ≤ T_odd (c_start L)` (lower seed is a post-fixed point),
2. `T_odd (c_max L) = c_max L` (upper corner is a fixed point),
3. If `c_start L ≤ c ≤ c_max L`, `c ≤ T_odd c`, and `c[L - 1] = 2^{L - 2}`, then `c = c_max L`.

Consequently, the invariant `c_start L ≤ c ≤ c_max L ∧ c ≤ T_odd c` is preserved under `T_odd`
while `c[L - 1] < 2^{L - 2}`, and at the unique exit `c = c_max L` an explicit length-increasing
jump (`Step A → Step B → Step C`) reaches `c_start (L + 2)`, proving non-halting.
-/

namespace BusyBeaver.M_1RB1LC_1RCHHH_0LD1RE_0LA1LD_0RC1RF_0LF0RB

open Turing BusyBeaver

@[expose] public section

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1RC---_0LD1RE_0LA1LD_0RC1RF_0LF0RB"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

end

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => none
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 5, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 1, Stmt.write 0 Dir.right)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

/-! ## Layer 1: Tape Encoding and Raw Micro-Step Lemmas -/

local infixr:67 " ∷ " => ListBlank.cons

/-- Prepend `(0, 1)^n` onto a left half-tape (representing `(10)^n` left-to-right). -/
private def z01 : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, l => l
  | n + 1, l => (0 : Fin 2) ∷ (1 : Fin 2) ∷ z01 n l

/-- Prepend `(1, 0)^n` onto a right half-tape. -/
private def z10 : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, r => r
  | n + 1, r => (1 : Fin 2) ∷ (0 : Fin 2) ∷ z10 n r

private theorem z01_add (a b : ℕ) (l : ListBlank (Fin 2)) :
    z01 (a + b) l = z01 a (z01 b l) := by
  induction a with
  | zero => simp [z01]
  | succ a ih => simp [Nat.succ_add, z01, ih]

private theorem z10_add (a b : ℕ) (r : ListBlank (Fin 2)) :
    z10 (a + b) r = z10 a (z10 b r) := by
  induction a with
  | zero => simp [z10]
  | succ a ih => simp [Nat.succ_add, z10, ih]

/-- Left half-tape for a head-outward gap list `xs`. -/
private def encLeft : List ℕ → ListBlank (Fin 2)
  | [] => default
  | [a] => z01 a default
  | a :: b :: rest => z01 a ((1 : Fin 2) ∷ encLeft (b :: rest))

/-- Right half-tape for a head-outward gap list `ys`. -/
private def encRight : List ℕ → ListBlank (Fin 2)
  | [] => default
  | [a] => z10 a default
  | a :: b :: rest => z10 a ((1 : Fin 2) ∷ encRight (b :: rest))

/-- Right half-tape with a leading separator `1` when nonempty. -/
private def encRightOpt : List ℕ → ListBlank (Fin 2)
  | [] => default
  | b :: rest => (1 : Fin 2) ∷ encRight (b :: rest)

private theorem encLeft_cons_ne_nil (a : ℕ) {xs : List ℕ} (h : xs ≠ []) :
    encLeft (a :: xs) = z01 a ((1 : Fin 2) ∷ encLeft xs) := by
  cases xs with
  | nil => exact absurd rfl h
  | cons b rest => rfl

private theorem z10_encRightOpt (a : ℕ) (ys : List ℕ) :
    z10 a (encRightOpt ys) = encRight (a :: ys) := by
  cases ys <;> rfl

/-- Right-turnaround configuration `0^∞ (10)^{a₀} 1 ... 1 (10)^{aₖ} C> 0^∞`. -/
private def cfgC (g : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some 2, ⟨0, encLeft g.reverse, default⟩⟩

/-- Head in state `D` reading `l.head`, with `l.tail` to its left and `r` to its right. -/
private def cfgD (l r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some 3, ⟨l.head, l.tail, r⟩⟩

/-- Head in state `C` reading `r.head`, with `l` to its left and `r.tail` to its right. -/
private def cfgCR (l r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some 2, ⟨r.head, l, r.tail⟩⟩

private theorem step_C_to_D (l : ListBlank (Fin 2)) :
    (⟨some 2, ⟨0, l, default⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfgD l default := by
  refine ReachesPlus.single ?_
  simp [step, target_tm, cfgD, Tape.move, Tape.write]

private theorem step_D_one (l r : ListBlank (Fin 2)) :
    (cfgD ((1 : Fin 2) ∷ l) r) [target_tm]⊢⁺ cfgD l ((1 : Fin 2) ∷ r) := by
  refine ReachesPlus.single ?_
  simp [step, target_tm, cfgD, Tape.move, Tape.write]

private theorem step_D_two_01 (l r : ListBlank (Fin 2)) :
    (cfgD ((0 : Fin 2) ∷ (1 : Fin 2) ∷ (0 : Fin 2) ∷ (1 : Fin 2) ∷ l) r) [target_tm]⊢⁺
      cfgD l ((1 : Fin 2) ∷ (0 : Fin 2) ∷ (1 : Fin 2) ∷ (0 : Fin 2) ∷ r) := by
  refine ⟨4, by decide, ?_⟩
  simp [multiStep_succ, step, target_tm, cfgD, Tape.move, Tape.write]

private theorem step_D_even (k : ℕ) (l r : ListBlank (Fin 2)) :
    (cfgD (z01 (2 * k) l) r) [target_tm]⊢* cfgD l (z10 (2 * k) r) := by
  induction k generalizing l r with
  | zero => exact ReachesStar.refl _ _
  | succ k ih =>
    have h1 : z01 (2 * (k + 1)) l =
        (0 : Fin 2) ∷ (1 : Fin 2) ∷ (0 : Fin 2) ∷ (1 : Fin 2) ∷ z01 (2 * k) l := by
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, z01_add]; rfl
    have h2 : z10 (2 * (k + 1)) r =
        z10 (2 * k) ((1 : Fin 2) ∷ (0 : Fin 2) ∷ (1 : Fin 2) ∷ (0 : Fin 2) ∷ r) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, z10_add]; rfl
    rw [h1, h2]
    exact (step_D_two_01 _ _).to_star.trans (ih l _)

private theorem step_D_odd_turn (l r : ListBlank (Fin 2)) :
    (cfgD ((0 : Fin 2) ∷ (1 : Fin 2) ∷ (1 : Fin 2) ∷ l) r) [target_tm]⊢⁺
      cfgCR ((1 : Fin 2) ∷ (0 : Fin 2) ∷ (1 : Fin 2) ∷ l) r := by
  refine ⟨7, by decide, ?_⟩
  simp [multiStep_succ, step, target_tm, cfgD, cfgCR, Tape.move, Tape.write]

private theorem step_D_default (r : ListBlank (Fin 2)) :
    (cfgD default r) [target_tm]⊢⁺ cfgCR ((1 : Fin 2) ∷ (1 : Fin 2) ∷ default) r := by
  refine ⟨3, by decide, ?_⟩
  simp [multiStep_succ, step, target_tm, cfgD, cfgCR, Tape.move, Tape.write]

private theorem step_C_10 (l r : ListBlank (Fin 2)) :
    (cfgCR l ((1 : Fin 2) ∷ (0 : Fin 2) ∷ r)) [target_tm]⊢⁺
      cfgCR ((0 : Fin 2) ∷ (1 : Fin 2) ∷ l) r := by
  refine ⟨2, by decide, ?_⟩
  simp [multiStep_succ, step, target_tm, cfgCR, Tape.move, Tape.write]

private theorem step_C_10_n (n : ℕ) (l r : ListBlank (Fin 2)) :
    (cfgCR l (z10 n r)) [target_tm]⊢* cfgCR (z01 n l) r := by
  induction n generalizing l r with
  | zero => exact ReachesStar.refl _ _
  | succ n ih =>
    have h1 : z10 (n + 1) r = (1 : Fin 2) ∷ (0 : Fin 2) ∷ z10 n r := rfl
    have h2 : z01 (n + 1) l = z01 n ((0 : Fin 2) ∷ (1 : Fin 2) ∷ l) := by
      rw [show n + 1 = n + 1 from rfl, z01_add]; rfl
    rw [h1, h2]
    exact (step_C_10 l _).to_star.trans (ih _ r)

private theorem step_C_110 (l r : ListBlank (Fin 2)) :
    (cfgCR l ((1 : Fin 2) ∷ (1 : Fin 2) ∷ (0 : Fin 2) ∷ r)) [target_tm]⊢⁺
      cfgCR ((1 : Fin 2) ∷ (0 : Fin 2) ∷ (1 : Fin 2) ∷ l) r := by
  refine ⟨5, by decide, ?_⟩
  simp [multiStep_succ, step, target_tm, cfgCR, Tape.move, Tape.write]

private theorem step_C_1110 (l r : ListBlank (Fin 2)) :
    (cfgCR l ((1 : Fin 2) ∷ (1 : Fin 2) ∷ (1 : Fin 2) ∷ (0 : Fin 2) ∷ r)) [target_tm]⊢⁺
      cfgCR ((1 : Fin 2) ∷ (0 : Fin 2) ∷ (1 : Fin 2) ∷ (1 : Fin 2) ∷ l) r := by
  refine ⟨4, by decide, ?_⟩
  simp [multiStep_succ, step, target_tm, cfgCR, Tape.move, Tape.write]

private theorem step_C_1_default (l : ListBlank (Fin 2)) :
    (cfgCR l ((1 : Fin 2) ∷ default)) [target_tm]⊢⁺
      cfgCR ((0 : Fin 2) ∷ (1 : Fin 2) ∷ l) default := by
  refine ⟨2, by decide, ?_⟩
  simp [multiStep_succ, step, target_tm, cfgCR, Tape.move, Tape.write]

/-! ## Layer 2: Sweep Lemmas and Full Lossless Turnaround Steps -/

/-- Every entry except possibly the last is at least `1`. -/
private def AllPosExceptLast : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => 1 ≤ a ∧ AllPosExceptLast (b :: rest)

/-- Decrement the last positive entry, or drop a trailing `0`. -/
private def decLast : List ℕ → List ℕ
  | [] => []
  | [0] => []
  | [a + 1] => [a]
  | a :: b :: rest => a :: decLast (b :: rest)

/-- Rightward sweep of `C>` from `encLeft (a :: xs)` across `1 ∷ encRight ys`. -/
private theorem sweep_C_right :
    ∀ (ys : List ℕ) (a : ℕ) (xs : List ℕ),
      ys ≠ [] → AllPosExceptLast ys →
      (cfgCR (encLeft (a :: xs)) ((1 : Fin 2) ∷ encRight ys)) [target_tm]⊢*
        cfgC (((a + 1) :: xs).reverse ++ decLast ys) := by
  intro ys
  induction ys with
  | nil => intro _ _ h; exact absurd rfl h
  | cons b rest ih =>
    intro a xs _ hall
    cases rest with
    | nil =>
      cases b with
      | zero =>
        simp only [encRight, z10, decLast, List.append_nil, cfgC, List.reverse_reverse]
        have hl : (0 : Fin 2) ∷ (1 : Fin 2) ∷ encLeft (a :: xs) = encLeft ((a + 1) :: xs) := by
          cases xs <;> simp [encLeft, z01]
        have hstep := step_C_1_default (encLeft (a :: xs))
        rw [hl] at hstep
        simpa [cfgCR] using hstep.to_star
      | succ b =>
        simp only [encRight, z10, decLast]
        have h1 := step_C_110 (encLeft (a :: xs)) (z10 b default)
        have h2 := step_C_10_n b
          ((1 : Fin 2) ∷ (0 : Fin 2) ∷ (1 : Fin 2) ∷ encLeft (a :: xs)) default
        have hl : z01 b ((1 : Fin 2) ∷ (0 : Fin 2) ∷ (1 : Fin 2) ∷ encLeft (a :: xs)) =
            encLeft ((((a + 1) :: xs).reverse ++ [b]).reverse) := by
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.reverse_reverse, List.singleton_append]
          rw [encLeft_cons_ne_nil b (by simp)]
          congr 2
          cases xs <;> simp [encLeft, z01]
        have htot := h1.to_star.trans h2
        rw [hl] at htot
        simpa [cfgCR, cfgC] using htot
    | cons c rest' =>
      obtain ⟨hb, hall'⟩ := hall
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
      have hr : (1 : Fin 2) ∷ encRight ((b' + 1) :: c :: rest') =
          (1 : Fin 2) ∷ (1 : Fin 2) ∷ (0 : Fin 2) ∷
            z10 b' ((1 : Fin 2) ∷ encRight (c :: rest')) := rfl
      rw [hr]
      have h1 := step_C_110 (encLeft (a :: xs))
        (z10 b' ((1 : Fin 2) ∷ encRight (c :: rest')))
      have h2 := step_C_10_n b'
        ((1 : Fin 2) ∷ (0 : Fin 2) ∷ (1 : Fin 2) ∷ encLeft (a :: xs))
        ((1 : Fin 2) ∷ encRight (c :: rest'))
      have hl : z01 b' ((1 : Fin 2) ∷ (0 : Fin 2) ∷ (1 : Fin 2) ∷ encLeft (a :: xs)) =
          encLeft (b' :: (a + 1) :: xs) := by
        rw [encLeft_cons_ne_nil b' (by simp)]
        congr 2
        cases xs <;> simp [encLeft, z01]
      have h3 := ih b' ((a + 1) :: xs) (by simp) hall'
      have heq : ((b' + 1) :: (a + 1) :: xs).reverse ++ decLast (c :: rest') =
          ((a + 1) :: xs).reverse ++ decLast ((b' + 1) :: c :: rest') := by
        simp [decLast, List.reverse_cons, List.append_assoc]
      rw [hl] at h2
      rw [heq] at h3
      exact (h1.to_star.trans h2).trans h3

/-- Leftward sweep of `<D` across a head-outward list `ls` of even gaps before nonempty `rs`. -/
private theorem sweep_D_even_list :
    ∀ (ls : List ℕ) (rs ys : List ℕ), (∀ x ∈ ls, x % 2 = 0) → rs ≠ [] →
      (cfgD (encLeft (ls ++ rs)) (encRightOpt ys)) [target_tm]⊢*
        cfgD (encLeft rs) (encRightOpt (ls.reverse ++ ys)) := by
  intro ls
  induction ls with
  | nil => intro rs ys _ _; simp
  | cons a rest ih =>
    intro rs ys hev hrs
    have ha : a % 2 = 0 := hev a (by simp)
    have hrest : ∀ x ∈ rest, x % 2 = 0 := fun x hx => hev x (by simp [hx])
    have hne : rest ++ rs ≠ [] := by intro h; exact hrs (List.append_eq_nil_iff.mp h).2
    rw [List.cons_append, encLeft_cons_ne_nil a hne]
    obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    have h1 := step_D_even k ((1 : Fin 2) ∷ encLeft (rest ++ rs)) (encRightOpt ys)
    rw [z10_encRightOpt] at h1
    have h2 := step_D_one (encLeft (rest ++ rs)) (encRight (2 * k :: ys))
    have h3 := ih rs (2 * k :: ys) hrest hrs
    simpa [encRightOpt, List.reverse_cons, List.append_assoc] using
      (h1.trans h2.to_star).trans h3

/-- Leftward sweep of `<D` across a nonempty list `ls` of all-even gaps all the way to `default`. -/
private theorem sweep_D_all_even :
    ∀ (ls : List ℕ) (ys : List ℕ), ls ≠ [] → (∀ x ∈ ls, x % 2 = 0) →
      (cfgD (encLeft ls) (encRightOpt ys)) [target_tm]⊢*
        cfgD default (encRight (ls.reverse ++ ys)) := by
  intro ls
  induction ls with
  | nil => intro _ h _; exact absurd rfl h
  | cons a rest ih =>
    intro ys _ hev
    have ha : a % 2 = 0 := hev a (by simp)
    obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    cases rest with
    | nil =>
      simp only [encLeft, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append]
      have h1 := step_D_even k default (encRightOpt ys)
      rw [z10_encRightOpt] at h1
      exact h1
    | cons b rest' =>
      have hrest : ∀ x ∈ b :: rest', x % 2 = 0 := fun x hx => hev x (by simp [hx])
      rw [encLeft_cons_ne_nil (2 * k) (by simp)]
      have h1 := step_D_even k ((1 : Fin 2) ∷ encLeft (b :: rest')) (encRightOpt ys)
      rw [z10_encRightOpt] at h1
      have h2 := step_D_one (encLeft (b :: rest')) (encRight (2 * k :: ys))
      have h3 := ih (2 * k :: ys) (by simp) hrest
      simpa [encRightOpt, List.reverse_cons, List.append_assoc] using
        (h1.trans h2.to_star).trans h3

/-- Turnaround Case 1a: rightmost entry is odd (`g = p ++ [a, 2m + 1]`). -/
private theorem cfgC_step_last_odd (p : List ℕ) (a m : ℕ) :
    (cfgC (p ++ [a, 2 * m + 1])) [target_tm]⊢⁺ cfgC (p ++ [a + 1, 2 * m]) := by
  unfold cfgC
  have hrev1 : (p ++ [a, 2 * m + 1]).reverse = (2 * m + 1) :: a :: p.reverse := by simp
  have hrev2 : (p ++ [a + 1, 2 * m]).reverse = (2 * m) :: (a + 1) :: p.reverse := by simp
  rw [hrev1, hrev2, encLeft_cons_ne_nil (2 * m + 1) (by simp), z01_add]
  have h0 := step_C_to_D (z01 (2 * m) (z01 1 ((1 : Fin 2) ∷ encLeft (a :: p.reverse))))
  have h1 := step_D_even m (z01 1 ((1 : Fin 2) ∷ encLeft (a :: p.reverse))) default
  have h2 := step_D_odd_turn (encLeft (a :: p.reverse)) (z10 (2 * m) default)
  have h3 := step_C_10_n (2 * m)
    ((1 : Fin 2) ∷ (0 : Fin 2) ∷ (1 : Fin 2) ∷ encLeft (a :: p.reverse)) default
  have hl : z01 (2 * m) ((1 : Fin 2) ∷ (0 : Fin 2) ∷ (1 : Fin 2) ∷ encLeft (a :: p.reverse)) =
      encLeft ((2 * m) :: (a + 1) :: p.reverse) := by
    rw [encLeft_cons_ne_nil (2 * m) (by simp)]
    congr 2
    cases p.reverse <;> simp [encLeft, z01]
  rw [hl] at h3
  have htot := ((h0.trans_star h1).trans h2).trans_star h3
  simpa [z01, cfgCR] using htot

/-- Turnaround Case 1b: rightmost odd is interior (`g = p ++ a :: (2m + 1) :: evs`, `evs ≠ []`). -/
private theorem cfgC_step_inner_odd (p : List ℕ) (a m : ℕ) (evs : List ℕ)
    (hevs_ne : evs ≠ []) (hevs_even : ∀ x ∈ evs, x % 2 = 0) (hevs_pos : AllPosExceptLast evs) :
    (cfgC (p ++ a :: (2 * m + 1) :: evs)) [target_tm]⊢⁺
      cfgC (p ++ (a + 1) :: (2 * m + 1) :: decLast evs) := by
  unfold cfgC
  have hrev1 : (p ++ a :: (2 * m + 1) :: evs).reverse =
      evs.reverse ++ (2 * m + 1) :: a :: p.reverse := by
    simp [List.reverse_cons, List.append_assoc]
  rw [hrev1]
  have h0 := step_C_to_D (encLeft (evs.reverse ++ (2 * m + 1) :: a :: p.reverse))
  have hrev_even : ∀ x ∈ evs.reverse, x % 2 = 0 := fun x hx =>
    hevs_even x (List.mem_reverse.mp hx)
  have h1 := sweep_D_even_list evs.reverse ((2 * m + 1) :: a :: p.reverse) [] hrev_even (by simp)
  simp only [List.reverse_reverse, List.append_nil] at h1
  have hne_evs : encRightOpt evs = (1 : Fin 2) ∷ encRight evs := by
    cases evs with
    | nil => exact absurd rfl hevs_ne
    | cons _ _ => rfl
  rw [hne_evs] at h1
  rw [encLeft_cons_ne_nil (2 * m + 1) (by simp), z01_add] at h1
  have h2 := step_D_even m (z01 1 ((1 : Fin 2) ∷ encLeft (a :: p.reverse)))
    ((1 : Fin 2) ∷ encRight evs)
  have h3 := step_D_odd_turn (encLeft (a :: p.reverse))
    (z10 (2 * m) ((1 : Fin 2) ∷ encRight evs))
  have h4 := step_C_10_n (2 * m)
    ((1 : Fin 2) ∷ (0 : Fin 2) ∷ (1 : Fin 2) ∷ encLeft (a :: p.reverse))
    ((1 : Fin 2) ∷ encRight evs)
  have hl : z01 (2 * m) ((1 : Fin 2) ∷ (0 : Fin 2) ∷ (1 : Fin 2) ∷ encLeft (a :: p.reverse)) =
      encLeft ((2 * m) :: (a + 1) :: p.reverse) := by
    rw [encLeft_cons_ne_nil (2 * m) (by simp)]
    congr 2
    cases p.reverse <;> simp [encLeft, z01]
  rw [hl] at h4
  have h5 := sweep_C_right evs (2 * m) ((a + 1) :: p.reverse) hevs_ne hevs_pos
  have heq : ((2 * m + 1) :: (a + 1) :: p.reverse).reverse ++ decLast evs =
      p ++ (a + 1) :: (2 * m + 1) :: decLast evs := by
    simp [List.append_assoc]
  rw [heq] at h5
  have htot := (((h0.trans_star h1).trans_star h2).trans h3).trans_star (h4.trans h5)
  simpa [z01, encRightOpt, cfgC] using htot

/-- Turnaround Case 2: all-even list `a :: evs` with `evs ≠ []` and `AllPosExceptLast evs`. -/
private theorem cfgC_step_all_even (a : ℕ) (evs : List ℕ)
    (ha : a % 2 = 0) (hevs_ne : evs ≠ []) (hevs_even : ∀ x ∈ evs, x % 2 = 0)
    (hevs_pos : AllPosExceptLast evs) :
    (cfgC (a :: evs)) [target_tm]⊢⁺ cfgC (0 :: 0 :: (a + 1) :: decLast evs) := by
  unfold cfgC
  have h0 := step_C_to_D (encLeft (a :: evs).reverse)
  have hall_even : ∀ x ∈ (a :: evs).reverse, x % 2 = 0 := by
    intro x hx
    rw [List.mem_reverse, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · exact hevs_even x hx
  have h1 := sweep_D_all_even (a :: evs).reverse [] (by simp) hall_even
  simp only [List.reverse_reverse, List.append_nil] at h1
  have hr : encRight (a :: evs) = z10 a ((1 : Fin 2) ∷ encRight evs) := by
    cases evs with
    | nil => exact absurd rfl hevs_ne
    | cons _ _ => rfl
  rw [hr] at h1
  have h2 := step_D_default (z10 a ((1 : Fin 2) ∷ encRight evs))
  have h3 := step_C_10_n a ((1 : Fin 2) ∷ (1 : Fin 2) ∷ default) ((1 : Fin 2) ∷ encRight evs)
  have hl : z01 a ((1 : Fin 2) ∷ (1 : Fin 2) ∷ default) = encLeft [a, 0, 0] := by
    simp [encLeft, z01]
  rw [hl] at h3
  have h4 := sweep_C_right evs a [0, 0] hevs_ne hevs_pos
  have heq : ((a + 1) :: [0, 0]).reverse ++ decLast evs = 0 :: 0 :: (a + 1) :: decLast evs := by
    simp
  rw [heq] at h4
  have htot := ((h0.trans_star h1).trans h2).trans_star (h3.trans h4)
  simpa [encRightOpt, cfgC] using htot

/-- Turnaround Case 3: all-even list `0 :: 0 :: (b + 1) :: rest` (the `000` transition). -/
private theorem cfgC_step_all_even_00 (b : ℕ) (rest : List ℕ)
    (hb : (b + 1) % 2 = 0) (hrest_even : ∀ x ∈ rest, x % 2 = 0)
    (hrest_pos : AllPosExceptLast rest) :
    (cfgC (0 :: 0 :: (b + 1) :: rest)) [target_tm]⊢⁺
      cfgC (0 :: 0 :: 0 :: 1 :: decLast ((b + 1) :: rest)) := by
  unfold cfgC
  have h0 := step_C_to_D (encLeft (0 :: 0 :: (b + 1) :: rest).reverse)
  have hall_even : ∀ x ∈ (0 :: 0 :: (b + 1) :: rest).reverse, x % 2 = 0 := by
    intro x hx
    rw [List.mem_reverse] at hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · decide
    · decide
    · exact hb
    · exact hrest_even x hx
  have h1 := sweep_D_all_even (0 :: 0 :: (b + 1) :: rest).reverse [] (by simp) hall_even
  simp only [List.reverse_reverse, List.append_nil] at h1
  cases rest with
  | nil =>
    have hr : encRight [0, 0, b + 1] =
        (1 : Fin 2) ∷ (1 : Fin 2) ∷ (1 : Fin 2) ∷ (0 : Fin 2) ∷ z10 b default := rfl
    rw [hr] at h1
    have h2 := step_D_default
      ((1 : Fin 2) ∷ (1 : Fin 2) ∷ (1 : Fin 2) ∷ (0 : Fin 2) ∷ z10 b default)
    have h3 := step_C_1110 ((1 : Fin 2) ∷ (1 : Fin 2) ∷ default) (z10 b default)
    have h4 := step_C_10_n b
      ((1 : Fin 2) ∷ (0 : Fin 2) ∷ (1 : Fin 2) ∷ (1 : Fin 2) ∷
        (1 : Fin 2) ∷ (1 : Fin 2) ∷ default) default
    have hl : z01 b ((1 : Fin 2) ∷ (0 : Fin 2) ∷ (1 : Fin 2) ∷ (1 : Fin 2) ∷
        (1 : Fin 2) ∷ (1 : Fin 2) ∷ default) =
        encLeft (0 :: 0 :: 0 :: 1 :: decLast [b + 1]).reverse := by
      simp only [decLast, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      rw [encLeft_cons_ne_nil b (by simp)]
      simp [encLeft, z01]
    rw [hl] at h4
    have htot := (((h0.trans_star h1).trans h2).trans h3).trans_star h4
    simpa [encRightOpt, cfgCR, cfgC] using htot
  | cons c rest' =>
    have hr : encRight (0 :: 0 :: (b + 1) :: c :: rest') =
        (1 : Fin 2) ∷ (1 : Fin 2) ∷ (1 : Fin 2) ∷ (0 : Fin 2) ∷
          z10 b ((1 : Fin 2) ∷ encRight (c :: rest')) := rfl
    rw [hr] at h1
    have h2 := step_D_default
      ((1 : Fin 2) ∷ (1 : Fin 2) ∷ (1 : Fin 2) ∷ (0 : Fin 2) ∷
        z10 b ((1 : Fin 2) ∷ encRight (c :: rest')))
    have h3 := step_C_1110 ((1 : Fin 2) ∷ (1 : Fin 2) ∷ default)
      (z10 b ((1 : Fin 2) ∷ encRight (c :: rest')))
    have h4 := step_C_10_n b
      ((1 : Fin 2) ∷ (0 : Fin 2) ∷ (1 : Fin 2) ∷ (1 : Fin 2) ∷
        (1 : Fin 2) ∷ (1 : Fin 2) ∷ default)
      ((1 : Fin 2) ∷ encRight (c :: rest'))
    have hl : z01 b ((1 : Fin 2) ∷ (0 : Fin 2) ∷ (1 : Fin 2) ∷ (1 : Fin 2) ∷
        (1 : Fin 2) ∷ (1 : Fin 2) ∷ default) = encLeft [b, 1, 0, 0, 0] := by
      simp [encLeft, z01]
    rw [hl] at h4
    have h5 := sweep_C_right (c :: rest') b [1, 0, 0, 0] (by simp) hrest_pos
    have heq : ((b + 1) :: [1, 0, 0, 0]).reverse ++ decLast (c :: rest') =
        0 :: 0 :: 0 :: 1 :: decLast ((b + 1) :: c :: rest') := by
      simp [decLast]
    rw [heq] at h5
    have htot := (((h0.trans_star h1).trans h2).trans h3).trans_star (h4.trans h5)
    simpa [encRightOpt, cfgC] using htot

/-! ## Base Reachability: Blank Tape → `cfgC [0, 2, 4, 6, 0]` (1,386 steps) -/

private structure ZCfg where
  q : Fin 6
  cur : Fin 2
  l : List (Fin 2)
  r : List (Fin 2)
  deriving DecidableEq

private def zToCfg (z : ZCfg) : Cfg (Fin 2) (Fin 6) :=
  ⟨some z.q, ⟨z.cur, ListBlank.mk z.l, ListBlank.mk z.r⟩⟩

private def zStep (z : ZCfg) : Option ZCfg :=
  match target_tm z.q z.cur with
  | none => none
  | some (none, _) => none
  | some (some q', Stmt.write w Dir.left) =>
    match z.l with
    | [] => some ⟨q', 0, [], w :: z.r⟩
    | x :: xs => some ⟨q', x, xs, w :: z.r⟩
  | some (some q', Stmt.write w Dir.right) =>
    match z.r with
    | [] => some ⟨q', 0, w :: z.l, []⟩
    | x :: xs => some ⟨q', x, w :: z.l, xs⟩

private def zMultiStep : ℕ → ZCfg → Option ZCfg
  | 0, z => some z
  | n + 1, z => (zStep z).bind (zMultiStep n)

private theorem zStep_sound (z z' : ZCfg) (h : zStep z = some z') :
    step target_tm (zToCfg z) = some (zToCfg z') := by
  rcases z with ⟨q, cur, l, r⟩
  fin_cases q <;> fin_cases cur
  all_goals
    unfold zStep target_tm at h
    dsimp only at h
    try cases h
    try
      (cases l <;>
        (dsimp only at h; injection h with h'; subst h';
         simp [zToCfg, step, target_tm, Tape.move, Tape.write, ListBlank.mk_nil]))
    try
      (cases r <;>
        (dsimp only at h; injection h with h'; subst h';
         simp [zToCfg, step, target_tm, Tape.move, Tape.write, ListBlank.mk_nil]))

private theorem zMultiStep_sound :
    ∀ (n : ℕ) (z z' : ZCfg), zMultiStep n z = some z' →
      (zToCfg z) [target_tm]⊢* zToCfg z' := by
  intro n
  induction n with
  | zero =>
    intro z z' h
    simp only [zMultiStep, Option.some.injEq] at h
    subst h; exact ReachesStar.refl _ _
  | succ n ih =>
    intro z z' h
    simp only [zMultiStep] at h
    cases hz : zStep z with
    | none => simp [hz] at h
    | some z1 =>
      simp only [hz, Option.bind_some] at h
      exact (ReachesStar.single (zStep_sound z z1 hz)).trans (ih z1 z' h)

private def zStart5 : ZCfg :=
  ⟨2, 0, [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1], []⟩

private theorem zStart5_eq_cfgC : zToCfg zStart5 = cfgC [0, 2, 4, 6, 0] := by
  rfl

private theorem init_reaches_start5 :
    (init ([] : List (Fin 2))) [target_tm]⊢* cfgC [0, 2, 4, 6, 0] := by
  have h : zMultiStep 1386 ⟨0, 0, [], []⟩ = some zStart5 := by decide +kernel
  have h1 := zMultiStep_sound 1386 ⟨0, 0, [], []⟩ zStart5 h
  rw [zStart5_eq_cfgC] at h1
  exact h1

/-! ## Layer 3: Reflected Gray-Code Counting (`runDown`, `dropDown`, `runUp`, `dropUp`) -/

/-- Number of positive integers `m ≤ x` with `v₂(m) = k`. -/
private def countV2 (x k : ℕ) : ℕ := (x + 2 ^ k) / 2 ^ (k + 1)

/-- `k`-th bit (from LSB) of the reflected binary Gray code of `b`. -/
private def grayParity (b k : ℕ) : ℕ := (b / 2 ^ k + b / 2 ^ (k + 1)) % 2

private theorem exists_pow2_odd : ∀ m : ℕ, 1 ≤ m → ∃ j q, m = 2 ^ j * (2 * q + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hodd : m % 2 = 1
    · exact ⟨0, m / 2, by omega⟩
    · have hhalf : 1 ≤ m / 2 := by omega
      have hlt : m / 2 < m := by omega
      obtain ⟨j, q, hq⟩ := ih (m / 2) hlt hhalf
      refine ⟨j + 1, q, ?_⟩
      calc m = 2 * (m / 2) := by omega
        _ = 2 * (2 ^ j * (2 * q + 1)) := by rw [hq]
        _ = 2 ^ (j + 1) * (2 * q + 1) := by ring

private theorem succ_div_eq (n D : ℕ) (hD : 0 < D) :
    (n + 1) / D = n / D + if D ∣ (n + 1) then 1 else 0 := by
  by_cases h : D ∣ (n + 1)
  · simp only [h, ↓reduceIte]
    obtain ⟨k, hk⟩ := h
    have hk1 : 1 ≤ k := by
      rcases k with _ | k
      · simp at hk
      · omega
    have h1 : (n + 1) / D = k := by rw [hk, Nat.mul_div_cancel_left _ hD]
    have h2 : n = D * (k - 1) + (D - 1) := by
      have : D * k = D * (k - 1) + D := by
        cases k with
        | zero => omega
        | succ k' => simp [Nat.mul_succ]
      omega
    have h3 : n / D = k - 1 := by
      rw [h2, Nat.mul_add_div hD, Nat.div_eq_of_lt (by omega)]; omega
    omega
  · simp only [h, ↓reduceIte, Nat.add_zero]
    have hmod : (n + 1) % D ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
    have hrem : n % D + 1 < D := by
      have := Nat.mod_lt n hD
      have hsucc : (n + 1) % D = (n % D + 1) % D := by simp [Nat.add_mod]
      by_contra hge
      have heq : n % D + 1 = D := by omega
      rw [heq, Nat.mod_self] at hsucc
      exact hmod hsucc
    have hdiv : n = D * (n / D) + n % D := (Nat.div_add_mod n D).symm
    have hdiv2 : n + 1 = D * (n / D) + (n % D + 1) := by omega
    rw [hdiv2, Nat.mul_add_div hD, Nat.div_eq_of_lt hrem, Nat.add_zero]

private theorem pow2_dvd_pow2_odd (j q k : ℕ) :
    2 ^ k ∣ 2 ^ j * (2 * q + 1) ↔ k ≤ j := by
  constructor
  · intro hdvd
    by_contra hgt
    have hle : j + 1 ≤ k := by omega
    have hpow : 2 ^ (j + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hle
    have h2 : 2 ^ (j + 1) ∣ 2 ^ j * (2 * q + 1) := dvd_trans hpow hdvd
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2] at h2
    have h3 : 2 ∣ 2 * q + 1 :=
      (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide : 0 < 2))).mp
        (by simpa [Nat.mul_comm] using h2)
    omega
  · intro hle
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hle) _

private theorem countV2_step (m j q k : ℕ) (hm : m = 2 ^ j * (2 * q + 1)) :
    countV2 m k = countV2 (m - 1) k + if k = j then 1 else 0 := by
  unfold countV2
  have hm_pos : 1 ≤ m := by rw [hm]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have h1 : m + 2 ^ k = (m - 1 + 2 ^ k) + 1 := by omega
  rw [h1, succ_div_eq _ _ (Nat.pow_pos (by decide : 0 < 2))]
  congr 1
  have hiff : 2 ^ (k + 1) ∣ (m - 1 + 2 ^ k) + 1 ↔ k = j := by
    rw [← h1, hm]
    constructor
    · intro hdvd
      by_cases hlt : k < j
      · have hle : k + 1 ≤ j := by omega
        have hdm : 2 ^ (k + 1) ∣ 2 ^ j * (2 * q + 1) :=
          dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hle) _
        have hd2 : 2 ^ (k + 1) ∣ 2 ^ k := (Nat.dvd_add_right hdm).mp hdvd
        have hle2 : 2 ^ (k + 1) ≤ 2 ^ k := Nat.le_of_dvd (Nat.pow_pos (by decide)) hd2
        rw [Nat.pow_succ] at hle2
        have := Nat.pow_pos (a := 2) (n := k) (by decide)
        omega
      · by_cases hgt : j < k
        · have hle1 : j + 1 ≤ k := by omega
          have hle2 : j + 1 ≤ k + 1 := by omega
          have hd1 : 2 ^ (j + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hle1
          have hd2 : 2 ^ (j + 1) ∣ 2 ^ j * (2 * q + 1) + 2 ^ k :=
            dvd_trans (Nat.pow_dvd_pow 2 hle2) hdvd
          have hd3 : 2 ^ (j + 1) ∣ 2 ^ j * (2 * q + 1) := (Nat.dvd_add_left hd1).mp hd2
          have := (pow2_dvd_pow2_odd j q (j + 1)).mp hd3
          omega
        · omega
    · intro hkj
      subst hkj
      refine ⟨q + 1, ?_⟩
      ring
  by_cases hkj : k = j
  · subst hkj
    have h1' := hiff.mpr rfl
    simp only [h1', ↓reduceIte]
  · have h1' : ¬ 2 ^ (k + 1) ∣ (m - 1 + 2 ^ k) + 1 := mt hiff.mp hkj
    simp only [h1', hkj, ↓reduceIte]

private theorem countV2_mono {x y : ℕ} (h : x ≤ y) (k : ℕ) :
    countV2 x k ≤ countV2 y k :=
  Nat.div_le_div_right (by omega)

private theorem countV2_two_mul (x k : ℕ) :
    countV2 (2 * x) (k + 1) = countV2 x k := by
  unfold countV2
  have h1 : 2 * x + 2 ^ (k + 1) = 2 * (x + 2 ^ k) := by ring
  have h2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
  rw [h1, h2, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]

private theorem countV2_two_mul_add_one (x k : ℕ) :
    countV2 (2 * x + 1) (k + 1) = countV2 x k := by
  have hs := countV2_step (2 * x + 1) 0 x (k + 1) (by simp)
  have hne : k + 1 ≠ 0 := by omega
  simp only [hne, ↓reduceIte, Nat.add_zero, Nat.add_sub_cancel] at hs
  rw [hs, countV2_two_mul]

private theorem countV2_zero (k : ℕ) : countV2 0 k = 0 := by
  unfold countV2
  apply Nat.div_eq_of_lt
  rw [Nat.zero_add, Nat.pow_succ]
  have := Nat.pow_pos (a := 2) (n := k) (by decide)
  omega

private theorem countV2_pow2_sub_one (n k : ℕ) :
    countV2 (2 ^ n - 1) k = if k < n then 2 ^ (n - 1 - k) else 0 := by
  unfold countV2
  have hpos : 1 ≤ 2 ^ n := Nat.pow_pos (by decide)
  by_cases hkn : k < n
  · simp only [hkn, ↓reduceIte]
    have hsplit : 2 ^ n = 2 ^ (k + 1) * 2 ^ (n - 1 - k) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h2k : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
    have hlt : 2 ^ k - 1 < 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; omega
    have heq : 2 ^ n - 1 + 2 ^ k = 2 ^ (k + 1) * 2 ^ (n - 1 - k) + (2 ^ k - 1) := by omega
    rw [heq, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hlt, Nat.add_zero]
  · simp only [hkn, ↓reduceIte]
    apply Nat.div_eq_of_lt
    have hle : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ]
    omega

private theorem grayParity_step (m j q k : ℕ) (hm : m = 2 ^ j * (2 * q + 1)) :
    grayParity m k = (grayParity (m - 1) k + if k = j then 1 else 0) % 2 := by
  unfold grayParity
  have hm_pos : 1 ≤ m := by rw [hm]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have hsucc : m = (m - 1) + 1 := by omega
  have h1 : m / 2 ^ k = (m - 1) / 2 ^ k + if k ≤ j then 1 else 0 := by
    conv_lhs => rw [hsucc]
    rw [succ_div_eq _ _ (Nat.pow_pos (by decide : 0 < 2)), ← hsucc, hm]
    simp only [pow2_dvd_pow2_odd]
  have h2 : m / 2 ^ (k + 1) = (m - 1) / 2 ^ (k + 1) + if k + 1 ≤ j then 1 else 0 := by
    conv_lhs => rw [hsucc]
    rw [succ_div_eq _ _ (Nat.pow_pos (by decide : 0 < 2)), ← hsucc, hm]
    simp only [pow2_dvd_pow2_odd]
  rw [h1, h2]
  by_cases hkj : k = j
  · subst hkj
    have hle1 : k ≤ k := le_refl k
    have hle2 : ¬ k + 1 ≤ k := by omega
    simp only [hle1, hle2, ↓reduceIte]; omega
  · by_cases hlt : k < j
    · have h1' : k ≤ j := by omega
      have h2' : k + 1 ≤ j := by omega
      simp only [hkj, h1', h2', ↓reduceIte]; omega
    · have h1' : ¬ k ≤ j := by omega
      have h2' : ¬ k + 1 ≤ j := by omega
      simp only [hkj, h1', h2', ↓reduceIte]; omega

private theorem grayParity_zero_below (m j q k : ℕ) (hm : m = 2 ^ j * (2 * q + 1))
    (hk : k + 1 < j) :
    grayParity m k = 0 ∧ grayParity (m - 1) k = 0 := by
  have h1 : m = 2 ^ (k + 1) * (2 ^ (j - (k + 1)) * (2 * q + 1)) := by
    rw [hm, ← Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have h2 : m = 2 ^ k * (2 ^ (j - k) * (2 * q + 1)) := by
    rw [hm, ← Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have hd1 : m / 2 ^ (k + 1) = 2 ^ (j - (k + 1)) * (2 * q + 1) := by
    rw [h1, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))]
  have hd2 : m / 2 ^ k = 2 ^ (j - k) * (2 * q + 1) := by
    rw [h2, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))]
  have hev1 : 2 ∣ 2 ^ (j - (k + 1)) := dvd_trans (by decide : 2 ∣ 2 ^ 1)
    (Nat.pow_dvd_pow 2 (by omega))
  have hev2 : 2 ∣ 2 ^ (j - k) := dvd_trans (by decide : 2 ∣ 2 ^ 1)
    (Nat.pow_dvd_pow 2 (by omega))
  have hm0 : grayParity m k = 0 := by
    unfold grayParity
    rw [hd1, hd2]
    obtain ⟨u, hu⟩ := hev1
    obtain ⟨v, hv⟩ := hev2
    rw [hu, hv, Nat.mul_assoc, Nat.mul_assoc]; omega
  have hstep := grayParity_step m j q k hm
  have hne : k ≠ j := by omega
  simp only [hne, ↓reduceIte, Nat.add_zero] at hstep
  have hm1 : grayParity (m - 1) k = 0 := by
    have : grayParity (m - 1) k < 2 := Nat.mod_lt _ (by decide)
    omega
  exact ⟨hm0, hm1⟩

private theorem grayParity_one_at_pred (m j q : ℕ) (hm : m = 2 ^ j * (2 * q + 1)) (hj : 1 ≤ j) :
    grayParity m (j - 1) = 1 ∧ grayParity (m - 1) (j - 1) = 1 := by
  have h1 : m / 2 ^ j = 2 * q + 1 := by
    rw [hm, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))]
  have h2 : m / 2 ^ (j - 1) = 2 * (2 * q + 1) := by
    have hpow : 2 ^ j = 2 ^ (j - 1) * 2 := by
      cases j with
      | zero => omega
      | succ j' => simp [Nat.pow_succ]
    rw [hm, hpow, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))]
  have hm1 : grayParity m (j - 1) = 1 := by
    unfold grayParity
    have : j - 1 + 1 = j := by omega
    rw [this, h1, h2]; omega
  have hstep := grayParity_step m j q (j - 1) hm
  have hne : j - 1 ≠ j := by omega
  simp only [hne, ↓reduceIte, Nat.add_zero] at hstep
  have hm2 : grayParity (m - 1) (j - 1) = 1 := by
    have : grayParity (m - 1) (j - 1) < 2 := Nat.mod_lt _ (by decide)
    omega
  exact ⟨hm1, hm2⟩

private theorem grayParity_div2 (b k : ℕ) :
    grayParity (b / 2) k = grayParity b (k + 1) := by
  unfold grayParity
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    show 2 * 2 ^ k = 2 ^ (k + 1) by ring, show 2 * 2 ^ (k + 1) = 2 ^ (k + 1 + 1) by ring]

private theorem grayParity_zero (k : ℕ) : grayParity 0 k = 0 := by
  simp [grayParity]

private theorem grayParity_pow2_sub_one (n k : ℕ) (hn : 1 ≤ n) :
    grayParity (2 ^ n - 1) k = if k + 1 = n then 1 else 0 := by
  by_cases hlt : k + 1 < n
  · have h := (grayParity_zero_below (2 ^ n) n 0 k (by simp) hlt).2
    have hne : k + 1 ≠ n := by omega
    simp [hne, h]
  · by_cases heq : k + 1 = n
    · have h := (grayParity_one_at_pred (2 ^ n) n 0 (by simp) hn).2
      have hsub : n - 1 = k := by omega
      rw [hsub] at h
      simp [heq, h]
    · have hge : n ≤ k := by omega
      have hpow1 : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
      have hpow2 : 2 ^ n ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 1 ≤ 2 ^ n := Nat.pow_pos (by decide)
      unfold grayParity
      rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
      simp [heq]

/-- All interior zeros are leading zeros: every entry to the right of a positive entry
    (except possibly the last entry) is positive. -/
private def PosAfterFirstPos (g : List ℕ) : Prop :=
  ∀ i j, (hi : i < g.length) → (hj : j < g.length) → i < j → j + 1 < g.length →
    1 ≤ g[i] → 1 ≤ g[j]

/-- Gray-code countdown invariant (odd-length phase, `b ↦ b - 1`). -/
private structure IsDown (b : ℕ) (g : List ℕ) : Prop where
  hlen : 3 ≤ g.length
  hblt : b < 2 ^ (g.length - 1)
  hpar : ∀ i, (hi : i < g.length - 1) → g[i]'(by omega) % 2 = grayParity b (g.length - 2 - i)
  hlast_par : g[g.length - 1]'(by omega) % 2 = b % 2

/-- Gray-code countup invariant (even-length phase, `b ↦ b + 1`). -/
private structure IsUp (b : ℕ) (g : List ℕ) : Prop where
  hlen : 3 ≤ g.length
  hblt : b < 2 ^ (g.length - 1)
  hpar : ∀ i, (hi : i < g.length - 1) → g[i]'(by omega) % 2 = grayParity b (g.length - 2 - i)
  hlast_par : g[g.length - 1]'(by omega) % 2 = (b + 1) % 2

private theorem allPosExceptLast_of_forall :
    ∀ (l : List ℕ), (∀ i, (hi : i < l.length) → i + 1 < l.length → 1 ≤ l[i]) →
      AllPosExceptLast l := by
  intro l
  induction l with
  | nil => intro _; trivial
  | cons a rest ih =>
    intro h
    cases rest with
    | nil => trivial
    | cons b rest' =>
      refine ⟨h 0 (by simp) (by simp), ih (fun i hi hlt => ?_)⟩
      have := h (i + 1) (by simpa using hi) (by simpa using hlt)
      simpa using this

private theorem list_split_last_two (g : List ℕ) (h : 2 ≤ g.length) :
    g = g.take (g.length - 2) ++ [g[g.length - 2]'(by omega), g[g.length - 1]'(by omega)] := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    by_cases hlt : i < g.length - 2
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_take, Nat.min_eq_left (show g.length - 2 ≤ g.length by omega)]
      by_cases heq : i = g.length - 2
      · subst heq; simp
      · have heq2 : i = g.length - 1 := by omega
        subst heq2
        have hsub : g.length - 1 - (g.length - 2) = 1 := by omega
        simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]

private theorem list_split_at_idx (g : List ℕ) (idx : ℕ)
    (h1 : 1 ≤ idx) (h2 : idx + 1 < g.length) :
    g = g.take (idx - 1) ++ g[idx - 1]'(by omega) :: g[idx]'(by omega) :: g.drop (idx + 1) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    by_cases hlt : i < idx - 1
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_take, Nat.min_eq_left (show idx - 1 ≤ g.length by omega)]
      by_cases heq1 : i = idx - 1
      · subst heq1; simp
      · by_cases heq2 : i = idx
        · subst heq2
          have hsub : i - (i - 1) = 1 := by omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
        · have hsub : i - (idx - 1) = (i - (idx + 1)) + 2 := by omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
          congr 1; omega

private theorem decLast_len_pos (l : List ℕ) (hne : l ≠ []) (hlast : 1 ≤ l[l.length - 1]'(by
    cases l with | nil => exact absurd rfl hne | cons _ _ => simp)) :
    ∃ hlen : (decLast l).length = l.length,
    (∀ i, (hi : i < l.length - 1) → (decLast l)[i]'(by omega) = l[i]'(by omega)) ∧
    (decLast l)[l.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) =
      l[l.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) - 1 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self, List.getElem_cons_zero] at hlast ⊢
      cases a with
      | zero => omega
      | succ a' =>
        refine ⟨rfl, fun i hi => by omega, ?_⟩
        simp [decLast]
    | cons b rest' =>
      have hlast' : 1 ≤ (b :: rest')[(b :: rest').length - 1]'(by simp) := by
        simpa [List.length_cons] using hlast
      obtain ⟨hlen, hmid, htail⟩ := ih (by simp) hlast'
      refine ⟨by simp [decLast, hlen], ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simp [decLast]
        | succ i' =>
          simp only [decLast, List.getElem_cons_succ]
          exact hmid i' (by simp [List.length_cons] at hi ⊢; omega)
      · simp only [decLast, List.length_cons]
        simpa [Nat.add_sub_cancel] using htail

private theorem decLast_len_zero (l : List ℕ) (hne : l ≠ []) (hlast : l[l.length - 1]'(by
    cases l with | nil => exact absurd rfl hne | cons _ _ => simp) = 0) :
    ∃ hlen : (decLast l).length = l.length - 1,
    ∀ i, (hi : i < l.length - 1) → (decLast l)[i]'(by omega) = l[i]'(by omega) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self, List.getElem_cons_zero] at hlast ⊢
      subst hlast
      exact ⟨rfl, fun i hi => by omega⟩
    | cons b rest' =>
      have hlast' : (b :: rest')[(b :: rest').length - 1]'(by simp) = 0 := by
        simpa [List.length_cons] using hlast
      obtain ⟨hlen, hmid⟩ := ih (by simp) hlast'
      refine ⟨by simp [decLast, hlen], ?_⟩
      intro i hi
      cases i with
      | zero => simp [decLast]
      | succ i' =>
        simp only [decLast, List.getElem_cons_succ]
        exact hmid i' (by simp [List.length_cons] at hi ⊢; omega)

/-- Single Gray-code step (for positive last entry). -/
private theorem cfgC_step_gray_pos (g : List ℕ) (j : ℕ)
    (hlen : 3 ≤ g.length) (hj : j < g.length - 1)
    (hpos : PosAfterFirstPos g)
    (hlast_pos : 1 ≤ g[g.length - 1]'(by omega))
    (hodd : g[g.length - 1 - j]'(by omega) % 2 = 1)
    (heven_after : ∀ k, (hk : k < g.length) → g.length - 1 - j < k → g[k] % 2 = 0) :
    ∃ (g' : List ℕ) (hlen' : g'.length = g.length),
      ((cfgC g) [target_tm]⊢⁺ cfgC g') ∧
      PosAfterFirstPos g' ∧
      (∀ i, (hi : i < g.length - 1) →
        g'[i]'(by omega) = g[i]'(by omega) + if g.length - 2 - i = j then 1 else 0) ∧
      g'[g.length - 1]'(by omega) = g[g.length - 1]'(by omega) - 1 := by
  cases j with
  | zero =>
    have hsplit := list_split_last_two g (by omega)
    set p := g.take (g.length - 2)
    set a := g[g.length - 2]'(by omega)
    set m := g[g.length - 1]'(by omega) / 2
    have hm : g[g.length - 1]'(by omega) = 2 * m + 1 := by
      simp only [Nat.sub_zero] at hodd; omega
    have hstep := cfgC_step_last_odd p a m
    rw [← hm, ← hsplit] at hstep
    have hlen' : (p ++ [a + 1, 2 * m]).length = g.length := by simp [p]; omega
    refine ⟨p ++ [a + 1, 2 * m], hlen', hstep, ?_, ?_, ?_⟩
    · intro i k hi hk hik hklt hgi
      have hgi' : ∀ t, (ht : t < g.length - 1) →
          (p ++ [a + 1, 2 * m])[t]'(by omega) =
            g[t]'(by omega) + if t = g.length - 2 then 1 else 0 := by
        intro t ht
        by_cases hlt : t < g.length - 2
        · rw [List.getElem_append_left (by simp [p]; omega)]
          simp [p, Nat.ne_of_lt hlt]
        · have heq : t = g.length - 2 := by omega
          subst heq
          rw [List.getElem_append_right (by simp [p])]
          simp [p, a]
      have htk : k < g.length - 1 := by omega
      rw [hgi' k htk]
      by_cases hkeq : k = g.length - 2
      · subst hkeq; simp
      · have hti : i < g.length - 1 := by omega
        rw [hgi' i hti] at hgi
        have hieq : i ≠ g.length - 2 := by omega
        simp only [hieq, ↓reduceIte, Nat.add_zero] at hgi
        have := hpos i k (by omega) (by omega) hik (by omega) hgi
        omega
    · intro i hi
      by_cases hlt : i < g.length - 2
      · rw [List.getElem_append_left (by simp [p]; omega)]
        have hne : g.length - 2 - i ≠ 0 := by omega
        simp [p, hne]
      · have heq : i = g.length - 2 := by omega
        subst heq
        rw [List.getElem_append_right (by simp [p])]
        simp [p, a]
    · rw [List.getElem_append_right (by simp [p]; omega)]
      have hsub : g.length - 1 - p.length = 1 := by simp [p]; omega
      simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
      omega
  | succ j' =>
    set idx := g.length - 1 - (j' + 1)
    have hidx1 : 1 ≤ idx := by omega
    have hidx2 : idx + 1 < g.length := by omega
    have hsplit := list_split_at_idx g idx hidx1 hidx2
    set p := g.take (idx - 1)
    set a := g[idx - 1]'(by omega)
    set m := g[idx]'(by omega) / 2
    set evs := g.drop (idx + 1)
    have hm : g[idx]'(by omega) = 2 * m + 1 := by
      have : g[idx]'(by omega) % 2 = 1 := hodd
      omega
    have hevs_ne : evs ≠ [] := by
      intro h; have := congrArg List.length h; simp [evs] at this; omega
    have hevs_even : ∀ x ∈ evs, x % 2 = 0 := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      simp only [evs, List.getElem_drop]
      exact heven_after (idx + 1 + r) (by simp [evs] at hr; omega) (by omega)
    have hevs_pos : AllPosExceptLast evs := by
      apply allPosExceptLast_of_forall
      intro r hr hrlt
      simp only [evs, List.getElem_drop]
      exact hpos idx (idx + 1 + r) (by omega) (by simp [evs] at hr; omega) (by omega)
        (by simp [evs] at hrlt; omega) (by omega)
    have hstep := cfgC_step_inner_odd p a m evs hevs_ne hevs_even hevs_pos
    rw [← hm, ← hsplit] at hstep
    have hevs_last : 1 ≤ evs[evs.length - 1]'(by
        cases heq : evs with | nil => exact absurd heq hevs_ne | cons _ _ => simp) := by
      simp only [evs, List.length_drop, List.getElem_drop]
      have : idx + 1 + (g.length - (idx + 1) - 1) = g.length - 1 := by omega
      simpa [this] using hlast_pos
    obtain ⟨hdec_len, hdec_mid, hdec_last⟩ := decLast_len_pos evs hevs_ne hevs_last
    set g' := p ++ (a + 1) :: (2 * m + 1) :: decLast evs
    have hstep' : (cfgC g) [target_tm]⊢⁺ cfgC g' := by simpa [g', ← hm] using hstep
    have hplen : p.length = idx - 1 := by simp [p]; omega
    have hevslen : evs.length = g.length - (idx + 1) := by simp [evs]
    have hglen' : g'.length = g.length := by
      simp [g', hplen, hdec_len, hevslen]; omega
    have hg'_get : ∀ i, (hi : i < g.length - 1) →
        g'[i]'(by omega) = g[i]'(by omega) + if g.length - 2 - i = j' + 1 then 1 else 0 := by
      intro i hi
      by_cases h1 : i < idx - 1
      · have hne : g.length - 2 - i ≠ j' + 1 := by omega
        simp only [g', hne, ↓reduceIte, Nat.add_zero]
        rw [List.getElem_append_left (by omega)]
        simp [p]
      · by_cases h2 : i = idx - 1
        · subst h2
          have heq : g.length - 2 - (idx - 1) = j' + 1 := by omega
          simp only [g', heq, ↓reduceIte]
          rw [List.getElem_append_right (by omega)]
          simp [hplen, a]
        · by_cases h3 : i = idx
          · subst h3
            have hne : g.length - 2 - idx ≠ j' + 1 := by omega
            simp only [g', hne, ↓reduceIte, Nat.add_zero]
            rw [List.getElem_append_right (by omega)]
            have hsub : idx - p.length = 1 := by omega
            simp [hsub, ← hm]
          · have hne : g.length - 2 - i ≠ j' + 1 := by omega
            simp only [g', hne, ↓reduceIte, Nat.add_zero]
            rw [List.getElem_append_right (by omega)]
            have hsub : i - p.length = (i - (idx + 1)) + 2 := by omega
            simp only [hsub, List.getElem_cons_succ]
            rw [hdec_mid (i - (idx + 1)) (by omega)]
            simp only [evs, List.getElem_drop]
            congr 1; omega
    have hg'_last : g'[g.length - 1]'(by omega) = g[g.length - 1]'(by omega) - 1 := by
      simp only [g']
      rw [List.getElem_append_right (by omega)]
      have hsub : g.length - 1 - p.length = (evs.length - 1) + 2 := by omega
      simp only [hsub, List.getElem_cons_succ, hdec_last]
      simp only [evs, List.length_drop, List.getElem_drop]
      have : idx + 1 + (g.length - (idx + 1) - 1) = g.length - 1 := by omega
      simp [this]
    refine ⟨g', hglen', hstep', ?_, hg'_get, hg'_last⟩
    intro i k hi hk hik hklt hgi
    rw [hg'_get k (by omega)]
    by_cases hkeq : k = idx - 1
    · have : g.length - 2 - k = j' + 1 := by omega
      simp [this]
    · by_cases hi_eq : i = idx - 1
      · subst hi_eq
        by_cases hki : k = idx
        · subst hki; rw [hm]; omega
        · have := hpos idx k (by omega) (by omega) (by omega) (by omega) (by omega)
          omega
      · rw [hg'_get i (by omega)] at hgi
        have hne_i : g.length - 2 - i ≠ j' + 1 := by omega
        simp only [hne_i, ↓reduceIte, Nat.add_zero] at hgi
        have := hpos i k (by omega) (by omega) hik (by omega) hgi
        omega

/-- Single Gray-code drop step (`g[n] = 0`, `j ≥ 1`): increments `g[n - 1 - j]` and drops `0`. -/
private theorem cfgC_step_gray_drop (g : List ℕ) (j : ℕ)
    (hlen : 4 ≤ g.length) (hj1 : 1 ≤ j) (hj2 : j < g.length - 1)
    (hpos : PosAfterFirstPos g)
    (hlast_zero : g[g.length - 1]'(by omega) = 0)
    (hodd : g[g.length - 1 - j]'(by omega) % 2 = 1)
    (heven_after : ∀ k, (hk : k < g.length) → g.length - 1 - j < k → g[k] % 2 = 0) :
    ∃ (g' : List ℕ) (hlen' : g'.length = g.length - 1),
      ((cfgC g) [target_tm]⊢⁺ cfgC g') ∧
      PosAfterFirstPos g' ∧
      ∀ i, (hi : i < g.length - 1) →
        g'[i]'(by omega) = g[i]'(by omega) + if g.length - 2 - i = j then 1 else 0 := by
  set idx := g.length - 1 - j
  have hidx1 : 1 ≤ idx := by omega
  have hidx2 : idx + 1 < g.length := by omega
  have hsplit := list_split_at_idx g idx hidx1 hidx2
  set p := g.take (idx - 1)
  set a := g[idx - 1]'(by omega)
  set m := g[idx]'(by omega) / 2
  set evs := g.drop (idx + 1)
  have hm : g[idx]'(by omega) = 2 * m + 1 := by
    have : g[idx]'(by omega) % 2 = 1 := hodd
    omega
  have hevs_ne : evs ≠ [] := by
    intro h; have := congrArg List.length h; simp [evs] at this; omega
  have hevs_even : ∀ x ∈ evs, x % 2 = 0 := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    simp only [evs, List.getElem_drop]
    exact heven_after (idx + 1 + r) (by simp [evs] at hr; omega) (by omega)
  have hevs_pos : AllPosExceptLast evs := by
    apply allPosExceptLast_of_forall
    intro r hr hrlt
    simp only [evs, List.getElem_drop]
    exact hpos idx (idx + 1 + r) (by omega) (by simp [evs] at hr; omega) (by omega)
      (by simp [evs] at hrlt; omega) (by omega)
  have hstep := cfgC_step_inner_odd p a m evs hevs_ne hevs_even hevs_pos
  rw [← hm, ← hsplit] at hstep
  have hevs_last : evs[evs.length - 1]'(by
      cases heq : evs with | nil => exact absurd heq hevs_ne | cons _ _ => simp) = 0 := by
    simp only [evs, List.length_drop, List.getElem_drop]
    have : idx + 1 + (g.length - (idx + 1) - 1) = g.length - 1 := by omega
    simpa [this] using hlast_zero
  obtain ⟨hdec_len, hdec_mid⟩ := decLast_len_zero evs hevs_ne hevs_last
  set g' := p ++ (a + 1) :: (2 * m + 1) :: decLast evs
  have hstep' : (cfgC g) [target_tm]⊢⁺ cfgC g' := by simpa [g', ← hm] using hstep
  have hplen : p.length = idx - 1 := by simp [p]; omega
  have hevslen : evs.length = g.length - (idx + 1) := by simp [evs]
  have hglen' : g'.length = g.length - 1 := by
    simp [g', hplen, hdec_len, hevslen]; omega
  have hg'_get : ∀ i, (hi : i < g.length - 1) →
      g'[i]'(by omega) = g[i]'(by omega) + if g.length - 2 - i = j then 1 else 0 := by
    intro i hi
    by_cases h1 : i < idx - 1
    · have hne : g.length - 2 - i ≠ j := by omega
      simp only [g', hne, ↓reduceIte, Nat.add_zero]
      rw [List.getElem_append_left (by omega)]
      simp [p]
    · by_cases h2 : i = idx - 1
      · subst h2
        have heq : g.length - 2 - (idx - 1) = j := by omega
        simp only [g', heq, ↓reduceIte]
        rw [List.getElem_append_right (by omega)]
        simp [hplen, a]
      · by_cases h3 : i = idx
        · subst h3
          have hne : g.length - 2 - idx ≠ j := by omega
          simp only [g', hne, ↓reduceIte, Nat.add_zero]
          rw [List.getElem_append_right (by omega)]
          have hsub : idx - p.length = 1 := by omega
          simp [hsub, ← hm]
        · have hne : g.length - 2 - i ≠ j := by omega
          simp only [g', hne, ↓reduceIte, Nat.add_zero]
          rw [List.getElem_append_right (by omega)]
          have hsub : i - p.length = (i - (idx + 1)) + 2 := by omega
          simp only [hsub, List.getElem_cons_succ]
          rw [hdec_mid (i - (idx + 1)) (by omega)]
          simp only [evs, List.getElem_drop]
          congr 1; omega
  refine ⟨g', hglen', hstep', ?_, hg'_get⟩
  intro i k hi hk hik hklt hgi
  rw [hg'_get k (by omega)]
  by_cases hkeq : k = idx - 1
  · have : g.length - 2 - k = j := by omega
    simp [this]
  · by_cases hi_eq : i = idx - 1
    · subst hi_eq
      by_cases hki : k = idx
      · subst hki; rw [hm]; omega
      · have := hpos idx k (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
    · rw [hg'_get i (by omega)] at hgi
      have hne_i : g.length - 2 - i ≠ j := by omega
      simp only [hne_i, ↓reduceIte, Nat.add_zero] at hgi
      have := hpos i k (by omega) (by omega) hik (by omega) hgi
      omega

/-- One step of `IsDown b g` (`1 ≤ b`, `1 ≤ g.last`) → `IsDown (b - 1) g'`. -/
private theorem step_down_one (b : ℕ) (g : List ℕ)
    (hdown : IsDown b g) (hpos : PosAfterFirstPos g)
    (hb : 1 ≤ b) (hlast : 1 ≤ g[g.length - 1]'(by have := hdown.hlen; omega)) :
    ∃ (g' : List ℕ) (hlen' : g'.length = g.length),
      ((cfgC g) [target_tm]⊢⁺ cfgC g') ∧
      IsDown (b - 1) g' ∧
      PosAfterFirstPos g' ∧
      (∀ i, (hi : i < g.length - 1) →
        g'[i]'(by omega) = g[i]'(by omega) +
          (countV2 b (g.length - 2 - i) - countV2 (b - 1) (g.length - 2 - i))) ∧
      g'[g.length - 1]'(by have := hdown.hlen; omega) =
        g[g.length - 1]'(by have := hdown.hlen; omega) - 1 := by
  obtain ⟨hlen, hblt, hpar, hlast_par⟩ := hdown
  obtain ⟨j, q, hbq⟩ := exists_pow2_odd b hb
  have hj : j < g.length - 1 := by
    by_contra hge
    have hpow : 2 ^ (g.length - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ j ≤ b := by rw [hbq]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hodd : g[g.length - 1 - j]'(by omega) % 2 = 1 := by
    cases j with
    | zero =>
      simp only [Nat.sub_zero, hlast_par, hbq, pow_zero, Nat.one_mul]; omega
    | succ j' =>
      have h1 := hpar (g.length - 1 - (j' + 1)) (by omega)
      have hidx : g.length - 2 - (g.length - 1 - (j' + 1)) = j' := by omega
      rw [hidx] at h1
      have h2 := (grayParity_one_at_pred b (j' + 1) q hbq (by omega)).1
      simpa using h1.trans h2
  have hev : ∀ k, (hk : k < g.length) → g.length - 1 - j < k → g[k] % 2 = 0 := by
    intro k hk hgt
    by_cases hklast : k = g.length - 1
    · subst hklast
      rw [hlast_par, hbq]
      cases j with
      | zero => omega
      | succ j' => rw [Nat.pow_succ]; simp [Nat.mul_mod]
    · have h1 := hpar k (by omega)
      have hlt : g.length - 2 - k + 1 < j := by omega
      exact h1.trans (grayParity_zero_below b j q (g.length - 2 - k) hbq hlt).1
  obtain ⟨g', hlen', hreach, hpos', hget', hlast'⟩ :=
    cfgC_step_gray_pos g j hlen hj hpos hlast hodd hev
  have hcnt : ∀ i, (hi : i < g.length - 1) →
      countV2 b (g.length - 2 - i) - countV2 (b - 1) (g.length - 2 - i) =
        if g.length - 2 - i = j then 1 else 0 := by
    intro i _
    rw [countV2_step b j q (g.length - 2 - i) hbq]; omega
  refine ⟨g', hlen', hreach, ⟨by omega, by rw [hlen']; omega, ?_, ?_⟩, hpos', ?_, hlast'⟩
  · intro i hi
    have hi' : i < g.length - 1 := by omega
    have h1 := hget' i hi'
    have h2 := hpar i hi'
    have h3 := grayParity_step b j q (g.length - 2 - i) hbq
    have h4 : g'.length - 2 - i = g.length - 2 - i := by omega
    rw [h4]
    have hgp : grayParity (b - 1) (g.length - 2 - i) < 2 := Nat.mod_lt _ (by decide)
    by_cases hkj : g.length - 2 - i = j
    · have hite : (if g.length - 2 - i = j then 1 else 0) = 1 := by simp [hkj]
      rw [hite] at h1 h3; omega
    · have hite : (if g.length - 2 - i = j then 1 else 0) = 0 := by simp [hkj]
      rw [hite] at h1 h3; omega
  · have h1 : g'[g'.length - 1]'(by omega) = g'[g.length - 1]'(by omega) := by congr 1; omega
    rw [h1, hlast']; omega
  · intro i hi
    rw [hcnt i hi]
    exact hget' i hi

/-- Multi-step Gray-code countdown: `d` steps from `IsDown b g` → `IsDown (b - d) g'`. -/
private theorem runDown :
    ∀ (d b : ℕ) (g : List ℕ) (hd : IsDown b g),
      PosAfterFirstPos g → d ≤ b →
      d ≤ g[g.length - 1]'(by have := hd.hlen; omega) →
      ∃ (g' : List ℕ) (hlen' : g'.length = g.length),
        ((cfgC g) [target_tm]⊢* cfgC g') ∧
        IsDown (b - d) g' ∧
        PosAfterFirstPos g' ∧
        (∀ i, (hi : i < g.length - 1) →
          g'[i]'(by omega) = g[i]'(by omega) +
            (countV2 b (g.length - 2 - i) - countV2 (b - d) (g.length - 2 - i))) ∧
        g'[g.length - 1]'(by have := hd.hlen; omega) =
          g[g.length - 1]'(by have := hd.hlen; omega) - d := by
  intro d
  induction d with
  | zero =>
    intro b g hd hp _ _
    refine ⟨g, rfl, ReachesStar.refl _ _, by simpa using hd, hp, fun i hi => by simp, by simp⟩
  | succ d ih =>
    intro b g hd hp hdb hdl
    have hglen := hd.hlen
    obtain ⟨g1, hlen1, hst1, hd1, hp1, hget1, hlast1⟩ :=
      step_down_one b g hd hp (by omega) (by omega)
    have hdl1 : d ≤ g1[g1.length - 1]'(by have := hd1.hlen; omega) := by
      have : g1[g1.length - 1]'(by have := hd1.hlen; omega) = g1[g.length - 1]'(by omega) := by
        congr 1; omega
      rw [this, hlast1]; omega
    obtain ⟨g2, hlen2, hst2, hd2, hp2, hget2, hlast2⟩ :=
      ih (b - 1) g1 hd1 hp1 (by omega) hdl1
    have hd2' : IsDown (b - (d + 1)) g2 := by
      rw [show b - 1 - d = b - (d + 1) by omega] at hd2; exact hd2
    refine ⟨g2, by omega, hst1.to_star.trans hst2, hd2', hp2, ?_, ?_⟩
    · intro i hi
      have h1 := hget1 i hi
      have h2 := hget2 i (by omega)
      have hle1 : countV2 (b - 1) (g.length - 2 - i) ≤ countV2 b (g.length - 2 - i) :=
        countV2_mono (by omega) _
      have hle2 : countV2 (b - (d + 1)) (g.length - 2 - i) ≤
          countV2 (b - 1) (g.length - 2 - i) := countV2_mono (by omega) _
      have hidx : g1.length - 2 - i = g.length - 2 - i := by omega
      have hsub : b - 1 - d = b - (d + 1) := by omega
      rw [hidx, hsub] at h2
      omega
    · have h2 : g2[g.length - 1]'(by omega) = g2[g1.length - 1]'(by omega) := by congr 1; omega
      rw [h2, hlast2]
      have h1 : g1[g1.length - 1]'(by omega) = g1[g.length - 1]'(by omega) := by congr 1; omega
      rw [h1, hlast1]; omega

/-- Drop step from `IsDown b g` (`g.last = 0`, `b ≥ 2` even, `g.length ≥ 4`)
    to `IsUp (b / 2 - 1) g'`. -/
private theorem dropDown (b : ℕ) (g : List ℕ)
    (hdown : IsDown b g) (hpos : PosAfterFirstPos g)
    (hlen4 : 4 ≤ g.length) (hb : 1 ≤ b)
    (hlast0 : g[g.length - 1]'(by omega) = 0) :
    ∃ (g' : List ℕ) (hlen' : g'.length = g.length - 1),
      ((cfgC g) [target_tm]⊢⁺ cfgC g') ∧
      IsUp (b / 2 - 1) g' ∧
      PosAfterFirstPos g' ∧
      ∀ i, (hi : i < g.length - 1) →
        g'[i]'(by omega) = g[i]'(by omega) +
          (countV2 b (g.length - 2 - i) - countV2 (b - 1) (g.length - 2 - i)) := by
  obtain ⟨hlen, hblt, hpar, hlast_par⟩ := hdown
  have hbeven : b % 2 = 0 := by rw [← hlast_par, hlast0]
  obtain ⟨j, q, hbq⟩ := exists_pow2_odd b hb
  have hj1 : 1 ≤ j := by
    cases j with
    | zero => simp at hbq; omega
    | succ _ => omega
  have hj2 : j < g.length - 1 := by
    by_contra hge
    have hpow : 2 ^ (g.length - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ j ≤ b := by rw [hbq]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hodd : g[g.length - 1 - j]'(by omega) % 2 = 1 := by
    have h1 := hpar (g.length - 1 - j) (by omega)
    have hidx : g.length - 2 - (g.length - 1 - j) = j - 1 := by omega
    rw [hidx] at h1
    exact h1.trans (grayParity_one_at_pred b j q hbq hj1).1
  have hev : ∀ k, (hk : k < g.length) → g.length - 1 - j < k → g[k] % 2 = 0 := by
    intro k hk hgt
    by_cases hklast : k = g.length - 1
    · subst hklast; simp [hlast0]
    · have h1 := hpar k (by omega)
      have hlt : g.length - 2 - k + 1 < j := by omega
      exact h1.trans (grayParity_zero_below b j q (g.length - 2 - k) hbq hlt).1
  obtain ⟨g', hlen', hreach, hpos', hget'⟩ :=
    cfgC_step_gray_drop g j hlen4 hj1 hj2 hpos hlast0 hodd hev
  have hcnt : ∀ i, (hi : i < g.length - 1) →
      countV2 b (g.length - 2 - i) - countV2 (b - 1) (g.length - 2 - i) =
        if g.length - 2 - i = j then 1 else 0 := by
    intro i _; rw [countV2_step b j q (g.length - 2 - i) hbq]; omega
  have hdiv : (b - 1) / 2 = b / 2 - 1 := by omega
  have hblt' : b / 2 - 1 < 2 ^ (g'.length - 1) := by
    have hpow : 2 ^ (g.length - 1) = 2 * 2 ^ (g'.length - 1) := by
      rw [hlen', ← Nat.pow_succ']; congr 1; omega
    omega
  refine ⟨g', hlen', hreach, ⟨by omega, hblt', ?_, ?_⟩, hpos', ?_⟩
  · intro i hi
    have hi' : i < g.length - 1 := by omega
    have h1 := hget' i hi'
    have h2 := hpar i hi'
    have h3 := grayParity_step b j q (g.length - 2 - i) hbq
    have hidx : g'.length - 2 - i + 1 = g.length - 2 - i := by omega
    have hdiv_gp : grayParity (b / 2 - 1) (g'.length - 2 - i) =
        grayParity (b - 1) (g.length - 2 - i) := by
      rw [← hdiv, grayParity_div2, hidx]
    rw [hdiv_gp]
    have hgp : grayParity (b - 1) (g.length - 2 - i) < 2 := Nat.mod_lt _ (by decide)
    by_cases hkj : g.length - 2 - i = j
    · have hite : (if g.length - 2 - i = j then 1 else 0) = 1 := by simp [hkj]
      rw [hite] at h1 h3; omega
    · have hite : (if g.length - 2 - i = j then 1 else 0) = 0 := by simp [hkj]
      rw [hite] at h1 h3; omega
  · have h1 : g'[g'.length - 1]'(by omega) = g'[g.length - 2]'(by omega) := by congr 1; omega
    rw [h1, hget' (g.length - 2) (by omega)]
    have h2 := hpar (g.length - 2) (by omega)
    have h0 : g.length - 2 - (g.length - 2) = 0 := by omega
    rw [h0] at h2 ⊢
    have hne : (0 : ℕ) ≠ j := by omega
    simp only [hne, ↓reduceIte, Nat.add_zero]
    rw [h2]
    unfold grayParity
    simp only [pow_zero, Nat.div_one]
    omega
  · intro i hi; rw [hcnt i hi]; exact hget' i hi

/-- One step of `IsUp b g` (`b + 1 < 2^(g.length - 1)`, `1 ≤ g.last`) → `IsUp (b + 1) g'`. -/
private theorem step_up_one (b : ℕ) (g : List ℕ)
    (hup : IsUp b g) (hpos : PosAfterFirstPos g)
    (hblt1 : b + 1 < 2 ^ (g.length - 1))
    (hlast : 1 ≤ g[g.length - 1]'(by have := hup.hlen; omega)) :
    ∃ (g' : List ℕ) (hlen' : g'.length = g.length),
      ((cfgC g) [target_tm]⊢⁺ cfgC g') ∧
      IsUp (b + 1) g' ∧
      PosAfterFirstPos g' ∧
      (∀ i, (hi : i < g.length - 1) →
        g'[i]'(by omega) = g[i]'(by omega) +
          (countV2 (b + 1) (g.length - 2 - i) - countV2 b (g.length - 2 - i))) ∧
      g'[g.length - 1]'(by have := hup.hlen; omega) =
        g[g.length - 1]'(by have := hup.hlen; omega) - 1 := by
  obtain ⟨hlen, _, hpar, hlast_par⟩ := hup
  obtain ⟨j, q, hbq⟩ := exists_pow2_odd (b + 1) (by omega)
  have hj : j < g.length - 1 := by
    by_contra hge
    have hpow : 2 ^ (g.length - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ j ≤ b + 1 := by rw [hbq]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hodd : g[g.length - 1 - j]'(by omega) % 2 = 1 := by
    cases j with
    | zero =>
      simp only [Nat.sub_zero, hlast_par, hbq, pow_zero, Nat.one_mul]; omega
    | succ j' =>
      have h1 := hpar (g.length - 1 - (j' + 1)) (by omega)
      have hidx : g.length - 2 - (g.length - 1 - (j' + 1)) = j' := by omega
      rw [hidx] at h1
      have h2 := (grayParity_one_at_pred (b + 1) (j' + 1) q hbq (by omega)).2
      simpa using h1.trans h2
  have hev : ∀ k, (hk : k < g.length) → g.length - 1 - j < k → g[k] % 2 = 0 := by
    intro k hk hgt
    by_cases hklast : k = g.length - 1
    · subst hklast
      rw [hlast_par, hbq]
      cases j with
      | zero => omega
      | succ j' => rw [Nat.pow_succ]; simp [Nat.mul_mod]
    · have h1 := hpar k (by omega)
      have hlt : g.length - 2 - k + 1 < j := by omega
      have h2 := (grayParity_zero_below (b + 1) j q (g.length - 2 - k) hbq hlt).2
      simpa using h1.trans h2
  obtain ⟨g', hlen', hreach, hpos', hget', hlast'⟩ :=
    cfgC_step_gray_pos g j hlen hj hpos hlast hodd hev
  have hcnt : ∀ i, (hi : i < g.length - 1) →
      countV2 (b + 1) (g.length - 2 - i) - countV2 b (g.length - 2 - i) =
        if g.length - 2 - i = j then 1 else 0 := by
    intro i _
    have hs := countV2_step (b + 1) j q (g.length - 2 - i) hbq
    simp only [Nat.add_sub_cancel] at hs; omega
  refine ⟨g', hlen', hreach, ⟨by omega, by rw [hlen']; exact hblt1, ?_, ?_⟩, hpos', ?_, hlast'⟩
  · intro i hi
    have hi' : i < g.length - 1 := by omega
    have h1 := hget' i hi'
    have h2 := hpar i hi'
    have h3 := grayParity_step (b + 1) j q (g.length - 2 - i) hbq
    simp only [Nat.add_sub_cancel] at h3
    have h4 : g'.length - 2 - i = g.length - 2 - i := by omega
    rw [h4, h3, h1]
    by_cases hkj : g.length - 2 - i = j
    · have hite : (if g.length - 2 - i = j then 1 else 0) = 1 := by simp [hkj]
      rw [hite]; omega
    · have hite : (if g.length - 2 - i = j then 1 else 0) = 0 := by simp [hkj]
      rw [hite]; omega
  · have h1 : g'[g'.length - 1]'(by omega) = g'[g.length - 1]'(by omega) := by congr 1; omega
    rw [h1, hlast']; omega
  · intro i hi; rw [hcnt i hi]; exact hget' i hi

/-- Multi-step Gray-code countup: `d` steps from `IsUp b g` → `IsUp (b + d) g'`. -/
private theorem runUp :
    ∀ (d b : ℕ) (g : List ℕ) (hu : IsUp b g),
      PosAfterFirstPos g → b + d < 2 ^ (g.length - 1) →
      d ≤ g[g.length - 1]'(by have := hu.hlen; omega) →
      ∃ (g' : List ℕ) (hlen' : g'.length = g.length),
        ((cfgC g) [target_tm]⊢* cfgC g') ∧
        IsUp (b + d) g' ∧
        PosAfterFirstPos g' ∧
        (∀ i, (hi : i < g.length - 1) →
          g'[i]'(by omega) = g[i]'(by omega) +
            (countV2 (b + d) (g.length - 2 - i) - countV2 b (g.length - 2 - i))) ∧
        g'[g.length - 1]'(by have := hu.hlen; omega) =
          g[g.length - 1]'(by have := hu.hlen; omega) - d := by
  intro d
  induction d with
  | zero =>
    intro b g hu hp _ _
    refine ⟨g, rfl, ReachesStar.refl _ _, by simpa using hu, hp, fun i hi => by simp, by simp⟩
  | succ d ih =>
    intro b g hu hp hblt hdl
    have hglen := hu.hlen
    obtain ⟨g1, hlen1, hst1, hu1, hp1, hget1, hlast1⟩ :=
      step_up_one b g hu hp (by omega) (by omega)
    have hdl1 : d ≤ g1[g1.length - 1]'(by have := hu1.hlen; omega) := by
      have : g1[g1.length - 1]'(by have := hu1.hlen; omega) = g1[g.length - 1]'(by omega) := by
        congr 1; omega
      rw [this, hlast1]; omega
    obtain ⟨g2, hlen2, hst2, hu2, hp2, hget2, hlast2⟩ :=
      ih (b + 1) g1 hu1 hp1 (by rw [hlen1]; omega) hdl1
    have hu2' : IsUp (b + (d + 1)) g2 := by
      rw [show b + 1 + d = b + (d + 1) by omega] at hu2; exact hu2
    refine ⟨g2, by omega, hst1.to_star.trans hst2, hu2', hp2, ?_, ?_⟩
    · intro i hi
      have h1 := hget1 i hi
      have h2 := hget2 i (by omega)
      have hle1 : countV2 b (g.length - 2 - i) ≤ countV2 (b + 1) (g.length - 2 - i) :=
        countV2_mono (by omega) _
      have hle2 : countV2 (b + 1) (g.length - 2 - i) ≤
          countV2 (b + (d + 1)) (g.length - 2 - i) := countV2_mono (by omega) _
      have hidx : g1.length - 2 - i = g.length - 2 - i := by omega
      have hadd : b + 1 + d = b + (d + 1) := by omega
      rw [hidx, hadd] at h2
      omega
    · have h2 : g2[g.length - 1]'(by omega) = g2[g1.length - 1]'(by omega) := by congr 1; omega
      rw [h2, hlast2]
      have h1 : g1[g1.length - 1]'(by omega) = g1[g.length - 1]'(by omega) := by congr 1; omega
      rw [h1, hlast1]; omega

/-- Drop step from `IsUp b g` (`g.last = 0`, `b + 1 < 2^(g.length - 1)`)
    to `IsDown ((b + 1) / 2) g'`. -/
private theorem dropUp (b : ℕ) (g : List ℕ)
    (hup : IsUp b g) (hpos : PosAfterFirstPos g)
    (hlen4 : 4 ≤ g.length) (hblt1 : b + 1 < 2 ^ (g.length - 1))
    (hlast0 : g[g.length - 1]'(by omega) = 0) :
    ∃ (g' : List ℕ) (hlen' : g'.length = g.length - 1),
      ((cfgC g) [target_tm]⊢⁺ cfgC g') ∧
      IsDown ((b + 1) / 2) g' ∧
      PosAfterFirstPos g' ∧
      ∀ i, (hi : i < g.length - 1) →
        g'[i]'(by omega) = g[i]'(by omega) +
          (countV2 (b + 1) (g.length - 2 - i) - countV2 b (g.length - 2 - i)) := by
  obtain ⟨hlen, _, hpar, hlast_par⟩ := hup
  have hbodd : (b + 1) % 2 = 0 := by rw [← hlast_par, hlast0]
  obtain ⟨j, q, hbq⟩ := exists_pow2_odd (b + 1) (by omega)
  have hj1 : 1 ≤ j := by
    cases j with
    | zero => simp at hbq; omega
    | succ _ => omega
  have hj2 : j < g.length - 1 := by
    by_contra hge
    have hpow : 2 ^ (g.length - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ j ≤ b + 1 := by rw [hbq]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hodd : g[g.length - 1 - j]'(by omega) % 2 = 1 := by
    have h1 := hpar (g.length - 1 - j) (by omega)
    have hidx : g.length - 2 - (g.length - 1 - j) = j - 1 := by omega
    rw [hidx] at h1
    have h2 := (grayParity_one_at_pred (b + 1) j q hbq hj1).2
    simpa using h1.trans h2
  have hev : ∀ k, (hk : k < g.length) → g.length - 1 - j < k → g[k] % 2 = 0 := by
    intro k hk hgt
    by_cases hklast : k = g.length - 1
    · subst hklast; simp [hlast0]
    · have h1 := hpar k (by omega)
      have hlt : g.length - 2 - k + 1 < j := by omega
      have h2 := (grayParity_zero_below (b + 1) j q (g.length - 2 - k) hbq hlt).2
      simpa using h1.trans h2
  obtain ⟨g', hlen', hreach, hpos', hget'⟩ :=
    cfgC_step_gray_drop g j hlen4 hj1 hj2 hpos hlast0 hodd hev
  have hcnt : ∀ i, (hi : i < g.length - 1) →
      countV2 (b + 1) (g.length - 2 - i) - countV2 b (g.length - 2 - i) =
        if g.length - 2 - i = j then 1 else 0 := by
    intro i _
    have hs := countV2_step (b + 1) j q (g.length - 2 - i) hbq
    simp only [Nat.add_sub_cancel] at hs; omega
  have hblt' : (b + 1) / 2 < 2 ^ (g'.length - 1) := by
    have hpow : 2 ^ (g.length - 1) = 2 * 2 ^ (g'.length - 1) := by
      rw [hlen', ← Nat.pow_succ']; congr 1; omega
    omega
  refine ⟨g', hlen', hreach, ⟨by omega, hblt', ?_, ?_⟩, hpos', ?_⟩
  · intro i hi
    have hi' : i < g.length - 1 := by omega
    have h1 := hget' i hi'
    have h2 := hpar i hi'
    have h3 := grayParity_step (b + 1) j q (g.length - 2 - i) hbq
    simp only [Nat.add_sub_cancel] at h3
    have hidx : g'.length - 2 - i + 1 = g.length - 2 - i := by omega
    rw [grayParity_div2, hidx, h3, h1]
    by_cases hkj : g.length - 2 - i = j
    · have hite : (if g.length - 2 - i = j then 1 else 0) = 1 := by simp [hkj]
      rw [hite]; omega
    · have hite : (if g.length - 2 - i = j then 1 else 0) = 0 := by simp [hkj]
      rw [hite]; omega
  · have h1 : g'[g'.length - 1]'(by omega) = g'[g.length - 2]'(by omega) := by congr 1; omega
    rw [h1, hget' (g.length - 2) (by omega)]
    have h2 := hpar (g.length - 2) (by omega)
    have h0 : g.length - 2 - (g.length - 2) = 0 := by omega
    rw [h0] at h2 ⊢
    have hne : (0 : ℕ) ≠ j := by omega
    simp only [hne, ↓reduceIte, Nat.add_zero]
    rw [h2]
    unfold grayParity
    simp only [pow_zero, Nat.div_one]
    omega
  · intro i hi; rw [hcnt i hi]; exact hget' i hi

/-! ## Layer 4: Monotone Epoch Operator `T_odd`, Uniqueness, and Length-Increasing Jump -/

private theorem two_pow_le {k n : ℕ} (h : k ≤ n) : 2 ^ k ≤ 2 ^ n :=
  Nat.pow_le_pow_right (by decide) h

private theorem two_pow_split {a b n : ℕ} (h : n = a + b) : 2 ^ n = 2 ^ b * 2 ^ a := by
  rw [h, Nat.pow_add, Nat.mul_comm]

/-- Exact entry `p` of the monotone epoch operator `T_odd c` on an odd-length list `c`. -/
private def tEntry (c : List ℕ) (p : ℕ) : ℕ :=
  let L := c.length
  let cl := c.getD (L - 1) 0
  let cp := c.getD (L - 2) 0
  let A := 2 ^ (L - 2) + 2 * cp
  let B := 2 ^ (L - 2) - cl - 1
  if p = 0 then (if 2 ^ (L - 3) ≤ cp then 1 else 0)
  else if p = 1 then 1 + (if 2 ^ (L - 2) ≤ cp then 1 else 0)
  else if p = 2 then c.getD 0 0 + 1 + countV2 A (L - 3) - countV2 B (L - 3)
  else if p + 1 < L then
    c.getD (p - 2) 0 + 2 ^ (p - 3) + countV2 A (L - 1 - p) - countV2 B (L - 1 - p)
  else
    c.getD (L - 3) 0 + (cl + 1) / 2 - 2 ^ (L - 4)

/-- One full 3-phase epoch operator on half-gaps `c` (`g = 2 · c`). -/
private def T_odd (c : List ℕ) : List ℕ :=
  List.ofFn (fun i : Fin c.length => tEntry c i.val)

private theorem length_T_odd (c : List ℕ) : (T_odd c).length = c.length := by
  simp [T_odd]

private theorem getElem_T_odd (c : List ℕ) (p : ℕ) (hp : p < c.length) :
    (T_odd c)[p]'(by simp [T_odd, hp]) = tEntry c p := by
  simp [T_odd]

private theorem getD_T_odd (c : List ℕ) (p : ℕ) (hp : p < c.length) :
    (T_odd c).getD p 0 = tEntry c p := by
  rw [List.getD_eq_getElem _ _ (by simp [T_odd, hp]), getElem_T_odd c p hp]

private theorem countV2_zero_eq (x : ℕ) : countV2 x 0 = (x + 1) / 2 := by
  simp [countV2]

set_option maxHeartbeats 800000 in
-- Three-phase Gray-code epoch proof with `cl = 0` vs `cl ≥ 1` case split and entrywise verification.
/-- Core 3-phase epoch execution: `cfgC (2 · c) ⊢⁺ cfgC (2 · T_odd c)` whenever `c` is in domain. -/
private theorem epoch_T_odd (c : List ℕ) (hL : 5 ≤ c.length)
    (hpos : ∀ i, (hi : i < c.length) → 1 ≤ i → i + 1 < c.length → 1 ≤ c[i])
    (hcl : c[c.length - 1]'(by omega) < 2 ^ (c.length - 2))
    (hcp : c[c.length - 2]'(by omega) ≤ 3 * 2 ^ (c.length - 3) - 2)
    (hge : 2 ^ (c.length - 4) ≤ c[c.length - 3]'(by omega) + (c[c.length - 1]'(by omega) + 1) / 2) :
    (cfgC (c.map (2 * ·))) [target_tm]⊢⁺ cfgC ((T_odd c).map (2 * ·)) := by
  set L := c.length
  set cl := c[L - 1]'(by omega)
  set cp := c[L - 2]'(by omega)
  have hcl' : cl < 2 ^ (L - 2) := hcl
  have hcp' : cp ≤ 3 * 2 ^ (L - 3) - 2 := hcp
  have hge' : 2 ^ (L - 4) ≤ c[L - 3]'(by omega) + (cl + 1) / 2 := hge
  set g0 := c.map (2 * ·)
  have hc_ne : c ≠ [] := by
    intro h
    have hL0 : L = 0 := by simp [L, h]
    omega
  obtain ⟨c0, ct, hct⟩ : ∃ c0 ct, c = c0 :: ct := List.exists_cons_of_ne_nil hc_ne
  have hctl : ct.length = L - 1 := by
    have : c.length = ct.length + 1 := by rw [hct]; simp
    omega
  have hct_ne : ct ≠ [] := by intro h; simp [h] at hctl; omega
  have hg0_eq : g0 = (2 * c0) :: ct.map (2 * ·) := by simp [g0, hct]
  have hct_pos : AllPosExceptLast (ct.map (2 * ·)) := by
    apply allPosExceptLast_of_forall
    intro i hi hilt
    simp only [List.length_map, List.getElem_map] at hi hilt ⊢
    have h1 := hpos (i + 1) (by omega) (by omega) (by omega)
    have hc_get : c[i + 1]'(by omega) = ct[i]'(by omega) := by simp [hct]
    omega
  have hct_even : ∀ x ∈ ct.map (2 * ·), x % 2 = 0 := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; omega
  have hstep0 := cfgC_step_all_even (2 * c0) (ct.map (2 * ·)) (by omega)
    (by simp [hct_ne]) hct_even hct_pos
  rw [← hg0_eq] at hstep0
  have hct_last_eq : ct[ct.length - 1]'(by omega) = cl := by
    have h1 : c[L - 1]'(by omega) = ct[ct.length - 1]'(by omega) := by
      have hidx : L - 1 = (ct.length - 1) + 1 := by omega
      simp only [hidx, hct, List.getElem_cons_succ]
    exact h1.symm
  -- Phase 1: reach `g1` of length `L + 1` with `IsUp (2^(L-2) - 1 - cl) g1`
  have hP1 : ∃ (g1 : List ℕ) (hlen1 : g1.length = L + 1),
      ((cfgC g0) [target_tm]⊢⁺ cfgC g1) ∧
      IsUp (2 ^ (L - 2) - 1 - cl) g1 ∧
      PosAfterFirstPos g1 ∧
      (∀ p, (hp : p < L + 1) →
        g1[p]'(by omega) =
          (if p < 2 then 0
           else if p = 2 then 2 * c[0]'(by omega) + 1
           else 2 * c[p - 2]'(by omega)) +
          (if p < 2 then 0
           else if p < L then
             2 ^ (p - 2) - countV2 (2 ^ (L - 2) - 1 - cl) (L - 1 - p)
           else cl)) := by
    set B := 2 ^ (L - 2) - 1 - cl
    have hpow2 : 1 ≤ 2 ^ (L - 2) := Nat.pow_pos (by decide)
    by_cases hcl0 : cl = 0
    · have hct_last : (ct.map (2 * ·))[(ct.map (2 * ·)).length - 1]'(by simp; omega) = 0 := by
        simp only [List.length_map, List.getElem_map]; omega
      obtain ⟨hdec_len, hdec_mid⟩ := decLast_len_zero (ct.map (2 * ·)) (by simp [hct_ne]) hct_last
      set g1 := 0 :: 0 :: (2 * c0 + 1) :: decLast (ct.map (2 * ·))
      have hlen1 : g1.length = L + 1 := by simp [g1, hdec_len, hctl]; omega
      have hg1_val : ∀ p, (hp : p < L + 1) →
          g1[p]'(by omega) =
            if p < 2 then 0
            else if p = 2 then 2 * c[0]'(by omega) + 1
            else 2 * c[p - 2]'(by omega) := by
        intro p hp
        match p with
        | 0 => simp [g1]
        | 1 => simp [g1]
        | 2 => simp [g1, hct]
        | p' + 3 =>
          have h1 : ¬ p' + 3 < 2 := by omega
          have h2 : p' + 3 ≠ 2 := by omega
          simp only [g1, h1, h2, ↓reduceIte, List.getElem_cons_succ]
          rw [hdec_mid p' (by simp [hctl]; omega)]
          simp only [List.getElem_map]
          have : c[p' + 3 - 2]'(by omega) = ct[p']'(by omega) := by
            simp only [show p' + 3 - 2 = p' + 1 by omega, hct, List.getElem_cons_succ]
          rw [this]
      have hB_eq : B = 2 ^ (L - 2) - 1 := by simp [B, hcl0]
      have hup1 : IsUp B g1 := by
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [hlen1, hB_eq, show L + 1 - 1 = L by omega]
          have : 2 ^ (L - 2) < 2 ^ L := Nat.pow_lt_pow_right (by decide) (by omega)
          omega
        · intro i hi
          rw [hg1_val i (by omega), hB_eq, grayParity_pow2_sub_one (L - 2) _ (by omega)]
          have hsub : g1.length - 2 - i + 1 = L - 2 ↔ i = 2 := by omega
          by_cases hi2 : i = 2
          · subst hi2; simp [hsub.mpr rfl]
          · have hne : ¬ (g1.length - 2 - i + 1 = L - 2) := mt hsub.mp hi2
            by_cases hi0 : i < 2
            · simp only [hi0, hne, ↓reduceIte]
            · simp only [hi0, hi2, hne, ↓reduceIte]; omega
        · have hidx : g1[g1.length - 1]'(by omega) = g1[L]'(by omega) := by congr 1; omega
          rw [hidx, hg1_val L (by omega), hB_eq]
          have h1 : ¬ L < 2 := by omega
          have h2 : L ≠ 2 := by omega
          simp only [h1, h2, ↓reduceIte, Nat.sub_add_cancel hpow2]
          have h2dvd : 2 ∣ 2 ^ (L - 2) := dvd_trans (by decide : 2 ∣ 2 ^ 1)
            (Nat.pow_dvd_pow 2 (by omega))
          obtain ⟨u, hu⟩ := h2dvd
          rw [hu]; omega
      have hpos1 : PosAfterFirstPos g1 := by
        intro i j hi hj hij hjlt hgi
        rw [hg1_val j (by omega)]
        by_cases hj2 : j < 2
        · rw [hg1_val i (by omega)] at hgi
          have hi2 : i < 2 := by omega
          simp only [hi2, ↓reduceIte] at hgi; omega
        · by_cases hjeq : j = 2
          · subst hjeq; simp
          · simp only [hj2, hjeq, ↓reduceIte]
            have := hpos (j - 2) (by omega) (by omega) (by omega)
            omega
      refine ⟨g1, hlen1, hstep0, hup1, hpos1, ?_⟩
      intro p hp
      rw [hg1_val p hp, hB_eq]
      by_cases hp2 : p < 2
      · simp only [hp2, ↓reduceIte]
      · by_cases hpL : p < L
        · simp only [hp2, hpL, ↓reduceIte]
          rw [countV2_pow2_sub_one (L - 2) (L - 1 - p)]
          have hlt : L - 1 - p < L - 2 := by omega
          have hsub : L - 2 - 1 - (L - 1 - p) = p - 2 := by omega
          simp only [hlt, hsub, ↓reduceIte, Nat.sub_self, Nat.add_zero]
        · simp only [hp2, hpL, hcl0, ↓reduceIte, Nat.add_zero]
    · have hcl_pos : 1 ≤ cl := by omega
      have hct_last : 1 ≤ (ct.map (2 * ·))[(ct.map (2 * ·)).length - 1]'(by simp; omega) := by
        simp only [List.length_map, List.getElem_map]; omega
      obtain ⟨hdec_len, hdec_mid, hdec_last⟩ :=
        decLast_len_pos (ct.map (2 * ·)) (by simp [hct_ne]) hct_last
      set g1a := 0 :: 0 :: (2 * c0 + 1) :: decLast (ct.map (2 * ·))
      have hlen1a : g1a.length = L + 2 := by simp [g1a, hdec_len, hctl]; omega
      have hg1a_val : ∀ p, (hp : p < L + 1) →
          g1a[p]'(by omega) =
            if p < 2 then 0
            else if p = 2 then 2 * c[0]'(by omega) + 1
            else 2 * c[p - 2]'(by omega) := by
        intro p hp
        match p with
        | 0 => simp [g1a]
        | 1 => simp [g1a]
        | 2 => simp [g1a, hct]
        | p' + 3 =>
          have h1 : ¬ p' + 3 < 2 := by omega
          have h2 : p' + 3 ≠ 2 := by omega
          simp only [g1a, h1, h2, ↓reduceIte, List.getElem_cons_succ]
          rw [hdec_mid p' (by simp [hctl]; omega)]
          simp only [List.getElem_map]
          have : c[p' + 3 - 2]'(by omega) = ct[p']'(by omega) := by
            simp only [show p' + 3 - 2 = p' + 1 by omega, hct, List.getElem_cons_succ]
          rw [this]
      have hg1a_last : g1a[L + 1]'(by omega) = 2 * cl - 1 := by
        have hsub : L + 1 = (ct.length - 1) + 3 := by omega
        simp only [g1a, hsub, List.getElem_cons_succ]
        have h1 : (decLast (ct.map (2 * ·)))[ct.length - 1]'(by
              rw [hdec_len, List.length_map]; omega) =
            (decLast (ct.map (2 * ·)))[(ct.map (2 * ·)).length - 1]'(by
              simp [hdec_len]; omega) := by
          congr 1; simp
        rw [h1, hdec_last]
        simp only [List.length_map, List.getElem_map, hct_last_eq]
      have hpow1 : 1 ≤ 2 ^ (L - 1) := Nat.pow_pos (by decide)
      have hdown1a : IsDown (2 ^ (L - 1) - 1) g1a := by
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [hlen1a, show L + 2 - 1 = L + 1 by omega]
          have : 2 ^ (L - 1) < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
          omega
        · intro i hi
          rw [hg1a_val i (by omega), grayParity_pow2_sub_one (L - 1) _ (by omega)]
          have hsub : g1a.length - 2 - i + 1 = L - 1 ↔ i = 2 := by omega
          by_cases hi2 : i = 2
          · subst hi2; simp [hsub.mpr rfl]
          · have hne : ¬ (g1a.length - 2 - i + 1 = L - 1) := mt hsub.mp hi2
            by_cases hi0 : i < 2
            · simp only [hi0, hne, ↓reduceIte]
            · simp only [hi0, hi2, hne, ↓reduceIte]; omega
        · have hidx : g1a[g1a.length - 1]'(by omega) = g1a[L + 1]'(by omega) := by congr 1; omega
          rw [hidx, hg1a_last]
          have h2dvd : 2 ∣ 2 ^ (L - 1) := dvd_trans (by decide : 2 ∣ 2 ^ 1)
            (Nat.pow_dvd_pow 2 (by omega))
          obtain ⟨u, hu⟩ := h2dvd
          rw [hu]; omega
      have hpos1a : PosAfterFirstPos g1a := by
        intro i j hi hj hij hjlt hgi
        rw [hg1a_val j (by omega)]
        by_cases hj2 : j < 2
        · rw [hg1a_val i (by omega)] at hgi
          have hi2 : i < 2 := by omega
          simp only [hi2, ↓reduceIte] at hgi; omega
        · by_cases hjeq : j = 2
          · subst hjeq; simp
          · simp only [hj2, hjeq, ↓reduceIte]
            have := hpos (j - 2) (by omega) (by omega) (by omega)
            omega
      have hcl_bound : 2 * cl - 1 ≤ 2 ^ (L - 1) - 1 := by
        have : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := two_pow_split (a := L - 2) (b := 1) (by omega)
        omega
      have hlast_ge : 2 * cl - 1 ≤ g1a[g1a.length - 1]'(by omega) := by
        have hidx : g1a[g1a.length - 1]'(by omega) = g1a[L + 1]'(by omega) := by congr 1; omega
        rw [hidx, hg1a_last]
      obtain ⟨g1b, hlen1b, hst1b, hdown1b, hpos1b, hget1b, hlast1b⟩ :=
        runDown (2 * cl - 1) (2 ^ (L - 1) - 1) g1a hdown1a hpos1a hcl_bound hlast_ge
      have hb1b_eq : 2 ^ (L - 1) - 1 - (2 * cl - 1) = 2 * (B + 1) := by
        have : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := two_pow_split (a := L - 2) (b := 1) (by omega)
        omega
      have hg1b_last0 : g1b[g1b.length - 1]'(by omega) = 0 := by
        have hidx1 : g1b[g1b.length - 1]'(by omega) = g1b[g1a.length - 1]'(by omega) := by
          congr 1; omega
        have hidx2 : g1a[g1a.length - 1]'(by omega) = g1a[L + 1]'(by omega) := by congr 1; omega
        rw [hidx1, hlast1b, hidx2, hg1a_last]; omega
      rw [hb1b_eq] at hdown1b
      obtain ⟨g1, hlen1, hst1, hup1, hpos1, hget1⟩ :=
        dropDown (2 * (B + 1)) g1b hdown1b hpos1b (by omega) (by omega) hg1b_last0
      have hdivB : 2 * (B + 1) / 2 - 1 = B := by omega
      rw [hdivB] at hup1
      refine ⟨g1, by omega, (hstep0.trans_star hst1b).trans hst1, hup1, hpos1, ?_⟩
      intro p hp
      have h1 := hget1 p (by omega)
      have h2 := hget1b p (by omega)
      have hidx1 : g1b.length - 2 - p = L - p := by omega
      have hidx2 : g1a.length - 2 - p = L - p := by omega
      rw [hidx1] at h1
      rw [hidx2, hb1b_eq] at h2
      have hle1 : countV2 (2 * (B + 1)) (L - p) ≤ countV2 (2 ^ (L - 1) - 1) (L - p) :=
        countV2_mono (by rw [← hb1b_eq]; omega) _
      have hle2 : countV2 (2 * (B + 1) - 1) (L - p) ≤ countV2 (2 * (B + 1)) (L - p) :=
        countV2_mono (by omega) _
      have hsum : g1[p]'(by omega) = g1a[p]'(by omega) +
          (countV2 (2 ^ (L - 1) - 1) (L - p) - countV2 (2 * (B + 1) - 1) (L - p)) := by omega
      rw [hsum, hg1a_val p hp, countV2_pow2_sub_one (L - 1) (L - p)]
      have hoddB : 2 * (B + 1) - 1 = 2 * B + 1 := by omega
      rw [hoddB]
      by_cases hp2 : p < 2
      · have hnot : ¬ L - p < L - 1 := by omega
        simp only [hp2, hnot, ↓reduceIte, Nat.zero_sub]
      · by_cases hpL : p < L
        · have hlt : L - p < L - 1 := by omega
          have hsub : L - 1 - 1 - (L - p) = p - 2 := by omega
          have hk : L - p = (L - 1 - p) + 1 := by omega
          simp only [hp2, hpL, hlt, hsub, ↓reduceIte]
          rw [hk, countV2_two_mul_add_one]
        · have hp_eq : p = L := by omega
          subst hp_eq
          simp only [hp2, hpL, ↓reduceIte, Nat.sub_self, Nat.sub_zero]
          have h0lt : 0 < L - 1 := by omega
          simp only [h0lt, ↓reduceIte, countV2_zero_eq]
          have : 2 ^ (L - 1 - 1) = 2 ^ (L - 2) := by congr 1
          rw [this]; omega
  -- Phase 2: `runUp (2*cp + cl)` then `dropUp` into length `L`, `IsDown (2^(L-3) + cp)`!
  obtain ⟨g1, hlen1, hst1, hup1, hpos1, hg1_val⟩ := hP1
  set B := 2 ^ (L - 2) - 1 - cl
  set A := 2 ^ (L - 2) + 2 * cp
  have hg1_last : g1[g1.length - 1]'(by omega) = 2 * cp + cl := by
    have hidx : g1[g1.length - 1]'(by omega) = g1[L]'(by omega) := by congr 1; omega
    rw [hidx, hg1_val L (by omega)]
    have h1 : ¬ L < 2 := by omega
    have h2 : L ≠ 2 := by omega
    have h3 : ¬ L < L := by omega
    simp only [h1, h2, h3, ↓reduceIte]; rfl
  have hpowL2 : 1 ≤ 2 ^ (L - 2) := Nat.pow_pos (by decide)
  have hBA : B + (2 * cp + cl) = A - 1 := by omega
  have hAlim : A < 2 ^ L := by
    have h1 : 2 ^ L = 4 * 2 ^ (L - 2) := two_pow_split (a := L - 2) (b := 2) (by omega)
    have h2 : 2 ^ (L - 2) = 2 * 2 ^ (L - 3) := two_pow_split (a := L - 3) (b := 1) (by omega)
    omega
  obtain ⟨g2a, hlen2a, hst2a, hup2a, hpos2a, hget2a, hlast2a⟩ :=
    runUp (2 * cp + cl) B g1 hup1 hpos1
      (by rw [hlen1, show L + 1 - 1 = L by omega]; omega) (by rw [hg1_last])
  have hg2a_last0 : g2a[g2a.length - 1]'(by omega) = 0 := by
    have hidx : g2a[g2a.length - 1]'(by omega) = g2a[g1.length - 1]'(by omega) := by congr 1; omega
    rw [hidx, hlast2a, hg1_last]; omega
  have hBA' : B + (2 * cp + cl) + 1 = A := by omega
  obtain ⟨g2, hlen2, hst2, hdown2, hpos2, hget2⟩ :=
    dropUp (B + (2 * cp + cl)) g2a hup2a hpos2a (by omega)
      (by rw [hlen2a, hlen1, show L + 1 - 1 = L by omega]; omega) hg2a_last0
  -- Phase 3: `runDown (A / 2)` down to `b = 0`!
  have hAeven : A = 2 * (2 ^ (L - 3) + cp) := by
    have : 2 ^ (L - 2) = 2 * 2 ^ (L - 3) := two_pow_split (a := L - 3) (b := 1) (by omega)
    omega
  have hAdiv2 : (B + (2 * cp + cl) + 1) / 2 = 2 ^ (L - 3) + cp := by
    rw [hBA', hAeven]; omega
  rw [hAdiv2] at hdown2
  have hg2_val : ∀ p, (hp : p < L) →
      g2[p]'(by omega) =
        (if p < 2 then 0
         else if p = 2 then 2 * c[0]'(by omega) + 1
         else 2 * c[p - 2]'(by omega)) +
        (if p < 2 then countV2 A (L - 1 - p)
         else 2 ^ (p - 2) + countV2 A (L - 1 - p) - 2 * countV2 B (L - 1 - p)) := by
    intro p hp
    have h1 := hget2 p (by omega)
    have h2 := hget2a p (by omega)
    have hidx1 : g2a.length - 2 - p = L - 1 - p := by omega
    have hidx2 : g1.length - 2 - p = L - 1 - p := by omega
    rw [hidx1, hBA'] at h1
    rw [hidx2] at h2
    have hle1 : countV2 B (L - 1 - p) ≤ countV2 (B + (2 * cp + cl)) (L - 1 - p) :=
      countV2_mono (by omega) _
    have hle2 : countV2 (B + (2 * cp + cl)) (L - 1 - p) ≤ countV2 A (L - 1 - p) :=
      countV2_mono (by omega) _
    have h3 := hg1_val p (by omega)
    have hltL : p < L := hp
    by_cases hp2 : p < 2
    · have hB0 : countV2 B (L - 1 - p) = 0 := by
        have hleB : countV2 B (L - 1 - p) ≤ countV2 (2 ^ (L - 2) - 1) (L - 1 - p) :=
          countV2_mono (by omega) _
        rw [countV2_pow2_sub_one (L - 2) (L - 1 - p)] at hleB
        have hnot : ¬ L - 1 - p < L - 2 := by omega
        simp only [hnot, ↓reduceIte] at hleB; omega
      simp only [hp2, ↓reduceIte] at h3 ⊢
      omega
    · have hBle : countV2 B (L - 1 - p) ≤ 2 ^ (p - 2) := by
        have hleB : countV2 B (L - 1 - p) ≤ countV2 (2 ^ (L - 2) - 1) (L - 1 - p) :=
          countV2_mono (by omega) _
        rw [countV2_pow2_sub_one (L - 2) (L - 1 - p)] at hleB
        have hlt : L - 1 - p < L - 2 := by omega
        have hsub : L - 2 - 1 - (L - 1 - p) = p - 2 := by omega
        simp only [hlt, hsub, ↓reduceIte] at hleB; exact hleB
      simp only [hp2, hltL, ↓reduceIte] at h3 ⊢
      omega
  have hg2_last_val : g2[g2.length - 1]'(by omega) =
      2 * c[L - 3]'(by omega) + (2 ^ (L - 3) + cp) + 2 * ((cl + 1) / 2) - 2 ^ (L - 3) := by
    have hidx : g2[g2.length - 1]'(by omega) = g2[L - 1]'(by omega) := by congr 1; omega
    rw [hidx, hg2_val (L - 1) (by omega)]
    have h1 : ¬ L - 1 < 2 := by omega
    have h2 : L - 1 ≠ 2 := by omega
    have hsub1 : L - 1 - 2 = L - 3 := by omega
    have hsub2 : L - 1 - (L - 1) = 0 := by omega
    simp only [h1, h2, hsub1, hsub2, ↓reduceIte, countV2_zero_eq]
    have hA0 : (A + 1) / 2 = 2 ^ (L - 3) + cp := by rw [hAeven]; omega
    have h2L2 : 2 ^ (L - 2) = 2 * 2 ^ (L - 3) := two_pow_split (a := L - 3) (b := 1) (by omega)
    have hB0 : (B + 1) / 2 = 2 ^ (L - 3) - (cl + 1) / 2 := by omega
    have hle_cl : (cl + 1) / 2 ≤ 2 ^ (L - 3) := by omega
    rw [hA0, hB0]; omega
  have hg2_last_ge : 2 ^ (L - 3) + cp ≤ g2[g2.length - 1]'(by omega) := by
    rw [hg2_last_val]
    have : 2 ^ (L - 3) = 2 * 2 ^ (L - 4) := two_pow_split (a := L - 4) (b := 1) (by omega)
    omega
  obtain ⟨g3, hlen3, hst3, _, _, hget3, hlast3⟩ :=
    runDown (2 ^ (L - 3) + cp) (2 ^ (L - 3) + cp) g2 hdown2 hpos2 (le_refl _) hg2_last_ge
  have hg3_eq : g3 = (T_odd c).map (2 * ·) := by
    apply List.ext_getElem
    · simp [hlen3, hlen2, hlen2a, hlen1, length_T_odd, L]
    · intro p hp1 hp2
      simp only [List.getElem_map, getElem_T_odd c p (by omega)]
      unfold tEntry; dsimp only
      have hcl_getD : c.getD (L - 1) 0 = cl := List.getD_eq_getElem _ _ (by omega)
      have hcp_getD : c.getD (L - 2) 0 = cp := List.getD_eq_getElem _ _ (by omega)
      have hB_getD : 2 ^ (L - 2) - cl - 1 = B := by omega
      change _ = 2 * _
      rw [show c.length = L from rfl]
      by_cases hplast : p = L - 1
      · subst hplast
        rw [show g3[L - 1]'hp1 = g3[g2.length - 1]'(by omega) by congr 1; omega, hlast3,
          hg2_last_val]
        have h0 : L - 1 ≠ 0 := by omega
        have h1 : L - 1 ≠ 1 := by omega
        have h2 : L - 1 ≠ 2 := by omega
        have h3 : ¬ L - 1 + 1 < L := by omega
        have hc3 : c.getD (L - 3) 0 = c[L - 3]'(by omega) := List.getD_eq_getElem _ _ (by omega)
        simp only [hcl_getD, hc3, h0, h1, h2, h3, ↓reduceIte]
        have : 2 ^ (L - 3) = 2 * 2 ^ (L - 4) := two_pow_split (a := L - 4) (b := 1) (by omega)
        omega
      · have hplt : p < g2.length - 1 := by omega
        have h3 := hget3 p hplt
        have hidx : g2.length - 2 - p = L - 2 - p := by omega
        rw [hidx, Nat.sub_self, countV2_zero, Nat.sub_zero] at h3
        have hAk : countV2 (2 ^ (L - 3) + cp) (L - 2 - p) = countV2 A (L - 1 - p) := by
          have hk : L - 1 - p = (L - 2 - p) + 1 := by omega
          rw [hk, hAeven, countV2_two_mul]
        rw [hAk, hg2_val p (by omega)] at h3
        rw [h3]
        match p with
        | 0 =>
          have hsub : L - 1 - 0 = L - 1 := by omega
          simp only [hcp_getD, hsub, show (0 : ℕ) < 2 by decide, ↓reduceIte, Nat.zero_add]
          unfold countV2
          have hpowL : 2 ^ L = 2 * 2 ^ (L - 1) := two_pow_split (a := L - 1) (b := 1) (by omega)
          have hpowL1 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) :=
            two_pow_split (a := L - 2) (b := 1) (by omega)
          have hpowL2 : 2 ^ (L - 2) = 2 * 2 ^ (L - 3) :=
            two_pow_split (a := L - 3) (b := 1) (by omega)
          have hpowL_eq : 2 ^ (L - 1 + 1) = 2 ^ L := by congr 1; omega
          rw [hpowL_eq]
          by_cases hcp1 : 2 ^ (L - 3) ≤ cp
          · rw [show (if 2 ^ (L - 3) ≤ cp then 1 else 0) = 1 by simp [hcp1]]
            have h1 : A + 2 ^ (L - 1) = 2 ^ L * 1 + (2 * cp - 2 ^ (L - 2)) := by omega
            have h2 : 2 * cp - 2 ^ (L - 2) < 2 ^ L := by omega
            have hdiv : (A + 2 ^ (L - 1)) / 2 ^ L = 1 := by
              rw [h1, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
                Nat.div_eq_of_lt h2, Nat.add_zero]
            omega
          · rw [show (if 2 ^ (L - 3) ≤ cp then 1 else 0) = 0 by simp [hcp1]]
            have hlt : A + 2 ^ (L - 1) < 2 ^ L := by omega
            rw [Nat.div_eq_of_lt hlt]
        | 1 =>
          have hsub : L - 1 - 1 = L - 2 := by omega
          simp only [hcp_getD, hsub, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) < 2 by decide,
            ↓reduceIte, Nat.zero_add]
          unfold countV2
          have hpowL1 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) :=
            two_pow_split (a := L - 2) (b := 1) (by omega)
          have hpowL2 : 2 ^ (L - 2) = 2 * 2 ^ (L - 3) :=
            two_pow_split (a := L - 3) (b := 1) (by omega)
          have hpowL1_eq : 2 ^ (L - 2 + 1) = 2 ^ (L - 1) := by congr 1; omega
          rw [hpowL1_eq]
          by_cases hcp2 : 2 ^ (L - 2) ≤ cp
          · rw [show (if 2 ^ (L - 2) ≤ cp then 1 else 0) = 1 by simp [hcp2]]
            have h1 : A + 2 ^ (L - 2) = 2 ^ (L - 1) * 2 + (2 * cp - 2 ^ (L - 1)) := by omega
            have h2 : 2 * cp - 2 ^ (L - 1) < 2 ^ (L - 1) := by omega
            have hdiv : (A + 2 ^ (L - 2)) / 2 ^ (L - 1) = 2 := by
              rw [h1, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
                Nat.div_eq_of_lt h2, Nat.add_zero]
            omega
          · rw [show (if 2 ^ (L - 2) ≤ cp then 1 else 0) = 0 by simp [hcp2]]
            have h1 : A + 2 ^ (L - 2) = 2 ^ (L - 1) * 1 + 2 * cp := by omega
            have h2 : 2 * cp < 2 ^ (L - 1) := by omega
            have hdiv : (A + 2 ^ (L - 2)) / 2 ^ (L - 1) = 1 := by
              rw [h1, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
                Nat.div_eq_of_lt h2, Nat.add_zero]
            omega
        | 2 =>
          have hc0 : c.getD 0 0 = c[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
          have hBle : countV2 B (L - 3) ≤ countV2 A (L - 3) := countV2_mono (by omega) _
          have hBle2 : countV2 B (L - 3) ≤ 1 := by
            have h1 := countV2_mono (show B ≤ 2 ^ (L - 2) - 1 by omega) (L - 3)
            rw [countV2_pow2_sub_one (L - 2) (L - 3)] at h1
            have hlt : L - 3 < L - 2 := by omega
            have hsub : L - 2 - 1 - (L - 3) = 0 := by omega
            simp only [hlt, hsub, pow_zero, ↓reduceIte] at h1; exact h1
          have hsub : L - 1 - 2 = L - 3 := by omega
          have hA_eq : 2 ^ (L - 2) + 2 * cp = A := rfl
          simp only [hcl_getD, hcp_getD, hc0, hB_getD, hA_eq, hsub, show (2 : ℕ) ≠ 0 by decide,
            show (2 : ℕ) ≠ 1 by decide, show ¬ (2 : ℕ) < 2 by decide, ↓reduceIte,
            Nat.sub_self, pow_zero]
          omega
        | p' + 3 =>
          have hcp2 : c.getD (p' + 1) 0 = c[p' + 1]'(by omega) :=
            List.getD_eq_getElem _ _ (by omega)
          have hBle : countV2 B (L - 1 - (p' + 3)) ≤ countV2 A (L - 1 - (p' + 3)) :=
            countV2_mono (by omega) _
          have hBle2 : countV2 B (L - 1 - (p' + 3)) ≤ 2 ^ (p' + 1) := by
            have hleB : countV2 B (L - 1 - (p' + 3)) ≤
                countV2 (2 ^ (L - 2) - 1) (L - 1 - (p' + 3)) := countV2_mono (by omega) _
            rw [countV2_pow2_sub_one (L - 2) (L - 1 - (p' + 3))] at hleB
            have hlt : L - 1 - (p' + 3) < L - 2 := by omega
            have hsub : L - 2 - 1 - (L - 1 - (p' + 3)) = p' + 1 := by omega
            simp only [hlt, hsub, ↓reduceIte] at hleB; exact hleB
          have hpow : 2 ^ (p' + 1) = 2 * 2 ^ p' := by rw [Nat.pow_succ]; ring
          have hltL : p' + 3 + 1 < L := by omega
          have hA_eq : 2 ^ (L - 2) + 2 * cp = A := rfl
          simp only [hcl_getD, hcp_getD, hB_getD, hA_eq, show p' + 3 ≠ 0 by omega,
            show p' + 3 ≠ 1 by omega, show p' + 3 ≠ 2 by omega, show ¬ p' + 3 < 2 by omega,
            hltL, show p' + 3 - 2 = p' + 1 by omega, show p' + 3 - 3 = p' by omega,
            hcp2, ↓reduceIte]
          omega
  rw [← hg3_eq]
  exact ((hst1.trans_star hst2a).trans hst2).trans_star hst3

/-- `T_odd` is componentwise monotone on lists of the same length `L ≥ 5`. -/
private theorem T_odd_mono {c₁ c₂ : List ℕ} {L : ℕ}
    (hL : 5 ≤ L) (h1 : c₁.length = L) (h2 : c₂.length = L)
    (hle : ∀ i < L, c₁.getD i 0 ≤ c₂.getD i 0) :
    ∀ i < L, (T_odd c₁).getD i 0 ≤ (T_odd c₂).getD i 0 := by
  intro i hi
  rw [getD_T_odd c₁ i (by omega), getD_T_odd c₂ i (by omega)]
  unfold tEntry; dsimp only
  rw [h1, h2]
  have hcl : c₁.getD (L - 1) 0 ≤ c₂.getD (L - 1) 0 := hle (L - 1) (by omega)
  have hcp : c₁.getD (L - 2) 0 ≤ c₂.getD (L - 2) 0 := hle (L - 2) (by omega)
  have hc0 : c₁.getD 0 0 ≤ c₂.getD 0 0 := hle 0 (by omega)
  have hc3 : c₁.getD (L - 3) 0 ≤ c₂.getD (L - 3) 0 := hle (L - 3) (by omega)
  have hA : 2 ^ (L - 2) + 2 * c₁.getD (L - 2) 0 ≤ 2 ^ (L - 2) + 2 * c₂.getD (L - 2) 0 := by omega
  have hB : 2 ^ (L - 2) - c₂.getD (L - 1) 0 - 1 ≤ 2 ^ (L - 2) - c₁.getD (L - 1) 0 - 1 := by omega
  by_cases hi0 : i = 0
  · subst hi0; simp only [↓reduceIte]; split_ifs <;> omega
  · by_cases hi1 : i = 1
    · subst hi1; simp only [hi0, ↓reduceIte]; split_ifs <;> omega
    · by_cases hi2 : i = 2
      · subst hi2
        simp only [hi0, hi1, ↓reduceIte]
        have h1' := countV2_mono hA (L - 3)
        have h2' := countV2_mono hB (L - 3)
        omega
      · by_cases hilt : i + 1 < L
        · simp only [hi0, hi1, hi2, hilt, ↓reduceIte]
          have h1' := countV2_mono hA (L - 1 - i)
          have h2' := countV2_mono hB (L - 1 - i)
          have hcm := hle (i - 2) (by omega)
          omega
        · simp only [hi0, hi1, hi2, hilt, ↓reduceIte]
          omega

/-! ### Explicit Boundary Families: `cStart`, `cMax`, `cFirst`, `cBridge` -/

private def cStartEntry (L i : ℕ) : ℕ :=
  if i = 0 then 0
  else if i < L - 2 then 2 ^ (i - 1)
  else if i = L - 2 then 2 ^ (L - 3) - 1
  else 0

private def cStart (L : ℕ) : List ℕ := List.ofFn (fun i : Fin L => cStartEntry L i.val)

private def cMaxEntry (L i : ℕ) : ℕ :=
  if i = 0 then 1
  else if i = 1 then 2
  else if i < L - 2 then if i % 2 = 0 then 3 * 2 ^ (i - 1) else 3 * 2 ^ (i - 1) - 1
  else if i = L - 2 then 3 * 2 ^ (L - 3) - 2
  else 2 ^ (L - 2)

private def cMax (L : ℕ) : List ℕ := List.ofFn (fun i : Fin L => cMaxEntry L i.val)

private def cFirstEntry (L i : ℕ) : ℕ :=
  if i < 2 then 0
  else if i < L - 2 then if i % 2 = 0 then 2 ^ (i - 1) else 2 ^ (i - 1) - 1
  else if i = L - 2 then 2 ^ (L - 3) - 2
  else 0

private def cFirst (L : ℕ) : List ℕ := List.ofFn (fun i : Fin L => cFirstEntry L i.val)

private def cBridgeEntry (L d i : ℕ) : ℕ :=
  if d = 0 then cStartEntry L i
  else
    let s := L - 2 - 2 * d
    if i = 0 then 0
    else if i ≤ s then 2 ^ (i - 1)
    else if i < L - 2 then
      let r := i - s
      if r ≤ 3 then 2 ^ (i - 1) - 1
      else if r % 2 = 0 then 2 ^ (i - 1) - 2 ^ (r - 3) - 1
      else 2 ^ (i - 1) - 2 ^ (r - 3)
    else if i = L - 2 then
      if d = 1 then 2 ^ (L - 3) - 2 else 2 ^ (L - 3) - 2 ^ (2 * d - 3) - 2
    else 2 ^ (2 * d - 2)

private def cBridge (L d : ℕ) : List ℕ := List.ofFn (fun i : Fin L => cBridgeEntry L d i.val)

private theorem countV2_pow2_sub_two (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    countV2 (2 ^ n - 2) k = 2 ^ (n - 1 - k) := by
  unfold countV2
  have hsplit : 2 ^ n = 2 ^ (k + 1) * 2 ^ (n - 1 - k) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h2k : 2 ≤ 2 ^ k := by simpa using two_pow_le (k := 1) (n := k) hk1
  have h2n : 2 ≤ 2 ^ n := by simpa using two_pow_le (k := 1) (n := n) (by omega)
  have hlt : 2 ^ k - 2 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have heq : 2 ^ n - 2 + 2 ^ k = 2 ^ (k + 1) * 2 ^ (n - 1 - k) + (2 ^ k - 2) := by omega
  rw [heq, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hlt, Nat.add_zero]

private theorem countV2_pow2_sub_four (n k : ℕ) (hn : 5 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    countV2 (2 ^ n - 4) k = if k = 1 then 2 ^ (n - 2) - 1 else 2 ^ (n - 1 - k) := by
  unfold countV2
  have h2n : 4 ≤ 2 ^ n := by simpa using two_pow_le (k := 2) (n := n) (by omega)
  by_cases hkeq : k = 1
  · subst hkeq
    simp only [↓reduceIte, show (1 : ℕ) + 1 = 2 by decide, show (2 : ℕ) ^ 1 = 2 by decide,
      show (2 : ℕ) ^ 2 = 4 by decide]
    have hsplit : 2 ^ n = 4 * 2 ^ (n - 2) := two_pow_split (a := n - 2) (b := 2) (by omega)
    have hpos : 1 ≤ 2 ^ (n - 2) := Nat.pow_pos (by decide)
    omega
  · simp only [hkeq, ↓reduceIte]
    have hsplit : 2 ^ n = 2 ^ (k + 1) * 2 ^ (n - 1 - k) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h2k : 4 ≤ 2 ^ k := by simpa using two_pow_le (k := 2) (n := k) (by omega)
    have hlt : 2 ^ k - 4 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    have heq : 2 ^ n - 4 + 2 ^ k = 2 ^ (k + 1) * 2 ^ (n - 1 - k) + (2 ^ k - 4) := by omega
    rw [heq, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hlt, Nat.add_zero]

private theorem countV2_three_pow2_sub_two (n r : ℕ) (hn : 3 ≤ n) :
    countV2 (3 * 2 ^ n - 2) r =
      if r = 0 then 3 * 2 ^ (n - 1) - 1
      else if r < n then 3 * 2 ^ (n - 1 - r)
      else if r ≤ n + 1 then 1
      else 0 := by
  unfold countV2
  have h2n : 4 ≤ 2 ^ n := by simpa using two_pow_le (k := 2) (n := n) (by omega)
  by_cases hr0 : r = 0
  · subst hr0
    simp only [↓reduceIte, pow_zero]
    have : 2 ^ n = 2 * 2 ^ (n - 1) := two_pow_split (a := n - 1) (b := 1) (by omega)
    omega
  · by_cases hrn : r < n
    · simp only [hr0, hrn, ↓reduceIte]
      have hsplit : 2 ^ n = 2 ^ (r + 1) * 2 ^ (n - 1 - r) := by
        rw [← Nat.pow_add]; congr 1; omega
      have h2r : 2 ≤ 2 ^ r := by simpa using two_pow_le (k := 1) (n := r) (by omega)
      have hlt : 2 ^ r - 2 < 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
      have hmul : 3 * 2 ^ n = 2 ^ (r + 1) * (3 * 2 ^ (n - 1 - r)) := by rw [hsplit]; ring
      have heq : 3 * 2 ^ n - 2 + 2 ^ r = 2 ^ (r + 1) * (3 * 2 ^ (n - 1 - r)) + (2 ^ r - 2) := by
        omega
      rw [heq, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
        Nat.div_eq_of_lt hlt, Nat.add_zero]
    · by_cases hrn1 : r ≤ n + 1
      · simp only [hr0, hrn, hrn1, ↓reduceIte]
        by_cases hreq : r = n
        · subst hreq
          have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; ring
          have heq : 3 * 2 ^ r - 2 + 2 ^ r = 2 ^ (r + 1) * 1 + (2 ^ (r + 1) - 2) := by omega
          rw [heq, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
            Nat.div_eq_of_lt (by omega), Nat.add_zero]
        · have hreq' : r = n + 1 := by omega
          subst hreq'
          have hpow1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; ring
          have hpow2 : 2 ^ (n + 1 + 1) = 4 * 2 ^ n := by
            rw [Nat.pow_succ, Nat.pow_succ]; ring
          have heq : 3 * 2 ^ n - 2 + 2 ^ (n + 1) =
              2 ^ (n + 1 + 1) * 1 + (2 ^ n - 2) := by omega
          rw [heq, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
            Nat.div_eq_of_lt (by omega), Nat.add_zero]
      · simp only [hr0, hrn, hrn1, ↓reduceIte]
        apply Nat.div_eq_of_lt
        have hle : 4 * 2 ^ n ≤ 2 ^ r := by
          have : 4 * 2 ^ n = 2 ^ (n + 2) := (two_pow_split (a := n) (b := 2) rfl).symm
          rw [this]; exact two_pow_le (by omega)
        have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; ring
        omega

/-- `cStart L ≤ T_odd (cStart L)` for all odd `L ≥ 5`. -/
private theorem T_odd_cStart_ge (L : ℕ) (hL : 5 ≤ L) :
    ∀ i < L, (cStart L).getD i 0 ≤ (T_odd (cStart L)).getD i 0 := by
  intro i hi
  have hlen : (cStart L).length = L := by simp [cStart]
  rw [getD_T_odd _ i (by omega), List.getD_eq_getElem _ _ (by omega)]
  simp only [cStart, List.getElem_ofFn]
  unfold tEntry; dsimp only
  rw [show (List.ofFn (fun j : Fin L => cStartEntry L j.val)).length = L by simp]
  have hget : ∀ k < L, (List.ofFn (fun j : Fin L => cStartEntry L j.val)).getD k 0 =
      cStartEntry L k := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]
  have hcl : (List.ofFn (fun j : Fin L => cStartEntry L j.val)).getD (L - 1) 0 = 0 := by
    rw [hget (L - 1) (by omega)]; unfold cStartEntry; split_ifs <;> omega
  have hcp : (List.ofFn (fun j : Fin L => cStartEntry L j.val)).getD (L - 2) 0 =
      2 ^ (L - 3) - 1 := by
    rw [hget (L - 2) (by omega)]; unfold cStartEntry; split_ifs <;> omega
  have hA : 2 ^ (L - 2) + 2 * (2 ^ (L - 3) - 1) = 2 ^ (L - 1) - 2 := by
    have h1 : 2 ^ (L - 2) = 2 * 2 ^ (L - 3) := two_pow_split (a := L - 3) (b := 1) (by omega)
    have h2 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := two_pow_split (a := L - 2) (b := 1) (by omega)
    have hpos : 1 ≤ 2 ^ (L - 3) := Nat.pow_pos (by decide)
    omega
  rw [hcl, hcp, hA, Nat.sub_zero]
  by_cases hi0 : i = 0
  · subst hi0; simp [cStartEntry]
  · by_cases hi1 : i = 1
    · subst hi1; simp [cStartEntry, show L - 2 > 1 by omega]
    · by_cases hi2 : i = 2
      · subst hi2
        have hc0 : (List.ofFn (fun j : Fin L => cStartEntry L j.val)).getD 0 0 = 0 := by
          rw [hget 0 (by omega)]; simp [cStartEntry]
        rw [hc0]
        simp only [cStartEntry, hi0, hi1, show 2 < L - 2 by omega, ↓reduceIte,
          countV2_pow2_sub_two (L - 1) (L - 3) (by omega) (by omega),
          countV2_pow2_sub_one (L - 2) (L - 3)]
        have : L - 3 < L - 2 := by omega
        have hsub1 : L - 1 - 1 - (L - 3) = 1 := by omega
        have hsub2 : L - 2 - 1 - (L - 3) = 0 := by omega
        simp [this, hsub1, hsub2]
      · by_cases hilt : i + 1 < L
        · have hcprev : (List.ofFn (fun j : Fin L => cStartEntry L j.val)).getD (i - 2) 0 =
              2 ^ (i - 3) := by
            rw [hget (i - 2) (by omega)]; unfold cStartEntry
            have hsub3 : i - 2 - 1 = i - 3 := by omega
            simp only [show i - 2 ≠ 0 by omega, show i - 2 < L - 2 by omega, hsub3, ↓reduceIte]
          simp only [hi0, hi1, hi2, hilt, ↓reduceIte, hcprev,
            countV2_pow2_sub_two (L - 1) (L - 1 - i) (by omega) (by omega),
            countV2_pow2_sub_one (L - 2) (L - 1 - i)]
          have hlt : L - 1 - i < L - 2 := by omega
          have hsub1 : L - 1 - 1 - (L - 1 - i) = i - 1 := by omega
          have hsub2 : L - 2 - 1 - (L - 1 - i) = i - 2 := by omega
          simp only [hlt, hsub1, hsub2, ↓reduceIte]
          have hp1 : 2 ^ (i - 1) = 2 * 2 ^ (i - 2) := two_pow_split (a := i - 2) (b := 1) (by omega)
          have hp2 : 2 ^ (i - 2) = 2 * 2 ^ (i - 3) := two_pow_split (a := i - 3) (b := 1) (by omega)
          unfold cStartEntry
          by_cases hieq : i = L - 2
          · subst hieq
            have hsub3 : L - 2 - 1 = L - 3 := by omega
            simp only [hi0, show ¬ L - 2 < L - 2 by omega, hsub3, ↓reduceIte] at hp1 ⊢
            omega
          · simp only [hi0, show i < L - 2 by omega, ↓reduceIte]
            omega
        · have hieq : i = L - 1 := by omega
          subst hieq
          simp [cStartEntry, show L - 1 ≠ 0 by omega, show ¬ L - 1 < L - 2 by omega,
            show L - 1 ≠ L - 2 by omega]

/-- `T_odd (cMax L) = cMax L` for all odd `L ≥ 5`. -/
private theorem T_odd_cMax_eq (L : ℕ) (hL : 5 ≤ L) (hodd : L % 2 = 1) :
    ∀ i < L, (T_odd (cMax L)).getD i 0 = (cMax L).getD i 0 := by
  intro i hi
  have hlen : (cMax L).length = L := by simp [cMax]
  rw [getD_T_odd _ i (by omega), List.getD_eq_getElem _ _ (by omega)]
  simp only [cMax, List.getElem_ofFn]
  unfold tEntry; dsimp only
  rw [show (List.ofFn (fun j : Fin L => cMaxEntry L j.val)).length = L by simp]
  have hget : ∀ k < L, (List.ofFn (fun j : Fin L => cMaxEntry L j.val)).getD k 0 =
      cMaxEntry L k := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]
  have hcl : (List.ofFn (fun j : Fin L => cMaxEntry L j.val)).getD (L - 1) 0 = 2 ^ (L - 2) := by
    rw [hget (L - 1) (by omega)]; unfold cMaxEntry; split_ifs <;> omega
  have hcp : (List.ofFn (fun j : Fin L => cMaxEntry L j.val)).getD (L - 2) 0 =
      3 * 2 ^ (L - 3) - 2 := by
    rw [hget (L - 2) (by omega)]; unfold cMaxEntry; split_ifs <;> omega
  have h2L3 : 4 ≤ 2 ^ (L - 3) := by simpa using two_pow_le (k := 2) (n := L - 3) (by omega)
  have h2L2 : 2 ^ (L - 2) = 2 * 2 ^ (L - 3) := two_pow_split (a := L - 3) (b := 1) (by omega)
  have hA : 2 ^ (L - 2) + 2 * (3 * 2 ^ (L - 3) - 2) = 2 ^ L - 4 := by
    have h2 : 2 ^ L = 4 * 2 ^ (L - 2) := two_pow_split (a := L - 2) (b := 2) (by omega)
    omega
  rw [hcl, hcp, hA, Nat.sub_self, Nat.zero_sub]
  by_cases hi0 : i = 0
  · subst hi0; unfold cMaxEntry
    simp only [↓reduceIte, show 2 ^ (L - 3) ≤ 3 * 2 ^ (L - 3) - 2 by omega]
  · by_cases hi1 : i = 1
    · subst hi1; unfold cMaxEntry
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
        show 2 ^ (L - 2) ≤ 3 * 2 ^ (L - 3) - 2 by omega]
    · by_cases hi2 : i = 2
      · subst hi2
        have hc0 : (List.ofFn (fun j : Fin L => cMaxEntry L j.val)).getD 0 0 = 1 := by
          rw [hget 0 (by omega)]; unfold cMaxEntry; simp
        rw [hc0]
        simp only [cMaxEntry, hi0, hi1, show 2 < L - 2 by omega, ↓reduceIte, countV2_zero,
          Nat.sub_zero, countV2_pow2_sub_four L (L - 3) hL (by omega) (by omega)]
        have hne : L - 3 ≠ 1 := by omega
        have hsub : L - 1 - (L - 3) = 2 := by omega
        simp [hne, hsub]
      · by_cases hilt : i + 1 < L
        · rw [hget (i - 2) (by omega),
            countV2_pow2_sub_four L (L - 1 - i) hL (by omega) (by omega)]
          simp only [hi0, hi1, hi2, hilt, countV2_zero, Nat.sub_zero, ↓reduceIte]
          by_cases hieq : i = L - 2
          · subst hieq
            have h1 : L - 1 - (L - 2) = 1 := by omega
            simp only [h1, ↓reduceIte]
            have hL4 : L - 2 - 2 = L - 4 := by omega
            have hL5 : L - 2 - 3 = L - 5 := by omega
            rw [hL4, hL5]
            have hpow3 : 2 ^ (L - 3) = 2 * 2 ^ (L - 4) :=
              two_pow_split (a := L - 4) (b := 1) (by omega)
            have hpow4 : 2 ^ (L - 4) = 2 * 2 ^ (L - 5) :=
              two_pow_split (a := L - 5) (b := 1) (by omega)
            unfold cMaxEntry
            by_cases hL5' : L = 5
            · subst hL5'; simp
            · have hne0 : L - 4 ≠ 0 := by omega
              have hne1 : L - 4 ≠ 1 := by omega
              have hlt : L - 4 < L - 2 := by omega
              have hne2 : ¬ (L - 4) % 2 = 0 := by omega
              have hsub5 : L - 4 - 1 = L - 5 := by omega
              simp only [hne0, hne1, hlt, hne2, hsub5, show L - 2 ≠ 0 by omega,
                show L - 2 ≠ 1 by omega, show ¬ L - 2 < L - 2 by omega, ↓reduceIte]
              have : 1 ≤ 2 ^ (L - 5) := Nat.pow_pos (by decide)
              omega
          · have hne1 : L - 1 - i ≠ 1 := by omega
            have hsub : L - 1 - (L - 1 - i) = i := by omega
            simp only [hne1, hsub, ↓reduceIte]
            have hp1 : 2 ^ i = 2 * 2 ^ (i - 1) := two_pow_split (a := i - 1) (b := 1) (by omega)
            have hp2 : 2 ^ (i - 1) = 2 * 2 ^ (i - 2) :=
              two_pow_split (a := i - 2) (b := 1) (by omega)
            have hp3 : 2 ^ (i - 2) = 2 * 2 ^ (i - 3) :=
              two_pow_split (a := i - 3) (b := 1) (by omega)
            unfold cMaxEntry
            by_cases hi3 : i = 3
            · subst hi3; simp [show 3 < L - 2 by omega]
            · have hne0 : i - 2 ≠ 0 := by omega
              have hne1' : i - 2 ≠ 1 := by omega
              have hlt1 : i - 2 < L - 2 := by omega
              have hlt2 : i < L - 2 := by omega
              have hpar : (i - 2) % 2 = 0 ↔ i % 2 = 0 := by omega
              have hsub3 : i - 2 - 1 = i - 3 := by omega
              simp only [hi0, hi1, hlt2, hne0, hne1', hlt1, hsub3, ↓reduceIte]
              have : 1 ≤ 2 ^ (i - 3) := Nat.pow_pos (by decide)
              by_cases hev : i % 2 = 0
              · simp only [hev, hpar.mpr hev, ↓reduceIte]; omega
              · simp only [hev, mt hpar.mp hev, ↓reduceIte]; omega
        · have hieq : i = L - 1 := by omega
          subst hieq
          rw [hget (L - 3) (by omega)]
          simp only [hi0, hi1, hi2, hilt, ↓reduceIte]
          have hL3_ev : (L - 3) % 2 = 0 := by omega
          have hpow4 : 2 ^ (L - 3) = 2 * 2 ^ (L - 4) :=
            two_pow_split (a := L - 4) (b := 1) (by omega)
          have hsub4 : L - 3 - 1 = L - 4 := by omega
          unfold cMaxEntry
          simp only [show L - 3 ≠ 0 by omega, show L - 3 ≠ 1 by omega,
            show L - 3 < L - 2 by omega, hL3_ev, hsub4, show L - 1 ≠ 0 by omega,
            show L - 1 ≠ 1 by omega, show ¬ L - 1 < L - 2 by omega, show L - 1 ≠ L - 2 by omega,
            ↓reduceIte]
          omega

/-- Uniqueness at the upper boundary: if `c ≤ cMax L`, `c ≤ T_odd c`, and `c[L-1] = 2^(L-2)`,
    then `c = cMax L`. -/
private theorem cMax_unique {c : List ℕ} {L : ℕ} (hL : 5 ≤ L) (hodd : L % 2 = 1)
    (hlen : c.length = L)
    (hle_max : ∀ i < L, c.getD i 0 ≤ (cMax L).getD i 0)
    (hle_T : ∀ i < L, c.getD i 0 ≤ (T_odd c).getD i 0)
    (hlast : c.getD (L - 1) 0 = 2 ^ (L - 2)) :
    c = cMax L := by
  have hgetM : ∀ k < L, (cMax L).getD k 0 = cMaxEntry L k := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by simp [cMax, hk])]; simp only [cMax, List.getElem_ofFn]
  have h2L3 : 4 ≤ 2 ^ (L - 3) := by simpa using two_pow_le (k := 2) (n := L - 3) (by omega)
  have h2L2 : 2 ^ (L - 2) = 2 * 2 ^ (L - 3) := two_pow_split (a := L - 3) (b := 1) (by omega)
  have h2L4 : 2 ^ (L - 3) = 2 * 2 ^ (L - 4) := two_pow_split (a := L - 4) (b := 1) (by omega)
  -- Step 1: `c[L - 3] = cMax[L - 3] = 3 * 2^(L - 4)`
  have hL3 : c.getD (L - 3) 0 = (cMax L).getD (L - 3) 0 := by
    have h1 := hle_T (L - 1) (by omega)
    rw [getD_T_odd c (L - 1) (by omega)] at h1
    unfold tEntry at h1; dsimp only at h1
    rw [hlen, hlast] at h1
    simp only [show L - 1 ≠ 0 by omega, show L - 1 ≠ 1 by omega, show L - 1 ≠ 2 by omega,
      show ¬ L - 1 + 1 < L by omega, ↓reduceIte] at h1
    have hmax3 : (cMax L).getD (L - 3) 0 = 3 * 2 ^ (L - 4) := by
      rw [hgetM (L - 3) (by omega)]; unfold cMaxEntry
      have hev : (L - 3) % 2 = 0 := by omega
      have hsub : L - 3 - 1 = L - 4 := by omega
      simp [show L - 3 ≠ 0 by omega, show L - 3 ≠ 1 by omega, show L - 3 < L - 2 by omega,
        hev, hsub]
    have hle3 := hle_max (L - 3) (by omega)
    omega
  -- Step 2: `c[L - 2] = cMax[L - 2] = 3 * 2^(L - 3) - 2`
  have hL2 : c.getD (L - 2) 0 = (cMax L).getD (L - 2) 0 := by
    have hmax2 : (cMax L).getD (L - 2) 0 = 3 * 2 ^ (L - 3) - 2 := by
      rw [hgetM (L - 2) (by omega)]; unfold cMaxEntry; split_ifs <;> omega
    have hle2 := hle_max (L - 2) (by omega)
    by_contra hne
    have hlt2 : c.getD (L - 2) 0 ≤ 3 * 2 ^ (L - 3) - 3 := by omega
    have hA_le : 2 ^ (L - 2) + 2 * c.getD (L - 2) 0 ≤ 2 ^ L - 6 := by
      have hpowL : 2 ^ L = 4 * 2 ^ (L - 2) := two_pow_split (a := L - 2) (b := 2) (by omega)
      omega
    have hcnt_le : countV2 (2 ^ (L - 2) + 2 * c.getD (L - 2) 0) 2 ≤ 2 ^ (L - 3) - 1 := by
      have hm := countV2_mono hA_le 2
      have hval : countV2 (2 ^ L - 6) 2 = 2 ^ (L - 3) - 1 := by
        unfold countV2
        have hpowL : 2 ^ L = 8 * 2 ^ (L - 3) := two_pow_split (a := L - 3) (b := 3) (by omega)
        have : 1 ≤ 2 ^ (L - 3) := Nat.pow_pos (by decide)
        omega
      omega
    have hT3 := hle_T (L - 3) (by omega)
    rw [getD_T_odd c (L - 3) (by omega)] at hT3
    unfold tEntry at hT3; dsimp only at hT3
    rw [hlen, hlast, Nat.sub_self, Nat.zero_sub, countV2_zero] at hT3
    have hmax3 : (cMax L).getD (L - 3) 0 = 3 * 2 ^ (L - 4) := by
      rw [hgetM (L - 3) (by omega)]; unfold cMaxEntry
      have hev : (L - 3) % 2 = 0 := by omega
      have hsub : L - 3 - 1 = L - 4 := by omega
      simp [show L - 3 ≠ 0 by omega, show L - 3 ≠ 1 by omega, show L - 3 < L - 2 by omega,
        hev, hsub]
    rw [hL3, hmax3] at hT3
    by_cases hL5 : L = 5
    · subst hL5
      have hc0 := hle_max 0 (by omega)
      rw [hgetM 0 (by omega)] at hc0
      simp [cMaxEntry] at hc0 hT3 hcnt_le
      omega
    · have hne0 : L - 3 ≠ 0 := by omega
      have hne1 : L - 3 ≠ 1 := by omega
      have hne2 : L - 3 ≠ 2 := by omega
      have hlt : L - 3 + 1 < L := by omega
      have hsub : L - 1 - (L - 3) = 2 := by omega
      simp only [hne0, hne1, hne2, hlt, hsub, countV2_zero, Nat.sub_zero, ↓reduceIte] at hT3
      have hc5 := hle_max (L - 5) (by omega)
      rw [hgetM (L - 5) (by omega)] at hc5
      have hmax5 : cMaxEntry L (L - 5) ≤ 3 * 2 ^ (L - 6) := by
        unfold cMaxEntry
        by_cases hL7 : L = 7
        · subst hL7; simp
        · have hev : (L - 5) % 2 = 0 := by omega
          have hsub6 : L - 5 - 1 = L - 6 := by omega
          simp [show L - 5 ≠ 0 by omega, show L - 5 ≠ 1 by omega,
            show L - 5 < L - 2 by omega, hev, hsub6]
      have hL5_eq : L - 3 - 2 = L - 5 := by omega
      have hL6_eq : L - 3 - 3 = L - 6 := by omega
      rw [hL5_eq, hL6_eq] at hT3
      have hpow5 : 2 ^ (L - 4) = 4 * 2 ^ (L - 6) := two_pow_split (a := L - 6) (b := 2) (by omega)
      omega
  -- Step 3: downward induction by 2 for all `p < L` using `T_odd (cMax L) = cMax L`!
  have hall : ∀ d, ∀ p, p < L → L - 1 - p ≤ d → c.getD p 0 = (cMax L).getD p 0 := by
    intro d
    induction d with
    | zero =>
      intro p hp hd
      have : p = L - 1 := by omega
      subst this
      rw [hlast, hgetM (L - 1) (by omega)]; unfold cMaxEntry; split_ifs <;> omega
    | succ d ih =>
      intro p hp hd
      by_cases hpd : L - 1 - p ≤ d
      · exact ih p hp hpd
      · by_cases hp_hi : L - 3 ≤ p
        · by_cases h1 : p = L - 1
          · subst h1; rw [hlast, hgetM (L - 1) (by omega)]; unfold cMaxEntry; split_ifs <;> omega
          · by_cases h2 : p = L - 2
            · subst h2; exact hL2
            · have hp3 : p = L - 3 := by omega
              subst hp3; exact hL3
        · have hp2_eq : c.getD (p + 2) 0 = (cMax L).getD (p + 2) 0 :=
            ih (p + 2) (by omega) (by omega)
          have hT_c := hle_T (p + 2) (by omega)
          rw [hp2_eq] at hT_c
          have hT_m := T_odd_cMax_eq L hL hodd (p + 2) (by omega)
          have hmax_len : (cMax L).length = L := by simp [cMax]
          rw [getD_T_odd c (p + 2) (by omega)] at hT_c
          rw [getD_T_odd (cMax L) (p + 2) (by simp only [cMax, List.length_ofFn]; omega)] at hT_m
          have hmax_last : (cMax L).getD (L - 1) 0 = 2 ^ (L - 2) := by
            rw [hgetM (L - 1) (by omega)]; unfold cMaxEntry; split_ifs <;> omega
          unfold tEntry at hT_c hT_m; dsimp only at hT_c hT_m
          rw [hlen, hlast, hL2] at hT_c
          rw [hmax_len, hmax_last] at hT_m
          have hle_p := hle_max p hp
          by_cases hp0 : p = 0
          · subst hp0
            simp only [show (0 : ℕ) + 2 = 2 by decide, show (2 : ℕ) ≠ 0 by decide,
              show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Nat.sub_self, Nat.zero_sub,
              countV2_zero, Nat.sub_zero] at hT_c hT_m
            omega
          · simp only [show p + 2 ≠ 0 by omega, show p + 2 ≠ 1 by omega, show p + 2 ≠ 2 by omega,
              show p + 2 + 1 < L by omega, show p + 2 - 2 = p by omega, ↓reduceIte,
              Nat.sub_self, Nat.zero_sub, countV2_zero, Nat.sub_zero] at hT_c hT_m
            omega
  apply List.ext_getElem
  · simp [cMax, hlen]
  · intro i hi1 hi2
    have h1 := hall L i (by omega) (by omega)
    rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at h1
    exact h1

/-! ### Length-Increasing Jump: `cMax L → cFirst (L + 2) → cBridge → cStart (L + 2)` -/

/-- Step A: `cfgC (2 · cMax L) ⊢⁺ cfgC (2 · cFirst (L + 2))`. -/
private theorem jump_stepA (L : ℕ) (hL : 5 ≤ L) (hodd : L % 2 = 1) :
    (cfgC ((cMax L).map (2 * ·))) [target_tm]⊢⁺ cfgC ((cFirst (L + 2)).map (2 * ·)) := by
  set c := cMax L
  have hlen : c.length = L := by simp [c, cMax]
  have hget : ∀ k, (hk : k < L) → c[k]'(by omega) = cMaxEntry L k := fun k hk => by
    simp only [c, cMax, List.getElem_ofFn]
  have hc_ne : c ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  obtain ⟨c0, ct, hct⟩ : ∃ c0 ct, c = c0 :: ct := List.exists_cons_of_ne_nil hc_ne
  have hctl : ct.length = L - 1 := by
    have : c.length = ct.length + 1 := by rw [hct]; simp
    omega
  have hct_ne : ct ≠ [] := by intro h; simp [h] at hctl; omega
  have hct_last_eq : ct[ct.length - 1]'(by omega) = c[L - 1]'(by omega) := by
    have h1 : c[L - 1]'(by omega) = ct[ct.length - 1]'(by omega) := by
      have hidx : L - 1 = (ct.length - 1) + 1 := by omega
      simp only [hidx, hct, List.getElem_cons_succ]
    exact h1.symm
  have hct_even : ∀ x ∈ ct.map (2 * ·), x % 2 = 0 := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; omega
  have hct_pos : AllPosExceptLast (ct.map (2 * ·)) := by
    apply allPosExceptLast_of_forall
    intro i hi hilt
    simp only [List.length_map, List.getElem_map] at hi hilt ⊢
    have h1 : c[i + 1]'(by omega) = cMaxEntry L (i + 1) := hget (i + 1) (by omega)
    have h2 : c[i + 1]'(by omega) = ct[i]'(by omega) := by simp [hct]
    rw [← h2, h1]; unfold cMaxEntry
    have h1i : 1 ≤ 2 ^ (i + 1 - 1) := Nat.pow_pos (by decide)
    have hL3 : 4 ≤ 2 ^ (L - 3) := by simpa using two_pow_le (k := 2) (n := L - 3) (by omega)
    have hL2 : 1 ≤ 2 ^ (L - 2) := Nat.pow_pos (by decide)
    split_ifs <;> omega
  have hstep0 := cfgC_step_all_even (2 * c0) (ct.map (2 * ·)) (by omega)
    (by simp [hct_ne]) hct_even hct_pos
  have hg0_eq : c.map (2 * ·) = (2 * c0) :: ct.map (2 * ·) := by simp [hct]
  rw [← hg0_eq] at hstep0
  have hct_last : 1 ≤ (ct.map (2 * ·))[(ct.map (2 * ·)).length - 1]'(by simp; omega) := by
    simp only [List.length_map, List.getElem_map, hct_last_eq, hget (L - 1) (by omega)]
    unfold cMaxEntry
    simp only [show L - 1 ≠ 0 by omega, show L - 1 ≠ 1 by omega, show ¬ L - 1 < L - 2 by omega,
      show L - 1 ≠ L - 2 by omega, ↓reduceIte]
    have := Nat.pow_pos (a := 2) (n := L - 2) (by decide); omega
  obtain ⟨hdec_len, hdec_mid, hdec_last⟩ :=
    decLast_len_pos (ct.map (2 * ·)) (by simp [hct_ne]) hct_last
  set g1 := 0 :: 0 :: (2 * c0 + 1) :: decLast (ct.map (2 * ·))
  have hlen1 : g1.length = L + 2 := by simp [g1, hdec_len, hctl]; omega
  have hg1_val : ∀ p, (hp : p < L + 1) →
      g1[p]'(by omega) =
        if p < 2 then 0
        else if p = 2 then 3
        else 2 * cMaxEntry L (p - 2) := by
    intro p hp
    match p with
    | 0 => simp [g1]
    | 1 => simp [g1]
    | 2 =>
      have hc0_eq : c0 = 1 := by
        have := hget 0 (by omega)
        simpa [hct, cMaxEntry] using this
      simp [g1, hc0_eq]
    | p' + 3 =>
      have h1 : ¬ p' + 3 < 2 := by omega
      have h2 : p' + 3 ≠ 2 := by omega
      simp only [g1, h1, h2, ↓reduceIte, List.getElem_cons_succ]
      rw [hdec_mid p' (by simp [hctl]; omega)]
      simp only [List.getElem_map]
      have : ct[p']'(by omega) = c[p' + 1]'(by omega) := by simp [hct]
      rw [this, hget (p' + 1) (by omega), show p' + 3 - 2 = p' + 1 by omega]
  have hg1_last : g1[L + 1]'(by omega) = 2 ^ (L - 1) - 1 := by
    have hsub : L + 1 = (ct.length - 1) + 3 := by omega
    simp only [g1, hsub, List.getElem_cons_succ]
    have h1 : (decLast (ct.map (2 * ·)))[ct.length - 1]'(by rw [hdec_len, List.length_map]; omega) =
        (decLast (ct.map (2 * ·)))[(ct.map (2 * ·)).length - 1]'(by simp [hdec_len]; omega) := by
      congr 1; simp
    rw [h1, hdec_last]
    simp only [List.length_map, List.getElem_map, hct_last_eq, hget (L - 1) (by omega)]
    unfold cMaxEntry
    simp only [show L - 1 ≠ 0 by omega, show L - 1 ≠ 1 by omega, show ¬ L - 1 < L - 2 by omega,
      show L - 1 ≠ L - 2 by omega, ↓reduceIte]
    have : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := two_pow_split (a := L - 2) (b := 1) (by omega)
    omega
  have hdown1 : IsDown (2 ^ (L - 1) - 1) g1 := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [hlen1, show L + 2 - 1 = L + 1 by omega]
      have hlt : 2 ^ (L - 1) < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      have hpos : 1 ≤ 2 ^ (L - 1) := Nat.pow_pos (by decide)
      omega
    · intro i hi
      rw [hg1_val i (by omega), grayParity_pow2_sub_one (L - 1) _ (by omega)]
      have hsub : g1.length - 2 - i + 1 = L - 1 ↔ i = 2 := by omega
      by_cases hi2 : i = 2
      · subst hi2; simp [hsub.mpr rfl]
      · have hne : ¬ (g1.length - 2 - i + 1 = L - 1) := mt hsub.mp hi2
        by_cases hi0 : i < 2
        · simp only [hi0, hne, ↓reduceIte]
        · simp only [hi0, hi2, hne, ↓reduceIte]; omega
    · have hidx : g1[g1.length - 1]'(by omega) = g1[L + 1]'(by omega) := by congr 1; omega
      rw [hidx, hg1_last]
  have hpos1 : PosAfterFirstPos g1 := by
    intro i j hi hj hij hjlt hgi
    rw [hg1_val j (by omega)]
    by_cases hj2 : j < 2
    · rw [hg1_val i (by omega)] at hgi
      have hi2 : i < 2 := by omega
      simp only [hi2, ↓reduceIte] at hgi; omega
    · by_cases hjeq : j = 2
      · subst hjeq; simp
      · simp only [hj2, hjeq, ↓reduceIte]
        unfold cMaxEntry
        have : 1 ≤ 2 ^ (j - 2 - 1) := Nat.pow_pos (by decide)
        have : 4 ≤ 2 ^ (L - 3) := by simpa using two_pow_le (k := 2) (n := L - 3) (by omega)
        have : 1 ≤ 2 ^ (L - 2) := Nat.pow_pos (by decide)
        split_ifs <;> omega
  have hlast_ge1 : 2 ^ (L - 1) - 1 ≤ g1[g1.length - 1]'(by omega) := by
    have hidx : g1[g1.length - 1]'(by omega) = g1[L + 1]'(by omega) := by congr 1; omega
    rw [hidx, hg1_last]
  obtain ⟨g2, hlen2, hst2, _, _, hget2, hlast2⟩ :=
    runDown (2 ^ (L - 1) - 1) (2 ^ (L - 1) - 1) g1 hdown1 hpos1 (le_refl _) hlast_ge1
  have hg2_eq : g2 = (cFirst (L + 2)).map (2 * ·) := by
    apply List.ext_getElem
    · simp [cFirst, hlen2, hlen1]
    · intro p hp1 hp2
      simp only [cFirst, List.getElem_map, List.getElem_ofFn]
      by_cases hplast : p = L + 1
      · subst hplast
        rw [show g2[L + 1]'hp1 = g2[g1.length - 1]'(by omega) by congr 1; omega, hlast2,
          show g1[g1.length - 1]'(by omega) = g1[L + 1]'(by omega) by congr 1; omega,
          hg1_last, Nat.sub_self]
        unfold cFirstEntry
        simp only [show ¬ L + 1 < 2 by omega, show ¬ L + 1 < L + 2 - 2 by omega,
          show L + 1 ≠ L + 2 - 2 by omega, ↓reduceIte, Nat.mul_zero]
      · have h2 := hget2 p (by omega)
        rw [Nat.sub_self, countV2_zero, Nat.sub_zero, show g1.length - 2 - p = L - p by omega,
          countV2_pow2_sub_one (L - 1) (L - p), hg1_val p (by omega)] at h2
        rw [h2]
        unfold cFirstEntry
        by_cases hp2' : p < 2
        · have hnot : ¬ L - p < L - 1 := by omega
          simp only [hp2', hnot, ↓reduceIte, Nat.add_zero, Nat.mul_zero]
        · have hlt : L - p < L - 1 := by omega
          have hsub : L - 1 - 1 - (L - p) = p - 2 := by omega
          simp only [hp2', hlt, hsub, ↓reduceIte]
          by_cases hpeq2 : p = 2
          · subst hpeq2; simp only [show (2 : ℕ) < L + 2 - 2 by omega, ↓reduceIte]; decide
          · by_cases hpeq3 : p = 3
            · subst hpeq3
              simp only [show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) < L + 2 - 2 by omega,
                ↓reduceIte, cMaxEntry]; decide
            · by_cases hpeqL : p = L
              · rw [hpeqL]
                have hL2 : L + 2 - 2 = L := by omega
                simp only [hL2, show ¬ L < L by omega, show L ≠ 2 by omega, ↓reduceIte]
                unfold cMaxEntry
                simp only [show L - 2 ≠ 0 by omega, show L - 2 ≠ 1 by omega,
                  show ¬ L - 2 < L - 2 by omega, ↓reduceIte]
                have hp1 : 2 ^ (L + 2 - 3) = 4 * 2 ^ (L - 3) :=
                  two_pow_split (a := L - 3) (b := 2) (by omega)
                have hp2'' : 2 ^ (L - 2) = 2 * 2 ^ (L - 3) :=
                  two_pow_split (a := L - 3) (b := 1) (by omega)
                omega
              · have hltL : p < L + 2 - 2 := by omega
                simp only [hpeq2, hltL, ↓reduceIte]
                unfold cMaxEntry
                have hne0 : p - 2 ≠ 0 := by omega
                have hne1 : p - 2 ≠ 1 := by omega
                have hlt2 : p - 2 < L - 2 := by omega
                have hpar : (p - 2) % 2 = 0 ↔ p % 2 = 0 := by omega
                have hsub3 : p - 2 - 1 = p - 3 := by omega
                simp only [hne0, hne1, hlt2, hsub3, ↓reduceIte]
                have hp1 : 2 ^ (p - 1) = 4 * 2 ^ (p - 3) :=
                  two_pow_split (a := p - 3) (b := 2) (by omega)
                have hp2'' : 2 ^ (p - 2) = 2 * 2 ^ (p - 3) :=
                  two_pow_split (a := p - 3) (b := 1) (by omega)
                by_cases hev : p % 2 = 0
                · simp only [hev, hpar.mpr hev, ↓reduceIte]; omega
                · simp only [hev, mt hpar.mp hev, ↓reduceIte]; omega
  rw [← hg2_eq]
  exact hstep0.trans_star hst2

/-- Step B: `cfgC (2 · cFirst (L + 2)) ⊢⁺ cfgC (2 · cBridge (L + 2) ((L + 1) / 2 - 1))`. -/
private theorem jump_stepB (L : ℕ) (hL : 5 ≤ L) (hodd : L % 2 = 1) :
    (cfgC ((cFirst (L + 2)).map (2 * ·))) [target_tm]⊢⁺
      cfgC ((cBridge (L + 2) ((L + 1) / 2 - 1)).map (2 * ·)) := by
  set L2 := L + 2
  set cf := cFirst L2
  have hlen : cf.length = L2 := by simp only [cf, cFirst, List.length_ofFn]
  have hget : ∀ k, (hk : k < L2) → cf[k]'(by omega) = cFirstEntry L2 k := fun k hk => by
    simp only [cf, cFirst, List.getElem_ofFn]
  set rest := (cf.drop 3).map (2 * ·)
  have hrest_len : rest.length = L2 - 3 := by simp [rest, hlen]
  have hcf_eq : cf.map (2 * ·) = 0 :: 0 :: 4 :: rest := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_cons, hlen, hrest_len, L2]; omega
    · intro i hi1 hi2
      match i with
      | 0 => simp [hget 0 (by omega), cFirstEntry]
      | 1 => simp [hget 1 (by omega), cFirstEntry]
      | 2 =>
        simp only [List.getElem_map, hget 2 (by omega), List.getElem_cons_succ,
          List.getElem_cons_zero]
        unfold cFirstEntry
        simp [show 2 < L2 - 2 by omega]
      | i' + 3 =>
        simp [rest, List.getElem_drop, show 3 + i' = i' + 3 by omega]
  have hrest_even : ∀ x ∈ rest, x % 2 = 0 := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; omega
  have hrest_pos : AllPosExceptLast rest := by
    apply allPosExceptLast_of_forall
    intro i hi hilt
    simp only [rest, List.length_map, List.length_drop, List.getElem_map, List.getElem_drop]
      at hi hilt ⊢
    rw [hget (3 + i) (by omega)]
    unfold cFirstEntry
    have h1 : 4 ≤ 2 ^ (3 + i - 1) := by simpa using two_pow_le (k := 2) (n := 3 + i - 1) (by omega)
    have h2 : 4 ≤ 2 ^ (L2 - 3) := by simpa using two_pow_le (k := 2) (n := L2 - 3) (by omega)
    split_ifs <;> omega
  have hstep0 := cfgC_step_all_even_00 3 rest (by decide) hrest_even hrest_pos
  rw [← hcf_eq] at hstep0
  have hrest_ne : rest ≠ [] := by intro h; simp [h] at hrest_len; omega
  have hrest_last : rest[rest.length - 1]'(by omega) = 0 := by
    simp only [rest, List.length_map, List.length_drop, List.getElem_map, List.getElem_drop]
    have h1 : cf[3 + (cf.length - 3 - 1)]'(by omega) = cf[L2 - 1]'(by omega) := by congr 1; omega
    rw [h1, hget (L2 - 1) (by omega)]
    unfold cFirstEntry; split_ifs <;> omega
  have h4rest_last : (4 :: rest)[(4 :: rest).length - 1]'(by simp) = 0 := by
    have h1 : (4 :: rest)[(4 :: rest).length - 1]'(by simp) = rest[rest.length - 1]'(by omega) := by
      have hidx : (4 :: rest).length - 1 = (rest.length - 1) + 1 := by simp; omega
      simp only [hidx, List.getElem_cons_succ]
    rw [h1, hrest_last]
  obtain ⟨hdec_len, hdec_mid⟩ := decLast_len_zero (4 :: rest) (by simp) h4rest_last
  set g1 := 0 :: 0 :: 0 :: 1 :: decLast (4 :: rest)
  have hlen1 : g1.length = L2 + 1 := by
    have h4len : (4 :: rest).length = L2 - 2 := by simp only [List.length_cons, hrest_len]; omega
    simp only [g1, List.length_cons, hdec_len, h4len]; omega
  have hg1_val : ∀ p, (hp : p < L2 + 1) →
      g1[p]'(by omega) =
        if p < 3 then 0
        else if p = 3 then 1
        else 2 * cFirstEntry L2 (p - 2) := by
    intro p hp
    match p with
    | 0 => simp [g1]
    | 1 => simp [g1]
    | 2 => simp [g1]
    | 3 => simp [g1]
    | 4 =>
      have h0 : 0 < (4 :: rest).length - 1 := by simp only [List.length_cons, hrest_len]; omega
      simp only [g1, List.getElem_cons_succ]
      rw [hdec_mid 0 h0]
      simp only [List.getElem_cons_zero, show ¬ (4 : ℕ) < 3 by decide, show (4 : ℕ) ≠ 3 by decide,
        ↓reduceIte]
      unfold cFirstEntry; simp [show 2 < L2 - 2 by omega]
    | p' + 5 =>
      have h1 : ¬ p' + 5 < 3 := by omega
      have h2 : p' + 5 ≠ 3 := by omega
      simp only [g1, h1, h2, ↓reduceIte, List.getElem_cons_succ]
      rw [hdec_mid (p' + 1) (by simp only [List.length_cons, hrest_len]; omega)]
      simp only [List.getElem_cons_succ, rest, List.getElem_map, List.getElem_drop]
      rw [hget (3 + p') (by omega)]
      congr 2; omega
  set b0 := 2 ^ (L - 1) - 1
  have hpowL1 : 1 ≤ 2 ^ (L - 1) := Nat.pow_pos (by decide)
  have hup1 : IsUp b0 g1 := by
    refine ⟨by omega, by rw [hlen1, show L2 + 1 - 1 = L2 by omega]; have : 2 ^ (L - 1) < 2 ^ L2 :=
      Nat.pow_lt_pow_right (by decide) (by omega); omega, ?_, ?_⟩
    · intro i hi
      rw [hg1_val i (by omega), grayParity_pow2_sub_one (L - 1) _ (by omega)]
      have hsub : g1.length - 2 - i + 1 = L - 1 ↔ i = 3 := by omega
      by_cases hi3 : i = 3
      · subst hi3; simp [hsub.mpr rfl]
      · have hne : ¬ (g1.length - 2 - i + 1 = L - 1) := mt hsub.mp hi3
        by_cases hi0 : i < 3
        · simp only [hi0, hne, ↓reduceIte]
        · simp only [hi0, hi3, hne, ↓reduceIte]; omega
    · have hidx : g1[g1.length - 1]'(by omega) = g1[L2]'(by omega) := by congr 1; omega
      rw [hidx, hg1_val L2 (by omega)]
      have h1 : ¬ L2 < 3 := by omega
      have h2 : L2 ≠ 3 := by omega
      simp only [h1, h2, ↓reduceIte, b0, Nat.sub_add_cancel hpowL1]
      have h2dvd : 2 ∣ 2 ^ (L - 1) := dvd_trans (by decide : 2 ∣ 2 ^ 1)
        (Nat.pow_dvd_pow 2 (by omega))
      obtain ⟨u, hu⟩ := h2dvd; rw [hu]; omega
  have hpos1 : PosAfterFirstPos g1 := by
    intro i j hi hj hij hjlt hgi
    rw [hg1_val j (by omega)]
    by_cases hj3 : j < 3
    · rw [hg1_val i (by omega)] at hgi
      have hi3 : i < 3 := by omega
      simp only [hi3, ↓reduceIte] at hgi; omega
    · by_cases hjeq : j = 3
      · subst hjeq; simp
      · simp only [hj3, hjeq, ↓reduceIte]
        unfold cFirstEntry
        have h1 : 2 ≤ 2 ^ (j - 2 - 1) := by
          simpa using two_pow_le (k := 1) (n := j - 2 - 1) (by omega)
        have h2 : 4 ≤ 2 ^ (L2 - 3) := by
          simpa using two_pow_le (k := 2) (n := L2 - 3) (by omega)
        split_ifs <;> omega
  set dUp := 2 * (2 ^ (L - 1) - 2)
  have hg1_last : g1[g1.length - 1]'(by omega) = dUp := by
    have hidx : g1[g1.length - 1]'(by omega) = g1[L2]'(by omega) := by congr 1; omega
    rw [hidx, hg1_val L2 (by omega)]
    have h1 : ¬ L2 < 3 := by omega
    have h2 : L2 ≠ 3 := by omega
    simp only [h1, h2, ↓reduceIte]
    unfold cFirstEntry
    simp only [show ¬ L2 - 2 < 2 by omega, show ¬ L2 - 2 < L2 - 2 by omega,
      show L2 - 3 = L - 1 by omega, ↓reduceIte]; rfl
  have hpowL : 2 ^ L2 = 4 * 2 ^ L := two_pow_split (a := L) (b := 2) rfl
  have hpowL_2 : 2 ^ L = 2 * 2 ^ (L - 1) := two_pow_split (a := L - 1) (b := 1) (by omega)
  have h2L1 : 4 ≤ 2 ^ (L - 1) := by simpa using two_pow_le (k := 2) (n := L - 1) (by omega)
  obtain ⟨g2a, hlen2a, hst2a, hup2a, hpos2a, hget2a, hlast2a⟩ :=
    runUp dUp b0 g1 hup1 hpos1
      (by rw [hlen1, show L2 + 1 - 1 = L2 by omega]; omega) (by rw [hg1_last])
  have hg2a_last0 : g2a[g2a.length - 1]'(by omega) = 0 := by
    have hidx : g2a[g2a.length - 1]'(by omega) = g2a[g1.length - 1]'(by omega) := by congr 1; omega
    rw [hidx, hlast2a, hg1_last]; omega
  set b2 := 3 * 2 ^ (L - 2) - 2
  have hb1_eq : b0 + dUp + 1 = 2 * b2 := by
    have : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := two_pow_split (a := L - 2) (b := 1) (by omega)
    omega
  obtain ⟨g2, hlen2, hst2, hdown2, hpos2, hget2⟩ :=
    dropUp (b0 + dUp) g2a hup2a hpos2a (by omega)
      (by rw [hlen2a, hlen1, show L2 + 1 - 1 = L2 by omega]; omega) hg2a_last0
  have hb2_div : (b0 + dUp + 1) / 2 = b2 := by rw [hb1_eq]; omega
  rw [hb2_div] at hdown2
  have hg2_val : ∀ p, (hp : p < L2) →
      g2[p]'(by omega) = g1[p]'(by omega) +
        (countV2 (2 * b2) (L2 - 1 - p) - countV2 b0 (L2 - 1 - p)) := by
    intro p hp
    have h1 := hget2 p (by omega)
    have h2 := hget2a p (by omega)
    rw [show g2a.length - 2 - p = L2 - 1 - p by omega, hb1_eq] at h1
    rw [show g1.length - 2 - p = L2 - 1 - p by omega] at h2
    have hle1 : countV2 b0 (L2 - 1 - p) ≤ countV2 (b0 + dUp) (L2 - 1 - p) :=
      countV2_mono (by omega) _
    have hle2 : countV2 (b0 + dUp) (L2 - 1 - p) ≤ countV2 (2 * b2) (L2 - 1 - p) :=
      countV2_mono (by omega) _
    omega
  have hg2_last : g2[g2.length - 1]'(by omega) = 2 ^ (L - 2) + b2 := by
    have hidx : g2[g2.length - 1]'(by omega) = g2[L2 - 1]'(by omega) := by congr 1; omega
    rw [hidx, hg2_val (L2 - 1) (by omega), hg1_val (L2 - 1) (by omega),
      show L2 - 1 - (L2 - 1) = 0 by omega, countV2_zero_eq, countV2_zero_eq]
    have h1 : ¬ L2 - 1 < 3 := by omega
    have h2 : L2 - 1 ≠ 3 := by omega
    simp only [h1, h2, ↓reduceIte]
    unfold cFirstEntry
    have hev_L3 : (L2 - 1 - 2) % 2 = 0 := by omega
    simp only [show ¬ L2 - 1 - 2 < 2 by omega, show L2 - 1 - 2 < L2 - 2 by omega,
      hev_L3, ↓reduceIte]
    have hp1 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := two_pow_split (a := L - 2) (b := 1) (by omega)
    have hidx2 : L2 - 1 - 2 - 1 = L - 2 := by omega
    rw [hidx2]; omega
  obtain ⟨g3, hlen3, hst3, _, _, hget3, hlast3⟩ :=
    runDown b2 b2 g2 hdown2 hpos2 (le_refl _) (by rw [hg2_last]; omega)
  have hg3_eq : g3 = (cBridge L2 ((L + 1) / 2 - 1)).map (2 * ·) := by
    set dTop := (L + 1) / 2 - 1
    have hdTop : 2 * dTop = L - 1 := by omega
    have hdTop_pos : 2 ≤ dTop := by omega
    apply List.ext_getElem
    · simp only [cBridge, List.length_map, List.length_ofFn, hlen3, hlen2, hlen2a, hlen1]; omega
    · intro p hp1 hp2
      simp only [cBridge, List.getElem_map, List.getElem_ofFn]
      by_cases hplast : p = L2 - 1
      · subst hplast
        rw [show g3[L2 - 1]'hp1 = g3[g2.length - 1]'(by omega) by congr 1; omega, hlast3, hg2_last]
        unfold cBridgeEntry; dsimp only
        simp only [show dTop ≠ 0 by omega, show L2 - 1 ≠ 0 by omega,
          show ¬ L2 - 1 ≤ L2 - 2 - 2 * dTop by omega, show ¬ L2 - 1 < L2 - 2 by omega,
          show L2 - 1 ≠ L2 - 2 by omega, ↓reduceIte]
        have hsub : 2 * dTop - 2 = L - 3 := by omega
        have hp1' : 2 ^ (L - 2) = 2 * 2 ^ (L - 3) := two_pow_split (a := L - 3) (b := 1) (by omega)
        rw [hsub]; omega
      · have h3 := hget3 p (by omega)
        rw [Nat.sub_self, countV2_zero, Nat.sub_zero, show g2.length - 2 - p = L - p by omega,
          hg2_val p (by omega), hg1_val p (by omega),
          show L2 - 1 - p = (L - p) + 1 by omega, countV2_two_mul,
          countV2_pow2_sub_one (L - 1) (L - p + 1),
          countV2_three_pow2_sub_two (L - 2) (L - p) (by omega)] at h3
        rw [h3]
        unfold cBridgeEntry; dsimp only
        have hs : L2 - 2 - 2 * dTop = 1 := by omega
        simp only [show dTop ≠ 0 by omega, hs, ↓reduceIte]
        match p with
        | 0 =>
          simp only [show (0 : ℕ) < 3 by decide, Nat.sub_zero, show ¬ L = 0 by omega,
            show ¬ L < L - 2 by omega, show ¬ L ≤ L - 2 + 1 by omega,
            show ¬ L + 1 < L - 1 by omega, ↓reduceIte]
        | 1 =>
          simp only [show (1 : ℕ) < 3 by decide, show (1 : ℕ) ≠ 0 by decide,
            show (1 : ℕ) ≤ 1 by decide, show ¬ L - 1 = 0 by omega, show ¬ L - 1 < L - 2 by omega,
            show L - 1 ≤ L - 2 + 1 by omega, show ¬ L - 1 + 1 < L - 1 by omega, ↓reduceIte]
          decide
        | 2 =>
          simp only [show (2 : ℕ) < 3 by decide, show (2 : ℕ) ≠ 0 by decide,
            show ¬ (2 : ℕ) ≤ 1 by decide, show (2 : ℕ) < L2 - 2 by omega,
            show (2 : ℕ) - 1 ≤ 3 by decide, show ¬ L - 2 = 0 by omega,
            show ¬ L - 2 < L - 2 by omega, show L - 2 ≤ L - 2 + 1 by omega,
            show ¬ L - 2 + 1 < L - 1 by omega, ↓reduceIte]
          decide
        | 3 =>
          simp only [show ¬ (3 : ℕ) < 3 by decide, show (3 : ℕ) ≠ 0 by decide,
            show ¬ (3 : ℕ) ≤ 1 by decide, show (3 : ℕ) < L2 - 2 by omega,
            show (3 : ℕ) - 1 ≤ 3 by decide, show ¬ L - 3 = 0 by omega,
            show L - 3 < L - 2 by omega, show L - 3 + 1 < L - 1 by omega,
            show L - 2 - 1 - (L - 3) = 0 by omega, show L - 1 - 1 - (L - 3 + 1) = 0 by omega,
            ↓reduceIte]
          decide
        | 4 =>
          have hlt : L - 4 + 1 < L - 1 := by omega
          simp only [show ¬ (4 : ℕ) < 3 by decide, show (4 : ℕ) ≠ 3 by decide,
            show ¬ L - 4 = 0 by omega, show L - 4 < L - 2 by omega, hlt,
            show L - 2 - 1 - (L - 4) = 1 by omega, show L - 1 - 1 - (L - 4 + 1) = 1 by omega,
            show (4 : ℕ) ≠ 0 by decide, show ¬ (4 : ℕ) ≤ 1 by decide,
            show (4 : ℕ) < L2 - 2 by omega, show (4 : ℕ) - 1 ≤ 3 by decide, ↓reduceIte]
          unfold cFirstEntry
          simp only [show ¬ (4 : ℕ) - 2 < 2 by decide, show (4 : ℕ) - 2 < L2 - 2 by omega,
            ↓reduceIte]; decide
        | p' + 5 =>
          have h1 : ¬ p' + 5 < 3 := by omega
          have h2 : p' + 5 ≠ 3 := by omega
          have h3' : L - (p' + 5) + 1 < L - 1 := by omega
          by_cases hpL : p' + 5 = L
          · rw [hpL]
            have hL_eq : L2 - 2 = L := by omega
            simp only [show ¬ L < 3 by omega, show L ≠ 3 by omega, Nat.sub_self,
              show 0 + 1 < L - 1 by omega, show L - 1 - 1 - (0 + 1) = L - 3 by omega,
              show L ≠ 0 by omega, show ¬ L ≤ 1 by omega, hL_eq,
              show ¬ L < L by omega, show dTop ≠ 1 by omega, ↓reduceIte]
            unfold cFirstEntry
            simp only [show ¬ L - 2 < 2 by omega, hL_eq, show L - 2 < L by omega,
              show ¬ (L - 2) % 2 = 0 by omega, ↓reduceIte]
            have hpow1 : 2 ^ (L2 - 3) = 4 * 2 ^ (L - 3) :=
              two_pow_split (a := L - 3) (b := 2) (by omega)
            have hpow2 : 2 ^ (L - 3) = 2 * 2 ^ (L - 4) :=
              two_pow_split (a := L - 4) (b := 1) (by omega)
            have hpow3 : 2 ^ (2 * dTop - 3) = 2 ^ (L - 4) := by congr 1; omega
            have hsub2 : L - 2 - 1 = L - 3 := by omega
            rw [hpow3, hsub2]
            have h2L4 : 2 ≤ 2 ^ (L - 4) := by
              simpa using two_pow_le (k := 1) (n := L - 4) (by omega)
            omega
          · have hltL : p' + 5 < L := by omega
            simp only [h1, h2, h3', show ¬ L - (p' + 5) = 0 by omega,
              show L - (p' + 5) < L - 2 by omega,
              show L - 2 - 1 - (L - (p' + 5)) = p' + 2 by omega,
              show L - 1 - 1 - (L - (p' + 5) + 1) = p' + 2 by omega,
              show p' + 5 ≠ 0 by omega, show ¬ p' + 5 ≤ 1 by omega,
              show p' + 5 < L2 - 2 by omega, show ¬ p' + 5 - 1 ≤ 3 by omega, ↓reduceIte]
            unfold cFirstEntry
            simp only [show ¬ p' + 5 - 2 < 2 by omega, show p' + 5 - 2 < L2 - 2 by omega,
              ↓reduceIte]
            have hp1' : 2 ^ (p' + 4) = 8 * 2 ^ (p' + 1) :=
              two_pow_split (a := p' + 1) (b := 3) (by omega)
            have hp2' : 2 ^ (p' + 2) = 2 * 2 ^ (p' + 1) :=
              two_pow_split (a := p' + 1) (b := 1) (by omega)
            have hsub1 : p' + 5 - 2 - 1 = p' + 2 := by omega
            have hsub2 : p' + 5 - 1 = p' + 4 := by omega
            have hsub3 : p' + 5 - 1 - 3 = p' + 1 := by omega
            have h1pos : 1 ≤ 2 ^ (p' + 1) := Nat.pow_pos (by decide)
            by_cases hevp : (p' + 5 - 2) % 2 = 0
            · have hne : ¬ (p' + 5 - 1) % 2 = 0 := by omega
              simp only [hevp, hne, ↓reduceIte]
              rw [hsub1, hsub3, hsub2]; omega
            · have hev2 : (p' + 5 - 1) % 2 = 0 := by omega
              simp only [hevp, hev2, ↓reduceIte]
              rw [hsub1, hsub3, hsub2]; omega
  rw [← hg3_eq]
  exact ((hstep0.trans_star hst2a).trans hst2).trans_star hst3

/-- Exact `countV2` cancellation for Step C (`cBridge L d`). -/
private theorem countV2_bridge_diff (L d k : ℕ) (hL : 5 ≤ L) (hd1 : 1 ≤ d) (hd2 : 2 * d ≤ L - 3)
    (hk1 : 1 ≤ k) (hk2 : k ≤ L - 3) :
    let cp := if d = 1 then 2 ^ (L - 3) - 2 else 2 ^ (L - 3) - 2 ^ (2 * d - 3) - 2
    let A := 2 ^ (L - 2) + 2 * cp
    let B := 2 ^ (L - 2) - 2 ^ (2 * d - 2) - 1
    countV2 A k - countV2 B k = if k = 1 then 2 ^ (L - 4) - 1 else 2 ^ (L - 3 - k) := by
  intro cp A B
  have h2L3 : 4 ≤ 2 ^ (L - 3) := by simpa using two_pow_le (k := 2) (n := L - 3) (by omega)
  have h2L2 : 2 ^ (L - 2) = 2 * 2 ^ (L - 3) := two_pow_split (a := L - 3) (b := 1) (by omega)
  have h2L1 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := two_pow_split (a := L - 2) (b := 1) (by omega)
  by_cases hd_eq1 : d = 1
  · subst hd_eq1
    have hA : A = 2 ^ (L - 1) - 4 := by simp [A, cp]; omega
    have hB : B = 2 ^ (L - 2) - 2 := by simp [B]; omega
    rw [hA, hB, countV2_pow2_sub_two (L - 2) k hk1 (by omega)]
    by_cases hL5 : L = 5
    · subst hL5
      have : k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl <;> decide
    · rw [countV2_pow2_sub_four (L - 1) k (by omega) hk1 (by omega)]
      by_cases hk_eq1 : k = 1
      · subst hk_eq1
        have : 2 ^ (L - 1 - 2) = 2 * 2 ^ (L - 4) := two_pow_split (a := L - 4) (b := 1) (by omega)
        have hsub : L - 2 - 1 - 1 = L - 4 := by omega
        simp only [↓reduceIte, hsub]; omega
      · simp only [hk_eq1, ↓reduceIte]
        have : 2 ^ (L - 1 - 1 - k) = 2 * 2 ^ (L - 3 - k) :=
          two_pow_split (a := L - 3 - k) (b := 1) (by omega)
        have hsub : L - 2 - 1 - k = L - 3 - k := by omega
        rw [hsub]; omega
  · set r := 2 * d - 2
    have hr2 : 2 ≤ r := by omega
    have hrL : r ≤ L - 5 := by omega
    have h2r : 4 ≤ 2 ^ r := by simpa using two_pow_le (k := 2) (n := r) hr2
    have h2r_le : 2 ^ r ≤ 2 ^ (L - 5) := two_pow_le hrL
    have hpowL5 : 2 ^ (L - 3) = 4 * 2 ^ (L - 5) := two_pow_split (a := L - 5) (b := 2) (by omega)
    have hA : A = 2 ^ (L - 1) - 2 ^ r - 4 := by
      have : 2 ^ r = 2 * 2 ^ (2 * d - 3) := two_pow_split (a := 2 * d - 3) (b := 1) (by omega)
      simp only [A, cp, hd_eq1, ↓reduceIte]; omega
    have hB : B = 2 ^ (L - 2) - 2 ^ r - 1 := rfl
    rw [hA, hB]
    unfold countV2
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      simp only [↓reduceIte, show (1 : ℕ) + 1 = 2 by decide, show (2 : ℕ) ^ 1 = 2 by decide,
        show (2 : ℕ) ^ 2 = 4 by decide]
      have h1 : 2 ^ (L - 1) = 4 * 2 ^ (L - 3) := two_pow_split (a := L - 3) (b := 2) (by omega)
      have h2 : 2 ^ (L - 2) = 4 * 2 ^ (L - 4) := two_pow_split (a := L - 4) (b := 2) (by omega)
      have h3 : 2 ^ r = 4 * 2 ^ (r - 2) := two_pow_split (a := r - 2) (b := 2) (by omega)
      have h4 : 2 ^ (L - 3) = 2 * 2 ^ (L - 4) := two_pow_split (a := L - 4) (b := 1) (by omega)
      have h5 : 2 ^ (r - 2) ≤ 2 ^ (L - 4) := two_pow_le (by omega)
      have h6 : 1 ≤ 2 ^ (L - 4) := Nat.pow_pos (by decide)
      omega
    · simp only [hk_eq1, ↓reduceIte]
      have h2k : 4 ≤ 2 ^ k := by simpa using two_pow_le (k := 2) (n := k) (by omega)
      have h2k_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
      have hsplitA : 2 ^ (L - 1) = 2 ^ (k + 1) * 2 ^ (L - 2 - k) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hsplitB : 2 ^ (L - 2) = 2 ^ (k + 1) * 2 ^ (L - 3 - k) := by
        rw [← Nat.pow_add]; congr 1; omega
      have h2sub : 2 ^ (L - 2 - k) = 2 * 2 ^ (L - 3 - k) :=
        two_pow_split (a := L - 3 - k) (b := 1) (by omega)
      by_cases hkr : k < r
      · have hsplitR : 2 ^ r = 2 ^ (k + 1) * 2 ^ (r - 1 - k) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hleR : 2 ^ (r - 1 - k) ≤ 2 ^ (L - 3 - k) := two_pow_le (by omega)
        have hqA : (2 ^ (L - 1) - 2 ^ r - 4 + 2 ^ k) / 2 ^ (k + 1) =
            2 ^ (L - 2 - k) - 2 ^ (r - 1 - k) := by
          have heq : 2 ^ (L - 1) - 2 ^ r - 4 + 2 ^ k =
              2 ^ (k + 1) * (2 ^ (L - 2 - k) - 2 ^ (r - 1 - k)) + (2 ^ k - 4) := by
            rw [Nat.mul_sub, ← hsplitA, ← hsplitR]; omega
          rw [heq, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
            Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hqB : (2 ^ (L - 2) - 2 ^ r - 1 + 2 ^ k) / 2 ^ (k + 1) =
            2 ^ (L - 3 - k) - 2 ^ (r - 1 - k) := by
          have heq : 2 ^ (L - 2) - 2 ^ r - 1 + 2 ^ k =
              2 ^ (k + 1) * (2 ^ (L - 3 - k) - 2 ^ (r - 1 - k)) + (2 ^ k - 1) := by
            rw [Nat.mul_sub, ← hsplitB, ← hsplitR]; omega
          rw [heq, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
            Nat.div_eq_of_lt (by omega), Nat.add_zero]
        rw [hqA, hqB]; omega
      · by_cases hkeqr : k = r
        · rw [hkeqr] at hsplitA hsplitB h2k h2k_succ h2sub ⊢
          have hposB : 1 ≤ 2 ^ (L - 3 - r) := Nat.pow_pos (by decide)
          have hqA : (2 ^ (L - 1) - 2 ^ r - 4 + 2 ^ r) / 2 ^ (r + 1) = 2 ^ (L - 2 - r) - 1 := by
            have heq : 2 ^ (L - 1) - 2 ^ r - 4 + 2 ^ r =
                2 ^ (r + 1) * (2 ^ (L - 2 - r) - 1) + (2 ^ (r + 1) - 4) := by
              rw [Nat.mul_sub, Nat.mul_one, ← hsplitA]; omega
            rw [heq, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
              Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hqB : (2 ^ (L - 2) - 2 ^ r - 1 + 2 ^ r) / 2 ^ (r + 1) = 2 ^ (L - 3 - r) - 1 := by
            have heq : 2 ^ (L - 2) - 2 ^ r - 1 + 2 ^ r =
                2 ^ (r + 1) * (2 ^ (L - 3 - r) - 1) + (2 ^ (r + 1) - 1) := by
              rw [Nat.mul_sub, Nat.mul_one, ← hsplitB]; omega
            rw [heq, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
              Nat.div_eq_of_lt (by omega), Nat.add_zero]
          rw [hqA, hqB]; omega
        · have hltR : 2 * 2 ^ r ≤ 2 ^ k := by
            have : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [Nat.pow_succ]; ring
            rw [this]; exact two_pow_le (by omega)
          have hqA : (2 ^ (L - 1) - 2 ^ r - 4 + 2 ^ k) / 2 ^ (k + 1) = 2 ^ (L - 2 - k) := by
            have heq : 2 ^ (L - 1) - 2 ^ r - 4 + 2 ^ k =
                2 ^ (k + 1) * 2 ^ (L - 2 - k) + (2 ^ k - 2 ^ r - 4) := by
              rw [← hsplitA]; omega
            rw [heq, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
              Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hqB : (2 ^ (L - 2) - 2 ^ r - 1 + 2 ^ k) / 2 ^ (k + 1) = 2 ^ (L - 3 - k) := by
            have heq : 2 ^ (L - 2) - 2 ^ r - 1 + 2 ^ k =
                2 ^ (k + 1) * 2 ^ (L - 3 - k) + (2 ^ k - 2 ^ r - 1) := by
              rw [← hsplitB]; omega
            rw [heq, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
              Nat.div_eq_of_lt (by omega), Nat.add_zero]
          rw [hqA, hqB]; omega

/-- One Step C bridge transition: `T_odd (cBridge L d) = cBridge L (d - 1)`. -/
private theorem T_odd_cBridge (L d : ℕ) (hL : 5 ≤ L) (hodd : L % 2 = 1)
    (hd1 : 1 ≤ d) (hd2 : 2 * d ≤ L - 3) :
    T_odd (cBridge L d) = cBridge L (d - 1) := by
  have hlen : (cBridge L d).length = L := by simp [cBridge]
  have hget : ∀ k < L, (cBridge L d).getD k 0 = cBridgeEntry L d k := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by simp [cBridge, hk])]; simp only [cBridge, List.getElem_ofFn]
  have h2L2_pos : 1 ≤ 2 ^ (L - 2) := Nat.pow_pos (by decide)
  apply List.ext_getElem
  · simp [T_odd, cBridge]
  · intro i hi1 hi2
    have hiL : i < L := by simpa [cBridge] using hi2
    rw [getElem_T_odd _ i (by omega)]
    simp only [cBridge, List.getElem_ofFn]
    unfold tEntry; dsimp only
    rw [show (List.ofFn (fun j : Fin L => cBridgeEntry L d j.val)).length = L by simp]
    have hcl : (cBridge L d).getD (L - 1) 0 = 2 ^ (2 * d - 2) := by
      rw [hget (L - 1) (by omega)]; unfold cBridgeEntry; dsimp only; split_ifs <;> omega
    have hcp : (cBridge L d).getD (L - 2) 0 =
        if d = 1 then 2 ^ (L - 3) - 2 else 2 ^ (L - 3) - 2 ^ (2 * d - 3) - 2 := by
      rw [hget (L - 2) (by omega)]; unfold cBridgeEntry; dsimp only
      simp [show d ≠ 0 by omega, show L - 2 ≠ 0 by omega, show ¬ L - 2 ≤ L - 2 - 2 * d by omega]
    change _ = _
    rw [show (List.ofFn fun j : Fin L => cBridgeEntry L d j.val) = cBridge L d from rfl]
    rw [hcl, hcp]
    have hdiff := countV2_bridge_diff L d
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte]
      have hlt : (if d = 1 then 2 ^ (L - 3) - 2 else 2 ^ (L - 3) - 2 ^ (2 * d - 3) - 2) <
          2 ^ (L - 3) := by
        have h2L3 : 2 ≤ 2 ^ (L - 3) := by simpa using two_pow_le (k := 1) (n := L - 3) (by omega)
        have hsub_le : 2 ^ (L - 3) - 2 ^ (2 * d - 3) ≤ 2 ^ (L - 3) := Nat.sub_le _ _
        by_cases hd1' : d = 1 <;> simp only [hd1', ↓reduceIte] <;> omega
      rw [show (if 2 ^ (L - 3) ≤ (if d = 1 then 2 ^ (L - 3) - 2
            else 2 ^ (L - 3) - 2 ^ (2 * d - 3) - 2) then 1 else 0) = 0 by simp [Nat.not_le.mpr hlt]]
      unfold cBridgeEntry cStartEntry; dsimp only; by_cases hd0 : d - 1 = 0 <;> simp [hd0]
    · by_cases hi1' : i = 1
      · subst hi1'
        simp only [hi0, ↓reduceIte]
        have hlt : (if d = 1 then 2 ^ (L - 3) - 2 else 2 ^ (L - 3) - 2 ^ (2 * d - 3) - 2) <
            2 ^ (L - 2) := by
          have : 2 ^ (L - 2) = 2 * 2 ^ (L - 3) := two_pow_split (a := L - 3) (b := 1) (by omega)
          have h2L3 : 2 ≤ 2 ^ (L - 3) := by simpa using two_pow_le (k := 1) (n := L - 3) (by omega)
          have hsub_le : 2 ^ (L - 3) - 2 ^ (2 * d - 3) ≤ 2 ^ (L - 3) := Nat.sub_le _ _
          by_cases hd1' : d = 1 <;> simp only [hd1', ↓reduceIte] <;> omega
        rw [show (if 2 ^ (L - 2) ≤ (if d = 1 then 2 ^ (L - 3) - 2
              else 2 ^ (L - 3) - 2 ^ (2 * d - 3) - 2) then 1 else 0) = 0 by
            simp [Nat.not_le.mpr hlt]]
        unfold cBridgeEntry cStartEntry; dsimp only
        have hs1 : 1 ≤ L - 2 - 2 * (d - 1) := by omega
        by_cases hd0 : d - 1 = 0
        · simp [hd0, show 1 < L - 2 by omega]
        · simp [hd0, hs1]
      · by_cases hi2' : i = 2
        · subst hi2'
          have hc0 : (cBridge L d).getD 0 0 = 0 := by
            rw [hget 0 (by omega)]; unfold cBridgeEntry; dsimp only; split_ifs <;> omega
          simp only [hi0, hi1', ↓reduceIte, hc0, Nat.zero_add]
          have hd_k := hdiff (L - 3) hL hd1 hd2 (by omega) (le_refl _)
          dsimp only at hd_k
          have hne1 : L - 3 ≠ 1 := by omega
          simp only [hne1, ↓reduceIte, Nat.sub_self, pow_zero] at hd_k
          have hle_cnt : countV2 (2 ^ (L - 2) - 2 ^ (2 * d - 2) - 1) (L - 3) ≤
              countV2 (2 ^ (L - 2) + 2 * if d = 1 then 2 ^ (L - 3) - 2
                else 2 ^ (L - 3) - 2 ^ (2 * d - 3) - 2) (L - 3) := by
            apply countV2_mono; omega
          have hlhs : 1 + countV2 (2 ^ (L - 2) + 2 * if d = 1 then 2 ^ (L - 3) - 2
              else 2 ^ (L - 3) - 2 ^ (2 * d - 3) - 2) (L - 3) -
              countV2 (2 ^ (L - 2) - 2 ^ (2 * d - 2) - 1) (L - 3) = 2 := by omega
          rw [hlhs]
          unfold cBridgeEntry cStartEntry; dsimp only
          have hs2 : d - 1 = 0 ∨ 2 ≤ L - 2 - 2 * (d - 1) := by omega
          by_cases hd0 : d - 1 = 0
          · simp [hd0, show 2 < L - 2 by omega]
          · have hs2' : 2 ≤ L - 2 - 2 * (d - 1) := by omega
            simp [hd0, hs2']
        · by_cases hilt : i + 1 < L
          · simp only [hi0, hi1', hi2', hilt, ↓reduceIte]
            rw [hget (i - 2) (by omega)]
            have hd_k := hdiff (L - 1 - i) hL hd1 hd2 (by omega) (by omega)
            dsimp only at hd_k
            have hle_cnt : countV2 (2 ^ (L - 2) - 2 ^ (2 * d - 2) - 1) (L - 1 - i) ≤
                countV2 (2 ^ (L - 2) + 2 * if d = 1 then 2 ^ (L - 3) - 2
                  else 2 ^ (L - 3) - 2 ^ (2 * d - 3) - 2) (L - 1 - i) := by
              apply countV2_mono; omega
            have hsum_eq : cBridgeEntry L d (i - 2) + 2 ^ (i - 3) +
                countV2 (2 ^ (L - 2) + 2 * if d = 1 then 2 ^ (L - 3) - 2
                  else 2 ^ (L - 3) - 2 ^ (2 * d - 3) - 2) (L - 1 - i) -
                countV2 (2 ^ (L - 2) - 2 ^ (2 * d - 2) - 1) (L - 1 - i) =
                cBridgeEntry L d (i - 2) + 2 ^ (i - 3) +
                  (if L - 1 - i = 1 then 2 ^ (L - 4) - 1 else 2 ^ (L - 3 - (L - 1 - i))) := by
              rw [Nat.add_sub_assoc hle_cnt, hd_k]
            rw [hsum_eq]
            have hp1 : 2 ^ (i - 1) = 4 * 2 ^ (i - 3) :=
              two_pow_split (a := i - 3) (b := 2) (by omega)
            have hp2 : 2 ^ (i - 2) = 2 * 2 ^ (i - 3) :=
              two_pow_split (a := i - 3) (b := 1) (by omega)
            have hsub_idx : L - 3 - (L - 1 - i) = i - 2 := by omega
            by_cases hi_L2 : i = L - 2
            · subst hi_L2
              have h1 : L - 1 - (L - 2) = 1 := by omega
              simp only [h1, ↓reduceIte]
              have h2L4 : 2 ^ (L - 3) = 2 * 2 ^ (L - 4) :=
                two_pow_split (a := L - 4) (b := 1) (by omega)
              have h2L5 : 2 ^ (L - 4) = 2 * 2 ^ (L - 5) :=
                two_pow_split (a := L - 5) (b := 1) (by omega)
              have hL5_sub : L - 2 - 3 = L - 5 := by omega
              rw [hL5_sub]
              unfold cBridgeEntry cStartEntry; dsimp only
              by_cases hd_eq1 : d = 1
              · subst hd_eq1
                simp only [Nat.sub_self, show (1 : ℕ) ≠ 0 by decide,
                  show L - 2 - 2 ≠ 0 by omega, show L - 2 - 2 ≤ L - 2 - 2 * 1 by omega,
                  show L - 2 ≠ 0 by omega, show ¬ L - 2 < L - 2 by omega, ↓reduceIte]
                have : L - 2 - 2 - 1 = L - 5 := by omega
                rw [this]; omega
              · have hd_ge2 : 2 ≤ d := by omega
                by_cases hd_eq2 : d = 2
                · subst hd_eq2
                  simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) - 1 = 1 by decide,
                    show (1 : ℕ) ≠ 0 by decide, show L - 2 - 2 ≠ 0 by omega,
                    show ¬ L - 2 - 2 ≤ L - 2 - 2 * 2 by omega,
                    show L - 2 - 2 < L - 2 by omega,
                    show L - 2 - 2 - (L - 2 - 2 * 2) ≤ 3 by omega,
                    show L - 2 ≠ 0 by omega, show ¬ L - 2 ≤ L - 2 - 2 * 1 by omega,
                    show ¬ L - 2 < L - 2 by omega, ↓reduceIte]
                  have : 1 ≤ 2 ^ (L - 5) := Nat.pow_pos (by decide)
                  rw [show L - 2 - 2 - 1 = L - 5 by omega]; omega
                · have h2d3 : 2 * 2 ^ (2 * (d - 1) - 3) ≤ 2 ^ (L - 5) := by
                    have : 2 * 2 ^ (2 * (d - 1) - 3) = 2 ^ (2 * (d - 1) - 3 + 1) := by
                      rw [Nat.pow_succ]; ring
                    rw [this]; exact two_pow_le (by omega)
                  have hr_eq : L - 2 - 2 - (L - 2 - 2 * d) = 2 * d - 2 := by omega
                  have hr_gt3 : ¬ 2 * d - 2 ≤ 3 := by omega
                  have hr_ev : (2 * d - 2) % 2 = 0 := by omega
                  simp only [show d ≠ 0 by omega, show d - 1 ≠ 0 by omega,
                    show d - 1 ≠ 1 by omega, show L - 2 - 2 ≠ 0 by omega,
                    show ¬ L - 2 - 2 ≤ L - 2 - 2 * d by omega,
                    show L - 2 - 2 < L - 2 by omega, hr_eq, hr_gt3, hr_ev,
                    show L - 2 ≠ 0 by omega, show ¬ L - 2 ≤ L - 2 - 2 * (d - 1) by omega,
                    show ¬ L - 2 < L - 2 by omega, ↓reduceIte]
                  have h1' : L - 2 - 2 - 1 = L - 5 := by omega
                  have h2' : 2 * d - 2 - 3 = 2 * (d - 1) - 3 := by omega
                  rw [h1', h2']
                  have : 1 ≤ 2 ^ (2 * (d - 1) - 3) := Nat.pow_pos (by decide)
                  omega
            · have hne1 : L - 1 - i ≠ 1 := by omega
              simp only [hne1, hsub_idx, ↓reduceIte]
              unfold cBridgeEntry cStartEntry; dsimp only
              have hs_shift : i - 2 - (L - 2 - 2 * d) = i - (L - 2 - 2 * (d - 1)) := by omega
              have hle_shift : i - 2 ≤ L - 2 - 2 * d ↔ i ≤ L - 2 - 2 * (d - 1) := by omega
              by_cases hd_eq1 : d = 1
              · subst hd_eq1
                simp only [Nat.sub_self, show (1 : ℕ) ≠ 0 by decide,
                  show i - 2 ≠ 0 by omega, show i - 2 ≤ L - 2 - 2 * 1 by omega,
                  show i ≠ 0 by omega, show i < L - 2 by omega, ↓reduceIte]
                have : i - 2 - 1 = i - 3 := by omega
                rw [this]; omega
              · simp only [show d ≠ 0 by omega, show d - 1 ≠ 0 by omega,
                  show i - 2 ≠ 0 by omega, show i ≠ 0 by omega,
                  show i - 2 < L - 2 by omega, show i < L - 2 by omega,
                  hs_shift, hle_shift, ↓reduceIte]
                have hsub3 : i - 2 - 1 = i - 3 := by omega
                rw [hsub3]
                by_cases hles : i ≤ L - 2 - 2 * (d - 1)
                · simp only [hles, ↓reduceIte]; omega
                · simp only [hles, ↓reduceIte]
                  set r := i - (L - 2 - 2 * (d - 1))
                  have h1pos : 1 ≤ 2 ^ (i - 3) := Nat.pow_pos (by decide)
                  by_cases hr3 : r ≤ 3
                  · simp only [hr3, ↓reduceIte]; omega
                  · have h2r_le : 2 * 2 ^ (r - 3) ≤ 2 ^ (i - 3) := by
                      have : 2 * 2 ^ (r - 3) = 2 ^ (r - 3 + 1) := by rw [Nat.pow_succ]; ring
                      rw [this]; exact two_pow_le (by omega)
                    have h1r : 1 ≤ 2 ^ (r - 3) := Nat.pow_pos (by decide)
                    simp only [hr3, ↓reduceIte]
                    by_cases hrev : r % 2 = 0 <;> simp only [hrev, ↓reduceIte] <;> omega
          · have hieq : i = L - 1 := by omega
            subst hieq
            simp only [hi0, hi1', hi2', hilt, ↓reduceIte]
            rw [hget (L - 3) (by omega)]
            unfold cBridgeEntry cStartEntry; dsimp only
            by_cases hd_eq1 : d = 1
            · subst hd_eq1
              simp only [Nat.sub_self, show (1 : ℕ) ≠ 0 by decide,
                show L - 3 ≠ 0 by omega, show ¬ L - 3 ≤ L - 2 - 2 * 1 by omega,
                show L - 3 < L - 2 by omega, show L - 3 - (L - 2 - 2 * 1) ≤ 3 by omega,
                show L - 1 ≠ 0 by omega, show ¬ L - 1 < L - 2 by omega,
                show L - 1 ≠ L - 2 by omega, ↓reduceIte]
              have : L - 3 - 1 = L - 4 := by omega
              have : 1 ≤ 2 ^ (L - 4) := Nat.pow_pos (by decide)
              rw [show L - 3 - 1 = L - 4 by omega]; omega
            · have hd2' : 2 ≤ d := by omega
              have h1 : 2 ^ (2 * d - 2) = 4 * 2 ^ (2 * (d - 1) - 2) :=
                two_pow_split (a := 2 * (d - 1) - 2) (b := 2) (by omega)
              have h2 : (2 ^ (2 * d - 2) + 1) / 2 = 2 * 2 ^ (2 * (d - 1) - 2) := by omega
              rw [h2]
              by_cases hd_eq2 : d = 2
              · subst hd_eq2
                simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) - 1 = 1 by decide,
                  show (1 : ℕ) ≠ 0 by decide, show L - 3 ≠ 0 by omega,
                  show ¬ L - 3 ≤ L - 2 - 2 * 2 by omega, show L - 3 < L - 2 by omega,
                  show L - 3 - (L - 2 - 2 * 2) ≤ 3 by omega, show L - 1 ≠ 0 by omega,
                  show ¬ L - 1 ≤ L - 2 - 2 * 1 by omega, show ¬ L - 1 < L - 2 by omega,
                  show L - 1 ≠ L - 2 by omega, ↓reduceIte]
                have : L - 3 - 1 = L - 4 := by omega
                rw [this]
                have : 1 ≤ 2 ^ (L - 4) := Nat.pow_pos (by decide)
                omega
              · have hr_eq : L - 3 - (L - 2 - 2 * d) = 2 * d - 1 := by omega
                have hr_gt3 : ¬ 2 * d - 1 ≤ 3 := by omega
                have hr_odd : ¬ (2 * d - 1) % 2 = 0 := by omega
                simp only [show d ≠ 0 by omega, show d - 1 ≠ 0 by omega,
                  show L - 3 ≠ 0 by omega, show ¬ L - 3 ≤ L - 2 - 2 * d by omega,
                  show L - 3 < L - 2 by omega, hr_eq, hr_gt3, hr_odd,
                  show L - 1 ≠ 0 by omega, show ¬ L - 1 ≤ L - 2 - 2 * (d - 1) by omega,
                  show ¬ L - 1 < L - 2 by omega, show L - 1 ≠ L - 2 by omega, ↓reduceIte]
                have h3 : L - 3 - 1 = L - 4 := by omega
                have h4 : 2 * d - 1 - 3 = 2 * (d - 1) - 2 := by omega
                rw [h3, h4]
                have : 2 ^ (2 * (d - 1) - 2) ≤ 2 ^ (L - 4) := two_pow_le (by omega)
                omega

/-- Step C: iterating `epoch_T_odd` `d` times takes `cBridge L d` to `cStart L`. -/
private theorem jump_stepC :
    ∀ (d L : ℕ), 5 ≤ L → L % 2 = 1 → 2 * d ≤ L - 3 →
      (cfgC ((cBridge L d).map (2 * ·))) [target_tm]⊢* cfgC ((cStart L).map (2 * ·)) := by
  intro d
  induction d with
  | zero =>
    intro L _ _ _
    have : cBridge L 0 = cStart L := by
      apply List.ext_getElem
      · simp [cBridge, cStart]
      · intro i _ _; simp [cBridge, cStart, cBridgeEntry]
    rw [this]
  | succ d ih =>
    intro L hL hodd hd
    have hlen : (cBridge L (d + 1)).length = L := by simp [cBridge]
    have hget : ∀ k, (hk : k < L) → (cBridge L (d + 1))[k]'(by omega) =
        cBridgeEntry L (d + 1) k := fun k hk => by simp only [cBridge, List.getElem_ofFn]
    have hpos : ∀ i, (hi : i < (cBridge L (d + 1)).length) →
        1 ≤ i → i + 1 < (cBridge L (d + 1)).length → 1 ≤ (cBridge L (d + 1))[i] := by
      intro i hi hi1 hilt
      rw [hget i (by omega)]
      unfold cBridgeEntry; dsimp only
      have h1 : 1 ≤ 2 ^ (i - 1) := Nat.pow_pos (by decide)
      simp only [show d + 1 ≠ 0 by omega, show i ≠ 0 by omega, ↓reduceIte]
      by_cases hles : i ≤ L - 2 - 2 * (d + 1)
      · simp only [hles, ↓reduceIte]; exact h1
      · by_cases hilt2 : i < L - 2
        · simp only [hles, hilt2, ↓reduceIte]
          set r := i - (L - 2 - 2 * (d + 1))
          have h2i : 2 ≤ 2 ^ (i - 1) := by simpa using two_pow_le (k := 1) (n := i - 1) (by omega)
          by_cases hr3 : r ≤ 3
          · simp [hr3]; omega
          · have hpow : 4 * 2 ^ (r - 3) ≤ 2 ^ (i - 1) := by
              have : 4 * 2 ^ (r - 3) = 2 ^ (r - 3 + 2) :=
                (two_pow_split (a := r - 3) (b := 2) rfl).symm
              rw [this]; exact two_pow_le (by omega)
            have : 1 ≤ 2 ^ (r - 3) := Nat.pow_pos (by decide)
            simp only [hr3, ↓reduceIte]; split_ifs <;> omega
        · have hieq : i = L - 2 := by omega
          subst hieq
          simp only [show ¬ L - 2 ≤ L - 2 - 2 * (d + 1) by omega, show ¬ L - 2 < L - 2 by omega,
            ↓reduceIte]
          have : 4 ≤ 2 ^ (L - 3) := by simpa using two_pow_le (k := 2) (n := L - 3) (by omega)
          by_cases hd0 : d + 1 = 1
          · simp only [hd0, ↓reduceIte]; omega
          · have hle : 4 * 2 ^ (2 * (d + 1) - 3) ≤ 2 ^ (L - 3) := by
              have : 4 * 2 ^ (2 * (d + 1) - 3) = 2 ^ (2 * (d + 1) - 3 + 2) :=
                (two_pow_split (a := 2 * (d + 1) - 3) (b := 2) rfl).symm
              rw [this]; exact two_pow_le (by omega)
            have : 1 ≤ 2 ^ (2 * (d + 1) - 3) := Nat.pow_pos (by decide)
            simp only [hd0, ↓reduceIte]; omega
    have hcl : (cBridge L (d + 1))[(cBridge L (d + 1)).length - 1]'(by omega) <
        2 ^ ((cBridge L (d + 1)).length - 2) := by
      have hidx : (cBridge L (d + 1))[(cBridge L (d + 1)).length - 1]'(by omega) =
          (cBridge L (d + 1))[L - 1]'(by omega) := by congr 1; omega
      rw [hidx, hget (L - 1) (by omega), hlen]
      unfold cBridgeEntry; dsimp only
      simp only [show d + 1 ≠ 0 by omega, show L - 1 ≠ 0 by omega,
        show ¬ L - 1 ≤ L - 2 - 2 * (d + 1) by omega, show ¬ L - 1 < L - 2 by omega,
        show L - 1 ≠ L - 2 by omega, ↓reduceIte]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hcp : (cBridge L (d + 1))[(cBridge L (d + 1)).length - 2]'(by omega) ≤
        3 * 2 ^ ((cBridge L (d + 1)).length - 3) - 2 := by
      have hidx : (cBridge L (d + 1))[(cBridge L (d + 1)).length - 2]'(by omega) =
          (cBridge L (d + 1))[L - 2]'(by omega) := by congr 1; omega
      rw [hidx, hget (L - 2) (by omega), hlen]
      unfold cBridgeEntry; dsimp only
      simp only [show d + 1 ≠ 0 by omega, show L - 2 ≠ 0 by omega,
        show ¬ L - 2 ≤ L - 2 - 2 * (d + 1) by omega, show ¬ L - 2 < L - 2 by omega, ↓reduceIte]
      have : 4 ≤ 2 ^ (L - 3) := by simpa using two_pow_le (k := 2) (n := L - 3) (by omega)
      have hsub_le : 2 ^ (L - 3) - 2 ^ (2 * (d + 1) - 3) ≤ 2 ^ (L - 3) := Nat.sub_le _ _
      by_cases hd0 : d + 1 = 1 <;> simp only [hd0, ↓reduceIte] <;> omega
    have hge : 2 ^ ((cBridge L (d + 1)).length - 4) ≤
        (cBridge L (d + 1))[(cBridge L (d + 1)).length - 3]'(by omega) +
          ((cBridge L (d + 1))[(cBridge L (d + 1)).length - 1]'(by omega) + 1) / 2 := by
      have hidx3 : (cBridge L (d + 1))[(cBridge L (d + 1)).length - 3]'(by omega) =
          (cBridge L (d + 1))[L - 3]'(by omega) := by congr 1; omega
      have hidx1 : (cBridge L (d + 1))[(cBridge L (d + 1)).length - 1]'(by omega) =
          (cBridge L (d + 1))[L - 1]'(by omega) := by congr 1; omega
      rw [hidx3, hidx1, hget (L - 3) (by omega), hget (L - 1) (by omega), hlen]
      unfold cBridgeEntry; dsimp only
      simp only [show d + 1 ≠ 0 by omega, show L - 3 ≠ 0 by omega, show L - 3 < L - 2 by omega,
        show L - 1 ≠ 0 by omega, show ¬ L - 1 ≤ L - 2 - 2 * (d + 1) by omega,
        show ¬ L - 1 < L - 2 by omega, show L - 1 ≠ L - 2 by omega, ↓reduceIte]
      have hidx : L - 3 - 1 = L - 4 := by omega
      rw [hidx]
      by_cases hd0 : d = 0
      · subst hd0
        simp only [show ¬ L - 3 ≤ L - 2 - 2 * (0 + 1) by omega,
          show L - 3 - (L - 2 - 2 * (0 + 1)) ≤ 3 by omega, ↓reduceIte]
        have : 1 ≤ 2 ^ (L - 4) := Nat.pow_pos (by decide)
        omega
      · by_cases hd1' : d = 1
        · subst hd1'
          simp only [show ¬ L - 3 ≤ L - 2 - 2 * 2 by omega,
            show L - 3 - (L - 2 - 2 * 2) ≤ 3 by omega, ↓reduceIte]
          have : 2 ^ (2 * 2 - 2) = 4 := by decide
          rw [this]; omega
        · have hr_eq : L - 3 - (L - 2 - 2 * (d + 1)) = 2 * d + 1 := by omega
          simp only [show ¬ L - 3 ≤ L - 2 - 2 * (d + 1) by omega, hr_eq,
            show ¬ 2 * d + 1 ≤ 3 by omega, show ¬ (2 * d + 1) % 2 = 0 by omega, ↓reduceIte]
          have h1 : 2 ^ (2 * (d + 1) - 2) = 4 * 2 ^ (2 * d + 1 - 3) :=
            two_pow_split (a := 2 * d + 1 - 3) (b := 2) (by omega)
          have h2 : 2 ^ (2 * d + 1 - 3) ≤ 2 ^ (L - 4) := two_pow_le (by omega)
          omega
    have hstep := epoch_T_odd (cBridge L (d + 1)) (by omega) hpos hcl hcp hge
    rw [T_odd_cBridge L (d + 1) hL hodd (by omega) hd, Nat.add_sub_cancel] at hstep
    exact hstep.to_star.trans (ih L hL hodd (by omega))

/-! ## Layer 5: Global Invariant and `IsNotHalt` -/

/-- Global configuration invariant: `cfg = cfgC (2 · c)` for odd `L ≥ 5` with `c` in the
    monotone post-fixed box `[cStart L, cMax L]`. -/
private def Inv (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ L c, 5 ≤ L ∧ L % 2 = 1 ∧ cfg = cfgC (c.map (2 * ·)) ∧ c.length = L ∧
    (∀ i < L, (cStart L).getD i 0 ≤ c.getD i 0 ∧ c.getD i 0 ≤ (cMax L).getD i 0 ∧
      c.getD i 0 ≤ (T_odd c).getD i 0)

private theorem Inv_cStart (L : ℕ) (hL : 5 ≤ L) (hodd : L % 2 = 1) :
    Inv (cfgC ((cStart L).map (2 * ·))) := by
  refine ⟨L, cStart L, hL, hodd, rfl, by simp [cStart], fun i hi => ?_⟩
  refine ⟨le_refl _, ?_, T_odd_cStart_ge L hL i hi⟩
  rw [List.getD_eq_getElem _ _ (by simp [cStart, hi]),
    List.getD_eq_getElem _ _ (by simp [cMax, hi])]
  simp only [cStart, cMax, List.getElem_ofFn]
  unfold cStartEntry cMaxEntry
  by_cases hi0 : i = 0
  · subst hi0; simp
  · by_cases hi1 : i = 1
    · subst hi1; simp [show 1 < L - 2 by omega]
    · have : 1 ≤ 2 ^ (i - 1) := Nat.pow_pos (by decide)
      have : 1 ≤ 2 ^ (L - 3) := Nat.pow_pos (by decide)
      have : 1 ≤ 2 ^ (L - 2) := Nat.pow_pos (by decide)
      simp only [hi0, hi1, ↓reduceIte]
      split_ifs <;> omega

private theorem Inv_step (cfg : Cfg (Fin 2) (Fin 6)) (h : Inv cfg) :
    ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ Inv cfg' := by
  obtain ⟨L, c, hL, hodd, rfl, hlen, hbox⟩ := h
  have hgetS : ∀ k < L, (cStart L).getD k 0 = cStartEntry L k := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by simp [cStart, hk])]; simp only [cStart, List.getElem_ofFn]
  have hgetM : ∀ k < L, (cMax L).getD k 0 = cMaxEntry L k := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by simp [cMax, hk])]; simp only [cMax, List.getElem_ofFn]
  have hlast_le : c.getD (L - 1) 0 ≤ 2 ^ (L - 2) := by
    have := (hbox (L - 1) (by omega)).2.1
    rw [hgetM (L - 1) (by omega)] at this
    unfold cMaxEntry at this; split_ifs at this <;> omega
  by_cases hlt : c.getD (L - 1) 0 < 2 ^ (L - 2)
  · have hpos : ∀ i, (hi : i < c.length) → 1 ≤ i → i + 1 < c.length → 1 ≤ c[i] := by
      intro i hi hi1 hilt
      have h1 := (hbox i (by omega)).1
      rw [hgetS i (by omega), List.getD_eq_getElem _ _ hi] at h1
      unfold cStartEntry at h1
      have : 1 ≤ 2 ^ (i - 1) := Nat.pow_pos (by decide)
      have : 2 ≤ 2 ^ (L - 3) := by simpa using two_pow_le (k := 1) (n := L - 3) (by omega)
      split_ifs at h1 <;> omega
    have hcl : c[c.length - 1]'(by omega) < 2 ^ (c.length - 2) := by
      have h1 : c[c.length - 1]'(by omega) = c.getD (L - 1) 0 := by
        rw [List.getD_eq_getElem _ _ (by omega)]; congr 1; omega
      rw [h1, hlen]; exact hlt
    have hcp : c[c.length - 2]'(by omega) ≤ 3 * 2 ^ (c.length - 3) - 2 := by
      have h1 : c[c.length - 2]'(by omega) = c.getD (L - 2) 0 := by
        rw [List.getD_eq_getElem _ _ (by omega)]; congr 1; omega
      rw [h1, hlen]
      have := (hbox (L - 2) (by omega)).2.1
      rw [hgetM (L - 2) (by omega)] at this
      unfold cMaxEntry at this; split_ifs at this <;> omega
    have hge : 2 ^ (c.length - 4) ≤ c[c.length - 3]'(by omega) +
        (c[c.length - 1]'(by omega) + 1) / 2 := by
      have h1 : c[c.length - 3]'(by omega) = c.getD (L - 3) 0 := by
        rw [List.getD_eq_getElem _ _ (by omega)]; congr 1; omega
      have hlen4 : 2 ^ (c.length - 4) = 2 ^ (L - 4) := by rw [hlen]
      rw [h1, hlen4]
      have h2 := (hbox (L - 3) (by omega)).1
      rw [hgetS (L - 3) (by omega)] at h2
      unfold cStartEntry at h2
      simp only [show L - 3 ≠ 0 by omega, show L - 3 < L - 2 by omega, ↓reduceIte,
        show L - 3 - 1 = L - 4 by omega] at h2
      omega
    have hstep := epoch_T_odd c (by omega) hpos hcl hcp hge
    refine ⟨cfgC ((T_odd c).map (2 * ·)), hstep, L, T_odd c, hL, hodd, rfl,
      by simp [length_T_odd, hlen], fun i hi => ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · exact le_trans (hbox i hi).1 (hbox i hi).2.2
    · have hm := T_odd_mono hL hlen (by simp [cMax]) (fun j hj => (hbox j hj).2.1) i hi
      rw [T_odd_cMax_eq L hL hodd i hi] at hm
      exact hm
    · exact T_odd_mono hL hlen (by simp [length_T_odd, hlen]) (fun j hj => (hbox j hj).2.2) i hi
  · have heq_last : c.getD (L - 1) 0 = 2 ^ (L - 2) := by omega
    have hc_max : c = cMax L :=
      cMax_unique hL hodd hlen (fun i hi => (hbox i hi).2.1) (fun i hi => (hbox i hi).2.2) heq_last
    rw [hc_max]
    have hA := jump_stepA L hL hodd
    have hB := jump_stepB L hL hodd
    have hC := jump_stepC ((L + 1) / 2 - 1) (L + 2) (by omega) (by omega) (by omega)
    exact ⟨cfgC ((cStart (L + 2)).map (2 * ·)), (hA.trans hB).trans_star hC,
      Inv_cStart (L + 2) (by omega) (by omega)⟩

private theorem is_does_not_halt : IsNotHalt target_tm := by
  have hstart : ([0, 2, 4, 6, 0] : List ℕ) = (cStart 5).map (2 * ·) := by decide
  refine IsNotHalt.of_reachesPlus_invariant (P := Inv) (c₀ := cfgC ((cStart 5).map (2 * ·)))
    (by rw [← hstart]; exact init_reaches_start5) (Inv_cStart 5 (le_refl _) rfl) Inv_step

public section

/-- The BB(6) Dekaheptoid `1RB1LC_1RC---_0LD1RE_0LA1LD_0RC1RF_0LF0RB` does not halt from the
    blank tape. -/
theorem is_not_halt : IsNotHalt target := by
  rw [target_eq_target_tm]
  exact is_does_not_halt

end

end BusyBeaver.M_1RB1LC_1RCHHH_0LD1RE_0LA1LD_0RC1RF_0LF0RB
