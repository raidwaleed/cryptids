/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Firoozbakht58
public import Cryptids.Propositions
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Semantics of `firoozbakht_58`

This file connects the choice-free prime enumeration `nthPrime` of `Cryptids/Propositions.lean` to
Mathlib's `Nat.nth Nat.Prime` (`nthPrime_eq_nat_nth`), and proves:

- `halts_firoozbakht58_iff_exists_counterexample`:
  `Halts firoozbakht58 ↔`
  `∃ n, (Nat.nth Nat.Prime n) ^ (n + 2) ≤ (Nat.nth Nat.Prime (n + 1)) ^ (n + 1)`
- `halts_firoozbakht58_iff_not_firoozbakht`:
  `Halts firoozbakht58 ↔ ¬ FiroozbakhtConjecture`
-/

@[expose] public section

namespace ConjectureMachines.Firoozbakht58

theorem nthPrime_strictMono : StrictMono nthPrime :=
  strictMono_nat_of_lt_succ fun n => nextPrime_gt (nthPrime n)

private theorem exists_nthPrime_bracket (m : ℕ) (hm : 2 ≤ m) :
    ∃ n, nthPrime n ≤ m ∧ m < nthPrime (n + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hm with heq | hlt
    · have : m = 1 := by omega
      subst this
      exact ⟨0, Nat.le_refl 2, nextPrime_gt 2⟩
    · obtain ⟨n, h1, h2⟩ := ih (by omega)
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h2) with hlt' | heq'
      · exact ⟨n, by omega, hlt'⟩
      · refine ⟨n + 1, by omega, ?_⟩
        have h' : m + 1 = nthPrime (n + 1) := heq'
        rw [h']
        exact nextPrime_gt (nthPrime (n + 1))

theorem exists_nthPrime_eq_of_prime {p : ℕ} (hp : p.Prime) : ∃ n, nthPrime n = p := by
  obtain ⟨n, h1, h2⟩ := exists_nthPrime_bracket p hp.two_le
  rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
  · exact ⟨n, rfl⟩
  · exact absurd hp (nextPrime_minimal (nthPrime n) p hlt h2)

theorem nthPrime_eq_nat_nth : ∀ n : ℕ, nthPrime n = Nat.nth Nat.Prime n := by
  have hmono_f : StrictMono nthPrime := nthPrime_strictMono
  have hmono_g : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hle1 : Nat.nth Nat.Prime n ≤ nthPrime n := by
      have hp : (nthPrime n).Prime := nthPrime_prime n
      set m := Nat.count Nat.Prime (nthPrime n)
      have hgm : Nat.nth Nat.Prime m = nthPrime n := Nat.nth_count hp
      have hnm : n ≤ m := by
        by_contra hlt
        have hlt' : m < n := Nat.lt_of_not_le hlt
        have heq : nthPrime m = nthPrime n := by rw [ih m hlt', hgm]
        exact absurd heq (ne_of_lt (hmono_f hlt'))
      rw [← hgm]
      exact hmono_g.monotone hnm
    have hle2 : nthPrime n ≤ Nat.nth Nat.Prime n := by
      have hp : (Nat.nth Nat.Prime n).Prime :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
      obtain ⟨m, hfm⟩ := exists_nthPrime_eq_of_prime hp
      have hnm : n ≤ m := by
        by_contra hlt
        have hlt' : m < n := Nat.lt_of_not_le hlt
        have heq : Nat.nth Nat.Prime m = Nat.nth Nat.Prime n := by rw [← ih m hlt', hfm]
        exact absurd heq (ne_of_lt (hmono_g hlt'))
      rw [← hfm]
      exact hmono_f.monotone hnm
    exact le_antisymm hle2 hle1

/-- `firoozbakht_58` halts on the blank tape if and only if there exists a counterexample to
Firoozbakht's conjecture expressed with `Nat.nth Nat.Prime`. -/
theorem halts_firoozbakht58_iff_exists_counterexample :
    ConjectureMachines.Halts firoozbakht58 ↔
      ∃ n : ℕ, (Nat.nth Nat.Prime n) ^ (n + 2) ≤ (Nat.nth Nat.Prime (n + 1)) ^ (n + 1) := by
  rw [halts_firoozbakht58_iff]
  simp only [nthPrime_eq_nat_nth]

/-- `firoozbakht_58` halts on the blank tape if and only if Firoozbakht's conjecture is false. -/
theorem halts_firoozbakht58_iff_not_firoozbakht :
    ConjectureMachines.Halts firoozbakht58 ↔ ¬ FiroozbakhtConjecture := by
  rw [halts_firoozbakht58_iff_exists_counterexample]
  unfold FiroozbakhtConjecture
  constructor
  · rintro ⟨n, hn⟩ hF
    exact Nat.not_lt_of_ge hn (hF n)
  · intro h
    by_contra hne
    exact h fun n => by
      by_contra hlt
      exact hne ⟨n, Nat.le_of_not_lt hlt⟩

end ConjectureMachines.Firoozbakht58
