/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.LehmerTotient48
public import Cryptids.Propositions

/-!
# Semantics of `lehmer_totient_48`

`halts_iff_exists_totientRec` of `Cryptids/LehmerTotient48.lean` yields the constructive
equivalence `halts_lehmerTotient48_iff_exists_totientRec` (`["propext", "Quot.sound"]`, zero
`Classical.choice`) using `totientRec` of `Cryptids/Propositions.lean`. With Mathlib's
`Nat.totient`, the same equivalence is `halts_lehmerTotient48_iff_exists_counterexample`, and
`halts_lehmerTotient48_iff_not_lehmerTotient` is
`Halts lehmerTotient48 ↔ ¬ LehmerTotientConjecture`.
-/

@[expose] public section

namespace ConjectureMachines.LehmerTotient48

/-- The 48-state machine halts on the all-blank tape if and only if some integer `n > 1` satisfies
`totientRec n < n - 1` and `totientRec n ∣ n - 1`. Free of `Classical.choice`. -/
theorem halts_lehmerTotient48_iff_exists_totientRec :
    ConjectureMachines.Halts lehmerTotient48 ↔
      ∃ n : ℕ, 1 < n ∧ totientRec n < n - 1 ∧ totientRec n ∣ n - 1 :=
  halts_iff_exists_totientRec

/-- The 48-state machine halts on the all-blank tape if and only if there exists a composite
integer `n > 1` with `Nat.totient n ∣ n - 1`. -/
theorem halts_lehmerTotient48_iff_exists_counterexample :
    ConjectureMachines.Halts lehmerTotient48 ↔
      ∃ n : ℕ, 1 < n ∧ ¬ n.Prime ∧ Nat.totient n ∣ n - 1 :=
  halts_iff_exists_counterexample

/-- The 48-state machine halts on the all-blank tape if and only if Lehmer's totient conjecture is
false. -/
theorem halts_lehmerTotient48_iff_not_lehmerTotient :
    ConjectureMachines.Halts lehmerTotient48 ↔ ¬ LehmerTotientConjecture := by
  rw [halts_lehmerTotient48_iff_exists_counterexample]
  unfold LehmerTotientConjecture
  constructor
  · rintro ⟨n, hn, hnp, hdvd⟩ hconj
    exact hnp (hconj n hn hdvd)
  · intro hnot
    by_contra hne
    exact hnot fun n hn hdvd => by
      by_contra hnp
      exact hne ⟨n, hn, hnp, hdvd⟩

end ConjectureMachines.LehmerTotient48
