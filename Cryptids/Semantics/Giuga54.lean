/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Giuga54
public import Cryptids.Propositions

/-!
# Semantics of `giuga_54`

`halts_iff_exists_witness` of `Cryptids/Giuga54.lean` yields the constructive equivalence
`halts_giuga54_iff` (`["propext", "Quot.sound"]`, zero `Classical.choice`) using `IsGiugaWitness`
of `Cryptids/Propositions.lean`. Via Giuga's 1950 prime-divisor criterion (`giuga_1950_iff`), the
same equivalence is `halts_giuga54_iff_exists_counterexample`, and `halts_giuga54_iff_not_giuga` is
`Halts giuga54 ↔ ¬ GiugaConjecture`.
-/

@[expose] public section

namespace ConjectureMachines.Giuga54

/-- The 54-state machine halts on the all-blank tape if and only if some integer `n ≥ 2` satisfies
Giuga's 1950 prime-divisor criterion (`IsGiugaWitness n`). Free of `Classical.choice`. -/
theorem halts_giuga54_iff :
    ConjectureMachines.Halts giuga54 ↔ ∃ n : ℕ, IsGiugaWitness n :=
  halts_iff_exists_witness

/-- The 54-state machine halts on the all-blank tape if and only if there exists a composite
integer `n > 1` dividing `1 + ∑_{k=1}^{n-1} k^(n-1)`. -/
theorem halts_giuga54_iff_exists_counterexample :
    ConjectureMachines.Halts giuga54 ↔
      ∃ n : ℕ, 1 < n ∧ ¬ n.Prime ∧
        n ∣ (1 + ∑ k ∈ @Finset.Ioo ℕ Nat.instPreorder Nat.instLocallyFiniteOrder 0 n,
          k ^ (n - 1)) :=
  halts_iff_exists_counterexample

/-- The 54-state machine halts on the all-blank tape if and only if Giuga's conjecture (1950) is
false. -/
theorem halts_giuga54_iff_not_giuga :
    ConjectureMachines.Halts giuga54 ↔ ¬ GiugaConjecture := by
  rw [halts_giuga54_iff_exists_counterexample]
  unfold GiugaConjecture
  constructor
  · rintro ⟨n, hn, hnp, hdvd⟩ hconj
    exact hnp (hconj n hn hdvd)
  · intro hnot
    by_contra hne
    exact hnot fun n hn hdvd => by
      by_contra hnp
      exact hne ⟨n, hn, hnp, hdvd⟩

end ConjectureMachines.Giuga54
