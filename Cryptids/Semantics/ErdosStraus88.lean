/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.ErdosStraus88
public import Cryptids.Propositions

/-!
# Semantics of `erdos_straus_88`

`halts_iff_exists_counterexample` of `Cryptids/ErdosStraus88.lean` yields the constructive
equivalence `halts_erdosStraus88_iff_exists_counterexample` (`["propext", "Quot.sound"]`, zero
`Classical.choice`) using `HasErdosStraus` of `Cryptids/Propositions.lean`. With Markov's
Principle (`Classical.choice`), `halts_erdosStraus88_iff_not_erdosStraus` gives
`Halts erdosStraus88 ↔ ¬ ErdosStrausConjecture`.
-/

@[expose] public section

namespace ConjectureMachines.ErdosStraus88

/-- The 88-state machine halts on the all-blank tape if and only if there exists an integer `n ≥ 2`
violating the Erdős–Straus Conjecture (`¬ HasErdosStraus n`). Free of `Classical.choice`. -/
theorem halts_erdosStraus88_iff_exists_counterexample :
    ConjectureMachines.Halts erdosStraus88 ↔ ∃ n : ℕ, 2 ≤ n ∧ ¬ HasErdosStraus n :=
  halts_iff_exists_counterexample

/-- The 88-state machine halts on the all-blank tape if and only if the Erdős–Straus Conjecture
is false. -/
theorem halts_erdosStraus88_iff_not_erdosStraus :
    ConjectureMachines.Halts erdosStraus88 ↔ ¬ ErdosStrausConjecture :=
  halts_iff_not_erdosStraus

end ConjectureMachines.ErdosStraus88
