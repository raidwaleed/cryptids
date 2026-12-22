/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Riemann77
public import Cryptids.Semantics.Riemann78

/-!
# Unconditional Riemann Hypothesis Semantics for `riemann_77` (`Cryptids.Semantics.Riemann77`)
-/

@[expose] public section

namespace ConjectureMachines.Riemann77.Semantics

/-- Unconditional blank-tape correctness for Mathlib's Riemann Hypothesis. -/
theorem halts_candidate_iff_not_riemannHypothesis :
    Halts ConjectureMachines.Riemann77.candidate ↔ ¬ RiemannHypothesis :=
  ConjectureMachines.Riemann77.candidate_equivalent.trans
    ConjectureMachines.Riemann78.Semantics.halts_candidate_iff_not_riemannHypothesis

end ConjectureMachines.Riemann77.Semantics
