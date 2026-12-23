/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Riemann78Definition

/-!
# 77-State Riemann Hypothesis Machine Aliases (`Cryptids.Riemann77Definition`)

Defines the 77-state Riemann Hypothesis candidate machine (`riemann77`) relative to the
78-state reference machine (`riemann78`).
-/

@[expose] public section

namespace ConjectureMachines.Riemann77

open ConjectureMachines

/-- 78-state Riemann Hypothesis reference machine. -/
abbrev reference : BundledMachine 2 := Machines.riemann78.bundle

/-- The 77-state machine loaded from `artifacts/riemann_77/machine.txt`. -/
abbrev machine : Machine 77 2 := Machines.riemann77

/-- Bundled 77-state Riemann Hypothesis candidate machine. -/
abbrev candidate : BundledMachine 2 := Machines.riemann77.bundle

end ConjectureMachines.Riemann77
