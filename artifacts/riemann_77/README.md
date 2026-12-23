# 77-state Riemann Hypothesis machine

This binary Turing machine has **77 states**, 153 defined transitions, and one
halting transition (`67/ZERO`). It starts in state 0 on the all-blank tape. Lean proves
unconditionally that it halts if and only if Mathlib's `RiemannHypothesis` is false,
one state fewer than [`riemann_78`](../riemann_78/README.md) (`77 < 78`).

## What changed from `riemann_78`

The bootloader state of `riemann_78` is removed. The 91-site Shunia program
(`shuniaDAG`), the register permutation, the 26-state `LeftShiftArithHW` backend and
the 51 control states are reused, and so is the program proof
(`Cryptids/Riemann80/Program.lean`, extended by one bridge lemma).

- **Renumbering (old `riemann_78` numbering):** old state `28` becomes the start state
  `0`; old states `1..27` keep their index; old states `29..77` shift down by one. The
  old bootloader (state `0`) is dropped.
- **One row change:** old state `24` on `0`: `1L11` → `0R35`. All 91
  `checkTreeSite` checks and `checkArithHW` still pass.
- **Canonical frame at step `3,649`**: `LeftShiftArithHW` root configuration with
  `W = 15`, `n_pad = 0`, `pc = 5`, logical registers `[m, j, x, f, v] = [2, 5, 0, 2, 2]`,
  an 8-cell `extra` file `[2, 2, 8, 2, 3, 2, 3, 1]` and a non-blank tail `ρ`.
- **Dirty-stage bridge to `M = 9`**: the frame is in the middle of a stage (the product
  register holds a dirty value). `Riemann80.Program.rmEval_dirty_to_stage9` follows it
  at the phase level (three product folds `2 → 21 → 175 → 1407`, two divide/fold
  iterations to `m = 11404799`, `j = 9`, the digit count, width loop and compare) to
  `stageState 9`. `rmHalts_stage_iff 9` covers every `n ≥ 11`; `Riemann77.lean` excludes
  `n = 7..10` (`Δ_n = 0` for each, via exact offset-digit counts).

The frame was found by a C depth-first search over boots from every shared state with
up to five of the 128 individually safe row edits (200,000-step cap). This was the only
canonical frame found.

## Review entry points

- [`Machines.lean`](../../Cryptids/Machines.lean): transition table loaded from `machine.txt`.
- [`Riemann77Definition.lean`](../../Cryptids/Riemann77Definition.lean): machine aliases
  (`reference := riemann78.bundle`, `candidate := riemann77.bundle`).
- [`Riemann77/VM.lean`](../../Cryptids/Riemann77/VM.lean): kernel-checked
  `checkArithHW`, 91-site `checkTreeSite`, the 3,649-step `FastBoot`, and the
  constructive TM-to-RM equivalence (`Halts candidate ↔ RMHalts logicalProg stage9`).
- [`Riemann80/Program.lean`](../../Cryptids/Riemann80/Program.lean), section 5:
  `rmEval_dirty_to_stage9`.
- [`Riemann77.lean`](../../Cryptids/Riemann77.lean): the `n = 7..10` cases,
  `halts_candidate_iff_counterexample`, `candidate_equivalent`, and
  `candidate_fewer_states` relative to `Riemann78`.
- [`Semantics/Riemann77.lean`](../../Cryptids/Semantics/Riemann77.lean):
  `halts_candidate_iff_not_riemannHypothesis`.

## Verification

```sh
lake build
lake comparator --config comparator/riemann_77_reduction.json
lake comparator --config comparator/riemann_77.json
python3 verify.py
```
