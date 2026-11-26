-- Run from the lean folder:  lake env lean demo/AxiomSweep.lean
-- Counts every theorem in the Rediscovery library and reports any that rests on more than Lean's three
-- standard axioms (a `sorry` would show up here as `sorryAx`).
import Rediscovery
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name info =>
    match info with
    | .thmInfo _ => if (`Rediscovery).isPrefixOf name && !name.isInternal then acc.push name else acc
    | _ => acc
  let mut bad : Array Name := #[]
  for name in names do
    let axs ← Lean.collectAxioms name
    if axs.any (fun a => !std.contains a) then bad := bad.push name
  logInfo m!"theorems in Rediscovery: {names.size}; resting on non-standard axioms: {bad.size} {bad}"
