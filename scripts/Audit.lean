module

import all Kourovka2052.Abelian
import all Kourovka2052.Action
import all Kourovka2052.Bounds
import all Kourovka2052.Case263169
import all Kourovka2052.Check
import all Kourovka2052.Checks
import all Kourovka2052.ClassNumber
import all Kourovka2052.Collision
import all Kourovka2052.Congruence
import all Kourovka2052.Controls
import all Kourovka2052.Cosets
import all Kourovka2052.Cube
import all Kourovka2052.Deficit
import all Kourovka2052.Disproof
import all Kourovka2052.Exclusions
import all Kourovka2052.Free
import all Kourovka2052.Fusion
import all Kourovka2052.Hall
import all Kourovka2052.Image
import all Kourovka2052.Keep
import all Kourovka2052.KernelUpper
import all Kourovka2052.Last
import all Kourovka2052.Levels
import all Kourovka2052.Lines
import all Kourovka2052.Nine
import all Kourovka2052.Out
import all Kourovka2052.Overlap
import all Kourovka2052.Parity
import all Kourovka2052.Peel
import all Kourovka2052.Pins
import all Kourovka2052.Power
import all Kourovka2052.Prime
import all Kourovka2052.Program
import all Kourovka2052.Quadratic
import all Kourovka2052.RowData
import all Kourovka2052.Rows
import all Kourovka2052.SCheck
import all Kourovka2052.Sections
import all Kourovka2052.Semis
import all Kourovka2052.Sharp
import all Kourovka2052.Simple
import all Kourovka2052.SimpleData
import all Kourovka2052.Solvable
import all Kourovka2052.Square
import all Kourovka2052.Top
import all Kourovka2052.TopData
import all Kourovka2052.Two
import all Kourovka2052.TwoPrime
import all Kourovka2052.Window
import all Kourovka2052
import all Solution
meta import Lean

/-! Audit the compared statements and every declaration in their project modules. -/

#print axioms Kourovka2052.not_kourovka_20_52
#print axioms Kourovka2052.below_16384
#print axioms Kourovka2052.first_missing

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let isProjectModule (m : Name) : Bool := (`Kourovka2052).isPrefixOf m || m == `Solution
  for m in env.header.moduleNames do
    if isProjectModule m && !env.header.imports.any (fun i => i.module == m && i.importAll) then
      throwError "scripts/Audit.lean must `import all {m}`"
  let mut audited : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless isProjectModule m do continue
    for c in data.constNames do
      let used ← collectAxioms c
      let extra := used.filter fun ax => !permitted.contains ax
      unless extra.isEmpty do
        throwError "{c} (module {m}) depends on {extra} outside {permitted}"
      audited := audited + 1
  if audited == 0 then
    throwError "no project declarations were found to audit"
  logInfo m!"Checked {audited} declarations against {permitted}"
