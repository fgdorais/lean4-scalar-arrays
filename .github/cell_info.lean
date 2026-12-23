/-
Print the public declarations of the given modules, one per line, sorted.
Each line is the declaration name; for a theorem it is followed by a tab and a
hash of its statement (type and universe parameters).
A theorem may be kept as an axiom in the public part of an `.olean`; it is
hashed in the same way.

Lean accepts the same theorem in two imported modules when both have the same
statement (lemmas such as `congr_simp` or `eq_1` are generated on demand in
whatever module first needs them), so the hash lets batteries-cell-monitor apply
the same rule as Lean's import check instead of a list of known suffixes.

Each module's `.olean` is read on its own, without importing it, so modules
that are never meant to be imported together (such as tests) can't conflict.

Run with `lake env lean --run .github/cell_info.lean <module>...`.
-/
import Lean
open Lean

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mut lines := #[]
  for mod in args do
    let (data, _) ← readModuleData (← findOLean mod.toName)
    for c in data.constants do
      let n := c.name
      if isPrivateName n || n.components.any (·.isInternalDetail) then continue
      lines := lines.push <| match c with
        -- the public part of an `.olean` may keep a theorem as an axiom
        | .thmInfo _ | .axiomInfo { isUnsafe := false, .. } =>
          s!"{n}\t{hash (c.type, c.levelParams)}"
        | _ => n.toString
  for l in lines.qsort (· < ·) do
    IO.println l
  return 0
