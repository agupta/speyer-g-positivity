import Speyer
import Lean.Util.CollectAxioms

open Lean

#print axioms Speyer.TheoremA
#print axioms Speyer.TheoremB
#print axioms Speyer.TheoremC
#print axioms Speyer.total_faces
#print axioms Speyer.connected_minor_chain
#print axioms Speyer.local_positivity

-- Small hypersimplices and out-of-range coefficients.
#guard Speyer.B 2 4 0 == 0
#guard Speyer.B 2 4 1 == 2
#guard Speyer.B 2 4 2 == 1
#guard Speyer.B 3 6 2 == 6
#guard Speyer.B 3 6 3 == 1
#guard Speyer.B 4 6 3 == 0

/- Walk the same kernel dependencies as #print axioms, sharing the visited
set between declarations. Module ownership also catches private helpers. -/
run_cmd do
  let env ← getEnv
  for path in ← System.FilePath.walkDir "Speyer" do
    if path.extension == some "lean" then
      let mod := (path.withExtension "").components.foldl Name.str Name.anonymous
      unless env.header.moduleNames.contains mod do throwError "Missing import {mod}"
  let mut roots := #[]
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Speyer).isPrefixOf mod then
      for ci in data.constants do
        if ci.isAxiom then throwError "Local postulate {ci.name}"
        if let .thmInfo _ := ci then count := count + 1
        roots := roots.push ci.name
  if count == 0 then throwError "No theorems to check"
  let (_, report) := ((roots.forM CollectAxioms.collect).run env).run {}
  for a in report.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "Unapproved dependency {a}"
  logInfo m!"Checked {count} theorems among {roots.size} declarations. Dependencies {report.axioms}"
