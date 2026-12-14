import Lean.Util.CollectAxioms
import ModTree.Main

/-! A single audit from the Gaussian and phase arguments through the
counterexample family and all syntactic modular Frege refutations. -/

#check ModTree.for_every_prime
#check ModTree.exponential
#check ModTree.superpoly
#print ModTree.AtPrime
#print ModTree.Refutes
#print ModTree.Step
#print axioms ModTree.for_every_prime
#print axioms ModTree.Refutes.compile
#check GUEWindow.for_every_prime
#check GUEWindow.modular
#check GUEWindow.exponential
#check GUEWindow.superpoly
#print ModFrege.Bound
#print ModFrege.Refutation
#print ModFrege.Proved
#print ModFrege.Net
#print ModFrege.Ports.formula
#print GUEWindow.large

#print axioms GUEWindow.for_every_prime
#print axioms GUEWindow.exponential
#print axioms GUEWindow.superpoly
#print axioms GUEWindow.invariant_law
#print axioms GUEWindow.good_spectrum
#print axioms GUEModel.law
#print axioms GUEBarrier.h_zero
#print axioms GUEBarrier.j_zero
#print axioms Rademacher.bounds
#print axioms PhaseCheck.Stable.package
#print axioms RankApprox.common
#print axioms ModFrege.exponential
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules := #[`RankApprox, `PhaseCheck, `SpectrumCheck, `ModFrege, `Rademacher,
    `GUEModel, `GUEBarrier, `GUEStein, `GUEWindow, `ModTree]
  let mut counts := Array.replicate modules.size 0
  let env ← getEnv
  for (name,ci) in env.constants do
    let publicName := (privateToUserName? name).getD name
    if let some i := modules.findIdx? (fun nm => nm.isPrefixOf publicName) then
      if let .axiomInfo _ := ci then throwError "Local axiom {name}"
      if ci.isTheorem then
        counts := counts.modify i (· + 1)
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} used in {name}"
  for target in modules, qty in counts do
    if qty = 0 then throwError "Missing theorem group {target}"
    logInfo m!"{target}: {qty}"
  let total : Nat := counts.foldl (· + ·) 0
  logInfo m!"Axiom check passed for {total} project theorems (including private and generated lemmas)."
