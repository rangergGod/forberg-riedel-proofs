import Forberg
import Lean.Util.CollectAxioms

#check Forberg.forberg_any_denominator
#check Forberg.forberg_signed_periodic
#check Forberg.forberg_recurrence
#check Forberg.approximation_degree
#check Forberg.forberg_recurrence_order
#print axioms Forberg.forberg_any_denominator
#print axioms Forberg.forberg_signed_periodic
#print axioms Forberg.forberg_recurrence
#print axioms Forberg.approximation_degree
#print axioms Forberg.forberg_recurrence_order
#print axioms Forberg.five_exact_floor
#print axioms Forberg.five_limit
#print axioms Forberg.five_least_period
#print axioms Forberg.fifth_root_three_limits
#print axioms Forberg.three_first_error

/- Check the union of the transitive axiom dependencies of the whole public
namespace. The command fails if any dependency is outside the allowlist. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for (name, _) in env.constants.toList do
    if (Name.mkSimple "Forberg").isPrefixOf name then
      roots := roots.push name
  if roots.isEmpty then throwError "No Forberg declarations were imported"
  let (_, state) := (roots.forM CollectAxioms.collect |>.run env).run {}
  let allowed := #[Name.mkSimple "propext", (Name.mkSimple "Classical").str "choice",
    (Name.mkSimple "Quot").str "sound"]
  for ax in state.axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom dependency: {ax}"
  logInfo m!"Checked {roots.size} declarations in Forberg. Axiom dependencies: {state.axioms}."
