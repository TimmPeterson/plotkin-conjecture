import Plotkin
import Lean.Util.CollectAxioms

/-! Audit all project declarations and their transitive proof dependencies. -/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut checked := 0
  let mut state : Lean.CollectAxioms.State := {}
  for (name, _) in env.constants.toList do
    if (`Plotkin).isPrefixOf name || (`_private.Plotkin).isPrefixOf name then
      let (_, next) := ((Lean.CollectAxioms.collect name).run env).run state
      state := next
      for axiomName in state.axioms do
        unless allowed.contains axiomName do
          throwError "{name} depends on the forbidden axiom {axiomName}"
      checked := checked + 1
  if checked == 0 then
    throwError "No Plotkin declarations were checked"
  logInfo m!"Checked {checked} Plotkin declarations; only standard Lean axioms occur."

#print axioms Plotkin.dimensionOmega_eq_lowerCentralOmega
#print axioms Plotkin.dimensionSubgroup_le_lowerCentralSeries_explicit
#print axioms Plotkin.plotkinBound_le_quadratic
#print axioms Plotkin.dimensionSubgroup_le_lowerCentralSeries_quadratic
#print axioms Plotkin.plotkinBound_pow_two_add_one
#print axioms Plotkin.dimensionSubgroup_two_eq_lowerCentralSeries
