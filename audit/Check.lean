import Lean.Replay
import Lean.Environment

/-!
Replay the project's proof declarations in one kernel environment populated
only by the external imports. This avoids opening one Mathlib environment
per file. Run through scripts/verify.py after compiling the library.
-/
open Lean

/- Traverse the actual dependency graph in the replayed environment.
The visited set is shared between roots. -/
partial def verifyAxioms (env : Kernel.Environment) (nm : Name)
    (seen : IO.Ref NameSet) (used : IO.Ref NameSet) : IO Unit := do
  if (← seen.get).contains nm then return
  seen.modify (·.insert nm)
  let some ci := env.find? nm | throw <| IO.userError s!"Unresolved dependency {nm}"
  if ci.isUnsafe || ci.isPartial then
    throw <| IO.userError s!"Unexpected unsafe or partial dependency {nm}"
  if ci matches .axiomInfo _ then
    unless [`propext, `Classical.choice, `Quot.sound].contains nm do
      throw <| IO.userError s!"Unapproved axiom {nm}"
    used.modify (·.insert nm)
  for dep in ci.getUsedConstantsAsSet do
    verifyAxioms env dep seen used

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mode :: modules := args
    | throw <| IO.userError "Specify upper, lower or both and the modules to check"
  let names := modules.map String.toName
  let roots ← match mode with
    | "upper" => pure [`DPaper]
    | "lower" => pure [`LResults]
    | "both" => pure [`VanDerWaerden, `DPaper, `LResults]
    | _ => throw <| IO.userError s!"Unknown mode {mode}"
  for root in roots do
    unless names.contains root do throw <| IO.userError s!"Missing required module {root}"
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut external : Array Import := #[]
  let mut skipped := 0
  for n in names do
    let f ← findOLean n
    if (← (OLeanLevel.server.adjustFileName f).pathExists) ||
        (← (OLeanLevel.private.adjustFileName f).pathExists) then
      throw <| IO.userError s!"Expected a single ordinary module object for {n}"
    let parts ← readModuleDataParts #[f]
    let some (m, _) := parts[0]? | throw <| IO.userError s!"Cannot read {f}"
    for i in m.imports do
      if !names.contains i.module && !external.any (·.module == i.module) then
        unless i.module.getRoot == `Mathlib || i.module.getRoot == `Init do
          throw <| IO.userError s!"Unexpected base module {i.module}"
        external := external.push {module := i.module}
    for nm in m.constNames, ci in m.constants do
      if ci.isUnsafe || ci.isPartial then
        unless !ci.isUnsafe && ci.isPartial && nm.toString.endsWith "._unsafe_rec" do
          throw <| IO.userError s!"Unexpected auxiliary {nm} in {n}"
        IO.println s!"Skipped auxiliary {n}: {nm} (unsafe={ci.isUnsafe}, partial={ci.isPartial})"
        skipped := skipped + 1
        continue
      if ci matches .axiomInfo _ then throw <| IO.userError s!"Unexpected project axiom: {nm}"
      for e in ci.type :: (ci.value? true).toList do
        if (e.find? (·.isConstOf `sorryAx)).isSome then
          throw <| IO.userError s!"Unproved declaration: {nm}"
      -- Separate imports can generate the same equation or congruence
      -- theorem on demand. Refuse to overwrite a differing declaration.
      if let some older := constants[nm]? then
        unless (older matches .thmInfo _) && (ci matches .thmInfo _) &&
            older.levelParams == ci.levelParams && older.type == ci.type &&
            older.value? true == ci.value? true do
          throw <| IO.userError s!"Conflicting declarations of {nm} in {n}"
        continue
      constants := constants.insert nm ci
  IO.println s!"Replaying {constants.size} safe declarations from {names.length} modules"
  let env ← importModules external {} 0
  for (nm, ci) in constants do
    if let some old := env.toKernelEnv.find? nm then
      unless (old matches .thmInfo _) && (ci matches .thmInfo _) &&
          old.levelParams == ci.levelParams && old.type == ci.type &&
          old.value? true == ci.value? true do
        throw <| IO.userError s!"Conflict with imported declaration {nm}"
      IO.println s!"Identical imported theorem: {nm}"
  let checked ← env.toKernelEnv.replay constants
  let upper := [`Scales.Double.Grid.predict,
    `Scales.Double.Grid.completion_table,
    `Scales.Double.Table.replace_row,
    `Scales.Double.Guard.extract,
    `Scales.Double.Records.prepare,
    `Scales.Double.Transport.propagate,
    `Scales.Double.Transfer.terminal_round,
    `Scales.Double.Transfer.reduce_round,
    `Scales.Double.Schedule.Frame.make_stage,
    `Scales.Double.Schedule.Parameters.Packet.stages,
    `Scales.Double.Schedule.Parameters.Packet.bounds,
    `Scales.Double.Initial.spectral,
    `Scales.Double.Initial.spectral_zero_cost,
    `Scales.Double.spectral,
    `Scales.Double.Order.pad_score,
    `Scales.Double.Order.Capped.sub,
    `Scales.Double.Order.score_tiny,
    `Scales.Double.Order.approximate,
    `Scales.Double.Density.interval_increment,
    `Scales.Double.Density.log_budget,
    `Scales.Double.Density.step,
    `Scales.Double.Density.upper,
    `Scales.Double.upper,
    `Scales.Double.density,
    `Scales.Double.least,
    `Scales.Double.interval,
    `Scales.Double.van_der_waerden,
    `Scales.Double.double_exponential,
    `Scales.Double.forcing_length,
    `Scales.Double.density_real,
    `Scales.Double.avoiding_card,
    `Scales.Double.arithmetic_progressions,
    `Scales.Double.VectorGrid.punctured,
     `Scales.Double.VectorGrid.table,
     `Scales.Double.Approx.common,
     `Scales.Double.General.dual,
     `Scales.Double.common_approximation,
     `Scales.Double.uniformity_tests]
  let lower := [`Scales.Convolution.Hankel.support,
    `Scales.Convolution.Hankel.detect,
    `Scales.Convolution.lift_coordinate,
    `Scales.Convolution.multiplicity,
    `Scales.Convolution.radix_ordinary,
    `Scales.Convolution.radix_floor,
    `Scales.Convolution.Carry.child_rep,
    `Scales.Convolution.Carry.code_path,
    `Scales.Convolution.Carry.all_coded,
    `Scales.Convolution.Num.log_cost,
    `Scales.Convolution.Num.growth,
    `Scales.Convolution.Num.binary_growth,
    `Scales.Convolution.Num.near_budget,
    `Scales.Convolution.Num.all_radix_coded,
    `Scales.Convolution.Num.prime_colours,
    `Scales.Convolution.Num.all_colours,
    `Scales.Convolution.Num.lower_bound,
    `Scales.Convolution.weighted_count,
    `Scales.Convolution.signed_coded,
    `Scales.Convolution.Num.binary_cycle,
    `Scales.Convolution.Num.balanced_primes,
    `Scales.Convolution.Num.step_mult,
    `Scales.Convolution.Num.staircase_coded,
    `Scales.Convolution.signed_hierarchy,
    `Scales.Convolution.signed_compact,
    `Scales.Convolution.Trial.count_nearby,
    `Scales.Convolution.signed_bands,
    `Scales.Convolution.Num.uniform_discrepancy,
    `Scales.Convolution.Num.signed_grids,
    `Scales.Convolution.Num.one_signing,
    `Scales.Convolution.Num.InfiniteGood.inverse,
    `Scales.Convolution.Num.InfiniteGood.both,
    `Scales.Convolution.Num.InfiniteGood.both_fixed,
    `Scales.Convolution.colours,
    `Scales.Convolution.discrepancy_primes,
    `Scales.Convolution.integers]
  let joint := [`VanDerWaerden.same_forcing, `VanDerWaerden.bounds,
    `VanDerWaerden.least_interval, `VanDerWaerden.largest_avoiding,
    `VanDerWaerden.prime_sandwich, `VanDerWaerden.two_sided, `VanDerWaerden.superexponential]
  let required := if mode == "upper" then upper else
    if mode == "lower" then lower else upper ++ lower ++ joint
  let seen ← IO.mkRef ({} : NameSet)
  let used ← IO.mkRef ({} : NameSet)
  for nm in required do
    if env.contains nm then throw <| IO.userError s!"Already in base environment: {nm}"
    let some (.thmInfo _) := checked.find? nm
      | throw <| IO.userError s!"Missing theorem: {nm}"
    verifyAxioms checked nm seen used
    IO.println s!"Replayed {nm}"
  IO.println s!"Checked {required.length} endpoints. Axioms in their dependencies: {(← used.get).toList}"
  for (nm, _) in constants do
    verifyAxioms checked nm seen used
  IO.println s!"Audited all {constants.size} safe declarations. Axioms: {(← used.get).toList}"
  IO.println s!"Unsafe or partial project declarations skipped: {skipped}"
  return 0
