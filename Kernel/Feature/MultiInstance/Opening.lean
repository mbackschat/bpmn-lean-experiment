module

public import Kernel.State

/-! # Multi-Instance Activities: the instances to begin

Which slots of a Multi-Instance body begin now, under the loop's mode: every waiting one of a parallel body, the first
waiting one of a sequential body once none runs. `Kernel.Feature.MultiInstance` enters and begins the slots this
module names.
-/

public section

namespace Kernel.Feature.MultiInstance

/-- The instances to begin now: every waiting one in parallel, else the first waiting one once none runs. Instances
begin in item order and never wait again, so the waiting ones are those from the begun count on, and the running ones
are the begun ones neither completed nor terminated. -/
def opening (mode : MultiInstanceMode) (run : MultiInstanceRun) : List Nat :=
  let total := run.iterations.size
  match mode with
  | .parallel => (List.range (total - run.begun)).map (run.begun + ·)
  | .sequential => if run.completed + run.terminated < run.begun || run.begun ≥ total then [] else [run.begun]

end Kernel.Feature.MultiInstance
