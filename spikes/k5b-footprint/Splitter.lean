module

public import Paths
public import Kernel.AdmissionRegistry
import all Kernel.Admission.Data
import all Kernel.Admission.Flow
import all Kernel.Admission.Flow.Check
import all Kernel.Admission.Flow.Closure
import all Kernel.Admission.Flow.Concurrency
import all Kernel.Admission.Flow.Level
import all Kernel.Admission.Flow.Order
import all Kernel.Admission.Listeners
import all Kernel.Admission.MultiInstance
import all Kernel.Admission.Profile
import all Kernel.Admission.Propagation
import all Kernel.Admission.Scopes
import all Kernel.Admission.Subscriptions
import all Kernel.Admission.Subscriptions.Starts
import all Kernel.Admission.Work
import all Kernel.Admission.Work.Decision
import all Kernel.AdmissionRegistry
import all Kernel.Feature.Compensation
import all Kernel.Feature.Compensation.Kept
import all Kernel.Feature.Correlation
import all Kernel.Feature.Data
import all Kernel.Feature.Data.Juel
import all Kernel.Feature.Data.Juel.Coercion
import all Kernel.Feature.Decision
import all Kernel.Feature.Flow
import all Kernel.Feature.Flow.Reach
import all Kernel.Feature.Listeners
import all Kernel.Feature.MultiInstance
import all Kernel.Feature.MultiInstance.Opening
import all Kernel.Feature.Propagation
import all Kernel.Feature.Propagation.Candidates
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Scopes
import all Kernel.Feature.Starts
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Feature.Subscriptions.Delivery
import all Kernel.Feature.Work
import all Kernel.Feature.Work.Call
import all Kernel.Feature.Work.UserTask
import all Kernel.Hooks
import all Kernel.IL.Footprint
import all Kernel.IL.Paths
import all Kernel.IL.Reads
import all Kernel.IL.Timer
import all Kernel.IL.Types
import all Kernel.IL.Types.Decision
import all Kernel.IL.Types.Expression
import all Kernel.IL.Types.Jobs
import all Kernel.IL.Types.Juel
import all Kernel.IL.Types.Lexical
import all Kernel.IL.Types.Message
import all Kernel.IL.Types.MultiInstance
import all Kernel.IL.Types.Options
import all Kernel.IL.Types.Recurrence
import all Kernel.IL.Types.Reference
import all Kernel.IL.Types.Work
import all Kernel.IL.Values
import all Kernel.Registry
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.CallDepth
import all Kernel.State.Called
import all Kernel.State.Criteria
import all Kernel.State.Crossing
import all Kernel.State.Draft
import all Kernel.State.Failure
import all Kernel.State.Fired
import all Kernel.State.Input
import all Kernel.State.Issue
import all Kernel.State.Items
import all Kernel.State.Journal
import all Kernel.State.Key
import all Kernel.State.KeyOrder
import all Kernel.State.Map
import all Kernel.State.MultiInstanceRun
import all Kernel.State.Occurrence
import all Kernel.State.ParkedOrder
import all Kernel.State.Raise
import all Kernel.State.Range
import all Kernel.State.Reach
import all Kernel.State.Removal
import all Kernel.State.Rename
import all Kernel.State.Request
import all Kernel.State.Root
import all Kernel.State.Signal
import all Kernel.State.Slots
import all Kernel.State.Summarized
import all Kernel.State.Token
import all Kernel.State.Touched
import all Kernel.State.Tree
import all Kernel.State.Values
import all Kernel.State.Variables
import all Kernel.State.Wait
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Budget
import all Kernel.Step.Commit
import all Kernel.Step.Context
import all Kernel.Step.Deferred
import all Kernel.Step.Finish
import all Kernel.Step.Idle
import all Kernel.Step.Inputs
import all Kernel.Step.Jobs
import all Kernel.Step.Offer
import all Kernel.Step.OfferQueue
import all Kernel.Step.Order
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Step.Root
import all Kernel.Step.Stale

/-!
# A program the path's theorem speaks of

One Parallel split into two Sub-Processes, each of which writes a variable of its own at the process's level when it completes. Every fact here is of
this program alone, decided by the kernel of Lean: the hypotheses of `paths_meet` hold together.
-/

@[expose] public section

namespace K5bSplitter

open Kernel Kernel.Step

def header (id sourceType : String) (parent : Option ElementId := none) : Header := { id := ⟨id⟩, origin := { sourceId := id }, sourceType, parent }

def writer (id start target : String) (value : Bool) (incoming outgoing : String) : Element :=
  .scope (header id "subProcess") { kind := .embedded, children := [⟨start⟩, ⟨start ++ "E"⟩], envelope := { incoming := [⟨incoming⟩], outgoing := [⟨outgoing⟩], outputs := [{ target, source := .expression (.literal (.bool value)) }] } }

def begins (id leave : String) (parent : Option ElementId) : Element := .start (header id "startEvent" parent) { subscription := none, outgoing := [⟨leave⟩] }

def ends (id reach : String) (parent : Option ElementId) : Element := .event (header id "endEvent" parent) { role := .throw .none, placement := .finish, incoming := [⟨reach⟩] }

def program : Program where
  identity := { processId := "splitter", sourceSha256 := "", profile := "" }
  variables := ["a", "b"]
  elements := [begins "S" "f0" none, .gateway (header "P" "parallelGateway") { kind := .parallel, incoming := [⟨"f0"⟩], outgoing := [⟨"f1"⟩, ⟨"f2"⟩] },
    writer "Y" "SY" "a" true "f1" "f3", begins "SY" "g1" (some ⟨"Y"⟩), ends "SYE" "g1" (some ⟨"Y"⟩),
    writer "Z" "SZ" "b" false "f2" "f4", begins "SZ" "g2" (some ⟨"Z"⟩), ends "SZE" "g2" (some ⟨"Z"⟩), ends "EY" "f3" none, ends "EZ" "f4" none]
  flows := [{ id := ⟨"f0"⟩, source := ⟨"S"⟩, target := ⟨"P"⟩ }, { id := ⟨"f1"⟩, source := ⟨"P"⟩, target := ⟨"Y"⟩ }, { id := ⟨"f2"⟩, source := ⟨"P"⟩, target := ⟨"Z"⟩ },
    { id := ⟨"f3"⟩, source := ⟨"Y"⟩, target := ⟨"EY"⟩ }, { id := ⟨"f4"⟩, source := ⟨"Z"⟩, target := ⟨"EZ"⟩ },
    { id := ⟨"g1"⟩, source := ⟨"SY"⟩, target := ⟨"SYE"⟩ }, { id := ⟨"g2"⟩, source := ⟨"SZ"⟩, target := ⟨"SZE"⟩ }]

theorem admitted : AdmissionRegistry.admit program = none := by decide +kernel

end K5bSplitter
