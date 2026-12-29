module

public import Kernel.Hooks
public import Kernel.State.Criteria

/-! # Correlation: whether a Message delivery or publication reaches a waiting item

A sub-feature of its own, which `Kernel.Feature.Subscriptions` and `Kernel.Feature.Work` reach through their hooks
records and `Kernel.Population` through `Hooks.correlates`: the modeled key under `MessageCorrelation.modeledKey`, the
API criteria under `apiCriteria`.

Message key correlation as the [specification](../../docs/kernel/semantics/SUBSCRIPTIONS-SEMANTICS-SPEC.md) bounds it: a
criterion names one correlation key and the expression its single property's value is bound to in the subscription's
scope; the delivered value is the Message payload's. Both must be non-empty Strings, compared by exact equality
([exact subset](../../docs/kernel/semantics/SUBSCRIPTIONS-SEMANTICS-SPEC.md)), and the
criterion is evaluated when a delivery is matched, never when the subscription opens, so the current Property value
decides.

An API criterion (CIB-EXT-0025, PC-MESSAGE-08) holds for an item waiting in a scope occurrence over the waiting
instance's own state.
-/

public section

namespace Kernel.Feature.Correlation

/-- Exact equality of kind and value of a queryable criterion value: `41` never equals `"41"`, and a held value of
another kind matches nothing. Every kind is named on both sides, so a new kind decides whether it matches (KD7,
`docs/REWRITE-2-PROPOSAL.md`). -/
def sameKindAndValue (left right : Value) : Bool :=
  match left with
  | .null _ =>
    match right with
    | .null _ => true
    | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _
    | .opaque _ => false
  | .bool held =>
    match right with
    | .bool expected => held == expected
    | .null _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _
    | .opaque _ => false
  | .int held _ =>
    match right with
    | .int expected _ => held == expected
    | .null _ | .bool _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _
    | .opaque _ => false
  | .string held =>
    match right with
    | .string expected => held == expected
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .stringList _ | .list _ | .map _
    | .opaque _ => false
  | .decimal _ _ | .double _ | .date _ | .stringList _ | .list _ | .map _ | .opaque _ => false

/-- Whether `criterion` holds for an item waiting in `scope`: `processVariable` names a variable the instance root holds
and `localVariable` one `scope` holds itself, never one of an enclosing scope, each with an equal value
(`sameKindAndValue`); `businessKey` the instance's own key, a called instance's own; `processInstance` its public
identifier. A null matches a present null, and an absent name nothing. -/
def criterionHolds (state : State) (scope : ScopeOccurrenceId) (criterion : CorrelationMatch) : Bool :=
  let root := state.instanceRoot scope
  let holds (owner : ScopeOccurrenceId) (name : String) : Bool :=
    match (state.variables.getD owner ∅)[name]? with
    | some value => sameKindAndValue value criterion.expected
    | none => false
  let names (actual : Option String) : Bool :=
    match criterion.expected with
    | .string expected =>
      match actual with
      | some actual => expected == actual
      | none => false
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .stringList _ | .list _ | .map _
    | .opaque _ => false
  match criterion.target with
  | .processVariable name => holds root name
  | .localVariable name => holds scope name
  | .businessKey => names (state.slots.instances[root]?.bind (·.businessKey))
  | .processInstance => names (some (state.instanceOf scope).text)

/-- Whether every one of a delivery's API `criteria` holds for an item waiting in `scope` (`criterionHolds`), the empty
list included, unless `criteriaRefusal` refuses the criteria under `apiCriteria`. -/
def criteriaHold (state : State) (scope : ScopeOccurrenceId) (criteria : List CorrelationMatch) : Except Failure Bool :=
  match criteriaRefusal [.apiCriteria] false criteria with
  | some failure => .error failure
  | none => .ok (criteria.all (criterionHolds state scope))

def criteria (trigger : Trigger) : List CorrelationCriterion :=
  (trigger.message?.map (·.correlation)).getD []

/-- The key a criterion binds, evaluated in `variables`. An unbound key is BPMN's uninitialized key (§8.4.2), which
the key domain excludes, so it is refused like an empty or non-String one, never read as a mismatch. -/
def keyValue (ctx : Ctx) (context : EvalContext) (criterion : CorrelationCriterion) :
    Except Failure String :=
  match ctx.evaluate context criterion.value with
  | .value value =>
    match value with
    -- dynamic-only(capacity): a key's value is the run's data.
    | .string key => if key.isEmpty then .error (.unsupported "correlation-key-empty") else .ok key
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .stringList _ | .list _ | .map _
    | .opaque _ =>
      -- dynamic-only(capacity): a key's value type is the run's data.
      .error (.unsupported "correlation-key-type")
  -- dynamic-only(capacity): whether a key's variable is bound is the run's data.
  | .failure "unknown-variable" => .error (.unsupported "correlation-key-unbound")
  -- Unreachable: `message.correlation.value` admits only a variable read, which fails only as `unknown-variable`.
  | .failure code => .error (.rolledBack code)
  | .unsupported code => .error (.unsupported code)
  | .request request => .error (.request request)

/-- Whether the delivered `correlation` names exactly the criteria's keys, in order, each with the String its criterion
binds, under `MessageCorrelation.modeledKey`, where a modeled key matches as `.processVariable`. Criteria delivered to a
wait that models no key, and criteria `criteriaRefusal` refuses under that reading, are `unsupported` or `rejected`,
never a mismatch. Every bound key is evaluated before the delivered criteria are compared, so a key outside the key
domain refuses whatever number of criteria the delivery carries. -/
def correlationMatches (ctx : Ctx) (context : EvalContext) (bound : List CorrelationCriterion)
    (correlation : List CorrelationMatch) : Except Failure Bool := do
  -- dynamic-only(capacity): a delivery's criteria are its caller's.
  if bound.isEmpty && !correlation.isEmpty then throw (.unsupported "profile-message-correlation-api-criteria")
  if let some failure := criteriaRefusal [.modeledKey] false correlation then throw failure
  let keys ← bound.mapM (keyValue ctx context)
  if bound.length != correlation.length then return false
  pure <| ((bound.zip keys).zip correlation).all fun ((criterion, expected), delivered) =>
    match delivered.target with
    | .processVariable key =>
      criterion.key == key && match delivered.expected with
        | .string value => value == expected
        | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .stringList _ | .list _ | .map _
        | .opaque _ => false
    -- `criteriaRefusal` refused every other target above; the arm keeps the match total.
    | .localVariable _ | .businessKey | .processInstance => false

/-- Whether `correlation` accepts an item waiting in `scope` whose subscription's `trigger` models the keys it binds:
under `modeledKey` as `correlationMatches` says; under `apiCriteria` as `criteriaHold` says, where admission leaves
the trigger without keys (`message.correlation.modeled`). `Kernel.Feature.Subscriptions` rechecks a firing with it. -/
def correlationAccepts (ctx : Ctx) (state : State) (scope : ScopeOccurrenceId) (trigger : Trigger)
    (correlation : List CorrelationMatch) : Except Failure Bool :=
  match ctx.program.options.messageCorrelation with
  | .modeledKey => correlationMatches ctx (state.evalContext ctx.program scope) (criteria trigger) correlation
  | .apiCriteria => criteriaHold state scope correlation

/-- `Hooks.correlates`. Under `modeledKey` a publication reaches only a subscription that models a key. A Message wait
whose element declares no subscription (`subscription?`) is a Receive Task's: it models no key
(`work.receive.correlation`), so a publication reaches it only under `apiCriteria`, whose criteria its own scope answers,
as the delivery that follows reads them (`Kernel.Feature.Work.triggerActivity`). On the unspecified channel it is no
event subscription of CIB's, and only a delivery addressed to its occurrence resumes it (CIB-INT-0004). No other element
opens such a wait, so a kind added later fails here instead of being delivered to under a Receive Task's rules. -/
def correlates (ctx : Ctx) (item : OpenItem) (channel : MessageChannel) (correlation : List CorrelationMatch)
    (state : State) : Except Failure Bool :=
  match item.kind.view.channel, (subscription? ctx item.element).map (·.trigger) with
  | some channel', some trigger =>
    if channel' != channel then .ok false
    else if (criteria trigger).isEmpty && ctx.program.options.messageCorrelation == .modeledKey then .ok false
    else correlationAccepts ctx state item.scope trigger correlation
  | some channel', none =>
    if channel' != channel then .ok false
    else match ((ctx.program.element? item.element).bind (·.activity?)).bind (·.2.work.receive?) with
      | none => .error (.semanticFailure .invariant "message-wait-without-subscription")
      | some _ =>
        if channel.messageId.isNone then .ok false
        else match ctx.program.options.messageCorrelation with
          | .modeledKey => .ok false
          | .apiCriteria => criteriaHold state (state.ownScope item.id.occurrence item.scope) correlation
  | none, _ => .ok false

end Kernel.Feature.Correlation
