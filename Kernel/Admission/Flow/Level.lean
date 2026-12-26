module

public import Kernel.Admission.Flow.Closure

/-! # The tokens of one level: blocks a Parallel join closes (#163), and which elements may hold tokens at once

A unit's walk passes every join (#162), except where a Parallel join closes the block its origin begins: there the
origin's branches, and two resumptions anchored in two of its regions, stop at the join (KD4, cold interpretation review
of 2026-12-08). `sourceBlock` and `entryBlock` recognize such a block: each region is an untrusted search (`spread`), and
the answer stands only once checks of the review's clauses accept it, which `Kernel.Laws.Admission.Flow.Level` proves
sound for `Kernel.Laws.Flow.Closes`. A search cut short by its fuel, a failed check, an Inclusive join and a branch
flowing straight into the join all answer no block, so the walk passes the join as before: a forward-compatible
restriction, never the meaning of the join.

The second half is the concurrency relation of a level's token game (`Kernel.Laws.Flow.Beside`). A place of a level is an
element (`.inl`) or a Sequence Flow (`.inr`), on which a token waiting at a Parallel join rests, and two are beside each
other when two tokens of one occurrence of the level may rest on them together. Again an untrusted search finds it
(`besidePairs`), and it stands only once every rule closes over it (`closedPairs`), so a search cut short answers that all
are. From it follows which parked Inclusive joins a token leaving an element may release (`unblocks`). `restBeside` narrows
it by what an Inclusive join waits for, which the law's relation leaves out. -/

public section

namespace Kernel.Admission.Flow.Level

/-! ## Blocks -/

/-- Whether `element` begins with its level rather than by a token: a start Event, or without one an element that
begins implicitly (`Kernel.Laws.Flow.EnteredChildren`). -/
def begunOnEntry (program : Program) (element : Element) : Bool :=
  element.start?.isSome || (!(program.siblings element.header).any (·.start?.isSome) && element.beginsImplicitly)

/-- The elements a token at one of `starts` may reach one step around at a time without entering `stops`, `starts`
outside `stops` included: a search whose fuel bounds its rounds, answered only as far as `closedIn` accepts it. -/
def spread (program : Program) (stops starts : List ElementId) : List ElementId :=
  let rec go : Nat → List ElementId → List ElementId → List ElementId
    | 0, found, _ => found
    | fuel + 1, found, next =>
      let fresh := (next.filter fun id => !stops.contains id && !found.contains id).eraseDups
      if fresh.isEmpty then found
      else go fuel (found ++ fresh) ((fresh.flatMap (around program)).filterMap program.target?)
  go (program.elements.length + 1) [] starts

/-- Whether every step around from a member of `set` targets a member or one of `stops`. -/
def closedIn (program : Program) (stops set : List ElementId) : Bool :=
  set.all fun id => (around program id).all fun flow =>
    (program.target? flow).all fun target => stops.contains target || set.contains target

/-- Whether a token at one of `starts` may reach `target`: `false` only where a closed set holding every start lacks
it. -/
def mayReach (program : Program) (starts : List ElementId) (target : ElementId) : Bool :=
  let found := spread program [] starts
  !(closedIn program [] found && starts.all found.contains) || found.contains target

/-- Whether a token leaving `source`, or one of its boundary Events, may reach the element `target`, or `source` is it
(`Kernel.Laws.Flow.Arrives`). -/
def mayArrive (program : Program) (source : Element) (target : ElementId) : Bool :=
  let leaving := source.header.id :: ((source.envelope?.map (·.boundaries)).getD []).map (·.id)
  source.header.id == target || mayReach program ((leaving.flatMap (leavingOn program)).filterMap program.target?) target

/-- Whether two tokens may arrive at `element` within one occurrence of its level (`Kernel.Laws.Flow.ArrivesTwice`),
read from closed sets (`mayArrive`), so a search cut short answers yes. -/
def arrivesTwiceChecked (program : Program) (element : Element) : Bool :=
  let id := element.header.id
  let level := program.siblings element.header
  let begun (child : Element) : Bool := child.start?.isSome || (!level.any (·.start?.isSome) && child.beginsImplicitly)
  let leads (flow : FlowId) : Bool := (program.target? flow).any fun next =>
    (program.element? next).all fun found => mayArrive program found id
  (level.filter fun child => begun child && mayArrive program child id).length ≥ 2 ||
    level.any fun other =>
      ((other.gateway?.all fun (_, payload) => (routing payload).concurrent) && (other.outgoing.filter leads).length ≥ 2) ||
      ((other.envelope?.map (·.boundaries)).getD []).any fun boundary =>
        (!boundary.interrupting && boundary.outgoing.any leads) || (boundary.outgoing.filter leads).length ≥ 2

/-- Whether `element` may send two tokens on at once: a Parallel or Inclusive Gateway, another element with two or more
onward flows, a boundary with two or more flows, or one that does not interrupt and has an outflow. -/
def emitsTwo (program : Program) (element : Element) : Bool :=
  (element.gateway?.any fun (_, payload) => (routing payload).concurrent && payload.outgoing.length ≥ 2) ||
    (element.gateway?.isNone && (leavingOn program element.header.id).length ≥ 2) ||
    ((element.envelope?.map (·.boundaries)).getD []).any fun boundary =>
      (!boundary.interrupting && !boundary.outgoing.isEmpty) || boundary.outgoing.length ≥ 2

/-- Whether `element` is a Parallel join of `count` incoming flows. -/
def parallelJoin (count : Nat) (element : Element) : Bool :=
  element.gateway?.any fun (_, payload) =>
    (routing payload).concurrent && (routing payload).conditional.isNone && payload.incoming.length == count

/-- Whether the lists are pairwise disjoint. -/
def disjoint : List (List ElementId) → Bool
  | [] => true
  | first :: rest => rest.all (fun other => first.all (!other.contains ·)) && disjoint rest

/-- The join closing the block `anchor` begins and its regions, one per element of `firsts`, by the review's clauses:
each region is closed one step around except into the join and never steps onto `anchor` (single exit), the regions are
disjoint and each holds the source of exactly one incoming flow of the join, and the source of each lies in exactly one
(bijective exclusive feeding), no element outside them and `anchor` steps into them or the join except `anchor` along
`outs` (single entry), none begins with its level except, for a Scope's entry, the entered children `firsts` the entry
itself begins, every element of a region that may send two tokens either is the origin of a block closed inside the
region with no other flow reaching the join, or has at most one flow reaching the join (one token per region), and
unless `entry`, a Scope's entry, `anchor` does not arrive twice (one activation). `anchor` is the origin, or for a
boundary its host; `outs` are the flows it sends into the block. -/
def closingJoin (program : Program) (fuel : Nat) (anchor : Element) (outs : List FlowId) (entry : Bool)
    (firsts : List ElementId) : Option (ElementId × List (List ElementId)) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let origin := anchor.header.id
    let closes (join : Element) : Option (ElementId × List (List ElementId)) :=
      let id := join.header.id
      let regions := firsts.map fun first => spread program [origin, id] [first]
      let inside (target : ElementId) : Bool := regions.any (·.contains target)
      let sources := ((join.gateway?.map (·.2.incoming)).getD []).map fun flow =>
        (program.flows.find? (·.id == flow)).map (·.source)
      let reachesJoin (flow : FlowId) : Bool := (program.target? flow).any fun next => next == id || mayReach program [next] id
      let oneToken (region : List ElementId) (element : Element) : Bool :=
        let flows := around program element.header.id
        !emitsTwo program element || (flows.filter reachesJoin).length ≤ 1 ||
          (if (element.gateway?.all fun (_, payload) => (routing payload).concurrent) then
            (closingJoin program fuel element element.outgoing false (element.outgoing.filterMap program.target?)).any
              fun (inner, nested) => region.contains inner && nested.all (·.all region.contains) &&
                (flows.filter (!element.outgoing.contains ·)).all (!reachesJoin ·)
          else false)
      let feeding := sources.all (fun source => source.any fun source => (regions.filter (·.contains source)).length == 1) &&
        regions.all fun region => (sources.filter fun source => source.any region.contains).length == 1
      let entering := program.elements.all fun element => inside element.header.id ||
        (around program element.header.id).all fun flow => (program.target? flow).all fun target =>
          !(inside target || target == id) || (element.header.id == origin && outs.contains flow)
      if (firsts.zip regions).all (fun (first, region) => first != origin && first != id && region.contains first) &&
          regions.all (closedIn program [id] ·) && disjoint regions && feeding && entering &&
          regions.all (fun region => region.all fun member =>
            (program.element? member).all fun element =>
              ((entry && firsts.contains member) || !begunOnEntry program element) && oneToken region element) &&
          (entry || !arrivesTwiceChecked program anchor) then
        some (id, regions)
      else none
    if firsts.length < 2 then none
    else (program.elements.filter (parallelJoin firsts.length)).findSome? closes

/-- The block a split from `source` begins: a Parallel or Inclusive Gateway, another element with two or more outgoing
flows, or an interrupting boundary with two or more flows (`Kernel.Laws.Flow.Forks`). -/
def sourceBlock (program : Program) (source : ElementId) : Option (ElementId × List (List ElementId)) :=
  let fuel := program.elements.length + 1
  match program.element? source with
  | some element =>
    if element.gateway?.all fun (_, payload) => (routing payload).concurrent then
      closingJoin program fuel element element.outgoing false (element.outgoing.filterMap program.target?)
    else none
  | none => (program.boundary? source).bind fun (host, boundary) =>
    if boundary.interrupting then
      closingJoin program fuel host boundary.outgoing false (boundary.outgoing.filterMap program.target?)
    else none

/-- The block the entry of the Scope `scope` begins with its entered children. -/
def entryBlock (program : Program) (scope : Element) : Option (ElementId × List (List ElementId)) :=
  closingJoin program (program.elements.length + 1) scope [] true
    (((program.children (some scope.header.id)).filter (begunOnEntry program)).map (·.header.id))

/-- Every block of the program: what each element's and boundary's split and each Scope's entry begins. -/
def blocks (program : Program) : List (ElementId × List (List ElementId)) :=
  program.elements.flatMap fun element =>
    (sourceBlock program element.header.id).toList ++
      (if element.scope?.isSome then (entryBlock program element).toList else []) ++
      ((element.envelope?.map (·.boundaries)).getD []).filterMap fun boundary => sourceBlock program boundary.id

/-- The join of a block holding `left` and `right` in two distinct regions, each found from the list of the elements
enclosing it, itself first. -/
def crossJoin (program : Program) (left right : List ElementId) : Option ElementId :=
  (blocks program).findSome? fun (join, regions) =>
    let index (place : List ElementId) : Option Nat := regions.findIdx? fun region => place.any region.contains
    match index left, index right with
    | some first, some second => if first != second then some join else none
    | _, _ => none

/-! ## The concurrency relation -/

/-- Two places, an element by `.inl` and a flow by `.inr`. -/
abbrev Pair := (ElementId ⊕ FlowId) × (ElementId ⊕ FlowId)

/-- Core hashes no sum. -/
instance : Hashable (ElementId ⊕ FlowId) where
  hash
    | .inl id => mixHash 7 (hash id)
    | .inr flow => mixHash 11 (hash flow)

/-- The pairs a search found, in buckets by hash, since a level has too many to look through one list for each. The kernel
takes no container from outside it but the state's map (guard 4). -/
abbrev Pairs := Array (List Pair)

/-- The bucket `pair` is in where `found` holds it. -/
def bucketOf (found : Pairs) (pair : Pair) : Nat := (hash pair).toNat % found.size

/-- The flows on which a token must rest before an element takes one, while another token rests at a place. -/
abbrev Awaits := Element → ElementId ⊕ FlowId → List FlowId

/-- Whether `element` begins beside its level's tokens, by no token of it: an Event Sub-Process or a compensation
handler. -/
def beginsAside (element : Element) : Bool :=
  element.isCompensationActivity || ((element.scope?).bind fun (_, payload) => payload.kind.start?).isSome

/-- The pairs of distinct positions of `places`, each in one direction. -/
def pairsOf : List (ElementId ⊕ FlowId) → List Pair
  | [] => []
  | first :: rest => rest.map (first, ·) ++ pairsOf rest

/-- The elements of `level` and the flows that leave them. -/
def placesOf (level : List Element) : List (ElementId ⊕ FlowId) :=
  level.flatMap fun element => .inl element.header.id :: (element.outgoing ++
    ((element.envelope?.map (·.boundaries)).getD []).flatMap (·.outgoing)).map .inr

/-- The pairs a level's entry and one firing of each element and boundary put beside each other, each in one
direction. -/
def firstPairs (program : Program) (level : List Element) : List Pair :=
  pairsOf ((level.filter (begunOnEntry program)).map (.inl ·.header.id)) ++
    ((level.filter beginsAside).flatMap fun element => (placesOf level).map (.inl element.header.id, ·)) ++
    level.flatMap fun element =>
      (if element.gateway?.all fun (_, payload) => (routing payload).concurrent then pairsOf ((leavingOn program element.header.id).map .inr) else []) ++
        ((element.envelope?.map (·.boundaries)).getD []).flatMap fun boundary =>
          pairsOf (boundary.outgoing.map .inr) ++ if boundary.interrupting then [] else
            boundary.outgoing.flatMap fun flow => [(.inl element.header.id, .inr flow), (.inr flow, .inr flow)]

/-- Whether a non-interrupting boundary Event of `element` that no flow leaves stands a job as it ends (`JobPhase.finish`): no token,
but the level stays open for it. -/
def endsByJob (element : Element) : Bool :=
  ((element.envelope?.map (·.boundaries)).getD []).any fun boundary =>
    !boundary.interrupting && boundary.outgoing.isEmpty && boundary.envelope.asyncAfter

/-- Whether an occurrence of a level never holds anything open beside its one token: a second one, an Event Sub-Process or a job. -/
def oneTokenAt (program : Program) (level : List Element) : Bool := (firstPairs program level).isEmpty && !level.any endsByJob

/-- The flows whose tokens `element` waits for together: a Parallel join's, none for an element one token begins. -/
def awaited (element : Element) : List FlowId :=
  ((element.gateway?).map fun (_, payload) =>
    if (routing payload).concurrent && (routing payload).conditional.isNone && payload.incoming.length ≥ 2 then payload.incoming
    else []).getD []

/-- Where the token of the pair's first place may go next while the second's stays: past its element, or into its flow's
target. -/
def moved (program : Program) (awaits : Awaits) (held : Pair → Bool) : Pair → List Pair
  | (.inl id, second) => (around program id).map (.inr ·, second)
  | (.inr flow, second) => (((program.target? flow).bind program.element?).map fun element =>
      if (awaits element second).all fun other => held (.inr other, second) then [(.inl element.header.id, second)] else []).getD []

/-- Whether `found` holds `pair`. -/
def holds (found : Pairs) (pair : Pair) : Bool := ((found[bucketOf found pair]?).getD []).any (decide <| · = pair)

/-- The pairs of the places of `levels` the rules reach, each in both directions: a search whose fuel bounds its rounds. -/
def besidePairs (program : Program) (awaits : Awaits) (levels : List (List Element)) : Pairs :=
  let rec go : Nat → Pairs → List Pair → Pairs
    | 0, found, _ => found
    | fuel + 1, found, next =>
      let (found, fresh) := next.foldl (init := (found, [])) fun known (first, second) =>
        [(first, second), (second, first)].foldl (init := known) fun (found, fresh) pair =>
          if holds found pair then (found, fresh) else (found.modify (bucketOf found pair) (pair :: ·), pair :: fresh)
      if fresh.isEmpty then found else go fuel found (fresh.flatMap (moved program awaits (holds found)))
  let places := program.elements.length + program.flows.length + 1
  go (places * places) (Array.replicate (64 * places) []) (levels.flatMap (firstPairs program))

/-- Whether `found` holds the first pairs of `levels` and, with each pair, its converse and every move of it. -/
def closedPairs (program : Program) (awaits : Awaits) (levels : List (List Element)) (found : Pairs) : Bool :=
  (levels.all fun level => (firstPairs program level).all (holds found)) && found.toList.flatten.all fun pair =>
    holds found (pair.2, pair.1) && (moved program awaits (holds found) pair).all (holds found)

/-- The pairs found for `levels`, `none` where the search was cut short. -/
def besideAmong (program : Program) (awaits : Awaits) (levels : List (List Element)) : Option Pairs :=
  let found := besidePairs program awaits levels
  if closedPairs program awaits levels found then some found else none

/-- Whether two tokens may rest at the elements `first` and `second` at once, or both at one: always where `found` is `none`. -/
def restAt (found : Option Pairs) (first second : ElementId) : Bool :=
  found.all (holds · (.inl first, .inl second))

/-- Whether a token may be parked before the join `join`, on one of its incoming flows, while another rests at `id`. -/
def parkedAt (found : Option Pairs) (join : Element) (id : ElementId) : Bool :=
  found.all fun pairs => join.incoming.any fun flow => holds pairs (.inr flow, .inl id)

/-- Whether an occurrence of `other` may be open beside one of `element`, both of `level`; of `element` itself, whether
a second one of it may. -/
def besideIn (program : Program) (level : List Element) (element other : Element) : Bool :=
  restAt (besideAmong program (fun element _ => awaited element) [level]) other.header.id element.header.id

/-! ## The joins a token releases -/

/-- Whether `element` is an Inclusive join, which parks a token while a position may still reach an empty incoming flow
(`Kernel.Feature.Flow.join`). -/
def inclusiveJoin (element : Element) : Bool :=
  element.gateway?.any fun (_, payload) =>
    (routing payload).concurrent && (routing payload).conditional.isSome && payload.incoming.length ≥ 2

/-- Whether `element` is a join, which fires once a closure rests (`Kernel.Feature.Flow.parksOnly`): an Inclusive or a Parallel
one. -/
def firesAtRest (element : Element) : Bool :=
  inclusiveJoin element || !(awaited element).isEmpty

/-- Whether a token leaving `element` could still go to the join `join` of `level`: on by its own flows, a boundary Event's
or, where `element` is an arm of an Event-Based Gateway, another arm's. -/
def mayGo (program : Program) (level : List Element) (element join : Element) : Bool :=
  let gateways := level.filter fun other => (other.gateway?.any fun (_, payload) => (routing payload).waits) &&
    (continuing program other).any (·.header.id == element.header.id)
  reaches program (element.header.id :: ((element.envelope?.map (·.boundaries)).getD []).map (·.id) ++ gateways.map (·.header.id))
    join.header.id

/-- The levels of `elements`, each once. -/
def levelsOf (program : Program) (elements : List Element) : List (List Element) :=
  let first (element : Element) : Option ElementId := (program.siblings element.header).head?.map (·.header.id)
  let heads := (elements.filterMap first).eraseDups
  heads.filterMap fun id => (program.element? id).map fun element => program.siblings element.header

/-- Each element beside each Inclusive join of its level a token leaving it may release: a token may be parked before the join
while one rests at the element (`parked`), and the one that leaves could still go to the join (`mayGo`). -/
def releasedBeside (program : Program) (parked : Element → ElementId → Bool) : List (ElementId × List ElementId) :=
  (program.elements.filter inclusiveJoin).flatMap fun join =>
    let level := program.siblings join.header
    (level.filter fun element => parked join element.header.id && mayGo program level element join).map
      fun element => (element.header.id, [join.header.id])

/-- `releasedBeside` by the law's relation (`besideIn`), in which a token parked before an Inclusive join counts as one at it. -/
def unblocks (program : Program) : List (ElementId × List ElementId) :=
  let found := besideAmong program (fun element _ => awaited element) <|
    (program.elements.filter inclusiveJoin).map fun join => program.siblings join.header
  releasedBeside program fun join => restAt found join.header.id

/-- The incoming flows of the join `join` by which a token at the element `id` may still arrive without passing it. -/
def arrivals (program : Program) (join : Element) (id : ElementId) : List FlowId :=
  let later := (spread program [join.header.id] [id]).flatMap (around program)
  join.incoming.filter later.contains

/-- The pairs two tokens of one occurrence may rest at together, in every level. It is each level's relation less what an
Inclusive join waits for: the join takes no token while one rests where it may still arrive by an empty flow
(`Kernel.Feature.Flow.reaches`), so past the join of one split no second token follows. No law rests on it. -/
def restBeside (program : Program) : Option Pairs :=
  let known := (program.elements.filter inclusiveJoin).map fun join =>
    (join.header.id, (program.siblings join.header).map fun element => (element.header.id, arrivals program join element.header.id))
  let awaits (element : Element) (place : ElementId ⊕ FlowId) : List FlowId :=
    if !inclusiveJoin element then awaited element
    else
      let from_ (id : ElementId) : List FlowId := (((known.lookup element.header.id).getD []).lookup id).getD []
      match place with
      | .inl id => from_ id
      | .inr flow => if element.incoming.contains flow then [flow] else ((program.target? flow).map from_).getD []
  besideAmong program awaits (levelsOf program program.elements)

end Kernel.Admission.Flow.Level
