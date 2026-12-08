module

public import Kernel.Laws.MultiInstance.Rules

/-! # Laws of the IL: references stay in one process

The model premise of the placement lane (`Kernel.Proofs.Former.Placed`): every element, boundary, flow and compensation
handler a reference names lies in the process of the element naming it (`ReferencesPlaced`), read in the process
vocabulary of `definitionAt`, the definition of the process `Laws.IL.processAt` reads. It lives in `Laws` so that the
admission registry's laws, which no proof imports (guard 15's admission cone), can establish it of every admitted
program (`Kernel.Laws.AdmissionRegistry.referencesPlaced_of_admit`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.IL

open Kernel

/-- The definition of the process `id` belongs to, `none` for the root process: an element's by its own header, a
boundary's by its host's (`Program.boundary?`), as `Program.publicId` reads either. -/
def definitionAt (program : Program) (id : ElementId) : Option DefinitionRef :=
  ((((program.element? id).map (·.header)).orElse fun _ => (program.boundary? id).map (·.1.header)).bind
    program.processOf).map (·.definition)

/-- `definitionAt` is the definition of the process `processAt` reads. -/
theorem definitionAt_processAt (program : Program) (id : ElementId) :
    definitionAt program id = (processAt program id).map (·.definition) := rfl

/-- The program's references stay in one process: what admission refuses as `il.reference`, or for a misplaced
compensation handler as `compensation.handlerPlacement`, otherwise (`Admission.Flow.references`,
`Admission.Scopes.membership`), read in the process vocabulary of `definitionAt`. Every admitted program satisfies it
(`Kernel.Laws.AdmissionRegistry.referencesPlaced_of_admit`).

- A root-process element (`Program.children none`) belongs to the root process, and a called process's top level
  (`Program.processChildren`) to that process: membership refuses a called process listing an element that names a
  parent, or listing one another called process lists.
- An element lies in its parent's process (membership: every parent chain ends), and the elements on the level of one
  of the program's elements (`Program.siblings`) in that element's process; at the process level, through the same
  disjoint child lists. The level is read of the program's own elements only: a header naming no element but a parent
  inside a called process has that parent's children as its level, in the called process, while `definitionAt` places
  the identifier nowhere, in the root process.
- A boundary lies in its host's process (`Admission.Flow.place`: a boundary sits where its host does), and no two
  envelopes declare one boundary identifier (`boundaryIds`).
- A flow joins two endpoints of one process (`flowReference`: one `place`), and every flow an element or boundary lists
  as outgoing, as its default or as a gateway's candidate or default, leaves it (`listReference`, `gatewayReference`).
- A compensation handler lies in its subject's process (`handlerReference`: in its subject's place, or its child).
- No two elements share an identifier (`ids`): admission refuses a repeated element or boundary identifier as
  `il.reference` (`Admission.Flow.references`, `distinct (elements ++ boundaries)`, `Kernel/Admission/Flow.lean:100`). It
  is the IL identifier contract `Laws.MultiInstance.IdsUnique` cites, read in place, so that `Program.element?` finds
  every element and the outgoing flows of a catching Link found among its siblings leave it
  (`Kernel.Proofs.Former.shared_linkId_rejected`).

A cross-cone premise (guard 15), composed with its discharge in `scripts/kernel-compositions.lean`. -/
structure ReferencesPlaced (program : Program) : Prop where
  rootChildren : ∀ element ∈ program.children none, definitionAt program element.header.id = none
  processChildren : ∀ process ∈ program.processes, ∀ element ∈ program.processChildren process,
    definitionAt program element.header.id = some process.definition
  children : ∀ parent, ∀ element ∈ program.children (some parent),
    definitionAt program element.header.id = definitionAt program parent
  siblings : ∀ element ∈ program.elements, ∀ sibling ∈ program.siblings element.header,
    definitionAt program sibling.header.id = definitionAt program element.header.id
  boundaries : ∀ id host boundary, program.boundary? id = some (host, boundary) →
    definitionAt program id = definitionAt program host.header.id
  /-- Boundary identifiers are pairwise distinct across all envelopes of `Program.elements`: two declarations of one
  identifier are one declaration, so `Program.boundary?`, which returns the first, finds every boundary an envelope
  declares under its host. Admission refuses a repeated boundary identifier as `il.reference`
  (`Admission.Flow.references`, `distinct (elements ++ boundaries)`, `Kernel/Admission/Flow.lean:100`). It is the
  identifier contract `Laws.MultiInstance.IdsUnique` cites, which compiled programs satisfy and the codec does not
  check: a boundary Event carries an `xsd:ID`, the reader refuses a document with a duplicate identifier by
  `parser.warning` (`packages/bpmn-source/src/kernel-reader/schema.ts:12-15`), and assembling a called process renames
  its element and boundary identifiers alike by their deployment (`carriedId`,
  `packages/bpmn-source/src/kernel-reader/assembly.ts:27`, applied at `:128`, `:139` and `:235`), which keeps distinct
  identifiers distinct. Without it a boundary declared in a second envelope lies where the first declaration's host does
  (`Kernel.Proofs.Former.shared_boundaryId_rejected`). -/
  boundaryIds : ∀ first ∈ program.elements, ∀ second ∈ program.elements, ∀ envelope envelope',
    first.envelope? = some envelope → second.envelope? = some envelope' → ∀ boundary ∈ envelope.boundaries,
    ∀ boundary' ∈ envelope'.boundaries, boundary.id = boundary'.id → first = second ∧ boundary = boundary'
  flows : ∀ flow ∈ program.flows, definitionAt program flow.target = definitionAt program flow.source
  outgoing : ∀ id element, program.element? id = some element → ∀ flow ∈ element.outgoing, program.source? flow = some id
  boundaryOutgoing : ∀ id host boundary, program.boundary? id = some (host, boundary) →
    ∀ flow ∈ boundary.outgoing, program.source? flow = some id
  defaults : ∀ id element envelope flow, program.element? id = some element → element.envelope? = some envelope →
    envelope.defaultFlow = some flow → flow ∈ element.outgoing
  candidates : ∀ id element header payload candidates default, program.element? id = some element →
    element.gateway? = some (header, payload) →
    (payload.kind = .exclusive candidates default ∨ payload.kind = .inclusive candidates default) →
    ∀ flow, (flow ∈ candidates ∨ default = some flow) → flow ∈ payload.outgoing
  handlers : ∀ element ∈ program.elements, ∀ envelope, element.envelope? = some envelope →
    ∀ handler ∈ envelope.compensationHandlers, definitionAt program handler = definitionAt program element.header.id
  ids : Laws.MultiInstance.IdsUnique program

end Kernel.Laws.IL
