import assert from "node:assert/strict";
import test from "node:test";

import {
  AuditActorSelectionDecision,
  isTaskClaimable,
  isTaskVisible,
  TaskAuthorizationDecision,
  TaskAuthorizationPolicy,
} from "@bpmn-lean/platform-identity-policy";

const actor = Object.freeze({
  id: "demo-user",
  groups: Object.freeze(["reviewers"]),
});
const policy = new TaskAuthorizationPolicy("operators");

test("shows and permits claiming an eligible unclaimed task", () => {
  const decision = policy.decideTask(actor, {
    candidateGroupId: "reviewers",
    claimActorId: null,
  });

  assert.equal(decision, TaskAuthorizationDecision.VisibleClaimable);
  assert.equal(isTaskVisible(decision), true);
  assert.equal(isTaskClaimable(decision), true);
});

test("shows but does not permit reclaiming the current actor's claim", () => {
  const decision = policy.decideTask(actor, {
    candidateGroupId: "reviewers",
    claimActorId: "demo-user",
  });

  assert.equal(
    decision,
    TaskAuthorizationDecision.VisibleClaimedByCurrentActor,
  );
  assert.equal(isTaskVisible(decision), true);
  assert.equal(isTaskClaimable(decision), false);
});

test("uniformly hides another actor's claim even when the group matches", () => {
  const claimedByAnotherActor = policy.decideTask(actor, {
    candidateGroupId: "reviewers",
    claimActorId: "other-user",
  });
  const groupMismatch = policy.decideTask(actor, {
    candidateGroupId: "managers",
    claimActorId: "other-user",
  });
  const metadataFree = policy.decideTask(actor, {
    candidateGroupId: null,
    claimActorId: null,
  });

  assert.equal(claimedByAnotherActor, TaskAuthorizationDecision.Hidden);
  assert.equal(claimedByAnotherActor, groupMismatch);
  assert.equal(claimedByAnotherActor, metadataFree);
  assert.equal(isTaskVisible(claimedByAnotherActor), false);
  assert.equal(isTaskClaimable(claimedByAnotherActor), false);
});

test("the operations group stands in for the group that a model does not name, and for no other", () => {
  const operator = { id: "olga", groups: ["operators"] };
  const decide = (who: typeof operator, candidateGroupId: string | null, claimActorId: string | null) => policy.decideTask(who, { candidateGroupId, claimActorId });
  assert.equal(decide(operator, null, null), TaskAuthorizationDecision.VisibleClaimable);
  assert.equal(decide(operator, null, "olga"), TaskAuthorizationDecision.VisibleClaimedByCurrentActor);
  assert.equal(decide(operator, null, "otto"), TaskAuthorizationDecision.Hidden);
  assert.equal(decide(operator, "reviewers", null), TaskAuthorizationDecision.Hidden, "a task with a group stays with it");
  for (const groups of [["reviewers"], ["Operators"], []]) assert.equal(decide({ id: "ada", groups }, null, "ada"), TaskAuthorizationDecision.Hidden);
});

test("the person that the model names sees the task while they hold it, also outside its group, and nobody else does", () => {
  const decide = (id: string, groups: readonly string[], candidateGroupId: string | null, claimActorId: string | null) =>
    policy.decideTask({ id, groups: [...groups] }, { candidateGroupId, claimActorId, namedPersonId: "anna" });
  for (const group of ["reviewers", null]) {
    for (const groups of [[], ["reviewers"]]) assert.equal(decide("anna", groups, group, "anna"), TaskAuthorizationDecision.VisibleClaimedByCurrentActor);
    for (const groups of [["reviewers"], ["operators"]]) assert.equal(decide("ben", groups, group, "anna"), TaskAuthorizationDecision.Hidden);
    assert.equal(decide("anna", [], group, null), TaskAuthorizationDecision.Hidden, "once it is freed, the name gives no right to it");
    assert.equal(decide("anna", [], group, "ben"), TaskAuthorizationDecision.Hidden);
  }
  assert.equal(decide("ben", ["reviewers"], "reviewers", null), TaskAuthorizationDecision.VisibleClaimable);
  assert.equal(decide("ben", ["operators"], null, null), TaskAuthorizationDecision.VisibleClaimable);
});

test("compares the name of whom the model names exactly, as CIB Seven compares an assignee", () => {
  for (const named of ["Demo-User", "demo-user ", "demo_user"]) {
    assert.equal(policy.decideTask(actor, { candidateGroupId: "elsewhere", claimActorId: named, namedPersonId: named }), TaskAuthorizationDecision.Hidden, named);
  }
});

test("uses exact group identifiers without canonicalization", () => {
  assert.equal(policy.decideTask(actor, {
    candidateGroupId: "Reviewers",
    claimActorId: null,
  }), TaskAuthorizationDecision.Hidden);
  assert.equal(policy.decideTask(actor, {
    candidateGroupId: "reviewers ",
    claimActorId: null,
  }), TaskAuthorizationDecision.Hidden);
});

test("permits only omitted or exact self audit selection", () => {
  assert.equal(
    policy.decideAuditActorSelection(actor, undefined),
    AuditActorSelectionDecision.Permitted,
  );
  assert.equal(
    policy.decideAuditActorSelection(actor, "demo-user"),
    AuditActorSelectionDecision.Permitted,
  );
  assert.equal(
    policy.decideAuditActorSelection(actor, "other-user"),
    AuditActorSelectionDecision.Forbidden,
  );
});

test("the sets of tasks that somebody may see hold exactly those that the decision shows, whoever asks and whoever holds them", () => {
  const groups = ["reviewers", "clerks", "operators"];
  const memberships = Array.from({ length: 1 << groups.length }, (_, bits) => groups.filter((_, index) => (bits >> index) % 2 === 1));
  let shown = 0;
  for (const id of ["anna", "ben"]) for (const own of memberships) {
    const scopes = policy.scopesOf({ id, groups: own });
    for (const candidateGroupId of [...groups, null]) for (const claimActorId of ["anna", "ben", null]) for (const namedPersonId of ["anna", "ben", undefined]) {
      const isOfGroup = scopes.groups.includes(candidateGroupId);
      const inSets = claimActorId === null ? isOfGroup : claimActorId === scopes.holder && (isOfGroup || namedPersonId === scopes.holder);
      const isSeen = isTaskVisible(policy.decideTask({ id, groups: own }, { candidateGroupId, claimActorId, namedPersonId }));
      assert.equal(inSets, isSeen, JSON.stringify({ id, own, candidateGroupId, claimActorId, namedPersonId }));
      shown += Number(isSeen);
    }
  }
  assert.ok(shown > 100, "the sets were compared over tasks that are seen");
  assert.deepEqual(policy.scopesOf({ id: "ada", groups: [] }), { groups: [], holder: "ada" }, "whoever has no group still has what they hold");
});
