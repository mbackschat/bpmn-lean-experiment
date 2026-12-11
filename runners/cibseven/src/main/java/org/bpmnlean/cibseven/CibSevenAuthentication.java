package org.bpmnlean.cibseven;

import java.util.function.Supplier;
import org.bpmnlean.cibseven.ScenarioProtocol.Issuer;
import org.cibseven.bpm.engine.ProcessEngine;

/**
 * Authenticates an input's own calls as its issuer; the jobs an input runs run unauthenticated (`CibSevenJobRuns`).
 */
final class CibSevenAuthentication {
  private CibSevenAuthentication() {}

  /** Runs `calls` authenticated as `issuer`, or unauthenticated when it is null, and clears it after them. */
  static <T> T as(ProcessEngine engine, Issuer issuer, Supplier<T> calls) {
    var identity = engine.getIdentityService();
    try {
      if (issuer != null) {
        identity.setAuthentication(issuer.userId(), issuer.groupIds());
      }
      return calls.get();
    } finally {
      identity.clearAuthentication();
    }
  }
}
