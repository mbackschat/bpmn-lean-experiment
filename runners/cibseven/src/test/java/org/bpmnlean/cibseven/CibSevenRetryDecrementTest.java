package org.bpmnlean.cibseven;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import org.junit.Test;

/**
 * The runner accepts a failed run only when CIB left the job exactly the retries `DefaultJobRetryCmd` gives it
 * (`DefaultJobRetryCmd.java:94-123`): one fewer, or on the first failure under a retry cycle the cycle's count less one.
 */
public class CibSevenRetryDecrementTest {
  @Test
  public void acceptsOneRetryFewerWithoutACycle() {
    assertTrue(CibSevenCommandExecutor.decremented(2, 3, true, null));
    assertTrue(CibSevenCommandExecutor.decremented(1, 2, false, null));
  }

  @Test
  public void acceptsTheCyclesCountLessOneOnTheFirstFailureOnly() {
    assertTrue(CibSevenCommandExecutor.decremented(4, 3, true, 5));
    assertTrue(CibSevenCommandExecutor.decremented(3, 4, false, 5));
    assertFalse(CibSevenCommandExecutor.decremented(4, 4, false, 5));
  }

  /** A run CIB did not decrement, or decremented by more than one, is no failed run CIB recorded. */
  @Test
  public void refusesARunThatKeptOrSkippedRetries() {
    assertFalse(CibSevenCommandExecutor.decremented(3, 3, true, null));
    assertFalse(CibSevenCommandExecutor.decremented(0, 3, true, null));
    assertFalse(CibSevenCommandExecutor.decremented(5, 3, true, 5));
    assertFalse(CibSevenCommandExecutor.decremented(null, 3, true, null));
  }
}
