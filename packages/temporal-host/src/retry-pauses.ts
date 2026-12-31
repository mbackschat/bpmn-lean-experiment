/** The pauses between the attempts of an Activity that is repeated without an end, apart from the SDK's types, since a reader without a server reckons with them. */

/** As Temporal's retry options name them, in milliseconds. */
export const retryPauses = { initialInterval: 1_000, backoffCoefficient: 2, maximumInterval: 60_000 } as const;

/** How long the pauses before the attempt `attempt`, from 1, are together. */
export function pausedBeforeMs(attempt: number): number {
  const { initialInterval, backoffCoefficient, maximumInterval } = retryPauses;
  let paused = 0;
  let pause: number = initialInterval;
  let before = attempt - 1;
  for (; before > 0 && pause < maximumInterval; before -= 1, pause *= backoffCoefficient) paused += pause;
  return paused + before * maximumInterval;
}
