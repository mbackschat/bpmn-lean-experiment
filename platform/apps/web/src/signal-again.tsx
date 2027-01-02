import { notByName } from "./signal-sending.ts";

/** What can be done where a Signal of an instance did not reach somebody, and whom that reaches as well. */
export function SignalAgain() {
  return (
    <p>
      Nothing sends the Signal again by itself. The operations group can send the Signal again under Messages and Signals. That one carries no values of the instance, unless they are entered
      there. It reaches everybody who waits by then, about 1,000 at most again, and a Process that it starts, or a step that reacts to it each time, begins once more as well.
      It comes first to those who failed before, and where they are many it can end at them again, so first correct or end those.
      {" "}{notByName} There only an instance that comes to the sending step sends the Signal, and starting its Process again helps only where all its steps may happen twice.
    </p>
  );
}
