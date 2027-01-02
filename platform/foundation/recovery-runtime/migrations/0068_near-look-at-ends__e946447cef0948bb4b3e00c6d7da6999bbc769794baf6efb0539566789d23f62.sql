-- Up to when Temporal was asked what has ended, between two whole looks at its list. Without it the next question begins where the last whole look did.
ALTER TABLE bpmn_platform.instance_look ADD COLUMN ended_asked_to_epoch_ms bigint CHECK (ended_asked_to_epoch_ms BETWEEN 0 AND 9007199254740991);
