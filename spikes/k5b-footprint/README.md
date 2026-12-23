# K5b Q3, footprint half: the draft's vocabulary on today's kernel (2026-12-23)

The modules `Equal*.lean` are the footprint draft's (`spike/k5b-final` and `spike/k5b-q3`), ported from branch `spike/k5b-q3` at `92a159902127600205201f406fdd112d5f53600f`. `Extra.lean` collects the lemmas the draft had added to the law modules and today's tree lacks; each returns to its owner when a proof lands.

What the port changed:

- `EqualIndex` no longer derives `Compact` from `WellFormed`. That the indexes keep no zero count and no empty entry is a premise where two orders are joined; it is a property of the index operations (`EqualCompact`) and needs no field in the state's invariant.
- `EqualSettled` drops `tokenUnit_formed`, which read the step relation's old form. Only the unit kinds' modules use it, which are not ported.

Compile in this order from the checkout's root, each with `LEAN_PATH=<folder> ./scripts/lake.sh env lean -o <folder>/<Module>.olean -i <folder>/<Module>.ilean spikes/k5b-footprint/<Module>.lean`: Extra, EqualLocal, EqualBound, EqualPair, EqualHook, EqualRead, EqualClimb, EqualScan, EqualIndex, EqualUnit, EqualNames, EqualWrite, EqualAt, Offer, EqualBegin, EqualTask, EqualWriter, EqualReader, EqualApart, EqualCompact, EqualSettled, EqualInside, EqualClear, EqualEffect.
