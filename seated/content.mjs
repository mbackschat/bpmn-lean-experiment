// What a run leaves, compared as the project's own schedule search compares it: the data, the facts as multisets and the encoded state. The
// raw maps are no measure, since one content has several trees.
import * as X from './libmain.mjs';
const S=await import('../packages/differential/test/schedule-oracle.ts');const {K,R,js}=X;
export function contentOf(program,t){if(!t.state)return js(t.out);const durable=js(K.encodeState(t.state));return js(t.out)+S.keysOfView(R.runViewJson(R.runViewOf(program,t.state,K.hostView(program,t.state))),K.observationJson(program,t.state),durable).unordered}
