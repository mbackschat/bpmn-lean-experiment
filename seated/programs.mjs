import {H,begin,complete} from './libmain.mjs';
const {start,activity,userWork,gateway,catchEvent,end,scope,loop,throwing,hears,throws,eventSubProcess,boundary,mapping,literalValue}=H;
const g=(id,p=null)=>gateway(id,'parallel',{},p), u=(id,p=null,e={})=>activity(id,userWork(),e,p), c=(id,n='A',p=null)=>catchEvent(id,hears(n),[],p);
const st=[begin,complete('U')];
const w=(id,n)=>[scope(id,'embedded',{}, {outputs:[mapping(n,literalValue({kind:'string',value:id}))]}),start(id+'S',null,[],id),end(id+'E','none',id)];
export const programs={
 // J inside the outer block that J3 closes, three catches on one Signal
 nested:{elements:[start('S'),g('F'),u('U'),end('X',throws('A')),g('O'),g('I'),c('C1'),c('C2'),c('C3'),g('J'),g('J3'),end('E')],
  paths:[['S','F','U','X'],['F','O','I','C1','J','J3','E'],['I','C2','J'],['O','C3','J3']],stimuli:st},
 // a Sub-Process with two Signal Ends heard outside it
 ends:{elements:[start('S'),g('F'),u('U'),scope('P','embedded'),start('PS',null,[],'P'),g('PG','P'),end('X1',throws('A'),'P'),end('X2',throws('B'),'P'),end('E'),c('C1','A'),c('C2','B'),end('E1'),end('E2')],
  paths:[['S','F','U','P','E'],['F','C1','E1'],['F','C2','E2'],['PS','PG','X1'],['PG','X2']],stimuli:st},
 // a parallel loop whose instances throw outside
 loop:{elements:[start('S'),g('F'),u('U'),scope('P','embedded',{}, {multiInstance:loop({outputDataItem:null})}),start('PS',null,[],'P'),end('X1',throws('A'),'P'),end('E'),c('C1','A'),end('E1')],
  paths:[['S','F','U','P','E'],['F','C1','E1'],['PS','X1']],stimuli:st},
 loopInner:{elements:[start('S'),g('F'),u('U'),scope('P','embedded',{}, {multiInstance:loop({outputDataItem:null})}),start('PS',null,[],'P'),end('PE','none','P'),end('E'),end('E1')],
  paths:[['S','F','U','P','E'],['F','E1'],['PS','PE']],stimuli:st},
 // control: two branches that write one name, refused
 race:{elements:[start('S'),g('F'),u('U'),g('G'),...w('P','x'),end('EP'),...w('Q','x'),end('EQ'),end('E')],
  paths:[['S','F','U','G','P','EP'],['F','E'],['G','Q','EQ'],['PS','PE'],['QS','QE']],stimuli:st},
 // the same nested joins below two splits: the Closing rows should be met here
 splitJoin:{elements:[start('S'),u('U'),g('O'),g('I'),g('J'),g('J3'),end('E'),throwing('M1','none'),throwing('M2','none'),throwing('M3','none')],
  paths:[['S','U','O','I','M1','J','J3','E'],['I','M2','J'],['O','M3','J3']],stimuli:st},
 // the smallest join with a third resumption beside it, no enclosing block
 joinBeside:{elements:[start('S'),g('F'),u('U'),end('X',throws('A')),g('I'),c('C1'),c('C2'),c('C3'),g('J'),end('E'),end('E3')],
  paths:[['S','F','U','X'],['F','I','C1','J','E'],['I','C2','J'],['F','C3','E3']],stimuli:st},
 // a loop beside a thrower outside it
 loopBeside:{elements:[start('S'),g('F'),u('U'),g('G'),end('X',throws('A')),scope('P','embedded',{}, {multiInstance:loop({outputDataItem:null})}),start('PS',null,[],'P'),g('PG','P'),end('PE','none','P'),end('PF','none','P'),end('E'),c('C1'),end('E1')],
  paths:[['S','F','U','G','P','E'],['G','X'],['F','C1','E1'],['PS','PG','PE'],['PG','PF']],stimuli:st},
 // a loop whose instances throw a Signal nobody hears
 loopUnheard:{elements:[start('S'),g('F'),u('U'),scope('P','embedded',{}, {multiInstance:loop({outputDataItem:null})}),start('PS',null,[],'P'),end('X1',throws('B'),'P'),end('E'),c('C1','A'),end('E1')],
  paths:[['S','F','U','P','E'],['F','C1','E1'],['PS','X1']],stimuli:st},
 // two catches before one join, nothing else
 twoCatches:{elements:[start('S'),g('F'),u('U'),end('X',throws('A')),g('I'),c('C1'),c('C2'),g('J'),end('E')],
  paths:[['S','F','U','X'],['F','I','C1','J','E'],['I','C2','J']],stimuli:st},
};
