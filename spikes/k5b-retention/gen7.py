# Handlers with structure of their own: compensable work, throws and Event Sub-Processes inside a boundary's handler.
import itertools,sys
out=sys.argv[1]
f=lambda i,a,b:f'<sequenceFlow id="{i}" sourceRef="{a}" targetRef="{b}"/>'
ce=lambda i:f'<compensateEventDefinition id="{i}"/>'; as_=lambda i,s,t:f'<association id="{i}" associationDirection="One" sourceRef="{s}" targetRef="{t}"/>'
def comp(k): return f'<userTask id="{k}"/><boundaryEvent id="{k}B" attachedToRef="{k}">{ce(k+"Bd")}</boundaryEvent><userTask id="U{k}" isForCompensation="true"/>',as_(k+'A',k+'B','U'+k)
def thr(t): return f'<intermediateThrowEvent id="{t}">{ce(t+"d")}</intermediateThrowEvent>'
def chain(p,steps,extra='',ass='',tag='subProcess',attr=''):
    ids=[p+'S']+[s[0] for s in steps]+[p+'E']
    return f'<{tag} id="{p}"{attr}><startEvent id="{p}S"/>'+''.join(s[1] for s in steps)+f'<endEvent id="{p}E"/>'+extra+''.join(f(f'{p}f{i}',a,b) for i,(a,b) in enumerate(zip(ids,ids[1:])))+ass+''.join(s[2] for s in steps)+f'</{tag}>'
mark=''
def esp(p,wait):
    return f'<subProcess id="{p}" triggeredByEvent="true"{mark}><startEvent id="{p}S">{ce(p+"Sd")}</startEvent>'+thr(p+'T')+(f'<userTask id="{p}W"/>' if wait else '')+f'<endEvent id="{p}E"/>'+f(p+'a',p+'S',p+'T')+(f(p+'b',p+'T',p+'W')+f(p+'c',p+'W',p+'E') if wait else f(p+'b',p+'T',p+'E'))+'</subProcess>'
def task(k): c=comp(k); return (k,c[0],c[1])
n=0
for mark,work,inner,own,sub in itertools.product(('',' isForCompensation="true"'),(0,1),(0,1),('','E','W'),('','q','qe')):
    steps=[]
    if work: steps.append(task('K'))
    if sub: steps.append(('Q',chain('Q',[task('L')],esp('QJ',0) if sub=='qe' else ''),''))
    if inner: steps.append(('HT',thr('HT'),''))
    steps.append(('HW','<userTask id="HW"/>',''))
    H=chain('H',steps,esp('HJ',own=='W') if own else '',attr=' isForCompensation="true"')
    A='<userTask id="A"/><boundaryEvent id="AB" attachedToRef="A">'+ce('ABd')+'</boundaryEvent>'+H; a=as_('AA','AB','H')
    for place in('proc','esp','gesp'):
        if place=='proc': body='<startEvent id="S"/>'+A+thr('T')+'<userTask id="Z"/><endEvent id="E"/>'+f('p1','S','A')+f('p2','A','T')+f('p3','T','Z')+f('p4','Z','E')+a
        else:
            G=chain('G',[('A',A,a)],esp('J',1))
            if place=='gesp': G=chain('O',[('G',G,''),task('M')],esp('OJ',0))
            top='O' if place=='gesp' else 'G'
            body='<startEvent id="S"/>'+G+thr('T')+'<userTask id="Z"/><endEvent id="E"/>'+f('p1','S',top)+f('p2',top,'T')+f('p3','T','Z')+f('p4','Z','E')
        open(f'{out}/{place}-{work}{inner}{own or "n"}{sub or "n"}{"-marked" if mark else ""}.bpmn','w').write('<?xml version="1.0" encoding="UTF-8"?>\n<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:r"><process id="P" isExecutable="true">'+body+'</process></definitions>'); n+=1
print(n)
