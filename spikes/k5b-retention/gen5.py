# scratch: X is an Event Sub-Process (or Sub-Process) with its own Compensation ESP H; the subject in X is wrapped in w1 (and w2);
# an outer throw begins H after X completed, H's throw takes the records handed up inside X, an interrupting Error ESP cuts H.
import itertools,os,shutil; shutil.rmtree('g5',ignore_errors=True); os.makedirs('g5')
exec(next(l for l in open('../rev4/gen.py').read().split('\n') if l.startswith('def mi(')))
f=lambda i,a,b:f'<sequenceFlow id="{i}" sourceRef="{a}" targetRef="{b}"/>'
comp=lambda i:f'<intermediateThrowEvent id="{i}"><compensateEventDefinition id="{i}d"/></intermediateThrowEvent>'
def wrapped(ws):
    s='<userTask id="Task"/><boundaryEvent id="TaskB" attachedToRef="Task"><compensateEventDefinition id="TaskBd"/></boundaryEvent><subProcess id="Undo" isForCompensation="true"><startEvent id="US"/><userTask id="UT"/><endEvent id="UE"/>'+f('u1','US','UT')+f('u2','UT','UE')+'</subProcess>'
    a='<association id="A1" associationDirection="One" sourceRef="TaskB" targetRef="Undo"/>'; first='Task'
    for i,w in enumerate(reversed(ws)):
        n=f'In{i}'; loop=mi(n,'false').replace('bpmn:','') if w=='mi' else ''
        s=f'<subProcess id="{n}">{loop}<startEvent id="{n}Z"/>{s}<endEvent id="{n}Y"/>{f(n+"a",n+"Z",first)}{f(n+"b",first,n+"Y")}{a}</subProcess>'; a=''; first=n
    return s,a,first
def model(kind,ws,outer,mid):
    s,a,first=wrapped(ws)
    cut='<subProcess id="Cut" triggeredByEvent="true"><startEvent id="CuS"><errorEventDefinition id="CuD" errorRef="Err"/></startEvent><userTask id="CT"/><endEvent id="CuE"/>'+f('c1','CuS','CT')+f('c2','CT','CuE')+'</subProcess>'
    work='<parallelGateway id="Fork"/>'+comp('Throw')+'<endEvent id="TE"/><userTask id="Fail2"/><endEvent id="FE"><errorEventDefinition id="FEd" errorRef="Err"/></endEvent>'+f('x1','Fork','Throw')+f('x2','Fork','Fail2')+f('x3','Throw','TE')+f('x4','Fail2','FE')+cut
    esc='<escalation id="EscX" escalationCode="X"/>'
    if mid: # H's throw one Event Sub-Process further in
        esc+='<escalation id="EscM" escalationCode="M"/>'
        body='<intermediateThrowEvent id="RM"><escalationEventDefinition id="RMd" escalationRef="EscM"/></intermediateThrowEvent><userTask id="WH"/><endEvent id="HE"/>'+f('h1','HS','RM')+f('h2','RM','WH')+f('h3','WH','HE')+'<subProcess id="M" triggeredByEvent="true"><startEvent id="MS" isInterrupting="false"><escalationEventDefinition id="MSd" escalationRef="EscM"/></startEvent>'+f('m0','MS','Fork')+work+'</subProcess>'
    else: body=work+f('h1','HS','Fork')
    H='<subProcess id="H" triggeredByEvent="true"><startEvent id="HS"><compensateEventDefinition id="HSd"/></startEvent>'+body+'</subProcess>'
    st='<startEvent id="XS" isInterrupting="false"><escalationEventDefinition id="XSd" escalationRef="EscX"/></startEvent>' if kind=='esp' else '<startEvent id="XS"/>'
    X=f'<subProcess id="X"'+(' triggeredByEvent="true"' if kind=='esp' else '')+f'>{st}{s}<endEvent id="XE"/>{f("k1","XS",first)}{f("k2",first,"XE")}{H}{a}</subProcess>'
    go='<intermediateThrowEvent id="RX"><escalationEventDefinition id="RXd" escalationRef="EscX"/></intermediateThrowEvent>' if kind=='esp' else ''
    s1='RX' if kind=='esp' else 'X'
    G='<startEvent id="GS"/>'+go+X+'<userTask id="WG"/>'+comp('Outer')+'<userTask id="WG2"/><endEvent id="GE"/>'+f('g1','GS',s1)+f('g2',s1,'WG')+f('g3','WG','Outer')+f('g4','Outer','WG2')+f('g5','WG2','GE')
    p=G if outer=='p' else '<startEvent id="PS"/><subProcess id="G">'+G+'</subProcess><endEvent id="PE"/>'+f('p1','PS','G')+f('p2','G','PE')
    return f'<?xml version="1.0" encoding="UTF-8"?>\n<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsd="http://www.w3.org/2001/XMLSchema" id="D" targetNamespace="urn:r" expressionLanguage="urn:bpmn-lean:expression:simple-boolean:v1"><itemDefinition id="IS" itemKind="Information" structureRef="xsd:string" isCollection="false"/><itemDefinition id="IL" itemKind="Information" isCollection="true"/><error id="Err" errorCode="E"/>{esc}<process id="P" isExecutable="true"><property id="items" itemSubjectRef="IL"/>{p}</process></definitions>'
c=0
for kind in('esp','sp'):
    for r in range(3):
        for ws in itertools.product(('sp','mi'),repeat=r):
            for outer in('p','g'):
                for mid in(0,1):
                    open(f"g5/{kind}X_{'-'.join(ws) or 'flat'}_{outer}_m{mid}.bpmn",'w').write(model(kind,ws,outer,mid)); c+=1
print(c)
