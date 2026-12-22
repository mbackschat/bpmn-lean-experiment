# scratch: Sub-Process S with a BOUNDARY compensation handler (task, Sub-Process with its own throw, or with inner work) holding compensable work, optionally wrapped and looped
import itertools,os,shutil; shutil.rmtree('g6',ignore_errors=True); os.makedirs('g6')
exec(next(l for l in open('../rev4/gen.py').read().split('\n') if l.startswith('def mi(')))
f=lambda i,a,b:f'<sequenceFlow id="{i}" sourceRef="{a}" targetRef="{b}"/>'
comp=lambda i:f'<intermediateThrowEvent id="{i}"><compensateEventDefinition id="{i}d"/></intermediateThrowEvent>'
def pair(s,h,handler): return f'{s}<boundaryEvent id="{h}B" attachedToRef="{h}"><compensateEventDefinition id="{h}Bd"/></boundaryEvent>{handler}'
def model(hk,wrap,loop,cut):
    task=pair('<userTask id="Task"/>','Task','<userTask id="Undo" isForCompensation="true"/>'); a='<association id="A1" associationDirection="One" sourceRef="TaskB" targetRef="Undo"/>'; first='Task'
    if wrap: task=f'<subProcess id="In"><startEvent id="InZ"/>{task}<endEvent id="InY"/>{f("i1","InZ","Task")}{f("i2","Task","InY")}{a}</subProcess>'; a=''; first='In'
    lp=mi('S','false').replace('bpmn:','') if loop else ''
    S=f'<subProcess id="S">{lp}<startEvent id="SZ"/>{task}<endEvent id="SY"/>{f("s1","SZ",first)}{f("s2",first,"SY")}{a}</subProcess>'
    if hk=='task': H='<userTask id="US" isForCompensation="true"/>'
    else:
        body='<userTask id="UT"/>'+(comp('UTh') if hk=='throw' else '')
        H='<subProcess id="US" isForCompensation="true"><startEvent id="UZ"/>'+body+'<endEvent id="UY"/>'+f('u1','UZ','UT')+(f('u2','UT','UTh')+f('u3','UTh','UY') if hk=='throw' else f('u2','UT','UY'))+'</subProcess>'
    main='<startEvent id="Z"/>'+pair(S,'S',H)+'<userTask id="W"/>'+comp('Throw')+'<userTask id="W2"/><endEvent id="Y"/>'+f('m1','Z','S')+f('m2','S','W')+f('m3','W','Throw')+f('m4','Throw','W2')+f('m5','W2','Y')+'<association id="A2" associationDirection="One" sourceRef="SB" targetRef="US"/>'
    if cut: main='<startEvent id="PZ"/><subProcess id="G">'+main+'</subProcess><endEvent id="PY"/>'+f('p1','PZ','G')+f('p2','G','PY')
    return f'<?xml version="1.0" encoding="UTF-8"?>\n<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsd="http://www.w3.org/2001/XMLSchema" id="D" targetNamespace="urn:r" expressionLanguage="urn:bpmn-lean:expression:simple-boolean:v1"><itemDefinition id="IS" itemKind="Information" structureRef="xsd:string" isCollection="false"/><itemDefinition id="IL" itemKind="Information" isCollection="true"/><process id="P" isExecutable="true"><property id="items" itemSubjectRef="IL"/>{main}</process></definitions>'
for c in itertools.product(('task','sub','throw'),(0,1),(0,1),(0,1)): open('g6/'+'_'.join(map(str,c))+'.bpmn','w').write(model(*c))
