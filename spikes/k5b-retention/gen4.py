# scratch: a compensable subject and a throw at any two levels of a container chain, levels with their own Compensation ESP,
# a handler that waits, and an interrupting Error ESP beside the throw that drops its run (interruptedScopeEnd = completed)
import itertools,os,shutil; shutil.rmtree('g4',ignore_errors=True); os.makedirs('g4')
f=lambda i,a,b:f'<sequenceFlow id="{i}" sourceRef="{a}" targetRef="{b}"/>'
def mi(i,seq): return (f'<bpmn:ioSpecification id="{i}io"><bpmn:dataInput id="{i}L" itemSubjectRef="IL" isCollection="true"/><bpmn:dataInput id="{i}I" itemSubjectRef="IS" isCollection="false"/><bpmn:inputSet id="{i}is"><bpmn:dataInputRefs>{i}L</bpmn:dataInputRefs><bpmn:dataInputRefs>{i}I</bpmn:dataInputRefs></bpmn:inputSet><bpmn:outputSet id="{i}os"/></bpmn:ioSpecification><bpmn:dataInputAssociation id="{i}da"><bpmn:sourceRef>items</bpmn:sourceRef><bpmn:targetRef>{i}L</bpmn:targetRef></bpmn:dataInputAssociation><bpmn:dataInputAssociation id="{i}db"><bpmn:sourceRef>{i}D</bpmn:sourceRef><bpmn:targetRef>{i}I</bpmn:targetRef></bpmn:dataInputAssociation><bpmn:multiInstanceLoopCharacteristics isSequential="{seq}"><bpmn:loopDataInputRef>{i}L</bpmn:loopDataInputRef><bpmn:inputDataItem id="{i}D" itemSubjectRef="IS" isCollection="false"/></bpmn:multiInstanceLoopCharacteristics>')
def build(chain,subj,hs,wrap):
    esc=''; n=len(chain)
    def level(k):
        nonlocal esc
        flows=[]; body=''; last=f'L{k}S'; tail=''
        def add(x,i):
            nonlocal body,last
            body+=x; flows.append(f(f'L{k}f{len(flows)}',last,i)); last=i
        if subj==k:
            s='<userTask id="Task"/><boundaryEvent id="TaskB" attachedToRef="Task"><compensateEventDefinition id="TaskBd"/></boundaryEvent><subProcess id="Undo" isForCompensation="true"><startEvent id="US"/><userTask id="UT"/><endEvent id="UE"/>'+f('u1','US','UT')+f('u2','UT','UE')+'</subProcess>'
            a='<association id="A1" associationDirection="One" sourceRef="TaskB" targetRef="Undo"/>'
            if wrap:
                loop=mi('In','false').replace('bpmn:','') if wrap=='mi' else ''
                add('<subProcess id="In">'+loop+'<startEvent id="InS"/>'+s+'<endEvent id="InE"/>'+f('in1','InS','Task')+f('in2','Task','InE')+a+'</subProcess>','In')
            else: add(s,'Task'); tail+=a
        if k<n:
            if chain[k]=='sp': add(f'<subProcess id="C{k+1}">{level(k+1)}</subProcess>',f'C{k+1}')
            else:
                esc+=f'<escalation id="Esc{k+1}" escalationCode="X{k+1}"/>'
                add(f'<intermediateThrowEvent id="R{k+1}"><escalationEventDefinition id="R{k+1}d" escalationRef="Esc{k+1}"/></intermediateThrowEvent>',f'R{k+1}')
                body+=f'<subProcess id="C{k+1}" triggeredByEvent="true">{level(k+1)}</subProcess>'
        else:
            body+='<parallelGateway id="Fork"/><intermediateThrowEvent id="Throw"><compensateEventDefinition id="Td"/></intermediateThrowEvent><endEvent id="TE"/><userTask id="Fail2"/><endEvent id="FE"><errorEventDefinition id="FEd" errorRef="Err"/></endEvent>'+f('x1','Fork','Throw')+f('x2','Fork','Fail2')+f('x3','Throw','TE')+f('x4','Fail2','FE')
            body+='<subProcess id="Cut" triggeredByEvent="true"><startEvent id="CuS"><errorEventDefinition id="CuD" errorRef="Err"/></startEvent><userTask id="CT"/><endEvent id="CuE"/>'+f('c1','CuS','CT')+f('c2','CT','CuE')+'</subProcess>'
            flows.append(f(f'L{k}fk',last,'Fork')); last=None
        if last is not None:
            body+=f'<userTask id="W{k}"/><endEvent id="L{k}E"/>'; flows.append(f(f'L{k}w',last,f'W{k}')); flows.append(f(f'L{k}e',f'W{k}',f'L{k}E'))
        if k in hs: body+=f'<subProcess id="H{k}" triggeredByEvent="true"><startEvent id="H{k}S"><compensateEventDefinition id="H{k}d"/></startEvent><endEvent id="H{k}E"/>{f(f"H{k}f",f"H{k}S",f"H{k}E")}</subProcess>'
        st=f'<startEvent id="L{k}S"'+(f' isInterrupting="false"><escalationEventDefinition id="L{k}d" escalationRef="Esc{k}"/></startEvent>' if k>0 and chain[k-1]=='esp' else '/>')
        return st+body+''.join(flows)+tail
    p=level(0)
    return f'<?xml version="1.0" encoding="UTF-8"?>\n<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsd="http://www.w3.org/2001/XMLSchema" id="D" targetNamespace="urn:r" expressionLanguage="urn:bpmn-lean:expression:simple-boolean:v1"><itemDefinition id="IS" itemKind="Information" structureRef="xsd:string" isCollection="false"/><itemDefinition id="IL" itemKind="Information" isCollection="true"/><error id="Err" errorCode="E"/>{esc}<process id="P" isExecutable="true"><property id="items" itemSubjectRef="IL"/>{p}</process></definitions>'
c=0
for n in range(1,4):
    for chain in itertools.product(('sp','esp'),repeat=n):
        for subj in range(n+1):
            for r in range(n+1):
                for hs in itertools.combinations(range(1,n+1),r):
                    for wrap in('','sp','mi'):
                        open(f"g4/{'-'.join(chain)}_s{subj}_h{''.join(map(str,hs)) or 'x'}_{wrap or 'flat'}.bpmn",'w').write(build(chain,subj,hs,wrap)); c+=1
print(c)
