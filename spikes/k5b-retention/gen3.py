# scratch: nests of containers around a compensable subject and a throw, with a racing writer. Every container is entered
# by an Escalation thrown just before it (Event Sub-Process) or by its flow (Sub-Process); no interruption, catalog bpmn-2.0.2.
import itertools,os,shutil; shutil.rmtree('g',ignore_errors=True); os.makedirs('g')
f=lambda i,a,b:f'<sequenceFlow id="{i}" sourceRef="{a}" targetRef="{b}"/>'
w=lambda i,v:f'<extensionElements><camunda:inputOutput><camunda:outputParameter name="outcome">{v}</camunda:outputParameter></camunda:inputOutput></extensionElements><startEvent id="{i}S"/><endEvent id="{i}E"/><sequenceFlow id="{i}F" sourceRef="{i}S" targetRef="{i}E"/>'
def assoc(x): return x
def build(chain,subj,hs,thr,inner):
    # chain: kinds from outside in, level 0 is the process; subj: level of the subject; hs: levels with their own Compensation ESP
    esc=''; n=len(chain)
    def level(k):
        nonlocal esc
        flows=[]; body=''; last=f'L{k}S'
        def add(x,i):
            nonlocal body,last
            body+=x; flows.append(f(f'L{k}f{len(flows)}',last,i)); last=i
        tail=''
        if subj==k:
            s='<userTask id="Task"/><boundaryEvent id="TaskB" attachedToRef="Task"><compensateEventDefinition id="TaskBd"/></boundaryEvent><subProcess id="Undo" isForCompensation="true">'+w('U','undone')+'</subProcess>'
            a='<association id="A1" associationDirection="One" sourceRef="TaskB" targetRef="Undo"/>'
            if inner: # the subject in a handlerless Sub-Process of its level
                s='<subProcess id="In"><startEvent id="InS"/>'+s+'<endEvent id="InE"/>'+f('in1','InS','Task')+f('in2','Task','InE')+a+'</subProcess>'; add(s,'In')
            else: add(s,'Task'); tail+=a
        if k<n:
            c=chain[k]
            if c=='sp': add(f'<subProcess id="C{k+1}">{level(k+1)}</subProcess>',f'C{k+1}')
            else:
                esc+=f'<escalation id="Esc{k+1}" escalationCode="X{k+1}"/>'
                add(f'<intermediateThrowEvent id="R{k+1}"><escalationEventDefinition id="R{k+1}d" escalationRef="Esc{k+1}"/></intermediateThrowEvent>',f'R{k+1}')
                body+=f'<subProcess id="C{k+1}" triggeredByEvent="true">{level(k+1)}</subProcess>'
        else:
            throw='<intermediateThrowEvent id="Throw"><compensateEventDefinition id="Td"/></intermediateThrowEvent>'
            body+='<parallelGateway id="Fork"/>'+throw+f'<subProcess id="Other">{w("O","other")}</subProcess><parallelGateway id="Join"/>'+f('x1','Fork','Throw')+f('x2','Fork','Other')+f('x3','Throw','Join')+f('x4','Other','Join')
            flows.append(f(f'L{k}fk',last,'Fork')); last='Join'
        body+=f'<userTask id="W{k}"/><endEvent id="L{k}E"/>'; flows.append(f(f'L{k}w',last,f'W{k}')); flows.append(f(f'L{k}e',f'W{k}',f'L{k}E'))
        if k in hs: body+=f'<subProcess id="H{k}" triggeredByEvent="true"><startEvent id="H{k}S"><compensateEventDefinition id="H{k}d"/></startEvent><endEvent id="H{k}E"/>{f(f"H{k}f",f"H{k}S",f"H{k}E")}</subProcess>'
        st=f'<startEvent id="L{k}S"'
        if k>0 and chain[k-1]=='esp': st+=f' isInterrupting="false"><escalationEventDefinition id="L{k}d" escalationRef="Esc{k}"/></startEvent>'
        else: st+='/>'
        return st+body+''.join(flows)+tail
    p=level(0)
    return f'<?xml version="1.0" encoding="UTF-8"?>\n<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:r">{esc}<process id="P" isExecutable="true"><property id="outcome" name="outcome"/>{p}</process></definitions>'
c=0
for n in range(0,4):
    for chain in itertools.product(('sp','esp'),repeat=n):
        for subj in range(n+1):
            for r in range(n+1):
                for hs in itertools.combinations(range(1,n+1),r):
                    for inner in(0,1):
                        name=f"{'-'.join(chain) or 'flat'}_s{subj}_h{''.join(map(str,hs)) or 'x'}_i{inner}"
                        open(f'g/{name}.bpmn','w').write(build(chain,subj,hs,None,inner)); c+=1
print(c)
