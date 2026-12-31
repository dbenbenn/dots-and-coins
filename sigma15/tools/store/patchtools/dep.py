import sys
I={}
for l in open('/tmp/sigma15-native/closure.txt'): m,*r=l.split(); I[m]=r
def clo(m):
    s=set(); st=[m]
    while st:
        x=st.pop()
        if x in s: continue
        s.add(x); st+=I.get(x,[])
    return s
T='/tmp/sigma15-native/'; a={l.split()[1]:l.split()[0] for l in open(T+'h.loc')}; c={l.split()[2]:l.split()[1] for l in open(T+'h2.bee') if l.startswith('SRUN')}
d=[k for k in c if a.get(k)!=c[k]]; C=clo('SAll'); print('differ',len(d),'; of these in the closure of SAll:',[k for k in d if k[:-6].replace('/','.') in C]); own=[m for m in C if m.startswith('Solutions.Sigma15')]; print('theory modules under SAll',len(own),'missing on the beelink copy',[m for m in own if m.replace('.','/')+'.olean' not in c][:9]); print([m for m in C if not m.startswith(('Mathlib','Lean','Init','Std','Batteries','Aesop','Qq','Plausible','ProofWidgets','ImportGraph','LeanSearch','Solutions','Definitions'))][:12])
