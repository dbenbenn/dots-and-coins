"""gendat.py OUT.lean MODULE-NAMESPACE KIND z..: Lean data of the series of part B and of the pair series KIND (E, J) at the nodes z (data/one-series.txt, data/pair-KIND-z.txt)"""
import sys,os; H=os.path.dirname(os.path.abspath(__file__))+'/../data/'
out,ns,K=sys.argv[1:4]; zs=sys.argv[4:]
def one():
    f=open(H+'one-series.txt').read().split('\n'); i=0; r={}
    while i<len(f) and f[i].strip():
        a,c0,n=f[i].split(); n=int(n); r[a]=(int(c0),[tuple(map(int,l.split())) for l in f[i+1:i+1+n]]); i+=n+1
    return r
o=one(); assert [a for a,_ in o['S'][1]]==[a for a,_ in o['B'][1]]
def enc(v):
    v+=56**7//2; assert 0<=v<56**7; s=''
    for _ in range(7): s+=chr(36+v%56); v//=56
    return s
D=[]
for z in zs:
    L=[tuple(map(int,l.split())) for l in open(H+'pair-%s-%.4f.txt'%(K,float(z))) if l.strip()]; assert L[0][:2]==(0,0); D.append((L[0][2],L[1:]))
Ns=sorted({a for _,d in D for a,_,_ in d}); NM=max(m for _,d in D for _,m,_ in d); ix={a:i for i,a in enumerate(Ns)}
f=open(out,'w'); f.write('import Solutions.Sigma15R.BesC\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace SigmaFifteen.Bes.%s\n'%ns)
for a,n in (('S','lS'),('B','lB')): f.write('def c%s : Int := %d\ndef %s : List (Nat × Int) := decP "%s"\n'%(a,o[a][0],n,''.join(enc(a)+enc(b) for a,b in o[a][1])))
f.write('def NM : Nat := %d\ndef Ns : List Nat := %s\ndef p : List Int := %s\n'%(NM,Ns,[c for c,_ in D]))
for i,(_,d) in enumerate(D):
    v=[0]*(len(Ns)*(NM+1))
    for a,m,c in d: v[ix[a]*(NM+1)+m]+=c
    f.write('def A%d : Array Int := decS "%s"\n'%(i,''.join(map(enc,v))))
f.write('def A : Array (Array Int) := #[%s]\ndef P : Pr := mkPr NM Ns p A\n'%','.join('A%d'%i for i in range(len(D))))
f.write('end SigmaFifteen.Bes.%s\n'%ns)
