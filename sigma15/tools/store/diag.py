"""diag.py CERT.pt STATE.pt DIR [K0] [side] : the whole triangle check of Lean on a state of the tables and a certificate at the target 0, without proof: numbers of triples, list of the failing ones DIR/fail.npy (merged cells i j k and their ranges).
Runs mkstore, mkdata, mkcert if DIR has no store of this state; 2 minutes for the store, 3 to 5 for the check (8 threads). The merged nodes are 0 and the union of the nodes of the certificate and of T."""
import sys,os,re,json,subprocess,numpy as np
H=os.path.dirname(os.path.abspath(__file__)); ce,st,D=[os.path.abspath(x) for x in sys.argv[1:4]]; k0=int(sys.argv[4]) if len(sys.argv)>4 else 10; os.makedirs(D+'/src',exist_ok=True); py=sys.executable
def sh(*a): subprocess.run(a,check=True)
def runs_():          # SRUN = directory with the proved runs of S (runs.bin, runs1.bin, oleans): their very modules StoreRuns, StoreRuns1 are used, after a comparison of the numbers
    if (S:=os.environ.get('SRUN')):
        for x in ('runs','runs1'): assert open(S+'/%s.bin'%x,'rb').read()==open(D+'/%s.bin'%x,'rb').read(),x+'.bin is not what was proved'
        for f in os.listdir(S):
            if f.endswith('.olean'): sh('ln','-f',S+'/'+f,D+'/lib/'+f) if os.stat(S).st_dev==os.stat(D).st_dev else sh('cp','-p',S+'/'+f,D+'/lib/'+f)
    else: sh(H+'/run.sh',D,'StoreRuns','olean'); sh(H+'/run.sh',D,'StoreRuns1','olean')
stamp='%s %d'%(st,os.stat(st).st_mtime_ns)
if not (os.path.exists(D+'/stamp') and open(D+'/stamp').read()==stamp):
    if os.path.exists(D+'/stamp'): os.remove(D+'/stamp')
    if os.path.isdir(D+'/lib'): [os.remove(D+'/lib/'+f) for f in os.listdir(D+'/lib') if f.startswith('Store')]
    sh(py,H+'/mkstore.py',st,D,os.environ.get('NB','64')); sh(H+'/mkdata.sh',D,'6'); open(D+'/stamp','w').write(stamp)
if not os.environ.get('PARSE'): sh(H+'/libsto.sh',D+'/libsto.so'); sh(py,H+'/mkcert.py',ce,os.environ.get('SIDE',st+'.side.npz'),D,*sys.argv[5:]); runs_(); sh(H+'/run.sh',D,'StoreCert','olean')
if os.environ.get('NOCHECK'): sys.exit(0)          # only the store and the certificate (cyc2.sh)
open(D+'/src/Diag.lean','w').write('import StoreCert\nopen SigmaFifteen.Sto Data SigmaFifteen.Tri.K\ndef go : IO Unit := do\n  let I := cert\n  IO.println s!"chk {I.chk}, okV {okV I.X I.V runs1}"\n  diags (dat raw.tab I) %d ((List.range (I.X.size - 2)).map (· + 1))\n#eval go\n'%k0)
if not os.environ.get('PARSE'): o=subprocess.run([H+'/run.sh',D,'Diag'],capture_output=True,text=True); open(D+'/diag.txt','w').write(o.stdout+o.stderr)          # PARSE=1: only read the last output again
t=np.zeros(6,int); F=[]; ms=0
for l in open(D+'/diag.txt').read().split('\n'):
    if l.startswith('i '): t+=np.array(re.search(r'\[(.*)\]',l).group(1).split(','),int); ms+=int(l.split()[-2])
    elif l.startswith('FAIL'): F+=[tuple(map(int,x.replace('(','').split(','))) for x in re.findall(r'\((\d+, \(\d+, \d+)\)\)',l)]
    elif l: print(l)
b=np.fromfile(D+'/cert.bin',np.int64); X=b[5+b[1]:5+b[1]+b[3]]/2**28; F=np.array(F,int).reshape(-1,3); np.savez(D+'/fail.npz',ijk=F,lo=X[F],hi=X[F+1])
print('triples: empty %d, quick %d, tree %d, FAILED %d; thin pieces: good %d, FAILED %d; %.0f s'%(*t,ms/1000)); print('failing triples of cells',len(F),'-> fail.npz (ijk, lo, hi)')
for f in F[::max(1,len(F)//12)]: print(' ',f,' '.join('%.4f..%.4f'%(X[i],X[i+1]) for i in f))
