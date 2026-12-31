"""cost2.py DIR: settings per class and level, and the cost of a state with strings computed by SxPMrg.strCK, in thread hours (times measured on a loaded machine, native/gen/out; interpolated in the distance; * in SET: not measured at that level).
`once`: every cell once per setting; `grid G`: runs of G x G groups of T cells, cells again in every run that uses them."""
import sys,os; os.environ.setdefault('CACHE','/tmp/sigma15-native/pr2cache'); os.makedirs(os.environ['CACHE'],exist_ok=True); sys.path[:0]=['box/tab',os.path.dirname(os.path.abspath(__file__))+'/../store']
import numpy as np; from grid import *; from rule import parts,opt as SET,MEAS,sec,T,jobs,GRIDS,width
def main(d):
    NS=np.load(d+'/NS.npy'); lev=np.maximum(np.load(d+'/lev.npy'),0); g=Grid(NS); K=g.K; P=[0,0.]; once={}; use={}; by={}; cnt={}
    for i in range(K):
        for j in range(i+1):
            c=cls(NS[i],NS[j]); l=int(lev[i,j]); u=setting(NS[i],NS[j],l); f,na,nu,ns=u[:4]; mo=u[6]; h=u[9] if len(u)>9 else f; S=SET(c,l); cnt[c,l]=cnt.get((c,l),0)+1
            w=lambda a,f:g.count(f)[a] if c!='A0' else int(np.ceil((NS[a+1]-NS[a]+(NS[0] if a==0 else 0))/width(c,f,NS[a])-1e-9)); n=w(i,f); k=w(j,h); J=jobs(nu,ns,mo); t=T[na]; N=n*k*(.5 if i==j and f==h else 1); P[0]+=N; P[1]+=N*(J*t[0]+t[1])/3.6e9
            for a,f_,m,ro in ((i,f,n,0),(j,h,k,1)):
                q=(c=='A0',f_,na,nu,ns,mo,parts(c,l,f_,ro),S['K'],S['tol'],a)
                if q not in once: once[q]=m*sec(NS[a],q[6],na,nu,ns,mo,S['K'],S['tol'])/3600; by[c]=by.get(c,0)+once[q]
                use.setdefault(q,[]).append((ro,j if ro==0 else i))
    print('| class | level | T pairs | grid | SR UH EY | angle cells | K | f X, k | f Y, k | dm | tol |\n|'+'---|'*11)
    for (c,l) in sorted(cnt):
        u=LAD[c][l]; f=u[0]; h=u[9] if len(u)>9 else f; S=SET(c,l); print(f"| {c} | {l}{'' if (c,l) in MEAS else '*'} | {cnt[c,l]} | {u[2]}x{u[3]} {u[6]} | {' '.join(map(str,GRIDS['G%d_%d'%(u[2],u[3])][2:]))} | {u[1]} | {S['K']} | {f}, {parts(c,l,f,0)} | {h}, {parts(c,l,h,1)} | {S['dm']} | {S['tol']} |")
    print('%.2f million pairs, products %.0f h'%(P[0]/1e6,P[1])); f3=lambda v:'strings %.0f h, strings of the bound %.0f h, together %.0f h'%(*v,v.sum())
    print('new strings by the class that needs them first:',{c:round(float(v.sum()),1) for c,v in by.items()})
    print('once:   ',f3(sum(once.values())))
    for G in (4,8,16): print('grid %2d: '%G,f3(sum(v*len({(x[1]*G//K,q[-1]*G//K) if x[0]==0 else (q[-1]*G//K,x[1]*G//K) for x in use[q]}) for q,v in once.items())))
if __name__=='__main__': main(sys.argv[1])
