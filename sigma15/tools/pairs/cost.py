"""cost.py DIR: cost of a state of the tables with the compiled pair checker (times of T2.lean, one thread). Reads box/tab, writes nothing there.
Per pair of C cells: jobs * PJ[n] + PC[n]; per string, cell and setting: transforms TR[n] for each role; per string, cell and number of tiles: strings of the bound from K = 4 times finer tiles SB[n].
jobs = strings, and one more per bin with a D string (diagonal form). Stored strings: the arcs of kcost.py, times MS milliseconds per arc (argument 2)."""
import sys,os,shutil,json; os.environ.setdefault('CACHE','/tmp/pr2cache'); sys.path[:0]=['box/tab']
import kcost; from kcost import *
shutil.copy(kcost.AF,'/tmp/arcs_pairs.json'); kcost.AF='/tmp/arcs_pairs.json'
T={512:(30,808,1266,2820),1024:(60,1632,2612,5430),2048:(135,3066,5486,10700),4096:(297,10598,13456,21990)}       # microseconds: per job, per pair, both transforms of a string, strings of the bound of a string
def t(n): return T[max(n,512)]
def run(NS,lev,ms):
    g=Grid(NS); K=g.K; D={}; P=[0,0.]; TR={}; ST={}; US={}; row=[]
    for i in range(K):
        for j in range(i+1): D.setdefault((cls(NS[i],NS[j]),int(lev[i,j])),[]).append((i,j))
    for (c,l),q in D.items():
        st=LAD[c][l]; f,na,nu,ns=st[:4]; mo=st[6]; h=st[9] if len(st)>9 else f; q=np.array(q); n,k=g.count(f),g.count(h)
        N=(n[q[:,0]]*k[q[:,1]]*np.where((q[:,0]==q[:,1])&(f==h),.5,1)).sum(); s=nst(nu,ns,mo); J=s+(s-nst(nu,ns,'F') if mo=='A' else 0); h_=N*(J*t(na)[0]+t(na)[1])/3.6e9; P[0]+=N; P[1]+=h_; row.append((h_,c,l,mo,st[:4],h,J,N))
        for i,j in q:
            u=setting(NS[i],NS[j],l); d2=u[7] if len(u)>7 else u[4]
            for a,f_,dm,m in ((i,f,u[4],n),(j,h,d2,k)):
                TR[c,l,f_,a]=m[a]*J*t(na)[2]/2/3.6e9 if i!=j else m[a]*J*t(na)[2]/3.6e9; ST[f_,na,nu,ns,mo,dm,a]=m[a]*s*t(na)[3]/3.6e9; US[f_,nu,ns,mo=='F',dm,a]=(m[a],f_,na,nu,ns,mo=='F',dm,a)
    ar=sum(m*arcs(max(NS[a],.003),f_,na,nu,ns,int(F),dm)*ms/1e3/3600 for m,f_,na,nu,ns,F,dm,a in US.values())
    for r in sorted(row,reverse=True)[:10]: print('%7.1f h  %s level %d mode %s %s, smaller %g, %d jobs, %9.0f pairs'%r)
    print('pairs of cells %.2f million, products %.0f h; transforms %.0f h; strings of the bound %.0f h; stored strings %.0f h at %g ms per arc (thread hours)'%(P[0]/1e6,P[1],sum(TR.values()),sum(ST.values()),ar,ms))
run(np.load(sys.argv[1]+'/NS.npy'),np.maximum(np.load(sys.argv[1]+'/lev.npy'),0),float(sys.argv[2]))
