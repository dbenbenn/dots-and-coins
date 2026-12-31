"""loss2.py r,s n,nu,ns,f[,uh,sr[,fy,uhy,sry]] ... (the last three: other step and pieces for s) (uh half width of the pieces, sr cuts by radius) : loss of the pair bound (env DB=0: far products only, DB=3: all) as the Lean checker makes it (bins of gen_bin.py, strings of ck2.py, stored rounding, factors of deriveS), without Lean;
prints the means over the angle by term, and a rough kernel time. TEST=1: compare the strings with those of the cell file Ca."""
import sys,os,pickle; sys.path[:0]=['exact/int']; import numpy as np, files as F, gen_bin2 as G2, ck, ck2, time
from concurrent.futures import ProcessPoolExecutor
def piece(a):
    P,C,n,D=a; z=G2.boxes(P) if hasattr(P,'kind') else F.boxes(P); R=[]
    for b in z[:1+D]:
        s=ck2.region(b,C,n); T=s.T; g=lambda x:[min(max(v,0),T) for v in x]; m0,m1=g(s.m0),g(s.m1); cut=[max(abs(a-c),abs(b_-d)) for a,b_,c,d in zip(s.m0,s.m1,m0,m1)]; R.append([np.array(x,float)/T for x in (m0,m1,s.dl,[r+c for r,c in zip(s.rs,cut)])])
    return R
def store(m0,m1,dl,rs):
    a,b=np.round(m0*4096),np.round(m1*4096); return a/4096,b/4096,np.ceil(dl*4096-1e-9)/4096,np.ceil(4096*rs+np.maximum(abs(4096*m0-a),abs(4096*m1-b))-1e-9)/4096
def h0(r): return max(2e-4,.0216*r) if r<.3 else min(.0054*r,.016)
def cell(r,f): h=h0(r)*f; return ck.Cell(r-h/2,r+h/2)
def mix(B,x,e,eta,i):
    z=[sum(P.w/65536*y[i][k] for P,y in zip(B.L,x)) for k in range(4)]; sp=z[2]+np.roll(z[2],1)+z[3]; hi=np.minimum(1,np.maximum(z[0],z[1])+sp); lo=np.maximum(0,np.minimum(z[0],z[1])-sp); z[3]=z[3]+np.minimum(e,eta*np.minimum(hi,1-lo)); return z
def strings(PO,C,n,R,ns=1,DB=0):
    """stored strings: (l, j) -> N, (l, j, 0) -> D (bands of the rule below DB)"""
    J=[(P,C,n,l<DB*ns) for l,j,B,_ in R for P in B.L]; H=iter(list(PO.map(piece,J,chunksize=4))); out={}
    for l,j,B,_ in R:
        x=[next(H) for _ in B.L]; e=B.ew/2**30*float(os.environ.get('EW','1')); eta=getattr(B,'eta',1.); N=mix(B,x,e,eta,0); out[l,j]=store(*N)
        if l<DB*ns: M=mix(B,x,e,eta,1); d0,d1=M[0]-N[0],M[1]-N[1]; out[l,j,0]=store(np.maximum(d0,0),np.maximum(d1,0),M[2]+N[2],M[3]+N[3]+np.maximum(0,np.maximum(-d0,-d1)))
    return out,len(J)
def fac(s):
    m0,m1,dl,rs=s; sp=dl+np.roll(dl,1)+rs; hi=np.minimum(1,np.maximum(m0,m1)+sp); lo=1-np.maximum(np.minimum(m0,m1)-sp,0); U=lambda v:np.roll(v,-1)
    d=np.maximum(np.maximum(U(hi)+lo-1,0),np.maximum(hi+U(lo)-1,0)); gr=np.maximum(d,np.roll(d,1)); gr0=np.maximum(abs(U(m0)-m0),abs(U(m1)-m1)); va=lambda h:np.min([c*c/64+(64-16*c)*h/64 for c in range(5)],0); cw=lambda h:np.min([(2.**(7+j)*h+2.**(7-j)*(1-h))/256 for j in range(8)],0)
    return dict(dl=dl,rs=rs,up=hi,gr=gr,gr0=gr0,va=np.minimum(va(hi),va(lo)),w=np.minimum(cw(hi),cw(lo)),wt=np.minimum(cw(np.minimum(1,hi+U(hi))),cw(np.minimum(1,lo+U(lo)))))
def loss(X,Y,R,ns,Kn):
    """by term; the products with D in keys D+term"""
    t={}
    for l,j,B,_ in R:
        for a in (0,1):
            for b in (0,1):
                k=Kn[l//ns][a][b]; ka,kb=[(l,j) if q else (l,j,0) for q in (a,b)]
                if not k or ka not in X or kb not in Y or (l,j,0) not in X and k>0: continue
                W=1e4*12*abs(k)/2**20*B.V1/2**40; x,y=fac(X[ka]),fac(Y[kb]); m=lambda u,v:x[u].mean()*y[v].mean(); p='' if a and b else 'D'
                for q,v in dict(cov=m('w','wt'),dist=m('dl','gr0'),rest=m('rs','up')+m('up','rs'),angle=m('gr','va')+m('gr','dl')).items(): t[p+q]=t.get(p+q,0)+W*v
    return t
def bins2(nu,ns,sr,uh):
    w=256//nu; R=[(l,j,G2.bin2(w*j,w*j+w,l,36*ns,sr,uh,float(os.environ.get('EY','3e-4'))),None) for l in range(12*ns) for j in range(nu)]; return [x for x in R if x[2]]
if __name__=='__main__':
    PO=ProcessPoolExecutor(int(os.environ.get('PROC','8'))); Kn,_=F.rule()
    if 'TEST' in os.environ:
        q=pickle.load(open('/tmp/Ca.pkl','rb')); R=[x for x in F.bins(16,1) if x[2]]; S,_=strings(PO,ck.Cell(q['r0'],q['r1']),512,R); W=0
        for l,j,B,_ in R:
            v=q['S'][l,j,1]; a=[(v>>(64*i))%2**64 for i in range(512)]; z=[np.array([(x>>o)%(1<<k) for x in a])/4096 for o,k in ((0,13),(13,13),(26,19),(45,19))]; W=max(W,max(abs(z[k]-S[l,j][k]).max() for k in range(4)))
        print('largest difference to the stored strings (units 1/4096): %.1f'%(W*4096)); sys.exit()
    r,s=map(float,sys.argv[1].split(','))
    for c in sys.argv[2:]:
        t0=time.time(); n,nu,ns=map(int,c.split(',')[:3]); f=float(c.split(',')[3]); os.environ['UH']=(c.split(',')+['99'])[4]; sr=int((c.split(',')+['99','1'])[5]) if c.count(',')>4 else 1; R=bins2(nu,ns,sr,min(int(os.environ['UH']),128//nu)); DB=int(os.environ.get('DB','0')); z=c.split(',')[6:]; fy,uy,sy=(float(z[0]),z[1],int(z[2])) if z else (f,os.environ['UH'],sr); X,p=strings(PO,cell(r,f),n,R,ns,DB); os.environ['UH']=uy; RY=bins2(nu,ns,sy,min(int(uy),128//nu)) if z else R; Y,py=strings(PO,cell(s,fy),n,RY,ns,DB); p=(p,py); t=loss(X,Y,R,ns,Kn); print((r,s),c,'bins',len(R),'pieces',p,{k:round(float(v),3) for k,v in t.items()},'loss %.3f'%sum(t.values()),'(%.0f s)'%(time.time()-t0),flush=True)
