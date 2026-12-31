# mkbins.py "nu ns SR UH" ... : bins as plain numbers for the evaluator Ev.lean (no proof): line 1: nu ns pieces; line 2: V0 V1 of all (l, j); then a line per bin
import sys,os,re,time; sys.path[:0]=['exact/int']; import ck; FI=int(os.environ.get('FINE','1')); ck.NA*=FI; ck.TU=0; ck.STEP=round(2*ck.math.pi*2**40/ck.NA)          # FINE: finer angles for the geometry (prototype; run with python -O)
from concurrent.futures import ProcessPoolExecutor
EY=float(os.environ.get("EY","3e-4")); TAGX=('f%d'%FI if FI>1 else '')+('' if EY==3e-4 else 'e%d'%round(-10*ck.math.log10(EY))); D=os.environ.get('GDIR','/tmp/sigma15-native/gen')
def one(a):
    nu,ns,SR,UH=map(int,a.split()); f=f'{D}/B{nu}_{ns}_{SR}_{UH}'+TAGX+'.txt'
    if os.path.exists(f): return
    import gen_col as gc,gen_bin as gb; w=256*FI//nu; ld=36*ns; out=[]; V=[]; k=0; t=time.time()
    for l in range(12*ns):
        for j in range(nu):
            B=gc.col(w*j,w*(j+1),l,ld,SR,min(UH*FI,w//2),EY)
            if B is None: V+=[0,gb.gapU(w*j,w*(j+1),ld+l,ld)]; continue
            V+=[B.V0,B.V1]; P=[]
            for p in B.L:
                b,bM,H=gc.boxes(p); P+=[str(int(x,0)) for x in re.findall(r'0x[0-9a-f]+|\d+',b)+re.findall(r'0x[0-9a-f]+|\d+',bM)]+[str(p.w)]; k+=1
            assert len(P)==21*len(B.L); out.append(' '.join([str(l),str(j),str(B.ew),str(B.et)]+P))
    open(f+'.t','w').write('\n'.join([f'{nu} {ns} {k}',' '.join(map(str,V))]+out)); os.replace(f+'.t',f); print(a,'pieces',k,'%.0fs'%(time.time()-t),flush=True)
if __name__=='__main__':
    sys.set_int_max_str_digits(0)
    with ProcessPoolExecutor(4) as Q: list(Q.map(one,sys.argv[1:]))
