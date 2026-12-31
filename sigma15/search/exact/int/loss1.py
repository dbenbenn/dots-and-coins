"""loss1.py r n,nu,ns,f,uh,sr ... : loss of the one-partner bound for the cell around r (unit 1e4 / area, as loss2.py; only the released errors rs count there). D in all bands of the rule below 3; also the part of D alone"""
import sys,os; sys.path[:0]=['exact/int']; import files as F,loss2; from concurrent.futures import ProcessPoolExecutor
if __name__=='__main__':
    _,K1=F.rule(); r=float(sys.argv[1])
    with ProcessPoolExecutor(int(os.environ.get('PROC','4'))) as PO:
        for c in sys.argv[2:]:
            n,nu,ns=map(int,c.split(',')[:3]); f=float(c.split(',')[3]); uh,sr=map(int,c.split(',')[4:6]); R=loss2.bins2(nu,ns,sr,uh); S,p=loss2.strings(PO,loss2.cell(r,f),n,R,ns,3); t=[0,0]; triv=0
            for l,j,B,_ in R:
                for a in (0,1):
                    k=(l,j) if a else (l,j,0); w=1e4*12*abs(K1[l//ns][a])/2**20*B.V1/2**40
                    if k in S: t[a]+=w*S[k][3].mean()
                    elif K1[l//ns][a]<0: triv+=w/2
            print(r,c,'pieces',p,'loss of N %.3f, of D %.3f, D not stored (trivial) %.3f'%(t[1],t[0],triv),flush=True)
