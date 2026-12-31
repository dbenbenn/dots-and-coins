"""loss_ideal.py r,s,budget f,na,nu[,ns] ... : loss of the pair bound (far, N N' only) with the strings of ideal.cpp, whole tiles, ranges from the decomposition, tangent lines for sqrt"""
import sys; A=sys.argv[1:]; sys.argv=['x','/dev/null']; exec(open('exact/int/cmp_simple.py').read()); import time
K4,DEC,TAN=0,1,1; pair.LIB=ctypes.CDLL('./exact/int/%s.so'%os.environ.get('RULE','ideal')); pair.LIB.setkp(int(os.environ.get('KP','0'))),pair.LIB.setcr(int(os.environ.get('CR','0'))) if 'KP' in os.environ else None; (pair.LIB.settg(int(os.environ.get('TG','1'))),pair.LIB.setpf(d(float(os.environ.get('PF','.5')))), pair.LIB.setks)[2](*map(int,os.environ['KS'].split(',')),d(0)) if 'KS' in os.environ else None; r,s,B=map(float,A[0].split(','))
for a in A[1:]:
    p=a.split(',')+['1']; f,na,nu,ns=float(p[0]),*map(int,p[1:4]); t=time.time(); M,L=bound(cell(r,f*h0(r)),cell(s,f*h0(s)),nu,na,8,far=True,ns=ns,K=(1,1),P=8,DM=5)
    print(os.environ.get('KP',os.environ.get('KS','')),'%.2f %.2f budget %.2f | %-12s'%(r,s,B,a),' '.join('%s %.2f'%(k,v.mean()) for k,v in L.items() if v.max()>0),'total %.2f main %.3f  %.0f s'%(sum(L.values()).mean(),M.mean(),time.time()-t),flush=True)
