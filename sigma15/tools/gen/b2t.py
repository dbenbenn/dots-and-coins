# b2t.py nu ns IN.bin OUT.txt (python -O, environment FINE as for IN): bins of genbins.py as plain numbers for the evaluators (format of mkbins.py)
import sys,os,struct; sys.path[:0]=['exact/int']; import ck; FI=int(os.environ.get('FINE','64')); ck.NA*=FI; ck.TU=0; ck.STEP=round(2*ck.math.pi*2**40/ck.NA)
import gen_bin as gb; sys.set_int_max_str_digits(0); M=1<<3360; SH=(0,1120,1280,2240,2400,2560); pk=lambda v:sum(x<<s for x,s in zip(v,SH))%M
nu,ns=map(int,sys.argv[1:3]); D=open(sys.argv[3],'rb').read(); d=struct.unpack('<%dq'%(len(D)//8),D); i=0; B={}; k=0
def box(b): x,y,q=b[:6],b[6:12],b[12:18]; n=lambda v:[-a for a in v]; return [pk(x),pk(y),pk(n(x)),pk(n(y)),b[18],b[19],b[21],pk(q),b[20],b[22]]
while i<len(d):
    l,j,ew,et,V0,V1,n=d[i:i+7]; i+=7; P=[]
    for _ in range(n): w=d[i+7]; P+=box(d[i+8:i+31])+box(d[i+31:i+54])+[w]; i+=54+7; i+=1+d[i]; k+=1
    B[l,j]=(ew,et,V0,V1,P)
ld=36*ns; w=256*FI//nu; V=[]; o=[]
for l in range(12*ns):
    for j in range(nu):
        b=B.get((l,j)); V+=[b[2],b[3]] if b else [0,gb.gapU(w*j,w*(j+1),ld+l,ld)]
        if b: o.append(' '.join(map(str,[l,j,b[0],b[1]]+b[4])))
open(sys.argv[4],'w').write('\n'.join([f'{nu} {ns} {k}',' '.join(map(str,V))]+o)); print(len(B),'bins',k,'pieces, ew %.1e et %.3f'%(max(b[0] for b in B.values())/2**30,max(b[1] for b in B.values())/2**30))
