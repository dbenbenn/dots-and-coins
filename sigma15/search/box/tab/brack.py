"""brack.py T.pt r/s/angle .. : lower and upper bracket (main part, main part + loss, very fine setting) of the pair term near an angle against T and T40"""
import sys,os; os.environ.update(DM='6',PN='4',CACHE='/tmp/u/cache'); sys.path[:0]=['box/tab']; ar=sys.argv[:]; from gram import *
sys.argv=["x",ar[1]]
exec(open('box/tab/why.py').read().split("P0=")[0].replace("A,B=","A_,B_=")); na=4096
for x in ar[2:]:
    r,s,t=map(float,x.split('/')); far=int(r>4); Z=Strings([cell(r,.03*h0(r)),cell(s,.03*h0(s))],na,32,4,far); 
    if True:
        M,L=Z.bound([0],Z,[1]); p,q=[(v-Z.c[i,0])/(Z.c[i,1]-Z.c[i,0]) for i,v in ((0,r),(1,s))]; m=((1-p)*(1-q)*M[0,0,0,0]+(1-p)*q*M[0,0,0,1]+p*(1-q)*M[0,0,1,0]+p*q*M[0,0,1,1]).numpy(); L=L[0,0].numpy(); k=t/2/np.pi*na; I=np.arange(na//2+1); f=lambda v,d:np.interp(k+d,I,v)
        print(x,'| main %s | loss %.2f | T %s | T40 %.2f'%(' '.join('%.2f'%f(m,d) for d in (-20,-4,0,4,20)),f(L,0),' '.join('%.2f'%A_(*[np.array([y]) for y in (r,s,max(0,t+d*2*np.pi/na))])[0] for d in (-20,-4,0,4,20)),B_(*[np.array([y]) for y in (r,s,t)])[0]),flush=True)
