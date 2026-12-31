"""ckpair.py r f n nu : N strings of one cell of distances with ck.py on the full bands, compared with ideal.cpp; how often each test succeeds"""
import sys,os; os.environ['LIBR']='units'; sys.path[:0]=['exact','box','.','exact/int']; import pair; from pair import *; import ck, math, time
pi=ck.math.pi if "ck" in globals() else 3.141592653589793
def region(B,C,n):
    St=ck.Str_(n); F=ck.annulus(C); st={}; bad=0; rg={}
    for l in F:
        if ck.noarc(B,C,l): continue
        v={}
        for sg in (-1,1):
            h=ck.hend(B,C,l,sg)
            if h:
                k=ck.end(B,C,l,h[0],h[1],sg)
                if k is not None and k<St.T//4: v[sg]=(h[0],h[1],k)
        if len(v)==2:
            st[l]=v; f=lambda w:(w[0]*ck.STEP+4096*w[1][0],4096*sum(map(abs,w[1][1:]))+w[2]); (s,ds),(e,de)=f(v[-1]),f(v[1]); rg[l]=(s-ds,s+ds,e-de,e+de); continue
        # crude: outer and inner table angles
        f0=math.atan2(-l[1]*math.sqrt(3),-l[0]) if l!=(0,0) else 0; a0=round(f0/(2*pi)*ck.NA); step=1
        def srch(d,test):
            i=1
            while i<ck.NA//4 and not test(a0+d*i): i*=2          # doubling, then bisection
            if i>=ck.NA//4: return None
            lo,hi=i//2,i
            while hi-lo>max(1,step//2):
                m=(lo+hi)//2
                if test(a0+d*m): hi=m
                else: lo=m
            return a0+d*hi
        o=[srch(d,lambda a:ck.outside(B,C,l,a) and ck.side(B,C,l,a)==d) for d in (-1,1)]
        if None in o: print('no outer',l); bad+=1; continue
        inn=[a for a in range(o[0],o[1]+1,max(1,(o[1]-o[0])//24)) if ck.inside(B,C,l,a)]; S=ck.STEP
        if inn: rg[l]=(o[0]*S,inn[0]*S,inn[-1]*S,o[1]*S)
        else: rg[l]=(o[0]*S,o[1]*S,o[0]*S,o[1]*S)
    co={l:[1,1] for l in rg}
    for (x,y) in rg:
        for dx,dy in ((2,0),(1,1),(1,-1)) if B.lin or True else ():
            m=(x+dx,y+dy)
            if m not in rg: continue
            A,Bm,sh=(x,y),m,0; ra,rb=rg[A],rg[m]; ca,cb=sum(ra)/4,sum(rb)/4; t=round((ca-cb)/ck.TU)*ck.TU
            if ca>cb+t: A,Bm=Bm,A; ra,rb=rb,ra; t=-t
            rb=tuple(v+t for v in rb)
            if rb[0]>=ra[3]: continue
            if A in st and Bm in st and rb[1]<=ra[2] and ra[1]<=rb[0] and ra[3]<=rb[2]: co[A][1]-=1; co[Bm][0]-=1; St.run(1,0,0); St.shift=getattr(St,'shift',0); St.run(-1,0,t//ck.TU*n) if 0 else (St.run(-1,0,n) if t>0 else St.run(1,0,n) if t<0 else None); continue
            sl,s2,e1,eh=max(ra[0],rb[0]),max(ra[1],rb[1]),min(ra[2],rb[2]),min(ra[3],rb[3])
            if eh>sl: ck.ucrude(St,2,1,sl,s2,e1,eh)
    for l in rg:
        if l in st:
            if co[l][0]: ck.uend(St,co[l][0],*st[l][-1])
            if co[l][1]: ck.uend(St,-co[l][1],*st[l][1])
        else: ck.ucrude(St,1,-1,*rg[l])
    St.info=(len(F),len(rg),len(st),bad); return St
if __name__=='__main__':
    r,f,n,nu=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); c=cell(r,f*h0(r)); C=ck.Cell(*c); LI=ctypes.CDLL('./exact/int/ideal.so'); pair.LIB=LI
    for b in (range(nu) if len(sys.argv)<6 else [int(sys.argv[5])]):
        X,wt=strings(c,np.pi/6*b/nu,np.pi/6*(b+1)/nu,n,K=(1,1),P=8,DM=5); u0,u1=ck.NA//12*b//nu,ck.NA//12*(b+1)//nu
        for l in range(12):
            if wt[l]<1-1e-9 or l%int(os.environ.get('LS','1')): continue
            t=time.time(); B=ck.Box((u0+u1)//2,(u1-u0)//2,1+l/36,1+(l+1)/36); St=region(B,C,n); m=np.array(St.m0)/St.T; m1=np.array(St.m1)/St.T; dl=np.array(St.dl)/St.T; rs=np.array(St.rs)/St.T
            y0,y1=X['m0'][1,l].numpy(),X['m1'][1,l].numpy(); w=dl+X['dl'][1,l].numpy(); tol=w+np.roll(w,1)+rs+X['rs'][1,l].numpy()+1e-3
            print('bin',b,'band',l,'discs',St.info,'units',St.cnt,'loss',[round(v/St.T,2) for v in St.los],'max diff %.3f excess %.4f'%(abs(m-y0).max(),max((abs(m-y0)-tol).max(),(abs(m1-y1)-tol).max())),'dl %.2f (ideal %.2f) rs %.2f (ideal %.2f)'%(dl.sum(),X['dl'][1,l].sum(),rs.sum(),X['rs'][1,l].sum()),'%.1f s'%(time.time()-t),flush=True)
