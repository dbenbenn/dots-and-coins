"""gen2.py : hints of a region for NumU.lean (kinds 0 tangent, 1 regular, 2 / 3 crude; flags: canceled ends, swallowed arcs)"""
import sys; sys.path[:0]=['exact/int']; from gen import *; import ck2
NONE=(0,0,0,0)             # hints without lattice points: trivial strings
def region2(B,C,n,note=None):
    TU,ST=ck.TU,ck.STEP; T=TU//n; F=sorted(ck.annulus(C),key=idx); no=[l for l in F if ck.noarc(B,C,l)]; ns=set(no); X=[l for l in F if l not in ns]; rec={}; rg={}
    for l in X:
        o=ck2.kinds(B,C,l,n)
        if o is None: return NONE
        if o[0]==1:
            v={sg:list(w) for sg,w in o[1].items()}; s=0 if min(v[-1][0],v[1][0])>=NAH//4 else NAH
            for w in v.values(): w[0]+=s
            rec[l]=(1,v); rg[l]=ranges(v[-1])+ranges(v[1])
        elif o[0]==0:
            f0=math.atan2(-l[1]*math.sqrt(3),-l[0]) if l!=(0,0) else 0; M=o[1]; f1=math.atan2(B.Yy[0]/ck.ONE-l[1]*math.sqrt(3),B.Yx[0]/ck.ONE-l[0]); a=round(f1/(2*math.pi)*NAH); a+=NAH*(round((f0-f1)/(2*math.pi))); a+=0 if a>=NAH//4 else NAH
            rec[l]=(0,[a]); rg[l]=tan_rg(B,C,l,a,M,M[0])
        else: a0,a1,a2,a3,q=o[1]; s=0 if a0>=NAH//4 else NAH; rec[l]=(2 if q else 3,[a0+s,a1+s,a2+s,a3+s]); rg[l]=tuple(ST*(w+s) for w in (a0,a1,a2,a3))
    pos={l:i for i,l in enumerate(X)}; fl={l:[0,0] for l in X}; ptr={l:[511]*3 for l in X}; cnt=dict(cancel=0,gap=0,lens=0,swallow=0,crude=0)
    for a in X:
        for d in range(3):
            b=(a[0]+DIR[d][0],a[1]+DIR[d][1])
            if b not in pos: continue
            ptr[a][d]=pos[b]; ra,rb=rg[a],rg[b]; ca,cb=ra[0]+ra[3],rb[0]+rb[3]
            if cb+TU<ca: rb=tuple(v+TU for v in rb)
            elif ca+TU<cb: ra=tuple(v+TU for v in ra)
            if ra[3]>=rb[0]+TU or rb[3]>=ra[0]+TU: return NONE                          # may meet at both ends
            if ra[3]<=rb[0] or rb[3]<=ra[0]: continue
            if rec[a][0]==1==rec[b][0]:
                done=False
                for p,q,e,s,ce,cs in ((ra,rb,a,b,d+1,d+4),(rb,ra,b,a,d+4,d+1)):          # end of the first, start of the second
                    if p[1]<=q[0] and p[3]<=q[2]:
                        mid=(q[0]+q[1])<(p[2]+p[3])
                        if (q[1]<=p[2] or mid) and not fl[e][0] and not fl[s][1]: fl[e][0]=ce; fl[s][1]=cs; cnt['cancel']+=1; cnt['gap']+=q[1]>p[2]
                        else: cnt['lens']+=1
                        done=True; break
                if done: continue
            for p,q,x,c in ((ra,rb,a,d+1),(rb,ra,b,d+4)):
                if q[1]<=p[0] and p[3]<=q[2] and fl[x]==[0,0]: fl[x]=[c,c]; cnt['swallow']+=1; break
            else: cnt['crude']+=1
    H=0; R=[]
    for l in X:
        kd,v=rec[l]; h=idx(l)|kd<<14|fl[l][0]<<16|fl[l][1]<<19|ptr[l][0]<<22|ptr[l][1]<<31|ptr[l][2]<<40
        if kd==1: h|=hrec(v[-1][0],v[-1][1],0)<<49|hrec(v[1][0],v[1][1],0)<<174
        elif kd==0: h|=v[0]<<49
        else: h|=v[0]<<49|v[1]<<62|v[2]<<75|v[3]<<88
        R.append(h)
    if note is not None: note.update(arcs=len(X),kinds=[sum(rec[l][0]==k for l in X) for k in range(4)],none=len(no),**cnt)
    return len(X),sum(h<<(320*i) for i,h in enumerate(R)),len(no),sum(idx(l)<<(14*i) for i,l in enumerate(no))
def tan_rg(B,C,l,a,M,fc):          # 1 % wider than computed: Lean rounds more
    fc0,df,m,P,z,e=M; e=e*21//20+(1<<44); T=ck.TU; fc=fc0+T*round((a*ck.STEP-fc0)/T); hm=ck2.isq(max(m+P+abs(z)+e,0))+2; hl=max(0,ck2.isq(max(0,m-P-abs(z)-e))-1); hm+=hm//100; hl-=hl//100; df+=2000+df//20
    return fc-df-hm,fc+df-hl,fc-df+hl,fc+df+hm
