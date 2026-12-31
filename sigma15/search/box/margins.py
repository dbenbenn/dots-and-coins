"""margins.py T CERT: the largest Phi found (sampling + climbing) by size of the triangle's sides"""
import sys; a=sys.argv; sys.argv=['x',a[1],a[2],'0','x']; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0]); torch.set_num_threads(4)
with torch.no_grad():
    Q=L*mask[:,:,None]; M=Q@Q.transpose(1,2)
    for lo,hi in ((9,10),(10,12),(12,14),(14,20),(20,30),(30,56)):
        N=150000; a=lo+(hi-lo)*rd(N).double(); w=rd(N)<.5; b=torch.where(w,side(N).clamp(max=hi),a+(rd(N).double()-.5)*2*torch.minimum(a-.01,4*rd(N).double())); b=b.clamp(1e-3,56); c=third(a,b); sm=rd(N)<.5; c=torch.where(sm,(a-b).abs()+rd(N).double()**3*2,c); C=torch.stack([a,b,c],1); C=C[ok(C)&(C.max(1).values<=56)]
        v=ker(C,M)+lin(C); j=v.argsort(descending=True)[:1500]; D,v2=climb(C[j],15,M); k=v2.argsort(descending=True)[0]; print('a side in [%g,%g]: sampled max %.2f, climbed %.2f at'%(lo,hi,v.max(),v2.max()),D[k].numpy().round(4),'median %.2f'%v.median(),flush=True)
