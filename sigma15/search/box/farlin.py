"""largest value without kernels on triangles with all sides >= R, T40 and T70, and the parts at the worst"""
import sys; src=open('box/train2.py').read().split("if __name__=='__main__'")[0]
for T in ('T40.pt','T71.pt'):
    sys.argv=['x',T,'box/t0.pt','0','x']; g={}; exec(src,g); torch=g['torch']; torch.manual_seed(1)
    for R,R2 in ((9,14),(14,20),(20,28),(28,56)):
        with torch.no_grad():
            C=R+(R2-R)*torch.rand(400000,3).double(); C[:100000]=C[:100000,:1]; C[100000:200000,1]=C[100000:200000,0]; C=C[g['ok'](C)]; v=torch.cat([g['lin'](c) for c in C.split(100000)]); j=v.argsort(descending=True)[:2000]; A=C[j]; w=v[j]
            for _ in range(30):
                B=(A+10**(-.5-3*torch.rand(len(A),1).double())*torch.randn_like(A)).clamp(min=R,max=R2); B=torch.where(g['ok'](B)[:,None],B,A); x=g['lin'](B); m=x>w; A=torch.where(m[:,None],B,A); w=torch.where(m,x,w)
            k=w.argmax(); c=A[k]; S=sum(float(__import__('numpy').interp(float(q),g['G1'].numpy(),g['S1'].numpy())) for q in c); print(T,'sides %g-%g: worst %.2f at'%(R,R2,w[k]),c.numpy().round(3),'= const+sides %.2f + corners %.2f; median of random %.2f'%(g['C1']+S,float(w[k])-g['C1']-S,v[200000:].median()),flush=True)
