"""fresh.py T.pt CERT.pt N SEED : largest Phi over N fresh random triangles (sampler of train2.py), the best 2 % climbed 40 steps; independent of the exported tables and of the branch and bound"""
import sys,os; a_=sys.argv; sys.path.insert(0,'box'); sys.argv=['x',a_[1],a_[2],'0','x']; os.environ['NODES']='old'; os.environ['SLOSS']='.5'; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0]); torch.manual_seed(int(a_[4])); torch.set_num_threads(3)
with torch.no_grad():
    Q=(L*mask[:,:,None]); M=Q@Q.transpose(1,2); n_=0; best=-9; W=None
    while n_<int(a_[3]):
        C=sample(200000); v=torch.cat([ker(x,M)+lin(x) for x in C.split(5000)]); n_+=len(C); w=v.max().item(); j=v.argsort(descending=True)[:4000]; Y,y=climb(C[j],40,M); k=y.argmax()
        if y[k]>best: best=y[k].item(); W=Y[k].numpy()
        print(n_,'plain %.3f climbed %.3f; largest so far %.3f at %s'%(w,y[k],best,W),flush=True)
