"""zone2.py : least whole-triangle budget -.3 - Phi for (r, s, c), r and s next to 2, over third sides c"""
import sys,os; sys.path[:0]=['box','.','exact']; import numpy as np,torch
q={}; sys.argv=['x','wZ.pt','cert/wB2.pt','0','x']; os.environ['NODES']='latt'; os.environ['TH']='6'; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q)
LL=q['L'].detach()*q['mask'][:,:,None]; M=LL@LL.transpose(1,2); c=np.geomspace(.001,.5,400)
for r,s in ((1.99999,1.99999),(1.999999,1.999999),(1.9999,1.9999),(1.9997,1.9997),(1.999,1.999),(1.997,1.997),(2.00001,1.99999),(2.0001,1.9999),(2.0001,2.0001),(2.001,1.999)):
    k=c>=abs(r-s); R=torch.tensor(np.stack([c*0+r,c*0+s,c],1)[k]).double()
    with torch.no_grad(): b=-.3-(q['ker'](R,M)+q['lin'](R)).numpy()
    print('(%g, %g):'%(r,s),'  '.join('c %.3f-%.3f: %.2f'%(x,y,b[(c[k]>=x)&(c[k]<=y)].min()) for x,y in ((.001,.002),(.002,.004),(.004,.008),(.008,.016),(.016,.03),(.03,.06),(.06,.12),(.12,.25),(.25,.5)) if ((c[k]>=x)&(c[k]<=y)).any()))
