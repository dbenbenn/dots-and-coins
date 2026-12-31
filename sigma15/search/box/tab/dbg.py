import sys,os; import numpy as np,torch; sys.argv=['x','box/tab/g2/T.pt','box/tab/g2/t8.pt','0','x']; os.environ['NODES']='old'; os.environ['SLOSS']='.5'; q={}; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); torch.set_num_threads(4)
P=torch.tensor([[37.,21.181641,15.818359],[42.257812,21.132813,21.125],[42.3125,21.183595,21.128906],[37.015625,21.25,15.765626],[54.,24.,30.],[1.97855643,1.97152556,.00703087]],dtype=torch.float64)
with torch.no_grad():
    v=(q['ker'](P)+q['lin'](P)).numpy(); print('Phi',v.round(3)); print('ker',q['ker'](P).numpy().round(3)); z=np.load('box/tab/g2/t8.hard.npz')['C']; s=np.sort(z,1); flat=(s[:,2]>s[:,0]+s[:,1]-1e-3); print('flat triangles in the hard set',flat.sum(),'with smallest side above 10:',(flat&(s[:,0]>10)).sum())
    # exact kernel at the corners of the last point vs chord
    Q=q['L']*q['mask'][:,:,None]; M=(Q@Q.transpose(1,2)).double(); i,a=q['hat'](P); W=q['B']+1; mo=q['modes'].double()
    for k in range(3):
        x,y=(k+1)%3,(k+2)%3; R=P[5]; u=((R[x]**2+R[y]**2-R[k]**2)/(2*R[x]*R[y])).clamp(-1,1); th=torch.acos(u); ph=lambda j:(lambda e:(e.__setitem__(i[5,j]+1,1-a[5,j].double()),e.__setitem__(i[5,j]+2,a[5,j].double()),e)[2])(torch.zeros(W).double()); c=2*torch.einsum('i,mij,j->m',ph(x),M,ph(y)); h=th/np.pi*1024; g=lambda t:(c*torch.cos(mo*t)).sum(); k0=int(h); f=h-k0; d=np.pi/1024; print('corner',k,'step %.4f'%h,'exact %.4f chord %.4f; f"-corr at nodes %.4f'%(g(th),(1-f)*g(torch.tensor(k0*d))+f*g(torch.tensor((k0+1)*d)),float((c*mo**2*torch.cos(mo*k0*d)).sum()*d*d/8)))
