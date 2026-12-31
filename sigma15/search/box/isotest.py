import sys; sys.argv=['x','T40.pt','box/t5.pt','0','x']; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0]); torch.set_num_threads(6)
with torch.no_grad():
    M=L*mask[:,:,None]; M=M@M.transpose(1,2); W=[]
    for _ in range(8): A=sample(200000); v=ker(A,M)+lin(A); j=v.argsort(descending=True)[:4000]; B_,w=climb(A[j],12,M); W.append((B_,w))
    A=torch.cat([a for a,_ in W]); w=torch.cat([b for _,b in W]); j=w.argsort(descending=True)[:4000]; print('worst %.3f, 100th %.3f, 4000th %.3f'%(w[j[0]],w[j[100]],w[j[-1]])); print(A[j[:200:20]].numpy().round(3)); np.savez('box/iso.hard.npz',C=A[j].numpy())
