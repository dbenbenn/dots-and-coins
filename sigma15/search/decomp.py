import sys; sys.argv=['sur2.py','train','T33.pt','0','sur4.pt']; exec(open('sur2.py').read().split("opt=torch.optim")[0])
with torch.no_grad():
    C=torch.tensor([[3.9995,.06,3.9994],[4.,.07,4.0002],[3.2898,3.0091,1.464],[6.7182,5.464,3.2911],[4.,.3,4.],[3.9,.06,3.9]]); R=corner(C); v=torch.tensor(pv(R.numpy())); e=(Tv(R,Q,Z)-v).reshape(3,-1).T; b=base(C); k=ker(C)
    for i in range(len(C)): print(C[i].tolist(),'exact share %.2f certificate %.2f exact Phi %.2f | loss per corner'%(b[i],k[i],b[i]+k[i]),e[i].numpy().round(2),'exact pair terms',v.reshape(3,-1).T[i].numpy().round(2))
