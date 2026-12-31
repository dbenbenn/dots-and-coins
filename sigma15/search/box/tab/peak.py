"""peak.py CLASS SETTING... : where the raise of far pairs is large: per pair and part count m the raise (largest over the parts and over the angle, mean over the angle), new computation"""
import sys; sys.path[:0]=['box/tab']; from state import *; s=State(sys.argv[1]); s.g.TT=torch.load(sys.argv[3]) if len(sys.argv)>3 else s.g.TT; f=lambda x:int(np.searchsorted(s.NS,x,'right')-1)
for st in eval(sys.argv[2]):
    for m in (1,4):
        o=[]
        def out(i,j,z): z=torch.where(z<-1e8,z*0,z); a=z.amax((0,1)); o.append((round(float(s.NS[i]),2),round(float(s.NS[j]),2),round(float(a.max()),2),round(int(a.argmax())*np.pi/1024,3),round(float(z.amax(-1).mean()),2),round(float(a.mean()),2),round(float(z.mean()),2)))
        P=sorted({(max(f(a),f(b)),min(f(a),f(b))) for a,b in ((50.25,50.3),(2.0,2.0),(2.001,2.0),(3.4642,3.4641),(5.2,5.2),(9.0,9.0),(1.0,1.0),(53.7,50.25),(50.3,44.8),(30,29.7),(20.1,20.1),(53.7,3.47),(24.3,12.1))}); s.g.log=lambda *a:0; s.g.raises(st,P,out,m=m); print(st,'parts',m,'| r, s, largest, at angle, mean over parts of the largest, mean over the angle, mean over all'); [print('   ',*x) for x in o]
