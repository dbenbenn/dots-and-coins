"""sidelean.py OLD.side.npz NEW.side.npz : one-side means that cover Lean's own runs of S (lean/native/one/runs.py with fix.txt): where Lean's value is above 6.5 s + .5 (the allowance SLOSS = .5) between two neighbors of a grid point, s is raised by the excess / 6.5. Tested at every node of the runs."""
import sys; import numpy as np; sys.path.insert(0,'lean/native/one'); import runs
z=dict(np.load(sys.argv[1])); g,s=z['g'],z['s'].astype(float); R=runs.all_runs(); x=np.concatenate([(q[1]+2*q[0]*np.arange(len(q[2])))/2**25 for q in R]); v=np.concatenate([q[2] for q in R]); m=(x>=g[0])&(x<=g[-1]); x,v=x[m],v[m]
def exc(s): return v-6.5*np.interp(x,g,s)-.5
e=exc(s); i=np.clip(np.searchsorted(g,x,'right')-1,0,len(g)-2); up=np.zeros(len(g)); np.maximum.at(up,i,e); np.maximum.at(up,i+1,e); n=s+np.maximum(up,0)/6.5
print('nodes of the runs above the allowance: before %d of %d (largest %.3f), after %d (largest %.4f); grid points raised %d, by at most %.3f in Phi per side'%((e>0).sum(),len(e),e.max(),(exc(n)>1e-6).sum(),exc(n).max(),(up>0).sum(),up.max()*2/13)); z['s']=n; np.savez(sys.argv[2],**z)
