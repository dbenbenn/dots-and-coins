"""prune.py DIR CERT LEVEL : all hard triangles of DIR above LEVEL -> DIR/keep.hard.npz, the other files deleted (those named pool*, tiny* stay)"""
import sys,os,glob,numpy as np,torch; D,c,lv=sys.argv[1],sys.argv[2],float(sys.argv[3]); torch.set_num_threads(12); os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); os.environ['FARX']='0'
F=[f for f in glob.glob(D+'/*.hard.npz') if not os.path.basename(f).startswith(('pool','tiny'))]; R=np.concatenate([np.load(f)['C'].astype(np.float64) for f in F]); R=np.sort(R,1); R=R[np.unique(np.round(R,8).view('V24'),return_index=True)[1]]
sys.argv=['x',D+'/T.pt',c,'0','x']; q={}; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); R=torch.tensor(R).clamp(1e-6,56-1e-6); v=[]
with torch.no_grad():
    for k in range(0,len(R),200000): r=R[k:k+200000]; v.append(q['ker'](r)+q['lin'](r))
v=torch.cat(v); w=v>lv; print(len(F),'files',len(R),'triangles, kept',int(w.sum()),'largest %.3f'%v.max()); K=R[w].numpy(); [os.remove(f) for f in F]; np.savez(D+'/keep.hard.npz',C=K)
