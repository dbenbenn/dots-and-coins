"""check.py DIR : random lookups of the Lean store (sample.npy of mkstore.py) against the exact values; needs DIR/lib from mkdata.sh and DIR/libsto.so from libsto.sh"""
import sys,json,numpy as np,subprocess,os
D=sys.argv[1]; q=np.load(D+'/sample.npy'); f=D+'/q.txt'; np.savetxt(f,q[:,:6],fmt='%d')
open(D+'/src/Chk.lean','w').write('''import Store
open SigmaFifteen.Sto Data
def main' : IO Unit := do
  let t0 ← IO.monoMsNow
  let R := raw; let n := (R.ix.size + R.tv.size + R.rz.size); let Q := R.tab
  let L := (← IO.FS.lines "%s").map fun l => ((l.splitOn " ").map String.toNat!).toArray
  let out := L.map fun q => s!"{Q.sp q[0]! q[1]!} {Q.tv q[0]! q[1]! q[4]!} {Q.rz q[0]! q[1]! q[2]! q[3]! q[4]!} {Q.mz q[0]! q[1]! q[2]! q[3]! q[4]! q[5]!}"
  IO.FS.writeFile "%s" ("\\n".intercalate out.toList)
  let t1 ← IO.monoMsNow
  let mut s := 0
  for A in [R.tv, R.rz] do for x in A do s := s + x.get.size
  let t2 ← IO.monoMsNow
  IO.println s!"{n} chunks; first lookups {t1 - t0} ms, decoding all {s} bytes {t2 - t1} ms"
#eval main'
'''%(f,D+'/a.txt'))
P=subprocess.run('cd ~/claude/prove2me_workspace && lake env printenv LEAN_PATH',shell=True,capture_output=True,text=True).stdout.strip()
r_=subprocess.run(['bash','-c','cd ~/claude/prove2me_workspace; time LEAN_PRIORITY=8 lean --root=%s/src --load-dynlib=%s/libsto.so %s/src/Chk.lean'%(D,D,D)],env=dict(os.environ,LEAN_PATH=P+':'+D+'/lib'),capture_output=True,text=True); print(r_.stdout,r_.stderr)
o=np.loadtxt(D+'/a.txt',dtype=np.int64); bad=(o[:,0]!=q[:,6]).sum(); ex=o[:,1:]-q[:,7:]
print('%d lookups; wrong number of parts %d; stored minus exact, unit 2^-16 (tv, raise, maximum): min'%(len(q),bad),ex.min(0),'mean',ex.mean(0),'max',ex.max(0)); assert bad==0 and ex.min()>-1e-3 and ex[:,0].max()<=1.001 and ex.max()<1500
