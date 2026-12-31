"""test_reg.py r f n nu ns sr uh : are the hints of all pieces of the bins of gen_bin2.py accepted by Lean (region2OK), N and M; env LIB: folder of the Lean files, MAX: number of boxes"""
import sys,os; LIB=os.environ.get('LIB','Sigma15'); MAX=int(os.environ.get('MAX','240')); a=sys.argv; sys.argv=a[:1]; sys.path[:0]=['exact/int']; import files as F,gen_bin2 as G2,gen2,gen,loss2,ck; from concurrent.futures import ProcessPoolExecutor
r,f=map(float,a[1:3]); n,nu,ns,sr,uh=map(int,a[3:8]); C=loss2.cell(r,f)
def one(b): s={}; return gen2.region2(b,C,n,s),s
J=[(l,j,P.kind,i) for l,j,B,_ in loss2.bins2(nu,ns,sr,uh) for P in B.L for i in (0,1)]; Q=[b for l,j,B,_ in loss2.bins2(nu,ns,sr,uh) for P in B.L for b in G2.boxes(P)]
if len(Q)>MAX: k=len(Q)//MAX+1; J,Q=J[::k|1],Q[::k|1]
with ProcessPoolExecutor(6) as PO: H=list(PO.map(one,Q,chunksize=4))
print(a[1:],len(Q),'boxes, trivial:',[j for j,h in zip(J,H) if not h[0][0]][:20]); T=[(q,h[0],j) for q,h,j in zip(Q,H,J) if h[0]]
o=F.eva([f'import Solutions.{LIB}.NumFinS',f'import Solutions.{LIB}.NumTabV'],[f'def C : Cell := {gen.cellL(C)}',f'def AN : ℕ := {gen.ann(C):#x}',f'def F : Fmt := mkFmt {n} 128','def bs : List (Box × RegH) := ['+',\n'.join(f'({gen.boxL(q) if hasattr(q,"a1") else 0}, {gen.regL(h)})' for q,h,_ in T)+']','#eval IO.println (toString (bs.map fun x => if region2OK tabV x.1 C F AN x.2 && s4OK F (region2 tabV x.1 C F x.2) && Nat.ble x.2.cnt 512 then 1 else 0))'])
v=o.replace('\n',' ').strip('[] ').split(','); print(len(v),'refused:',[j for x,(_,_,j) in zip(v,T) if x.strip()!='1'],o[:300] if 'error' in o else '')
