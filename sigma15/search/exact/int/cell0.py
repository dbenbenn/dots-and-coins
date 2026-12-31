"""cell0.py : one bin on the first cell of distances (NumZCCS.lean): hints, the stored strings (Lean), the kernel check and the theorem cellCD0_ok.
  UH=.. ./py exact/int/cell0.py rc rho n nu ns l j        (cell [rc - rho, rc + rho] / 2^28; prints the charges of the points near an edge; output /tmp/cell0_*.lean)"""
import sys; sys.path[:0]=['exact/int']; from files import *; import files,gen0; LIB=os.environ.get("LIB","Sigma15"); files.IM=IM=lambda *a:[f"import Solutions.{LIB}."+x for x in a]
def hint0(P,rc,rho):
    """hints of N (box or area, whichever charges less) and of the directions"""
    b,bM=boxes(P); hs,he,nb,m=gen0.region0(b,rc,rho); s=gen0.strip0(rc+rho,P.uh,P.v0) if P.v0 else 1<<20; q=s<m; k=gen0.region0(bM,rc,rho)
    return f'⟨{hs}, {he}, {"true" if q else "false"}, {0 if q else nb}, {min(s,m)}⟩',f'⟨{k[0]}, {k[1]}, false, {k[2]}, {k[3]}⟩',min(s,m)/2**20,k[3]/2**20
def main():
    rc,rho,n,nu,ns,l,j=map(int,sys.argv[1:8]); R=bins(nu,ns); B=next(x[2] for x in R if x[:2]==(l,j)); V=[(x[2].V0,x[2].V1) if x[2] else (0,x[3]) for x in R]; H=[hint0(P,rc,rho) for P in B.L]; a,L,e=gc.args(B)
    print(len(B.L),'pieces, weight and charges (N, M):',*[f'{P.w/65536:.3f} {h[2]:.4f} {h[3]:.4f};' for P,h in zip(B.L,H)]); print('charge of the bin: N %.5f M %.5f'%tuple(sum(P.w*h[i] for P,h in zip(B.L,H))/65536 for i in (2,3)))
    d=[f'def g : GridD := ⟨{L0}, {ns}, {36*ns}, {nu}, {256//nu}, [{", ".join(map(str,V))}]⟩',f'def B : BinC := ⟨{l}, {j}, {L}, {B.ew}, {B.et}, {B.V0}, {B.V1}⟩',f'def n : ℕ := {n}',f'def C : Cell := mkCell {rc} {rho}',f'def h : List Reg0H := [{", ".join(x[0] for x in H)}]',f'def m : List Reg0H := [{", ".join(x[1] for x in H)}]']
    ev=d+[STORE,'def F : Fmt := mkFmt n 128','def e : ℕ := B.ew * F.T / 1073741824 + 1','def LN := (B.P.zip h).map fun x => (x.1.b, x.1.w, nearNC C x.1 x.2, x.2)','def LM := (B.P.zip m).map fun x => (x.1.bM, x.1.w, nearMC C x.1 x.2, x.2)',
        '#eval IO.println s!"({pieces0OK tabV C F LN}, {store F ((mixC0 tabV C F LN).sharp F e B.et)})"','#eval IO.println s!"({pieces0OK tabV C F LM}, {store F (S4.diff F ((mixC0 tabV C F LM).sharp F e B.et) ((mixC0 tabV C F LN).sharp F e B.et))})"']
    o=eva(IM('NumZCC','NumTabV'),ev); v=re.findall(r'\((true|false), (\d+)\)',o); print([x[0] for x in v],o[:600] if len(v)!=2 else '')
    if len(v)!=2: return
    s=lambda z,i:[(z>>(64*k))%2**64>>i[0]&(1<<i[1])-1 for k in range(n)]; N,D=[int(x[1]) for x in v]; print('in tiles: N sums m0 %.2f m1 %.2f rs %.3f; D rs %.3f'%(sum(s(N,(0,13)))/4096,sum(s(N,(13,13)))/4096,sum(s(N,(45,19)))/4096,sum(s(D,(45,19)))/4096))
    P='tabV n C B h m N D'; b=d+[f'def N : ℕ := {N:#x}',f'def D : ℕ := {D:#x}','theorem c : B.chk tabV g = true := by decide +kernel','theorem hn : fmtRC n = true := by decide +kernel',f'theorem hC : C.OK0 := cellRC0_ok (rc := {rc}) (rho := {rho}) (by decide +kernel)','theorem s : cellCD0 tabV n C B h m N D = true := by decide +kernel',f'def t := cellCD0_ok tabV_ok c hC hn s','#check t','#print axioms t']
    p=f'/tmp/cell0_{"_".join(sys.argv[1:8])}.lean'; open(p,'w').write('\n'.join(IM('NumZCC','NumTabV')+OPT+['set_option Elab.async false','set_option profiler true','namespace SigmaFifteen.Num.Z0']+b+['end SigmaFifteen.Num.Z0'])+'\n'); o=lean(p); print(re.findall('type checking took.*',o),*re.findall('error.*',o)[:3]); print(o[o.find('t :'):][-900:] if 't :' in o else o[-900:])
if __name__=='__main__': main()
