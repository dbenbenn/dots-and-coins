"""pairfile.py r s f n nu OUT [half] : complete Lean file for one pair of cells (N N' in the full regions, trivial bound elsewhere): `pair_bound` with `grid_bins`.
half: half width of a cell per unit of f (default .008). BB: from a first run of Lean (#eval)."""
import sys,os,subprocess,re; sys.path[:0]=['exact/int']; from gen import *
r,s,f=map(float,sys.argv[1:4]); n,nu=map(int,sys.argv[4:6]); out=sys.argv[6]; rad=float(sys.argv[7]) if len(sys.argv)>7 else .008; W=os.path.expanduser('~/claude/prove2me_workspace')
C,C2=[ck.Cell(x-rad*f,x+rad*f) for x in (r,s)]; uh=128//nu; J=[]
for b in range(nu):
    for l in range(12):
        try: bl,arg=regionL(uh*(2*b+1),uh,36+l,37+l,36)
        except AssertionError: continue
        B=ck.Box(uh*(2*b+1),uh,(36+l)/36,(37+l)/36); h=[region(B,c,n) for c in (C,C2)]
        if None not in h: J.append((l,b,bl,arg,*map(regL,h)))
def text(BB,part):
    L=['import Solutions.Sigma15.NumMain','import Solutions.Sigma15.NumTabV','set_option maxRecDepth 1000000','set_option exponentiation.threshold 100000','set_option autoImplicit false','namespace SigmaFifteen.Num.Ex','open MeasureTheory SigmaFourteen Finset Tile Ends Arcs',f'def F : Fmt := mkFmt {n} 128',f'def C : Cell := {cellL(C)}',f'def C2 : Cell := {cellL(C2)}',f'def AN : ℕ := {ann(C):#x}',f'def AN2 : ℕ := {ann(C2):#x}']
    for (l,b,bl,arg,h,h2),v in zip(J,BB): L.append(f'def d{b}_{l} : BinD := ⟨{bl}, {arg.replace(" ",", ")}, {h}, {h2}, {v}⟩')
    if part==0:
        L+=['def mx (F : Fmt) (Z : ℕ) : ℕ := (List.range F.n).foldl (fun m i => max m ((Z >>> (F.w*i)) % 2^F.w)) 0','def val0 (d : BinD) : Bool × ℕ := (fun X Y => (regionOK tabV d.b C F AN d.H && regionOK tabV d.b C2 F AN2 d.H\', mx F (pairS F X (X.rev F) Y (Y.rev F)))) (derive F (region tabV d.b C F d.H)) (derive F (region tabV d.b C2 F d.H\'))']+[f'#eval val0 d{b}_{l}' for l,b,*_ in J]
    else:
        L+=['theorem hA : annOK C AN 16384 0 = true := by decide +kernel','theorem hA2 : annOK C2 AN2 16384 0 = true := by decide +kernel']
        L+=[f'theorem h{b}_{l} : binChk tabV C C2 F AN AN2 d{b}_{l} = true := by decide +kernel' for l,b,*_ in J]
        L+=['noncomputable def cert : ℕ × ℕ → Option BinD']+[f'  | ({l}, {b}) => some d{b}_{l}' for l,b,*_ in J]+['  | _ => none']
        L+=['theorem cert_ok : ∀ i, ∀ d, cert i = some d → Bin (Real.pi / 6 * i.2 / %d) (Real.pi / 6 * (i.2 + 1 : ℕ) / %d) (1 + (i.1 : ℕ) / 36) (1 + (i.1 + 1 : ℕ) / 36) = d.G.R ∧ binChk tabV C C2 F AN AN2 d = true := by'%(nu,nu),
            '  intro i d h','  unfold cert at h','  split at h']
        L+=[f'  · obtain rfl := Option.some.inj h; refine ⟨?_, h{b}_{l}⟩; simp only [BinD.G, Reg.R, regN, d{b}_{l}, NA]; congr 1 <;> push_cast <;> ring' for l,b,*_ in J]+['  · exact absurd h (by simp)']
        fr=lambda c:(f'{c.rc-c.rho} / 2 ^ 28',f'{c.rc+c.rho} / 2 ^ 28')
        L+=[f'/-- `|X| ∈ [{(C.rc-C.rho)/2**28:.6f}, {(C.rc+C.rho)/2**28:.6f}]`, `|X\'| ∈ [{(C2.rc-C2.rho)/2**28:.6f}, {(C2.rc+C2.rho)/2**28:.6f}]` -/',
            'theorem pair_example {q : ℕ → Quad} (hq : ∀ l < 12, ∀ a a\', (a, a\') ≠ (1, 1) → 0 ≤ (q l).K a a\') {κ r s θ : ℝ} (hκ : 0 ≤ κ)',
            f'    (hr : r ∈ Set.Icc ({fr(C)[0]} : ℝ) ({fr(C)[1]})) (hs : s ∈ Set.Icc ({fr(C2)[0]} : ℝ) ({fr(C2)[1]})) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :',
            '    -(κ * Vterm 12 (fun l => 1 + (l : ℝ) / 36) q r s θ) ≤ κ * ∑ i ∈ range 12 ×ˢ range %d,'%nu,
            '      6 * volume.real (Bin (Real.pi / 6 * i.2 / %d) (Real.pi / 6 * (i.2 + 1 : ℕ) / %d) (1 + (i.1 : ℕ) / 36) (1 + (i.1 + 1 : ℕ) / 36)) * (max 0 (-(q i.1).K 1 1) * cst F (cert i)) := by'%(nu,nu),
            '  have hb : Monotone fun l : ℕ => 1 + (l : ℝ) / 36 := fun a b h => by','    have : (a : ℝ) ≤ b := by exact_mod_cast h','    dsimp only; linarith',
            '  have hC : C.OK := ⟨%d, %d, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩'%(C.rc,C.rho),'  have hC2 : C2.OK := ⟨%d, %d, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩'%(C2.rc,C2.rho),
            '  have e : (C.r0 = %s ∧ C.r1 = %s) ∧ C2.r0 = %s ∧ C2.r1 = %s := by'%(fr(C)+fr(C2)),'    have h : (C.rl = %d ∧ C.rp = %d) ∧ C2.rl = %d ∧ C2.rp = %d := by decide +kernel'%(C.rc-C.rho,C.rc+C.rho,C2.rc-C2.rho,C2.rc+C2.rho),
            '    simp only [Cell.r0, Cell.r1, h.1.1, h.1.2, h.2.1, h.2.2]; norm_num',
            f'  have hF : F.OK := mkFmt_ok (n := {n}) (w := 128) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)','  refine pair_bound tabV_ok hC hC2 hF hA hA2 (grid_bins (by norm_num) (by norm_num) hb) (fun l => by positivity)',
            '    (fun i hi => hq i.1 (mem_range.1 (mem_product.1 hi).1)) (fun i _ d h => cert_ok i d h) hκ (by rw [e.1.1, e.1.2]; exact hr) (by rw [e.2.1, e.2.2]; exact hs) h0 h1',
            '#print axioms pair_example']
    return '\n'.join(L+['end SigmaFifteen.Num.Ex'])+'\n'
def lean(p): return subprocess.run(['lake','env','lean',p],cwd=W,capture_output=True,text=True,env=dict(os.environ,LEAN_PRIORITY='8')).stdout
open(out+'.0.lean','w').write(text([0]*len(J),0)); o=lean(out+'.0.lean'); v=re.findall(r'\((true|false), (\d+)\)',o); print(o[:600] if len(v)!=len(J) else [(j[1],j[0],a[0]) for j,a in zip(J,v)])
T=ck.TU//n; BB=[int(a[1])+10**4 for a in v]; print('values',[round(b/(2**16*n*T*T),4) for b in BB],'trivial 3.5')
open(out,'w').write(text(BB,1))
