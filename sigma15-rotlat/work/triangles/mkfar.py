"""mkfar.py CERT.pt CONSTS.json DIR [NAME] : DIR/src/NAME.lean (FarData): the constant `farC` of the Lean checker (Sigma15R/TriFP) from the far row t of the certificate (node 56 if there is none) and the constants of farcheck.py (train units),
rounded: values up to 2^-16, cells of E, J to 2^-28 with common ends."""
import sys,json,math,os,numpy as np,torch
ce,cj,D=sys.argv[1:4]; NAME=sys.argv[4] if len(sys.argv)>4 else 'FarData'; d=torch.load(ce,weights_only=False,map_location='cpu'); t=(d['t'] if 't' in d else d['L'][0,-1]).double().numpy(); assert len(t)==d['L'].shape[2]
c=json.load(open(cj)); up=lambda v:math.ceil(v*65536-1e-9); z=lambda v:round(v*2**28)
cells=lambda l:'['+', '.join(f'({z(a)}, {z(b)}, {up(v)})' for a,b,v in sorted(l))+']'
os.makedirs(D+'/src',exist_ok=True); open(f'{D}/src/{NAME}.lean','w').write(f'''import Solutions.Sigma15R.TriFP
set_option autoImplicit false
set_option maxRecDepth 100000
namespace SigmaFifteen.FarR.Data
@[noinline] def farE : List (Nat × Nat × Int) := {cells(c['E'])}
@[noinline] def farJ : List (Nat × Nat × Int) := {cells(c['J'])}
@[noinline] def farC : FarC where
  tf := #[{', '.join(str(int(x)) for x in np.round(t*65536))}]
  t1 := {up(c['t1'])}
  t2 := {up(c['t2'])}
  t3 := {up(c['t3'])}
  B := {up(c['B'])}
  E := farE
  J := farJ
end SigmaFifteen.FarR.Data
'''); print(f"{NAME}: {len(c['E'])} cells of E, {len(c['J'])} cells of J, {len(t)} columns")
