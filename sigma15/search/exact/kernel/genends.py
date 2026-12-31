import sys,random; N=int(sys.argv[1]); mode=sys.argv[2]; random.seed(N); R=random.randint
src=open(sys.argv[3]).read(); print(src[:src.index('noncomputable def step')])
W=64; T=[(R(0,2000),R(2**20,2**20+6000),R(100,3000),R(100,3000),R(100,3000),R(2**60,2**61)) for _ in range(N)]
B=100; ch=[T[i:i+B] for i in range(0,N,B)]
def pack(c):
    x=0
    for t in reversed(c):
        for v in reversed(t): x=(x<<W)|v
    return x
print('noncomputable def step (c m p q v s acc : Nat) : Nat := Nat.add acc (Nat.mul (Nat.pow 2 (Nat.mul 32 c)) (Nat.add (node m p q s) (Nat.mul (Nat.pow 2 65536) (node (Nat.add m v) p q s))))')
f={'d':'step c m p q v s acc','dc':'Nat.add (step c m p q v s acc) (Nat.mul 0 (chk 20 m (chk 1 p q)))','z':'Nat.add acc (Nat.add m (Nat.add c (Nat.add p (Nat.add q (Nat.add v s)))))'}[mode]
print('def fld (x i : Nat) : Nat := Nat.mod (Nat.shiftRight x i) 18446744073709551616')
# strict evaluation of the row through a Nat.rec on a literal: force with match on Nat.ble
print('noncomputable def body (c m p q v s acc : Nat) : Nat := %s'%f)
print('noncomputable def run (n : Nat) (x acc : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ a => a) (fun _ ih x a => ih (Nat.shiftRight x 384) (body (fld x 0) (fld x 64) (fld x 128) (fld x 192) (fld x 256) (fld x 320) a)) n x acc')
for i,c in enumerate(ch): print('def D%d : Nat := 0x%x'%(i,pack(c)))
print('set_option profiler true in\nset_option profiler.threshold 1 in\ntheorem t : Nat.ble 1 ('+''.join('Nat.add (run %d D%d 0) ('%(len(c),i) for i,c in enumerate(ch))+'0'+')'*len(ch)+') = true := by decide +kernel')
