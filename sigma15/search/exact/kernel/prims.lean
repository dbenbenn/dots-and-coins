def c3 (a b : Nat) : Nat := (fun d => Nat.mul d (Nat.mul d d)) (Nat.sub a b)
/-- 24 p q T(m; p, q) for truncated m + 2^20 -/
def tri (m p q : Nat) : Nat := Nat.sub (Nat.add (c3 (Nat.add m (Nat.add p q)) 1048576) (c3 m (Nat.add 1048576 (Nat.add p q)))) (Nat.add (c3 (Nat.add m p) (Nat.add 1048576 q)) (c3 (Nat.add m q) (Nat.add 1048576 p)))
def dig (m p q s : Nat) : Nat := Nat.div (Nat.mul (tri m p q) s) 1267650600228229401496703205376
/-- three digits at one node, packed with 32-bit slots -/
def node (m p q s : Nat) : Nat := Nat.add (dig m p q s) (Nat.add (Nat.mul 4294967296 (dig (Nat.sub m 4096) p q s)) (Nat.mul 18446744073709551616 (dig (Nat.sub m 8192) p q s)))
/-- stand-in for the remainder check: Horner steps, 2 operations each -/
noncomputable def chk : Nat → Nat → Nat → Nat := fun n x a => Nat.rec (motive := fun _ => Nat → Nat) (fun a => a) (fun _ f a => f (Nat.mod (Nat.add (Nat.mul a x) 12345) 1099511627776)) n a
noncomputable def step (c m p q v s : Nat) (acc : Nat) : Nat := Nat.add acc (Nat.mul (Nat.pow 2 (Nat.mul 32 c)) (Nat.add (node m p q s) (Nat.mul (Nat.pow 2 65536) (node (Nat.add m v) p q s))))
