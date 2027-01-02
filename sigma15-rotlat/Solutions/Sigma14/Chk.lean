import Mathlib.Tactic.NormNum
/-! Integer checker for upper bounds of the mean shortfall on `[r0(1-eta), r0(1+eta)]`: a machine driven by a stream of hints. -/
namespace SigmaFourteen.Check
noncomputable section
local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:70 " /' " => Nat.div
local infixl:75 " <<' " => Nat.shiftLeft
local infixl:75 " >>' " => Nat.shiftRight
local notation "IF " c " THEN " a " ELSE " b => @Bool.rec (fun _ => Nat) b a c
/-- the unit `2^40` -/
def U : Nat := nat_lit 1099511627776
/-- the bias `16 U` -/
def B : Nat := nat_lit 17592186044416
def BIG : Nat := nat_lit 1267650600228229401496703205376000000000000000000000000000000000
def SC : Nat := nat_lit 1132016505530  -- ⌈√1.06 U⌉
/-- a lattice copy: the translation, `U`-scaled and biased by `B` -/
structure Cp where
  a : Nat
  b : Nat
/-- a cell of directions `(1, V/(3·512))`, `V1 ≤ V ≤ V2`: `s ≥ √(1+V²/(3·512²))`, `r ≤ 1/s`, `z` the vertices of a line above the core -/
structure Vc where
  V1 : Nat
  V2 : Nat
  s1 : Nat
  s2 : Nat
  r1 : Nat
  r2 : Nat
  z1 : Nat
  z2 : Nat
/-- constants of the radius cell -/
structure Rc where
  h0 : Nat   -- (π/6)/√3, rounded down
  hu : Nat   -- (1+η)(π/6)/√3
  eta : Nat
  R2 : Nat   -- r0² (rounded up), unit U
def TH2 : Nat := nat_lit 150718677786 -- ⌈(π/6)²/2 U⌉

/-- the per-copy quantities, passed on -/
def cq (P Q V1 V2 a b : Nat) (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Nat :=
  (fun Zp Zq => k
    ((((Zp -' ((nat_lit 2) *' B)) +' (((nat_lit 2) *' B) -' Zp)) *' ((Zp -' ((nat_lit 2) *' B)) +' (((nat_lit 2) *' B) -' Zp))) +' (nat_lit 3) *' (((Zq -' ((nat_lit 2) *' B)) +' (((nat_lit 2) *' B) -' Zq)) *' ((Zq -' ((nat_lit 2) *' B)) +' (((nat_lit 2) *' B) -' Zq))))
    ((nat_lit 3) *' (P *' Zq +' (nat_lit 2) *' B *' Q +' B *' Zp))
    ((nat_lit 3) *' (Q *' Zp +' (nat_lit 2) *' B *' P +' B *' Zq))
    (P *' Zp +' (nat_lit 3) *' (Q *' Zq) +' (nat_lit 8) *' (B *' B))
    ((nat_lit 2) *' B *' (P +' (nat_lit 3) *' Q) +' B *' (Zp +' (nat_lit 3) *' Zq))
    (((nat_lit 512) *' Zp +' V1 *' Zq) -' ((nat_lit 2) *' B *' ((nat_lit 512) +' V1)))
    (((nat_lit 512) *' Zp +' V2 *' Zq) -' ((nat_lit 2) *' B *' ((nat_lit 512) +' V2)))) (P +' a) (Q +' b)

def EC : Nat := nat_lit 2305843009213693952 -- 2^-28 at scale 2^89
/-- `2 (|t - m A| hu + |W - m E| hw)` at scale 2^129; `m` at scale 2^40 -/
def gg (P Q hu hw T1 T2 W1 W2 V m : Nat) : Nat :=
  (nat_lit 2) *' (hu *' ((((nat_lit 512) *' T1 +' m *' ((nat_lit 1536) *' Q +' V *' B)) -' ((nat_lit 512) *' T2 +' m *' (V *' P +' (nat_lit 1536) *' B)))
      +' (((nat_lit 512) *' T2 +' m *' (V *' P +' (nat_lit 1536) *' B)) -' ((nat_lit 512) *' T1 +' m *' ((nat_lit 1536) *' Q +' V *' B))))
    +' hw *' ((((nat_lit 512) *' W1 +' m *' (B *' ((nat_lit 512) +' V))) -' ((nat_lit 512) *' W2 +' m *' ((nat_lit 512) *' P +' V *' Q)))
      +' (((nat_lit 512) *' W2 +' m *' ((nat_lit 512) *' P +' V *' Q)) -' ((nat_lit 512) *' W1 +' m *' (B *' ((nat_lit 512) +' V))))))
def nearB (P Q hu hw qd N T1 T2 W1 W2 L V m : Nat) : Bool :=
  Nat.ble ((((nat_lit 512) *' N +' EC +' qd) <<' (nat_lit 40)) +' gg P Q hu hw T1 T2 W1 W2 V m) (((nat_lit 2) *' m *' L) <<' (nat_lit 40))
def farB (P Q hu hw N T1 T2 W1 W2 L Lm V m : Nat) : Bool :=
  Nat.ble ((((nat_lit 2) *' m *' L +' EC) <<' (nat_lit 40)) +' gg P Q hu hw T1 T2 W1 W2 V m) (((nat_lit 512) *' N +' (nat_lit 2) *' m *' Lm) <<' (nat_lit 40))

/-- lower bound of the bisector distance along the ray `V`, unit `U` -/
def mlow2 (P Q hu hw N T1 T2 W1 W2 L V m0 Lh : Nat) : Nat :=
  IF Nat.blt Lh (L <<' (nat_lit 40)) THEN m0 -' ((gg P Q hu hw T1 T2 W1 W2 V m0 +' (EC <<' (nat_lit 40))) /' ((nat_lit 2) *' ((L <<' (nat_lit 40)) -' Lh)) +' (nat_lit 1)) ELSE (nat_lit 0)
def mlow (P Q hu hw N T1 T2 W1 W2 L V : Nat) : Nat :=
  mlow2 P Q hu hw N T1 T2 W1 W2 L V ((N <<' (nat_lit 8)) /' L)
    (hu *' (((V *' P +' (nat_lit 1536) *' B) -' ((nat_lit 1536) *' Q +' V *' B)) +' (((nat_lit 1536) *' Q +' V *' B) -' (V *' P +' (nat_lit 1536) *' B)))
     +' hw *' ((((nat_lit 512) *' P +' V *' Q) -' (B *' ((nat_lit 512) +' V))) +' ((B *' ((nat_lit 512) +' V)) -' ((nat_lit 512) *' P +' V *' Q))))
def nmin (a b : Nat) : Nat := IF Nat.ble a b THEN a ELSE b
def vC (P Q hu hw V1 V2 z1 z2 : Nat) (cs : List Cp) : Nat → Nat → Nat :=
  @List.rec Cp (fun _ => Nat → Nat → Nat) (fun m1 m2 => z1 *' z2 -' m1 *' m2)
    (fun c _ ih m1 m2 => @Cp.rec (fun _ => Nat) (fun a b => cq P Q V1 V2 a b (fun N T1 T2 W1 W2 L1 L2 =>
      ih (nmin m1 (mlow P Q hu hw N T1 T2 W1 W2 L1 V1)) (nmin m2 (mlow P Q hu hw N T1 T2 W1 W2 L2 V2)))) c) cs

def absd (a b : Nat) : Nat := (a -' b) +' (b -' a)
def nmax (a b : Nat) : Nat := IF Nat.ble a b THEN b ELSE a
def vH3 (sup X A Bb : Nat) : Nat :=
  IF Nat.ble ((nat_lit 2) *' Bb) X THEN (nmin (X -' Bb) ((nat_lit 2) *' A) *' sup) /' ((nat_lit 2) *' A) +' (nat_lit 1) ELSE (X *' X *' sup) /' ((nat_lit 8) *' A *' Bb) +' (nat_lit 1)
def vH2 (sup Sp Sm A Bb : Nat) : Nat :=
  IF Nat.ble Bb A THEN vH3 sup ((A +' Bb +' Sp) -' Sm) A Bb ELSE vH3 sup ((A +' Bb +' Sp) -' Sm) Bb A
/-- half-plane leaf, scale 2^120, everything doubled -/
def vH1 (sup hw h0 du qd N s1 s2 L1 L2 ap1 am1 ap2 am2 o1 o2 : Nat) : Nat :=
  vH2 sup (((N *' (s1 +' s2) +' ((qd *' s2) >>' (nat_lit 8)) +' (EC <<' (nat_lit 34))) <<' (nat_lit 40)) +' (nat_lit 4) *' (hw *' nmax o1 o2)
      +' (nat_lit 2) *' h0 *' absd (ap1 +' am2) (ap2 +' am1) +' (nat_lit 4) *' du *' nmax (absd ap1 am1) (absd ap2 am2) +' (nat_lit 2))
    ((L1 +' L2) <<' (nat_lit 112))
    ((nat_lit 2) *' h0 *' absd (ap1 +' ap2) (am1 +' am2) +' (nat_lit 1))
    (absd (N *' s1 +' (L2 <<' (nat_lit 72))) (N *' s2 +' (L1 <<' (nat_lit 72))) <<' (nat_lit 40) +' (nat_lit 1))
def vH (P Q hu hw h0 du qd V1 V2 s1 s2 r2 z1 z2 N T1 T2 W1 W2 L1 L2 : Nat) : Nat :=
  IF Nat.ble (nat_lit 1) (L1 *' L2) THEN vH1 (nmax z1 z2 *' nmax z1 z2 -' r2 *' r2) hw h0 du qd N s1 s2 L1 L2
    (T1 *' s1 +' (((nat_lit 1536) *' Q +' V1 *' B) <<' (nat_lit 71))) (T2 *' s1 +' ((V1 *' P +' (nat_lit 1536) *' B) <<' (nat_lit 71)))
    (T1 *' s2 +' (((nat_lit 1536) *' Q +' V2 *' B) <<' (nat_lit 71))) (T2 *' s2 +' ((V2 *' P +' (nat_lit 1536) *' B) <<' (nat_lit 71)))
    (absd (W1 *' s1 +' ((B *' ((nat_lit 512) +' V1)) <<' (nat_lit 71))) (W2 *' s1 +' (((nat_lit 512) *' P +' V1 *' Q) <<' (nat_lit 71))))
    (absd (W1 *' s2 +' ((B *' ((nat_lit 512) +' V2)) <<' (nat_lit 71))) (W2 *' s2 +' (((nat_lit 512) *' P +' V2 *' Q) <<' (nat_lit 71)))) ELSE BIG

def vT2 (hw z1 z2 N L12 G : Nat) : Nat :=
  z1 *' z2 -' (((N *' ((N *' L12) -' (((G *' hw) >>' (nat_lit 40)) +' (nat_lit 1) +' ((nat_lit 1) <<' (nat_lit 153))))) <<' (nat_lit 18)) /' (L12 *' L12 *' (nat_lit 4)))
def vT (P Q hu hw qd V1 V2 z1 z2 N T1 T2 W1 W2 L1 L2 : Nat) : Nat :=
  IF nearB P Q hu hw qd N T1 T2 W1 W2 L1 V1 z1 THEN (IF nearB P Q hu hw qd N T1 T2 W1 W2 L2 V2 z2 THEN
    vT2 hw z1 z2 N (L1 *' L2) (absd ((nat_lit 4) *' W1 *' (L1 *' L2) +' N *' (B *' ((nat_lit 512) +' V1) *' L2 +' B *' ((nat_lit 512) +' V2) *' L1))
      ((nat_lit 4) *' W2 *' (L1 *' L2) +' N *' (((nat_lit 512) *' P +' V1 *' Q) *' L2 +' ((nat_lit 512) *' P +' V2 *' Q) *' L1)))
    ELSE BIG) ELSE BIG

/-- the first copy -/
def hd (cs : List Cp) (k : Nat → Nat → Nat) : Nat := @List.rec Cp (fun _ => Nat) BIG (fun c _ _ => @Cp.rec (fun _ => Nat) k c) cs
def one (cs : List Cp) (k : Nat → Nat → Nat) : Nat :=
  @List.rec Cp (fun _ => Nat) BIG (fun c l _ => @List.rec Cp (fun _ => Nat) (@Cp.rec (fun _ => Nat) k c) (fun _ _ _ => BIG) l) cs
def snoc (cs : List Cp) (c : Cp) : List Cp := @List.rec Cp (fun _ => List Cp) [c] (fun d _ ih => d :: ih) cs
def rotl (cs : List Cp) : List Cp := @List.rec Cp (fun _ => List Cp) [] (fun c l _ => snoc l c) cs
def tl (cs : List Cp) : List Cp := @List.rec Cp (fun _ => List Cp) [] (fun _ l _ => l) cs

/-- cosines and sines/√3 of `(π/6)/2^j`, unit 2^50, 64 bits each -/
def CT : Nat := nat_lit 0x40000000000000003ffffffffffff0003fffffffffffe0003fffffffffff70003ffffffffffdd0003ffffffffff740003fffffffffdcf0003fffffffff73a0003ffffffffdce80003ffffffff73a20003fffffffdce870003fffffff73a1e0003ffffffdce8770003ffffff73a1de0003fffffdce87780003fffff73a1de20003ffffdce877b00003ffff73a1e1290003fffdce87ab1e0003fff73a2114300003ffdce8aacc2e0003ff73a512e26e0003fdcebac553890003f73d525d8d130003dd1ba8e917e3000376cf5d0b0995
def ST : Nat := nat_lit 0x9ac70d0000000001358e1a00000000026b1c350000000004d6386a0000000009ac70d4000000001358e1a80000000026b1c34f000000004d63869e000000009ac70d3d00000001358e1a7a000000026b1c34f300000004d63869e400000009ac70d3b30000001358e1a6bd00000026b1c3482b0000004d638665e80000009ac70b7858000001358e0c54f80000026b1bc3cc30000004d634e0aaf3000009ac5489fbef00001357ff5b568d000026aab1376ce300004d2aff2d3d4d00009903fae7925b0001279a74590332
/-- `⌈U √(1+V²/(3·512²))⌉`, `⌊U / √⌋`, 48 bits each, `V ≤ 512` -/
def SV : Nat := nat_lit 0x1279a74590401277587f8f5012750a9795601272bd8df5b0127071630370126e261711e0126bdbaa74501269921d7e301267497082e0126501a3d5b01262bab7ca40126074acb3f0125e2f82e650125beb3ab5001259a7d473a01257655075c0125523af0f101252e2f093401250a3155620124e641dab70124c2609e6f01249e8da5c801247ac8f5ff0124571294540124336a860401240fd0d04f0123ec4578740123c8c883b40123a559f74f012381f9d88601235ea82c9a01233b64f8ce0123183042620122f50a0e9b0122d1f262b90122aee9440201228beeb7b801226902c31f012246256b7c01222356b61301220096a8290121dde547040121bb4297e9012198aea01d0121762964e7012153b2eb8d0121314b395601210ef253890120eca83f6c0120ca6d02470120a840a16201208623220401206414897601204214dcff0120202421e8011ffe425d78011fdc6f94fa011fbaabcdb5011f98f70cf3011f775157fc011f55bab41a011f34332696011f12bab4b9011ef15163cd011ecff7391b011eaeac39ed011e8d706b8d011e6c43d343011e4b26765a011e2a185a1c011e091983d2011de829f8c5011dc749be40011da678d98d011d85b74ff4011d650526bf011d44626339011d23cf0aa9011d034b225b011ce2d6af96011cc271b7a4011ca21c3fcf011c81d64d5e011c619fe59c011c41790dcf011c2161cb42011c015a233c011be1621b05011bc179b7e5011ba1a0ff25011b81d7f60a011b621ea1dd011b427507e5011b22db2d67011b035117ac011ae3d6cbf8011ac46c4f93011aa511a7c0011a85c6d9c6011a668beaea011a4760e06f011a2845bf9b011a093a8db20119ea3f4ff50119cb540baa0119ac78c61201198dad847001196ef24c05011950472213011931ac0bdb011913210e9d0118f4a62f9a0118d63b74100118b7e0e13f011899967c6501187b5c4ac101185d32518f01183f18960c0118210f1d7501180315ed050117e52d09f80117c75479880117a98c40ee01178bd4656401176e2cec2301175095da620117330f355801171599023d0116f83346450116dade06a70116bd9948960116a06511460116834165ea0116662e4bb30116492bc7d501162c39df7d01160f5897de0115f287f6250115d5c7ff800115b918b91d01159c7a282801157fec51cc0115636f3b3401154702e98901152aa761f501150e5ca99f0114f222c5ae0114d5f9bb470114b9e18f9001149dda47ac011481e3e8bf011465fe77e901144a29fa4d01142e667509011412b3ed3d0113f71268050113db81ea7f0113c00279c60113a4941af401138936d32301136deaa76a011352af9cdf01133785b89a01131c6cffae01130165772f0112e66f242d0112cb8a0bbb0112b0b632e8011295f39ec201127b425456011260a258af01124613b0d901122b9661db0112112a70be0111f6cfe2880111dc86bc3e0111c24f02e30111a828bb7a01118e13eb0301117410967d01115a1ec2e70111403e753d0111266fb27a01110cb27f960110f306e18a0110d96cdd4d0110bfe477d30110a66db60f01108d089cf3011073b5316f01105a7378720110414376e80110282531bd01100f18adda010ff61df028010fdd34fd8c010fc45ddaeb010fab988d27010f92e51923010f7a4383bd010f61b3d1d3010f49360841010f30ca2be1010f1870418b010f00284e15010ee7f25654010ecfce5f1b010eb7bc6d3b010e9fbc8582010e87ceacbe010e6ff2e7b9010e58293b3e010e4071ac13010e28cc3efe010e1138f8c2010df9b7de20010de248f3d8010dcaec3ea6010db3a1c347010d9c698674010d85438ce3010d6e2fdb49010d572e765a010d403f62c7010d2962a53d010d1298426a010cfbe03ef8010ce53a9f8e010ccea768d4010cb8269f6d010ca1b847f9010c8b5c6719010c7513016a010c5edc1b86010c48b7ba05010c32a5e17e010c1ca69684010c06b9dda9010bf0dfbb7b010bdb183489010bc5634d5b010bafc10a79010b9a31706a010b84b483af010b6f4a48ca010b59f2c439010b44adfa76010b2f7beffc010b1a5ca941010b05502ab8010af05678d3010adb6f9801010ac69b8cae010ab1da5b44010a9d2c082a010a889097c4010a74080e74010a5f927099010a4b2fc28f010a36e008b0010a22a34754010a0e7982cd0109fa62bf6e0109e65f01860109d26e4d600109be90a7450109aac6137c0109970e96480109836a33e901096fd8f09f01095c5ad0a2010948efd82c010935980b72010922536ea501090f2205f50108fc03d58e0108e8f8e1990108d6012e3d0108c31cbf9c0108b04b99d801089d8dc10c01088ae339540108784c06c7010865c82d7701085357b177010840fa96d401082eb0e19901081c7a95cc01080a57b7730107f8484a8f0107e64c531d0107d463d5180107c28ed4770107b0cd552f01079f1f5b3101078d84ea6b01077bfe06c601076a8ab42a0107592af67b010747ded198010736a649600107258161ac010714701e510107037283240106f28893f30106e1b2548b0106d0efc8b40106c040f4330106afa5daca01069f1e803601068eaae83401067e4b167a01066dff0eba01065dc6d4a701064da26beb01063d91d83001062d951d1b01061dac3e4e01060dd73f660105fe1623ff0105ee68efae0105decfa6070105cf4a4a990105bfd8e0f00105b07b6c940105a131f109010591fc71cf010582daf263010573cd763d010564d400d4010555ee95980105471d37f70105385feb5a010529b6b32801051b2192c101050ca08d840104fe33a6cb0104efdae1ed0104e196423b0104d365cb050104c5497f930104b741632e0104a94d791601049b6dc48b01048da248c801047feb090201047248086c010464b94a340104573ed184010449d8a18301043c86bd5301042f4928120104221fe4d90104150af6bf0104080a60d50103fb1e26280103ee4649c10103e182cea60103d4d3b7d80103c83908530103bbb2c30f0103af40eb010103a2e383190103969a8e4201038a660f6401037e4609620103723a7f1b01036643736801035a60e92101034e92e317010342d96417010337346eeb01032ba40657010320282d1b010314c0e5f40103096e33990102fe3018bd0102f306980e0102e7f1b4370102dcf16fdd0102d205cda20102c72ed0230102bc6c79f70102b1becdb20102a725cde301029ca17d1601029231ddd0010287d6f29201027d90bdda0102735f42200102694281d801025f3a7f70010255473d5501024b68bdea0102419f0393010237ea10ab01022e49e78a010224be8a8401021b47fbe7010211e63dfe01020899530d0101ff613d550101f63dff110101ed2f9a7a0101e43611c10101db5167140101d2819c9b0101c9c6b47b0101c120b0d30101b88f93bd0101b0135f4f0101a7ac159a01019f59b8a90101971c4a8401018ef3cd2e010186e042a301017ee1acdd010176f80dcf01016f23676701016763bb9101015fb90c31010158235b26010150a2aa4d01014936fb7c010141e0508401013a9eab31010133720d4c01012c5a789601012557eecd01011e6a71aa0101179202e0010110cea41f01010a20570f010103871d550100fd02f8910100f693ea5d0100f039f4500100e9f517f80100e3c556e30100ddaab2960100d7a52c930100d1b4c6550100cbd981550100c6135f040100c06260d00100bac6881f0100b53fd6560100afce4cd20100aa71ecea0100a52ab7f401009ff8af3e01009adbd40f010095d427ad010090e1ab5701008c0460460100873c47b00100828962c201007debb2a8010079633888010074eff57f01007091eaab01006c49191f0100681581ed010063f7262001005fee06bd01005bfa24c60100581b8135010054521d020100509df91d01004cff16710100497575e701004601185f010042a1feb401003f5829bf01003c239a51010039045135010035fa4f3401003305950e01003026238201002d5bfb4501002aa71d0a01002807897e0100257d414701002308450a010020a8956101001e5e32e501001c291e2901001a0957b8010017fee01b01001609b7d501001429df620100125f573b010010aa1fd101000f0a399201000d7fa4e501000c0a622e01000aaa71ca0100095fd4100100082a89530100070a91e1010005ffee010100050a9df60100042aa1fd0100035ffa4f010002aaa71d0100020aa8960100017ffee10100010aaa20010000aaaa720100005fffef0100002aaaa80100000aaaab010000000000
def RV : Nat := nat_lit 0xddb3d742c200ddcf8c00be00ddeb3d3ed000de06eaf3d600de229516aa00de3e3b9e1e00de59de810000de757db61700de9119342500deacb0f1e400dec844e60a00dee3d5074700deff614c4400df1ae9aba500df366e1c0800df51ee940400df6d6b0a2c00df88e3750b00dfa457cb2900dfbfc8030600dfdb34131c00dff69bf1e100e011ff95c300e02d5ef52c00e048ba068000e06410c01d00e07f63185a00e09ab1058a00e0b5fa7dfa00e0d13f77f100e0ec7fe9b100e107bbc97400e122f30d7100e13e25abd900e159539ad600e1747cd08d00e18fa1431f00e1aac0e8a500e1c5dbb73300e1e0f1a4d900e1fc02a7a100e2170eb58e00e23215c49e00e24d17cacb00e26814be0900e2830c944500e29dff436800e2b8ecc15600e2d3d503ed00e2eeb8010500e30995ae7200e3246e020100e33f40f17b00e35a0e72a500e374d67b3b00e38f9900f700e3aa55f98d00e3c50d5aab00e3dfbf19fb00e3fa6b2d2000e4151189bb00e42fb2256400e44a4cf5b100e464e1f03100e47f710a7000e499fa39f400e4b47d743c00e4cefaaec500e4e971df0600e503e2fa7000e51e4df67100e538b2c87100e5531165d300e56d69c3f600e587bbd83400e5a20797e100e5bc4cf84d00e5d68beec500e5f0c4708e00e60af672eb00e62521eb1900e63f46ce5100e6596511c800e6737caaad00e68d8d8e2a00e6a797b16800e6c19b098700e6db978ba600e6f58d2cdd00e70f7be24300e72963a0e600e743445dd400e75d1e0e1300e776f0a6a900e790bc1c9300e7aa8064cd00e7c43d744f00e7ddf3400a00e7f7a1bced00e81148dfe300e82ae89dd300e84480eb9e00e85e11be2400e8779b0a3e00e8911cc4c300e8aa96e28600e8c409585500e8dd741afc00e8f6d71f4100e9103259e800e92985bfb100e942d1455700e95c14df9200e97550831800e98e84249900e9a7afb8c200e9c0d3343f00e9d9ee8bb400e9f301b3c500ea0c0ca11100ea250f483600ea3e099dca00ea56fb966500ea6fe5269900ea88c642f300eaa19ee00100eaba6ef24b00ead3366e5600eaebf548a500eb04ab75b800eb1d58ea0a00eb35fd9a1600eb4e997a5200eb672c7f3100eb7fb69d2400eb9837c89b00ebb0aff5ff00ebc91f19b900ebe185282f00ebf9e215c600ec1235d6dc00ec2a805fd000ec42c1a4ff00ec5af99ac100ec7328356c00ec8b4d695500eca3692acf00ecbb7b6e2800ecd38427af00eceb834bae00ed0378ce6f00ed1b64a43900ed3346c15000ed4b1f19f800ed62eda27100ed7ab24efa00ed926d13d100edaa1de53000edc1c4b75100edd9617e6c00edf0f42eb700ee087cbc6600ee1ffb1bab00ee376f40b900ee4ed91fbe00ee6638ace900ee7d8ddc6600ee94d8a26200eeac18f30500eec34ec27900eeda7a04e600eef19aae7100ef08b0b34100ef1fbc077900ef36bc9f3c00ef4db26ead00ef649d69ed00ef7b7d851d00ef9252b45c00efa91cebc800efbfdc1f8100efd69043a400efed394c4d00f003d72d9800f01a69dba300f030f14a8700f0476d6e6000f05dde3b4900f07443a55b00f08a9da0b100f0a0ec216500f0b72f1b9100f0cd66834e00f0e3924cb500f0f9b26be100f10fc6d4ec00f125cf7bee00f13bcc550300f151bd544500f167a26dce00f17d7b95ba00f19348c02300f1a909e12700f1bebeece100f1d467d76e00f1ea0494ec00f1ff95197a00f21519593700f22a91484300f23ffcdabe00f2555c04cb00f26aaeba8d00f27ff4f02700f2952e99be00f2aa5bab7800f2bf7c197e00f2d48fd7f700f2e996db0e00f2fe9116ee00f3137e7fc400f3285f09bf00f33d32a90e00f351f951e400f366b2f87400f37b5f90f200f38fff0f9700f3a491689a00f3b916903800f3cd8e7aac00f3e1f91c3500f3f656691600f40aa6559000f41ee8d5eb00f4331dde6d00f44745636100f45b5f591300f46f6bb3d400f4836a67f400f4975b69c800f4ab3eada800f4bf1427ed00f4d2dbccf500f4e695911e00f4fa4168cc00f50ddf486300f5216f244e00f534f0f0f700f54864a2cf00f55bca2e4600f56f2187d300f5826aa3f000f595a5771700f5a8d1f5cb00f5bbf0148e00f5ceffc7e800f5e201046500f5f4f3be9100f607d7eb0200f61aad7e4d00f62d746d0d00f6402cabe200f652d62f6c00f66570ec5500f677fcd74700f68a79e4f200f69ce80a0900f6af473b4600f6c1976d6500f6d3d8952800f6e60aa75600f6f82d98b800f70a415e2000f71c45ec6100f72e3b385500f7402136db00f751f7dcd600f763bf1f2f00f77576f2d300f7871f4cb700f798b821d200f7aa41672200f7bbbb11aa00f7cd25167400f7de7f6a8d00f7efca030b00f80104d50600f8122fd59e00f8234af9f800f83456374100f8455182a900f8563cd16800f8671818bb00f877e34de700f8889e663400f8994956f400f8a9e4157d00f8ba6e972d00f8cae8d16700f8db52b99500f8ebac452900f8fbf5699a00f90c2e1c6700f91c56531600f92c6e033200f93c75224f00f94c6ba60800f95c5183fe00f96c26b1d900f97beb254b00f98b9ed40b00f99b41b3d600f9aad3ba7400f9ba54ddb300f9c9c5136700f9d924516f00f9e8728dae00f9f7afbe1200fa06dbd89000fa15f6d32300fa2500a3d100fa33f940a500fa42e09fb500fa51b6b71e00fa607b7d0500fa6f2ee79800fa7dd0ed0c00fa8c6183a000fa9ae0a19c00faa94e3d4e00fab7aa4d1000fac5f4c74200fad42da24e00fae254d4a600faf06a54c800fafe6e193700fb0c60188100fb1a40493d00fb280ea20b00fb35cb199500fb4375a68d00fb510e3faf00fb5e94dbc200fb6c09719300fb796bf7fc00fb86bc65df00fb93fab22800fba126d3cd00fbae40c1cd00fbbb48733300fbc83ddf1100fbd520fc8500fbe1f1c2b700fbeeb028d900fbfb5c262700fc07f5b1e700fc147cc36a00fc20f1520a00fc2d53552e00fc39a2c44600fc45df96cb00fc5209c44500fc5e21444200fc6a260e5d00fc76181a3c00fc81f75f9100fc8dc3d61500fc997d759000fca52435d400fcb0b80ebc00fcbc38f83200fcc7a6ea2800fcd301dc9d00fcde49c79b00fce97ea33600fcf4a0679100fcffaf0cd700fd0aaa8b4000fd1592db1000fd2067f49600fd2b29d02e00fd35d8663e00fd4073af3900fd4afba39e00fd55703bf800fd5fd170de00fd6a1f3af200fd745992e400fd7e80717000fd8893cf5c00fd9293a57e00fd9c7fecb400fda6589ded00fdb01db22100fdb9cf225600fdc36ce79f00fdccf6fb1a00fdd66d55f400fddfcff16600fde91ec6b300fdf259cf3000fdfb81043a00fe04945f3f00fe0d93d9b600fe167f6d2700fe1f57132400fe281ac54d00fe30ca7d5200fe396634ec00fe41ede5e300fe4a618a0e00fe52c11b4e00fe5b0c939600fe6343ece100fe6b67213c00fe73762ac000fe7b71039300fe8357a5ea00fe8b2a0c0700fe92e8303900fe9a920cde00fea2279c6200fea9a8d93e00feb115bdf800feb86e452800febfb2696e00fec6e2257e00fecdfd741700fed504500600fedbf6b42600fee2d49b6300fee99e00b400fef052df2000fef6f331bb00fefd7ef3aa00ff03f6201e00ff0a58b25700ff10a6a5a400ff16dff56300ff1d049cfe00ff231497f100ff290fe1c500ff2ef6761100ff34c8507c00ff3a856cbb00ff402dc69200ff45c159d500ff4b40226400ff50aa1c3100ff55ff433b00ff5b3f938f00ff606b094d00ff6581a0a000ff6a8355c400ff6f70250300ff74480ab700ff790b034900ff7db90b3000ff82521ef500ff86d63b2c00ff8b455c7d00ff8f9f7f9b00ff93e4a14b00ff9814be6000ff9c2fd3be00ffa035de5600ffa426db2900ffa802c74a00ffabc99fd900ffaf7b620400ffb3180b0d00ffb69f984200ffba12070000ffbd6f54b700ffc0b77ee400ffc3ea831400ffc7085ee400ffca11100000ffcd04942500ffcfe2e91e00ffd2ac0cc600ffd55ffd0a00ffd7feb7e300ffda883b5d00ffdcfc859200ffdf5b94ab00ffe1a566e400ffe3d9fa8500ffe5f94de900ffe8035f7900ffe9f82dad00ffebd7b70f00ffeda1fa3900ffef56f5d200fff0f6a89400fff281114700fff3f62ec400fff555fff400fff6a083cd00fff7d5b95a00fff8f59fb200fffa0035fd00fffaf57b7400fffbd56f5f00fffca0111500fffd555fff00fffdf55b9500fffe80035f00fffef556f500ffff5555ff00ffffa0003500ffffd5555f00fffff55555010000000000
def fld (T w i : Nat) : Nat := Nat.land (T >>' (w *' i)) (((nat_lit 1) <<' w) -' (nat_lit 1))

def zv (sm V Vm : Nat) : Nat := (SC *' sm *' (nat_lit 786432)) /' (U *' ((nat_lit 786432) +' V *' Vm)) +' (nat_lit 1)
def mkVc (V1 V2 s1 s2 r1 r2 : Nat) : Vc :=
  @Bool.rec (fun _ => Vc) (Vc.mk V1 V2 s1 s2 r1 r2 (zv (fld SV (nat_lit 48) ((V1 +' V2) /' (nat_lit 2))) V1 ((V1 +' V2) /' (nat_lit 2))) (zv (fld SV (nat_lit 48) ((V1 +' V2) /' (nat_lit 2))) V2 ((V1 +' V2) /' (nat_lit 2))))
    (Vc.mk V1 V2 s1 s2 r1 r2 U U) (Nat.ble V2 (nat_lit 217))

/-- State → hints → accumulated value → continuation -/
abbrev Ev := Nat → Nat → Nat → List Cp → Vc → Nat → Nat → Nat → (Nat → Nat → Nat) → Nat

def spP (ih : Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat) → Nat) (P Q j : Nat) (w h acc : Nat) (k : Nat → Nat → Nat) (C S : Nat) : Nat :=
  ih ((C *' P +' (nat_lit 3) *' (S *' Q) +' ((nat_lit 1125899906842624) -' C) *' B -' (nat_lit 3) *' (S *' B)) >>' (nat_lit 50)) ((C *' Q +' S *' B +' ((nat_lit 1125899906842624) -' C) *' B -' S *' P) >>' (nat_lit 50)) j w h acc
    (fun h' acc' => ih ((C *' P +' (nat_lit 3) *' (S *' B) +' ((nat_lit 1125899906842624) -' C) *' B -' (nat_lit 3) *' (S *' Q)) >>' (nat_lit 50)) ((C *' Q +' S *' P +' ((nat_lit 1125899906842624) -' C) *' B -' S *' B) >>' (nat_lit 50)) j w h' acc' k)
def spV (ih : Ev) (P Q j : Nat) (cs : List Cp) (w h acc : Nat) (k : Nat → Nat → Nat) (V1 V2 s1 s2 r1 r2 Vm sm rm : Nat) : Nat :=
  IF Nat.beq (Nat.land (V1 +' V2) (nat_lit 1)) (nat_lit 0) THEN
    ih P Q j cs (mkVc V1 Vm s1 sm r1 rm) w h acc (fun h' acc' => ih P Q j cs (mkVc Vm V2 sm s2 rm r2) w h' acc' k) ELSE BIG

/-- candidates for the copies near the sector -/
def cand (a b : Nat) (l : List Cp) : List Cp :=
  @Bool.rec (fun _ => List Cp) l (Cp.mk (a *' U) (b *' U) :: l) (Nat.beq (Nat.land (a +' b) (nat_lit 1)) (nat_lit 0))
def lst (a b : Nat) : List Cp :=
  cand a b (cand (a +' (nat_lit 1)) b (cand (a +' (nat_lit 2)) b (cand (a +' (nat_lit 3)) b
    (cand a (b +' (nat_lit 1)) (cand (a +' (nat_lit 1)) (b +' (nat_lit 1)) (cand (a +' (nat_lit 2)) (b +' (nat_lit 1)) (cand (a +' (nat_lit 3)) (b +' (nat_lit 1)) [])))))))

/-- one leaf or test: the constants of the level -/
def lev (rc : Rc) (j : Nat) (k : Nat → Nat → Nat → Nat → Nat) : Nat :=
  @Rc.rec (fun _ => Nat) (fun h0 hu eta R2 => (fun hu' hw' => k hu' hw' (h0 >>' j)
     ((R2 *' ((nat_lit 3) *' (hu' *' hu') +' hw' *' hw')) >>' (nat_lit 31) +' (nat_lit 1))) ((hu >>' j) +' (nat_lit 1)) (eta +' (TH2 >>' ((nat_lit 2) *' j)) +' (nat_lit 1))) rc

def sZ (rc : Rc) (P Q j : Nat) (cs : List Cp) (h acc : Nat) (k : Nat → Nat → Nat) (V1 V2 r1 r2 : Nat) : Nat :=
  hd cs (fun a b => cq P Q V1 V2 a b (fun N T1 T2 W1 W2 L1 L2 => lev rc j (fun hu hw _ qd =>
    IF nearB P Q hu hw qd N T1 T2 W1 W2 L1 V1 r1 THEN (IF nearB P Q hu hw qd N T1 T2 W1 W2 L2 V2 r2 THEN k h acc ELSE BIG) ELSE BIG)))
def sC (rc : Rc) (P Q j : Nat) (cs : List Cp) (w h acc : Nat) (k : Nat → Nat → Nat) (V1 V2 z1 z2 : Nat) : Nat :=
  lev rc j (fun hu hw _ _ => k h (acc +' w *' vC P Q hu hw V1 V2 z1 z2 cs z1 z2))
def sH (rc : Rc) (P Q j : Nat) (cs : List Cp) (w h acc : Nat) (k : Nat → Nat → Nat) (V1 V2 s1 s2 r2 z1 z2 : Nat) : Nat :=
  hd cs (fun a b => cq P Q V1 V2 a b (fun N T1 T2 W1 W2 L1 L2 => lev rc j (fun hu hw h0 qd =>
    k h (acc +' w *' vH P Q hu hw h0 (hu -' h0 +' ((h0 *' (TH2 >>' ((nat_lit 2) *' j))) >>' (nat_lit 41)) +' (nat_lit 1)) qd V1 V2 s1 s2 r2 z1 z2 N T1 T2 W1 W2 L1 L2))))
def sT (rc : Rc) (P Q j : Nat) (cs : List Cp) (w h acc : Nat) (k : Nat → Nat → Nat) (V1 V2 z1 z2 : Nat) : Nat :=
  one cs (fun a b => cq P Q V1 V2 a b (fun N T1 T2 W1 W2 L1 L2 => lev rc j (fun hu hw _ qd =>
    k h (acc +' w *' vT P Q hu hw qd V1 V2 z1 z2 N T1 T2 W1 W2 L1 L2))))
def sDrop (rc : Rc) (ih : Ev) (P Q j : Nat) (cs : List Cp) (vc : Vc) (w h acc : Nat) (k : Nat → Nat → Nat) (V1 V2 z1 z2 : Nat) : Nat :=
  hd cs (fun a b => cq P Q V1 V2 a b (fun N T1 T2 W1 W2 L1 L2 => lev rc j (fun hu hw _ _ =>
    IF farB P Q hu hw N T1 T2 W1 W2 L1 (((nat_lit 2) *' B *' ((nat_lit 512) +' V1)) -' ((nat_lit 512) *' (P +' a) +' V1 *' (Q +' b))) V1 z1 THEN
      (IF farB P Q hu hw N T1 T2 W1 W2 L2 (((nat_lit 2) *' B *' ((nat_lit 512) +' V2)) -' ((nat_lit 512) *' (P +' a) +' V2 *' (Q +' b))) V2 z2 THEN
        ih P Q j (tl cs) vc w h acc k ELSE BIG) ELSE BIG)))
def sX (rc : Rc) (ih : Ev) (P Q j : Nat) (cs : List Cp) (vc : Vc) (w h acc : Nat) (k : Nat → Nat → Nat) (V1 V2 z1 z2 t : Nat) : Nat :=
  IF Nat.beq t (nat_lit 0) THEN sDrop rc ih P Q j cs vc w (h >>' (nat_lit 2)) acc k V1 V2 z1 z2 ELSE
  IF Nat.beq t (nat_lit 1) THEN ih P Q j (rotl cs) vc w (h >>' (nat_lit 2)) acc k ELSE BIG
def step2 (rc : Rc) (ih : Ev) (P Q j : Nat) (cs : List Cp) (vc : Vc) (w h acc : Nat) (k : Nat → Nat → Nat) (V1 V2 s1 s2 r1 r2 z1 z2 tag : Nat) : Nat :=
  IF Nat.ble tag (nat_lit 3) THEN
    (IF Nat.ble tag (nat_lit 1) THEN
      (IF Nat.beq tag (nat_lit 0) THEN sZ rc P Q j cs h acc k V1 V2 r1 r2 ELSE sC rc P Q j cs w h acc k V1 V2 z1 z2) ELSE
      (IF Nat.beq tag (nat_lit 2) THEN sH rc P Q j cs w h acc k V1 V2 s1 s2 r2 z1 z2 ELSE sT rc P Q j cs w h acc k V1 V2 z1 z2)) ELSE
    (IF Nat.ble tag (nat_lit 5) THEN
      (IF Nat.beq tag (nat_lit 4) THEN IF Nat.ble j (nat_lit 24) THEN spP (fun P Q j => ih P Q j cs vc) P Q (j +' (nat_lit 1)) (w >>' (nat_lit 1)) h acc k (fld CT (nat_lit 64) (j +' (nat_lit 1))) (fld ST (nat_lit 64) (j +' (nat_lit 1))) ELSE BIG ELSE
        spV ih P Q j cs (w >>' (nat_lit 1)) h acc k V1 V2 s1 s2 r1 r2 ((V1 +' V2) /' (nat_lit 2)) (fld SV (nat_lit 48) ((V1 +' V2) /' (nat_lit 2))) (fld RV (nat_lit 48) ((V1 +' V2) /' (nat_lit 2)))) ELSE
      (IF Nat.beq tag (nat_lit 6) THEN k h (acc +' w *' (z1 *' z2 -' r1 *' r2)) ELSE sX rc ih P Q j cs vc w h acc k V1 V2 z1 z2 (Nat.land h (nat_lit 3))))
def step (rc : Rc) (ih : Ev) (P Q j : Nat) (cs : List Cp) (vc : Vc) (w h acc : Nat) (k : Nat → Nat → Nat) : Nat :=
  @Vc.rec (fun _ => Nat) (fun V1 V2 s1 s2 r1 r2 z1 z2 => step2 rc ih P Q j cs vc w (h >>' (nat_lit 3)) acc k V1 V2 s1 s2 r1 r2 z1 z2 (Nat.land h (nat_lit 7))) vc

def ev (rc : Rc) (n : Nat) : Ev :=
  @Nat.rec (fun _ => Ev) (fun _ _ _ _ _ _ _ _ _ => BIG) (fun _ ih P Q j cs vc w h acc k => step rc ih P Q j cs vc w h acc k) n
def vc0 : Vc := mkVc (nat_lit 0) (nat_lit 512) (fld SV (nat_lit 48) (nat_lit 0)) (fld SV (nat_lit 48) (nat_lit 512)) (fld RV (nat_lit 48) (nat_lit 0)) (fld RV (nat_lit 48) (nat_lit 512))
/-- the splits before the list of copies is made -/
def pre (rc : Rc) (n : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat) → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat) → Nat) (fun _ _ _ _ _ _ _ => BIG)
    (fun _ ih P Q j w h acc k => IF Nat.beq (Nat.land h (nat_lit 7)) (nat_lit 4) THEN
        (IF Nat.ble j (nat_lit 24) THEN spP ih P Q (j +' (nat_lit 1)) (w >>' (nat_lit 1)) (h >>' (nat_lit 3)) acc k (fld CT (nat_lit 64) (j +' (nat_lit 1))) (fld ST (nat_lit 64) (j +' (nat_lit 1))) ELSE BIG) ELSE
      lev rc j (fun _ _ _ qd => IF Nat.ble qd (nat_lit 6189700196426901374495621) THEN
        ev rc (nat_lit 90) P Q j (lst (((nat_lit 32) *' U -' P) >>' (nat_lit 40)) (((nat_lit 32) *' U -' Q) >>' (nat_lit 40))) vc0 w (h >>' (nat_lit 5)) acc k ELSE BIG)) n
/-- one frame: the arc of 60 degrees around `(P,Q)` -/
def frame (rc : Rc) (P Q h : Nat) : Nat := pre rc (nat_lit 10) P Q (nat_lit 0) ((nat_lit 1) <<' (nat_lit 100)) h (nat_lit 0) (fun _ acc => acc)
end
end SigmaFourteen.Check
