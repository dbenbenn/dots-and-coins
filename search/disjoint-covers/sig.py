"""GPU oracle for coverings of Q by pairwise DISJOINT open unit disks, and the trimming search on it (cf. ../exact-covers).
A set is non-coverable iff it meets uncovered(F) for every disjoint disk family F. A family found here is a rigorous cut
(centers are float32 = exact rationals, distances >= 2 with margin); "no cover found" is only a candidate."""
import sys, os, time, json, numpy as np, wgpu
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'exact-covers'))
import gpu, trim
WGSL = '''
struct P { seed:u32, steps:u32, a0:u32, n:u32, gam:f32, beta:f32, t0:f32, t1:f32, from_:u32, upto:u32, a_:u32, b_:u32, w:f32, h:f32, c_:f32, d_:f32 };
@group(0) @binding(0) var<uniform> prm: P;
@group(0) @binding(1) var<storage,read> pt: array<vec2f>;
@group(0) @binding(2) var<storage,read> qs: array<u32>;
@group(0) @binding(3) var<storage,read_write> outp: array<u32>;
const W=WWu; const K=KKu; const NQ=QQu; const SEP=4.00002; const IN=0.999995;
var<private> s: u32; var<private> qb: u32; var<private> nq: u32; var<private> no: u32; var<private> pick: u32;
fn rnd()->u32 { s^=s<<13u; s^=s>>17u; s^=s<<5u; return s; }
fn uf()->f32 { return f32(rnd()>>8u)/16777216.0; }
fn below(m:u32)->u32 { return min(m-1u,u32(uf()*f32(m))); }
fn disc()->vec2f { let r=sqrt(uf()); let a=6.2831853*uf(); return r*vec2f(cos(a),sin(a)); }
fn lg(lo:f32,hi:f32)->f32 { return exp(mix(log(lo),log(hi),uf())); }
fn energy(c: ptr<function,array<vec2f,K>>)->f32 {
  nq=0u; no=0u; pick=9999u; var e=0.0;
  for(var i=0u;i<prm.n;i++){ let p=pt[i]; var d=1e9; for(var k=0u;k<K;k++){ let v=p-(*c)[k]; d=min(d,dot(v,v)); }
    if(d>=IN){ if(((qs[qb+(i>>5u)]>>(i&31u))&1u)==1u){ nq++; e+=1.0+prm.gam*(sqrt(d)-1.0); if(below(nq)==0u){pick=i;} } else { no++; e+=prm.beta; } } }
  return e; }
fn free(c: ptr<function,array<vec2f,K>>)->bool { for(var i=0u;i<K;i++){ for(var j=0u;j<i;j++){ let v=(*c)[i]-(*c)[j]; if(dot(v,v)<SEP){return false;} } } return true; }
fn rot(v:vec2f,a:f32)->vec2f { return vec2f(v.x*cos(a)-v.y*sin(a), v.x*sin(a)+v.y*cos(a)); }
@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) g: vec3<u32>) {
  let id=g.x; let ob=id*(4u*K+3u); let first=prm.from_==0u; qb=(id%NQ)*W;
  s=(id*2654435761u)^(prm.seed*1597334677u+0x9e3779b9u); if(s==0u){s=1u;} for(var i=0u;i<8u;i++){ let z=rnd(); }
  var c: array<vec2f,K>; var best: array<vec2f,K>; var bq=0u; var bo=0u;
  if(first){ // random honeycomb: the K lattice points nearest to the window
    let a=1.0471976*uf(); let o=2.0*disc(); var dd: array<f32,K>; for(var k=0u;k<K;k++){dd[k]=1e9;}
    for(var i=-4;i<=4;i++){ for(var j=-4;j<=4;j++){ let v=rot(1.00001*vec2f(2.0*f32(i)+f32(j),1.7320508*f32(j)),a)+o;
      let q=max(abs(v)-0.5*vec2f(prm.w,prm.h),vec2f(0.0)); let d=dot(q,q)+1e-3*dot(v,v); if(d<dd[K-1u]){ var k=K-1u; while(k>0u && dd[k-1u]>d){ dd[k]=dd[k-1u]; c[k]=c[k-1u]; k--; } dd[k]=d; c[k]=v; } } }
  } else { s=outp[ob+2u+4u*K]; bq=outp[ob]; bo=outp[ob+1u]; for(var k=0u;k<K;k++){ best[k]=vec2f(bitcast<f32>(outp[ob+2u+2u*k]),bitcast<f32>(outp[ob+3u+2u*k])); c[k]=vec2f(bitcast<f32>(outp[ob+2u+2u*K+2u*k]),bitcast<f32>(outp[ob+3u+2u*K+2u*k])); } }
  var cur=energy(&c); if(first){ best=c; bq=nq; bo=no; } var hole=pick;
  let lr=log(prm.t1/prm.t0);
  for(var st=prm.from_; st<prm.upto; st++){
    let temp=prm.t0*exp(lr*f32(st)/f32(prm.steps)); var m=c; let u=below(100u); let k=below(K);
    if(u<40u){ m[k]+=lg(2e-5,0.6)*disc(); }
    else if(u<52u){ if(hole<9999u){ m[k]=pt[hole]+disc(); } else { m[k]+=0.02*disc(); } }
    else if(u<70u){ let v=lg(2e-5,0.4)*disc(); let a=lg(1e-5,0.3)*(1.0-2.0*f32(rnd()&1u)); let ce=c[k]; for(var j=0u;j<K;j++){ m[j]=rot(c[j]-ce,a)+ce+v; } }
    else if(u<80u){ // tangent to disk j, keeping roughly the direction
      let j=(k+1u+below(K-1u))%K; let v=c[k]-c[j]; m[k]=c[j]+2.00001*rot(v/length(v),lg(1e-4,3.0)*(1.0-2.0*f32(rnd()&1u))*f32(below(3u)>0u)); }
    else if(u<92u){ // tangent to two disks
      let j=(k+1u+below(K-1u))%K; let l=(k+1u+below(K-1u))%K; let v=c[l]-c[j]; let q=dot(v,v); if(l!=j && q<15.9){ let x=0.5*(c[j]+c[l]); let y=sqrt(4.00005/q-0.25)*vec2f(-v.y,v.x); m[k]=select(x-y,x+y,(rnd()&1u)==1u); } }
    else { // slide one side of a random line along it
      let a=6.2831853*uf(); let t=vec2f(cos(a),sin(a)); let nn=vec2f(-t.y,t.x); let r=dot(c[k],nn); let v=lg(1e-4,0.5)*(1.0-2.0*f32(rnd()&1u))*t; for(var j=0u;j<K;j++){ if(dot(c[j],nn)>=r){ m[j]+=v; } } }
    if(!free(&m)){ continue; }
    let e=energy(&m);
    if(e<=cur || uf()<exp((cur-e)/temp)){ cur=e; c=m; hole=pick; if(nq<bq || (nq==bq && no<bo)){ bq=nq; bo=no; best=c; } }
  }
  outp[ob]=bq; outp[ob+1u]=bo; for(var k=0u;k<K;k++){ outp[ob+2u+2u*k]=bitcast<u32>(best[k].x); outp[ob+3u+2u*k]=bitcast<u32>(best[k].y); outp[ob+2u+2u*K+2u*k]=bitcast<u32>(c[k].x); outp[ob+3u+2u*K+2u*k]=bitcast<u32>(c[k].y); }
  outp[ob+2u+4u*K]=s;
}
'''
_dev = None
class Oracle:
    def __init__(s, XY, K=8, NQ=8, chains=8192):
        global _dev
        s.XY = np.asarray(XY, float); s.n = len(XY); s.W = (s.n + 31)//32; s.K, s.NQ, s.chains = K, NQ, chains; s.mid = (s.XY.max(0) + s.XY.min(0))/2; s.wh = np.ptp(s.XY, axis=0)
        if _dev is None: _dev = wgpu.gpu.request_adapter_sync(power_preference='high-performance').request_device_sync()
        s.d = _dev; U = wgpu.BufferUsage; s.bp = s.d.create_buffer(size=64, usage=U.UNIFORM | U.COPY_DST); s.bq = s.d.create_buffer(size=4*NQ*s.W, usage=U.STORAGE | U.COPY_DST)
        s.R = 4*K + 3; s.bo = s.d.create_buffer(size=4*chains*s.R, usage=U.STORAGE | U.COPY_SRC); bx = s.d.create_buffer_with_data(data=np.ascontiguousarray(s.XY - s.mid, np.float32), usage=U.STORAGE)
        code = WGSL.replace('WWu', f'{s.W}u').replace('KKu', f'{K}u').replace('QQu', f'{NQ}u')
        s.pl = s.d.create_compute_pipeline(layout='auto', compute={'module': s.d.create_shader_module(code=code), 'entry_point': 'main'})
        s.bg = s.d.create_bind_group(layout=s.pl.get_bind_group_layout(0), entries=[{'binding': i, 'resource': {'buffer': b}} for i, b in enumerate((s.bp, bx, s.bq, s.bo))]); s.seed = int(time.time()*1000) & 0x7fffffff; s.slice = 20
    def run(s, Q, steps=1000, gam=2., beta=.03, t0=.6, t1=.05):
        s.seed += 1; p = np.zeros(16, np.uint32); p[:4] = s.seed & 0x7fffffff, steps, 0, s.n; p[4:8] = np.array([gam, beta, t0, t1], np.float32).view(np.uint32); p[12:14] = s.wh.astype(np.float32).view(np.uint32)
        s.d.queue.write_buffer(s.bq, 0, np.ascontiguousarray(Q, np.uint32)); at = 0
        while at < steps:
            sl, duty = gpu.SLICE, gpu.DUTY; to = min(steps, at + s.slice); p[8:10] = at, to; s.d.queue.write_buffer(s.bp, 0, p)
            e = s.d.create_command_encoder(); c = e.begin_compute_pass(); c.set_pipeline(s.pl); c.set_bind_group(0, s.bg); c.dispatch_workgroups(s.chains//64); c.end()
            t = time.perf_counter(); s.d.queue.submit([e.finish()]); s.d.queue.read_buffer(s.bo, 0, 4); t = time.perf_counter() - t
            if to - at == s.slice: s.slice = int(min(1000, max(2, s.slice*min(2., max(.5, sl/t)))))
            at = to; time.sleep(t*(1/duty - 1))
        return np.frombuffer(s.d.queue.read_buffer(s.bo), np.uint32).reshape(s.chains, s.R)[:, :2 + 2*s.K]
    def uncovered(s, rows):
        """(valid, uncovered points) in float64 from the exact float32 centers"""
        c = np.ascontiguousarray(rows).view(np.float32).reshape(-1, s.K, 2).astype(float); d = ((c[:, :, None] - c[:, None])**2).sum(-1); i, j = np.triu_indices(s.K, 1)
        X = s.XY - s.mid; e = ((X[None, None] - c[:, :, None])**2).sum(-1).min(1); return (d[:, i, j] >= 4 + 1e-9).all(1), e >= 1 - 1e-7
class Trim(trim.Trim):
    def __init__(s, XY, K=8, NQ=8, seed=0, chains=8192):
        s.n, s.NQ = len(XY), NQ; s.O = Oracle(XY, K, NQ, chains); s.rng = np.random.default_rng(seed); s.C = np.zeros((0, s.n), np.uint8); s.calls = 0; s.steps = 1000; s.missed = 0; s.deadline = 1e18
    def ask(s, Qs, steps):
        o = s.O; p = np.packbits(Qs, axis=1, bitorder='little'); p = np.pad(p, ((0, 0), (0, 4*o.W - p.shape[1]))).view(np.uint32); r = o.run(p, steps); s.calls += 1
        z = np.nonzero(r[:, 0] == 0)[0]; found = np.zeros(s.NQ, bool)
        if len(z):
            ok, B = o.uncovered(r[z][:, 2:]); wh = z % s.NQ; ok &= ~(B & Qs[wh]).any(1); B, wh = B[ok], wh[ok]; found[wh] = True; keep = []
            for j in np.nonzero(found)[0]: keep += trim.minimal(B[wh == j], 60)[:12]
            if keep: s.C = np.vstack([s.C, np.unique(np.array(keep, np.uint8), axis=0)])
            if len(s.C) > 60000: s.C = s.C[np.sort(np.argsort(s.C.sum(1), kind='stable')[:40000])]
        return found


class SymTrim(Trim):
    """Trim with the window's mirror symmetries: cuts are added with their mirror images; with sym=True only
    mirror-symmetric sets are searched (whole orbits are deleted)."""
    def __init__(s, XY, sym=False, group='D2', **k):
        super().__init__(XY, **k); s.sym = sym; s.steps = 300; X = np.asarray(XY, float); X = X - X.mean(0); s.perms = []
        ops = {'C2': [180], 'D1': ['m0'], 'D2': [180, 'm0'], 'C3': [120], 'D3': [120, 'm0'], 'D3b': [120, 'm90'], 'C6': [60], 'D6': [60, 'm0'], 'C4': [90], 'D4': [90, 'm0'], 'none': []}
        def perm(op):
            t = np.radians(float(op) if not isinstance(op, str) else 2*float(op[1:])); M = np.array([[np.cos(t), -np.sin(t)], [np.sin(t), np.cos(t)]])
            if isinstance(op, str): M = M @ np.diag([1, -1])
            Y = X @ M.T; d = ((Y[:, None] - X[None])**2).sum(-1); q = d.argmin(1); return q if d.min(1).max() < 1e-9 and len(set(q)) == s.n else None
        s.ok = True; lab = np.arange(s.n)
        for op in ops[group]:
            q = perm(op); s.ok &= q is not None
            if q is not None: s.perms.append(q)
        while True:
            l2 = lab.copy()
            for q in s.perms: l2 = np.minimum(l2, l2[q]); np.minimum.at(l2, q, lab)
            if (l2 == lab).all(): break
            lab = l2
        s.orb = [np.nonzero(lab == v)[0] for v in np.unique(lab)] if sym else [np.array([i]) for i in range(s.n)]
    def ask(s, Qs, steps):
        k = len(s.C); f = super().ask(Qs, steps)
        if len(s.C) > k and s.perms: s.C = np.unique(np.vstack([s.C] + [s.C[k:][:, q] for q in s.perms]), axis=0)
        return f
    def close(s, Q):
        if s.sym:
            Q = Q.copy()
            for o in s.orb:
                if Q[o].any(): Q[o] = True
        return Q
    def repair(s, Q): return s.close(super().repair(Q))
    def trim(s, Q, pref=None, steps=None, orb=None):
        Q = s.close(Q); size = 8
        while True:
            if time.time() > s.deadline: return None
            H = s.C[:, Q].sum(1) if len(s.C) else np.zeros(0)
            if (H == 0).any(): Q = s.repair(Q); s.miss(); continue
            tot = H; free = [j for j, o in enumerate(s.orb) if Q[o].any() and not (len(H) and (s.C[:, o].sum(1) >= tot).any())]
            if not free: return Q
            pr = np.array([s.rng.random() + (0 if pref is None else 2*pref[s.orb[j]].mean()) for j in free]); free = [free[i] for i in np.argsort(pr)]
            size = max(1, min(size, len(free))); Qs = np.repeat(Q[None], s.NQ, 0)
            for j in range(s.NQ):
                d = [free[j % len(free)]] if size == 1 else [free[i] for i in s.rng.permutation(min(4*size, len(free)))[:size]]
                for v in d: Qs[j, s.orb[v]] = False
            f = s.ask(Qs, steps or s.steps)
            if len(s.C): f |= (Qs.astype(np.float32) @ s.C.T.astype(np.float32) == 0).any(1)
            ok = np.nonzero(~f)[0]
            if len(ok): Q = Qs[ok[0]]; size = size if len(ok) < s.NQ//2 else size*2
            else: size = max(1, size//2)
