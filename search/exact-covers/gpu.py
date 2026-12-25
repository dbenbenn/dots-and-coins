"""GPU oracle: for a point set Q (mask on the window U) find families of <= K disks whose bad set
(points covered 0 or >= 2 times) misses Q, with few bad points outside Q. Heuristic; callers recheck exactly."""
import numpy as np, wgpu, time, os
# length of one GPU burst (s) and busy share of the GPU: GPU_SLICE=0.012 GPU_DUTY=0.7 keeps a desktop usable
SLICE = float(os.environ.get('GPU_SLICE', '0.05')); DUTY = float(os.environ.get('GPU_DUTY', '1'))
WGSL = '''
struct P { seed:u32, steps:u32, T:u32, n:u32, alpha:f32, beta:f32, t0:f32, t1:f32, from_:u32, upto:u32, a_:u32, b_:u32 };
@group(0) @binding(0) var<uniform> prm: P;
@group(0) @binding(1) var<storage,read> tr: array<u32>;      // T*W traces; index T = empty
@group(0) @binding(2) var<storage,read> nbr: array<u32>;     // (T+1)*NB
@group(0) @binding(3) var<storage,read> plist: array<u32>;     // n+1, then the list (offset n+1)
@group(0) @binding(4) var<storage,read> qs: array<u32>;      // NQ*W
@group(0) @binding(5) var<storage,read_write> outp: array<u32>; // chains*(K+2)
@group(0) @binding(6) var<storage,read> full: array<u32>;
const W=WWu; const K=KKu; const NB=NNu; const NQ=QQu;
var<private> s: u32;
fn rnd()->u32 { s^=s<<13u; s^=s>>17u; s^=s<<5u; return s; }
fn below(m:u32)->u32 { return u32((f32(rnd()>>8u)/16777216.0)*f32(m)); }
fn uf()->f32 { return f32(rnd()>>8u)/16777216.0; }
@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) g: vec3<u32>) {
  let id=g.x; s=(id*2654435761u)^(prm.seed*1597334677u+0x9e3779b9u); if(s==0u){s=1u;} for(var i=0u;i<8u;i++){ let z=rnd(); }
  let ob=id*(2u*K+3u); let first=prm.from_==0u; if(!first){ s=outp[ob+2u+2u*K]; }
  let qb=(id%NQ)*W; let T=prm.T;
  var idx: array<u32,K>; var m: array<array<u32,W>,K>; var best: array<u32,K>;
  for(var k=0u;k<K;k++){ idx[k]=T; best[k]=T; for(var w=0u;w<W;w++){ m[k][w]=0u; } }
  var cq=0u; var co=0u; for(var w=0u;w<W;w++){ cq+=countOneBits(full[w]&qs[qb+w]); co+=countOneBits(full[w]&~qs[qb+w]); }
  var cur=prm.alpha*f32(cq)+prm.beta*f32(co); var bq=cq; var bo=co;
  var o: array<u32,W>; var t: array<u32,W>; var bad: array<u32,W>;
  if(!first){ bq=outp[ob]; bo=outp[ob+1u]; for(var k=0u;k<K;k++){ best[k]=outp[ob+2u+k]; idx[k]=outp[ob+2u+K+k]; for(var w=0u;w<W;w++){ m[k][w]=tr[idx[k]*W+w]; } }
    cq=0u; co=0u; for(var w=0u;w<W;w++){ var a=0u; var b=0u; for(var j=0u;j<K;j++){ b|=a&m[j][w]; a|=m[j][w]; } let bd=full[w]&~(a&~b); cq+=countOneBits(bd&qs[qb+w]); co+=countOneBits(bd&~qs[qb+w]); }
    cur=prm.alpha*f32(cq)+prm.beta*f32(co); }
  let lr=log(prm.t1/prm.t0);
  for(var st=prm.from_; st<prm.upto; st++){
    let temp=prm.t0*exp(lr*f32(st)/f32(prm.steps));
    var k=below(K);
    for(var w=0u;w<W;w++){ var a=0u; var b=0u; for(var j=0u;j<K;j++){ if(j!=k){ b|=a&m[j][w]; a|=m[j][w]; } } o[w]=a; t[w]=b; }
    for(var rep=0u; rep<6u; rep++){
      let u=below(100u); var c=T;
      if(u<50u){ c=nbr[idx[k]*NB+below(NB)]; }
      else if(u<85u){ // a trace through a random bad point of Q
        let w0=below(W); var p=1000u;
        for(var z=0u; z<W; z++){ let w=(w0+z)%W; let nc=~(o[w]|m[k][w])&full[w]&qs[qb+w];
          if(nc!=0u){ var x=nc; let r=below(countOneBits(nc)); for(var y=0u;y<r;y++){ x&=x-1u; } p=w*32u+countTrailingZeros(x); break; } }
        if(p<1000u){ let a=plist[p]; c=plist[prm.n+1u+a+below(plist[p+1u]-a)]; } else { c=below(T); } }
      else if(u<96u){ c=below(T); }
      var nq=0u; var no=0u;
      for(var w=0u;w<W;w++){ let x=tr[c*W+w]; let e=(o[w]&~t[w]&~x)|(~o[w]&x); let b=full[w]&~e; nq+=countOneBits(b&qs[qb+w]); no+=countOneBits(b&~qs[qb+w]); }
      let v=prm.alpha*f32(nq)+prm.beta*f32(no);
      if(v<=cur || uf()<exp((cur-v)/temp)){ cur=v; idx[k]=c; for(var w=0u;w<W;w++){ m[k][w]=tr[c*W+w]; }
        if(nq<bq || (nq==bq && no<bo)){ bq=nq; bo=no; best=idx; } }
    }
  }
  outp[ob]=bq; outp[ob+1u]=bo; for(var k=0u;k<K;k++){ outp[ob+2u+k]=best[k]; outp[ob+2u+K+k]=idx[k]; } outp[ob+2u+2u*K]=s;
}
'''
class Oracle:
    def __init__(s, tw, n, K=10, NB=32, NQ=1, chains=16384, dev=None):
        """tw: (T,W) uint32 traces."""
        s.T, s.W = tw.shape; s.n, s.K, s.NQ, s.chains = n, K, NQ, chains
        s.tw = np.vstack([tw, np.zeros((1, s.W), np.uint32)])
        ad = wgpu.gpu.request_adapter_sync(power_preference='high-performance'); s.info = ad.info
        s.d = dev or ad.request_device_sync(required_limits={'max-storage-buffers-per-shader-stage': 8})
        bits = np.unpackbits(s.tw.view(np.uint8), axis=1, bitorder='little')[:, :n]
        s.bits = bits
        nb = s.neighbors(NB)
        ls = [np.nonzero(bits[:s.T, p])[0] for p in range(n)]; off = np.concatenate([[0], np.cumsum([len(x) for x in ls])])
        U = wgpu.BufferUsage
        mk = lambda arr, u=U.STORAGE: s.d.create_buffer_with_data(data=np.ascontiguousarray(arr), usage=u | U.COPY_DST)
        fullm = np.packbits(np.ones(n, np.uint8), bitorder='little'); f = np.zeros(4*s.W, np.uint8); f[:len(fullm)] = fullm
        s.bp = s.d.create_buffer(size=48, usage=U.UNIFORM | U.COPY_DST); s.bq = mk(np.zeros((NQ, s.W), np.uint32))
        s.bo = s.d.create_buffer(size=4*chains*(2*K+3), usage=U.STORAGE | U.COPY_SRC)
        bufs = [s.bp, mk(s.tw), mk(nb), mk(np.concatenate([off]+ls).astype(np.uint32)), s.bq, s.bo, mk(f.view(np.uint32))]
        code = WGSL.replace('WWu', f'{s.W}u').replace('KKu', f'{K}u').replace('NNu', f'{NB}u').replace('QQu', f'{NQ}u')
        s.pl = s.d.create_compute_pipeline(layout='auto', compute={'module': s.d.create_shader_module(code=code), 'entry_point': 'main'})
        s.bg = s.d.create_bind_group(layout=s.pl.get_bind_group_layout(0), entries=[{'binding': i, 'resource': {'buffer': b}} for i, b in enumerate(bufs)])
        s.seed = int(time.time()*1000) & 0x7fffffff
    def neighbors(s, NB):
        N = s.T+1; U = wgpu.BufferUsage; C = 4096
        code = '''
@group(0) @binding(0) var<storage,read> tr: array<u32>; @group(0) @binding(1) var<storage,read_write> o: array<u32>; @group(0) @binding(2) var<uniform> u: vec4<u32>;
@compute @workgroup_size(64) fn main(@builtin(global_invocation_id) g: vec3<u32>) { let i=g.x+u.x; if(g.x>=u.z||i>=N){return;}
 var d: array<u32,NB>; var e: array<u32,NB>; for(var k=0u;k<NB;k++){d[k]=9999u;e[k]=0u;}
 for(var jj=1u;jj<N;jj++){ let j=(i+jj)%N; var c=0u; for(var w=0u;w<W;w++){ c+=countOneBits(tr[i*W+w]^tr[j*W+w]); }
  if(c<d[NB-1u]){ var k=NB-1u; while(k>0u && d[k-1u]>c){ d[k]=d[k-1u]; e[k]=e[k-1u]; k--; } d[k]=c; e[k]=j; } }
 for(var k=0u;k<NB;k++){ o[g.x*NB+k]=e[k]; } }'''.replace('NB', f'{NB}').replace('N)', f'{N}u)').replace('<N;', f'<{N}u;').replace('%N;', f'%{N}u;').replace('W', f'{s.W}u')
        code = code.replace(f'array<u32,{NB}>', f'array<u32,{NB}>').replace(f'<{NB};', f'<{NB}u;').replace(f'k={NB}-1u', f'k={NB}u-1u').replace(f'd[{NB}-1u]', f'd[{NB}u-1u]').replace(f'g.x*{NB}+', f'g.x*{NB}u+')
        p = s.d.create_compute_pipeline(layout='auto', compute={'module': s.d.create_shader_module(code=code), 'entry_point': 'main'})
        bt = s.d.create_buffer_with_data(data=s.tw, usage=U.STORAGE); bo = s.d.create_buffer(size=4*C*NB, usage=U.STORAGE | U.COPY_SRC); bu = s.d.create_buffer(size=16, usage=U.UNIFORM | U.COPY_DST)
        g = s.d.create_bind_group(layout=p.get_bind_group_layout(0), entries=[{'binding': i, 'resource': {'buffer': b}} for i, b in enumerate((bt, bo, bu))]); out = []
        for a in range(0, N, C):
            s.d.queue.write_buffer(bu, 0, np.array([a, 0, C, 0], np.uint32)); e = s.d.create_command_encoder(); c = e.begin_compute_pass(); c.set_pipeline(p); c.set_bind_group(0, g); c.dispatch_workgroups(C//64); c.end()
            s.d.queue.submit([e.finish()]); out.append(np.frombuffer(s.d.queue.read_buffer(bo), np.uint32).reshape(C, NB)[:N-a])
        return np.vstack(out)
    def run(s, Q, steps=1000, alpha=1., beta=.1, t0=1., t1=.15):
        """in slices of about SLICE seconds of GPU time, idle the rest of the time (DUTY = busy share), so the desktop can draw"""
        s.seed += 1; p = np.zeros(12, np.uint32); p[:4] = s.seed & 0x7fffffff, steps, s.T, s.n; p[4:8] = np.array([alpha, beta, t0, t1], np.float32).view(np.uint32)
        s.d.queue.write_buffer(s.bq, 0, np.ascontiguousarray(Q, np.uint32).reshape(s.NQ, s.W)); at = 0; s.slice = getattr(s, 'slice', 50)
        while at < steps:
            to = min(steps, at + s.slice); p[8:10] = at, to; s.d.queue.write_buffer(s.bp, 0, p)
            e = s.d.create_command_encoder(); c = e.begin_compute_pass(); c.set_pipeline(s.pl); c.set_bind_group(0, s.bg); c.dispatch_workgroups(s.chains//64); c.end()
            t = time.perf_counter(); s.d.queue.submit([e.finish()]); s.d.queue.read_buffer(s.bo, 0, 4); t = time.perf_counter() - t
            if to - at == s.slice: s.slice = int(min(2000, max(5, s.slice*min(2., max(.5, SLICE/t)))))
            at = to; time.sleep(t*(1/DUTY - 1))
        return np.frombuffer(s.d.queue.read_buffer(s.bo), np.uint32).reshape(s.chains, 2*s.K+3)[:, :s.K+2]
    def bad(s, idx):
        """exact bad sets (bool, points of U) of families given as (m,K) indices"""
        return s.bits[idx].astype(np.int16).sum(1) != 1
