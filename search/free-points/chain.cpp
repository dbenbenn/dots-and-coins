// Search for small point sets that no family of pairwise disjoint open unit disks covers.
//
// r(Q) = min over families of centers pairwise >= 2 apart of max over p in Q of dist(p, nearest center).
// Q cannot be covered iff r(Q) >= 1, so the program moves the points of Q to make r(Q) large:
//   - it keeps a pool of families; each is improved by successive linear programs (polish), whose multipliers give the
//     gradient of its r in the points;
//   - one LP over the whole pool moves the points (step);
//   - simulated annealing looks for covers the pool lacks (hunt).
// Annealing can miss a cover, so r is only an upper estimate. Every set with r >= 1 therefore goes to Bundo and Nakai's
// exact verifier (doi:10.5281/zenodo.24749021). If the verifier finds a cover, it joins the pool and the climb goes on;
// if it proves there is none, the set is saved in best/ and loses its least important point.
//
// usage: DISK_VERIFIER=/path/to/disjoint_unit_disk_cover ./chain SEED TARGET HOURS LOG.jsonl [CHAINS]
//   TARGET: stop a run at this many points. CHAINS: annealing runs per hunt (250).
//   Workers started in the same directory share best/ (files N_r_sSEED_time.txt, one coordinate per line).
// build: g++ -O3 -march=native -std=c++20 -o chain chain.cpp -I$HIGHS/include/highs -L$HIGHS/lib -lhighs
//   (HiGHS, https://highs.dev, is the LP solver)
#include <Highs.h>
#include <bits/stdc++.h>
using namespace std;
typedef vector<double> V;
const int K = 9;
static mt19937_64 R; // random numbers: U uniform, G normal, LG log-uniform
static double U(double a = 0, double b = 1) { return a + (b - a) * (R() >> 11) * 0x1p-53; }
static double G() {
  static normal_distribution<double> n;
  return n(R);
}
static double LG(double a, double b) { return a * pow(b / a, U()); }
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
// a family of K disk centers; r = largest distance of a point to its nearest center; g = gradient of r in the points; sig = which
// points share a disk
struct Fam {
  array<double, 2 * K> c;
  double r;
  V g;
  vector<char> sig;
};
static Highs &lp() {
  static Highs h;
  static bool f = true;
  if (f) {
    f = false;
    h.setOptionValue("output_flag", false);
    h.setOptionValue("threads", 1);
    h.setOptionValue("presolve", "off");
    h.setOptionValue("solver", "simplex");
    h.setOptionValue("parallel", "off");
  }
  return h;
}
// the point set: x0, y0, x1, y1, ...
struct Q_ {
  int n;
  V x;
};
static double eval(const Q_ &q, const double *c, int *a = nullptr, double *dd = nullptr) {
  double m = 0;
  for (int i = 0; i < q.n; i++) {
    double b = 1e9;
    int bk = 0;
    for (int k = 0; k < K; k++) {
      double u = q.x[2 * i] - c[2 * k], v = q.x[2 * i + 1] - c[2 * k + 1], d = u * u + v * v;
      if (d < b) {
        b = d;
        bk = k;
      }
    }
    b = sqrt(b);
    if (a) a[i] = bk;
    if (dd) dd[i] = b;
    m = max(m, b);
  }
  return m;
}
// centers pairwise at least 2 apart?
static bool sep(const double *c) {
  for (int i = 0; i < K; i++)
    for (int j = 0; j < i; j++) {
      double u = c[2 * i] - c[2 * j], v = c[2 * i + 1] - c[2 * j + 1];
      if (u * u + v * v < 4 - 1e-9) return false;
    }
  return true;
}
// SLP descent of r in the centres; fills r, gradient, signature
static void polish(const Q_ &q, Fam &F, int maxit = 25, double rho = .05) {
  vector<int> a(q.n);
  V d(q.n);
  double r = eval(q, F.c.data(), a.data(), d.data());
  V g(2 * q.n, 0.);
  bool haveg = false;
  Highs &h = lp();
  for (int it = 0; it < maxit; it++) {
    HighsLp L;
    L.num_col_ = 2 * K + 1;
    L.col_cost_.assign(2 * K + 1, 0.);
    L.col_cost_[2 * K] = 1;
    L.col_lower_.assign(2 * K + 1, -rho);
    L.col_upper_.assign(2 * K + 1, rho);
    L.col_lower_[2 * K] = 0;
    L.col_upper_[2 * K] = 9;
    L.a_matrix_.format_ = MatrixFormat::kRowwise;
    auto &S = L.a_matrix_;
    S.start_ = {0};
    vector<int> pr;
    for (int i = 0; i < q.n; i++)
      if (d[i] > r - 3 * rho - 1e-6 && d[i] > 1e-6) {
        int k = a[i];
        double u = (q.x[2 * i] - F.c[2 * k]) / d[i], v = (q.x[2 * i + 1] - F.c[2 * k + 1]) / d[i];
        S.index_.insert(S.index_.end(), {2 * k, 2 * k + 1, 2 * K});
        S.value_.insert(S.value_.end(), {u, v, 1.});
        S.start_.push_back(S.index_.size());
        L.row_lower_.push_back(d[i]);
        L.row_upper_.push_back(kHighsInf);
        pr.push_back(i);
      }
    for (int i = 0; i < K; i++)
      for (int j = 0; j < i; j++) {
        double u = F.c[2 * i] - F.c[2 * j], v = F.c[2 * i + 1] - F.c[2 * j + 1], e = hypot(u, v);
        if (e < 2 + 3 * rho + 1e-6) {
          u /= e;
          v /= e;
          S.index_.insert(S.index_.end(), {2 * i, 2 * i + 1, 2 * j, 2 * j + 1});
          S.value_.insert(S.value_.end(), {u, v, -u, -v});
          S.start_.push_back(S.index_.size());
          L.row_lower_.push_back(2 - e);
          L.row_upper_.push_back(kHighsInf);
        }
      }
    L.num_row_ = L.row_lower_.size();
    h.clearSolver();
    if (h.passModel(L) == HighsStatus::kError) break;
    h.run();
    if (h.getModelStatus() != HighsModelStatus::kOptimal) break;
    const auto &s = h.getSolution();
    double pred = s.col_value[2 * K];
    fill(g.begin(), g.end(), 0.);
    for (size_t z = 0; z < pr.size(); z++) {
      int i = pr[z], k = a[i];
      double l = fabs(s.row_dual[z]);
      g[2 * i] += l * (q.x[2 * i] - F.c[2 * k]) / d[i];
      g[2 * i + 1] += l * (q.x[2 * i + 1] - F.c[2 * k + 1]) / d[i];
    }
    haveg = true;
    if (r - pred < 1e-10) break;
    auto c = F.c;
    for (int k = 0; k < 2 * K; k++) c[k] += s.col_value[k];
    vector<int> a2(q.n);
    V d2(q.n);
    double r2 = eval(q, c.data(), a2.data(), d2.data());
    if (r2 < r - 1e-12 && sep(c.data())) {
      double gain = r - r2;
      F.c = c;
      r = r2;
      a = a2;
      d = d2;
      if (gain < .25 * (r + gain - pred))
        rho *= .3;
      else
        rho = min(.1, rho * 1.5);
      if (gain < 1e-10) break;
    } else {
      rho *= .25;
      if (rho < 1e-9) break;
    }
  }
  F.r = r;
  F.g = haveg ? g : V(2 * q.n, 0.);
  vector<int> m(K, -1);
  int t = 0;
  F.sig.resize(q.n);
  for (int i = 0; i < q.n; i++) {
    if (m[a[i]] < 0) m[a[i]] = t++;
    F.sig[i] = m[a[i]];
  }
}
// start family: the K disks of a randomly placed honeycomb packing nearest to the points
static void honey(const Q_ &q, double *c) {
  double cx = 0, cy = 0;
  for (int i = 0; i < q.n; i++) {
    cx += q.x[2 * i] / q.n;
    cy += q.x[2 * i + 1] / q.n;
  }
  double hx = 0, hy = 0;
  for (int i = 0; i < q.n; i++) {
    hx = max(hx, fabs(q.x[2 * i] - cx));
    hy = max(hy, fabs(q.x[2 * i + 1] - cy));
  }
  double a = U(0, M_PI / 3), ox = U(-1, 1) * 2, oy = U(-1, 1) * 2, C = cos(a), S = sin(a);
  vector<array<double, 3>> L;
  for (int i = -5; i <= 5; i++)
    for (int j = -5; j <= 5; j++) {
      double x = 1.00001 * (2 * i + j), y = 1.00001 * sqrt(3) * j, u = x * C - y * S + ox, v = x * S + y * C + oy,
             e = max(fabs(u) - hx, 0.), f = max(fabs(v) - hy, 0.);
      L.push_back({e * e + f * f + 1e-3 * (u * u + v * v), u + cx, v + cy});
    }
  sort(L.begin(), L.end());
  for (int k = 0; k < K; k++) {
    c[2 * k] = L[k][1];
    c[2 * k + 1] = L[k][2];
  }
}
// annealing; energy sum over points of max(0, dist - tau) plus .1 per uncovered point
struct Ann {
  const Q_ &q;
  double tau;
  double dd[K][64];
  void row(const double *c, int k) {
    for (int i = 0; i < q.n; i++) {
      double u = q.x[2 * i] - c[0], v = q.x[2 * i + 1] - c[1];
      dd[k][i] = u * u + v * v;
    }
  }
  double E(int &hole) {
    double e = 0, t2 = tau * tau;
    int m = 0;
    hole = -1;
    double b[64];
    for (int i = 0; i < q.n; i++) b[i] = dd[0][i];
    for (int k = 1; k < K; k++)
      for (int i = 0; i < q.n; i++) b[i] = min(b[i], dd[k][i]);
    for (int i = 0; i < q.n; i++)
      if (b[i] >= t2) {
        e += .1 + sqrt(b[i]) - tau;
        if (R() % (++m) == 0) hole = i;
      }
    return e;
  }
  double run(double *c, int steps, double t0, double t1) {
    for (int k = 0; k < K; k++) row(c + 2 * k, k);
    int hole;
    double cur = E(hole), best = cur;
    double bc[2 * K];
    memcpy(bc, c, sizeof bc);
    double lr = log(t1 / t0);
    double sv[K][64];
    for (int st = 0; st < steps && best > 0; st++) {
      double T = t0 * exp(lr * st / steps);
      double m[2 * K];
      memcpy(m, c, sizeof m);
      int u = R() % 100, k = R() % K;
      bool all = false;
      auto disc = [&](double s, double &x, double &y) {
        double r = s * sqrt(U()), a = U(0, 2 * M_PI);
        x = r * cos(a);
        y = r * sin(a);
      };
      double x, y;
      if (u < 48) {
        disc(LG(2e-5, .6), x, y);
        m[2 * k] += x;
        m[2 * k + 1] += y;
      } else if (u < 62 && hole >= 0) {
        disc(tau, x, y);
        m[2 * k] = q.x[2 * hole] + x;
        m[2 * k + 1] = q.x[2 * hole + 1] + y;
      } else if (u < 72) {
        all = true;
        disc(LG(2e-5, .4), x, y);
        double a = LG(1e-5, .3) * (R() & 1 ? 1 : -1), C = cos(a), S = sin(a), ox = c[2 * k], oy = c[2 * k + 1];
        for (int j = 0; j < K; j++) {
          double p = c[2 * j] - ox, w = c[2 * j + 1] - oy;
          m[2 * j] = p * C - w * S + ox + x;
          m[2 * j + 1] = p * S + w * C + oy + y;
        }
      } else if (u < 82) {
        int j = (k + 1 + R() % (K - 1)) % K;
        double p = c[2 * k] - c[2 * j], w = c[2 * k + 1] - c[2 * j + 1], l = hypot(p, w),
               a = R() % 3 ? LG(1e-4, 3.) * (R() & 1 ? 1 : -1) : 0;
        p *= 2.000001 / l;
        w *= 2.000001 / l;
        m[2 * k] = c[2 * j] + p * cos(a) - w * sin(a);
        m[2 * k + 1] = c[2 * j + 1] + p * sin(a) + w * cos(a);
      } else if (u < 95) {
        int j = (k + 1 + R() % (K - 1)) % K, l = (k + 1 + R() % (K - 1)) % K;
        if (j == l) continue;
        double p = c[2 * l] - c[2 * j], w = c[2 * l + 1] - c[2 * j + 1], qq = p * p + w * w;
        if (qq > 15.99) continue;
        double s = sqrt(4.00001 / qq - .25) * (R() & 1 ? 1 : -1);
        m[2 * k] = .5 * (c[2 * j] + c[2 * l]) - s * w;
        m[2 * k + 1] = .5 * (c[2 * j + 1] + c[2 * l + 1]) + s * p;
      } else {
        all = true;
        double a = U(0, 2 * M_PI), tx = cos(a), ty = sin(a), r = -c[2 * k] * ty + c[2 * k + 1] * tx,
               s = LG(1e-4, .5) * (R() & 1 ? 1 : -1);
        for (int j = 0; j < K; j++)
          if (-c[2 * j] * ty + c[2 * j + 1] * tx >= r) {
            m[2 * j] += s * tx;
            m[2 * j + 1] += s * ty;
          }
      }
      bool ok = true;
      if (all)
        ok = sep(m);
      else
        for (int j = 0; j < K && ok; j++)
          if (j != k) {
            double p = m[2 * k] - m[2 * j], w = m[2 * k + 1] - m[2 * j + 1];
            ok = p * p + w * w >= 4;
          }
      if (!ok) continue;
      int h2;
      if (all) {
        memcpy(sv, dd, sizeof sv);
        for (int j = 0; j < K; j++) row(m + 2 * j, j);
      } else {
        memcpy(sv[k], dd[k], sizeof sv[k]);
        row(m + 2 * k, k);
      }
      double e = E(h2);
      if (e <= cur || U() < exp((cur - e) / T)) {
        cur = e;
        hole = h2;
        memcpy(c, m, sizeof m);
        if (e < best) {
          best = e;
          memcpy(bc, c, sizeof bc);
        }
      } else {
        if (all)
          memcpy(dd, sv, sizeof sv);
        else
          memcpy(dd[k], sv[k], sizeof sv[k]);
      }
    }
    memcpy(c, bc, sizeof bc);
    return best;
  }
};
typedef vector<Fam> Pool;
static int CH = 250, ST = 3000;
static double DEAD;
// keep the best family for every way to split the points among disks
static void dedupe(Pool &P, size_t cap = 400) {
  sort(P.begin(), P.end(), [](const Fam &a, const Fam &b) { return a.r < b.r; });
  set<vector<char>> s;
  Pool O;
  for (auto &f : P) {
    if (O.size() >= cap) break;
    if (s.insert(f.sig).second) O.push_back(f);
  }
  P.swap(O);
}
static void repolish(const Q_ &q, Pool &P) {
  for (auto &f : P) polish(q, f, 6, .02);
  dedupe(P);
}
// search for families below the pool's minimum; adds every good one found; returns the pool's minimum
static double hunt(const Q_ &q, Pool &P, int chains) {
  for (int z = 0; z < chains; z++) {
    double lo = P.empty() ? 1.05 : P[0].r;
    Fam F;
    bool warm = !P.empty() && U() < .4;
    if (warm)
      F.c = P[(size_t)(P.size() * U() * U())].c;
    else
      honey(q, F.c.data());
    if (U() < .6) {
      int np = R() % 6;
      for (int z2 = 0; z2 < np; z2++) {
        int k = R() % K;
        F.c[2 * k] = 60 + 10 * k;
        F.c[2 * k + 1] = 60;
      }
    }
    Ann A{q, min(lo - 1e-5, 1.02)};
    double e = A.run(F.c.data(), warm ? ST / 2 : ST, warm ? LG(.03, .3) : LG(.15, .6), .01);
    if (e < .35) {
      polish(q, F);
      if (F.r < lo + .06) P.push_back(F);
      if (F.r < lo || P.size() > 800) dedupe(P);
    }
  }
  dedupe(P);
  return P.empty() ? 9 : P[0].r;
}
// LP step: maximise min_j r_j + g_j dQ over |dQ| <= del; w = weight of each point in the optimum
static Q_ step(const Q_ &q, const Pool &P, double del, double &pred, V &w) {
  int N = 2 * q.n;
  HighsLp L;
  L.num_col_ = N + 1;
  L.sense_ = ObjSense::kMaximize;
  L.col_cost_.assign(N + 1, 0.);
  L.col_cost_[N] = 1;
  L.col_lower_.assign(N + 1, -del);
  L.col_upper_.assign(N + 1, del);
  L.col_lower_[N] = 0;
  L.col_upper_[N] = 3;
  L.a_matrix_.format_ = MatrixFormat::kRowwise;
  auto &S = L.a_matrix_;
  S.start_ = {0};
  vector<int> id;
  for (size_t j = 0; j < P.size(); j++)
    if (P[j].r < P[0].r + 2.5 * del + 1e-4) {
      for (int i = 0; i < N; i++)
        if (fabs(P[j].g[i]) > 1e-9) {
          S.index_.push_back(i);
          S.value_.push_back(-P[j].g[i]);
        }
      S.index_.push_back(N);
      S.value_.push_back(1);
      S.start_.push_back(S.index_.size());
      L.row_lower_.push_back(-kHighsInf);
      L.row_upper_.push_back(P[j].r);
      id.push_back(j);
    }
  L.num_row_ = id.size();
  Highs &h = lp();
  h.clearSolver();
  h.passModel(L);
  h.run();
  Q_ o = q;
  pred = P[0].r;
  w.assign(q.n, 0.);
  if (h.getModelStatus() != HighsModelStatus::kOptimal) return o;
  const auto &s = h.getSolution();
  pred = s.col_value[N];
  for (int i = 0; i < N; i++) o.x[i] += s.col_value[i];
  for (size_t z = 0; z < id.size(); z++) {
    double l = fabs(s.row_dual[z]);
    if (l > 1e-9)
      for (int i = 0; i < q.n; i++) w[i] += l * hypot(P[id[z]].g[2 * i], P[id[z]].g[2 * i + 1]);
  }
  return o;
}
// alternate LP steps and hunts until no step helps
static double climb(Q_ &q, Pool &P, V &w, double del, int maxit, double tmin = 1e-4) {
  double r = hunt(q, P, CH);
  int bad = 0;
  for (int it = 0; it < maxit && now() < DEAD && del > tmin; it++) {
    double pr;
    Q_ o = step(q, P, del, pr, w);
    if (pr < r + 1e-7) break;
    Pool P2 = P;
    repolish(o, P2);
    double r2 = P2[0].r;
    if (r2 > r) r2 = hunt(o, P2, CH);
    if (r2 > r + 1e-8) {
      q = o;
      P.swap(P2);
      double g = r2 - r;
      r = r2;
      bad = 0;
      if (g > .6 * (pr - r + g)) del = min(.08, del * 1.5);
    } else {
      for (auto f : P2) {
        polish(q, f);
        P.push_back(f);
      }
      dedupe(P);
      r = min(r, P[0].r);
      del *= .5;
      if (++bad > 9) break;
    }
  }
  return r;
}
static string TAG;
static int calls = 0;
static string env(const char *k, const char *d) {
  const char *e = getenv(k);
  return e ? e : d;
}
// ask the exact verifier. 1 = proved non-coverable, 0 = coverable (its cover joins the pool), -1 = no verdict. Coordinates are
// rounded to 1e-6 first.
static int certify(Q_ &q, Pool &P) {
  for (auto &x : q.x) x = round(x * 1e6) / 1e6;
  string a = "tmp/" + TAG + ".toml", b = "tmp/" + TAG + ".r.toml";
  FILE *f = fopen(a.c_str(), "w");
  fprintf(f, "scale = 100000000\n");
  for (int i = 0; i < q.n; i++)
    fprintf(f, "\n[[points]]\nx = %lld\ny = %lld\n", llround(q.x[2 * i] * 1e6) * 100, llround(q.x[2 * i + 1] * 1e6) * 100);
  fclose(f);
  unlink(b.c_str());
  calls++;
  if (system(("timeout 1200 '" + env("DISK_VERIFIER", "disjoint_unit_disk_cover") + "' --points-path " + a +
              " --center-discharge --report-path " + b + " >/dev/null 2>&1")
                 .c_str())) {}
  ifstream in(b);
  string l, t;
  while (getline(in, l)) t += l + "\n";
  if (t.find("status = 'non_coverable'") != string::npos) return 1;
  if (t.find("status = 'coverable'") == string::npos) return -1;
  size_t z = t.find("[[sample.centers]]");
  if (z == string::npos) z = t.find("centers");
  Fam F;
  for (int k = 0; k < K; k++) {
    F.c[2 * k] = 60 + 10 * k;
    F.c[2 * k + 1] = 60;
  }
  int k = 0;
  size_t e = t.find("partition", z);
  regex rx("x = (-?[0-9]+)[^-0-9]+y = (-?[0-9]+)");
  string u = t.substr(z, e == string::npos ? string::npos : e - z);
  for (sregex_iterator it(u.begin(), u.end(), rx), en; it != en && k < K; ++it, k++) {
    F.c[2 * k] = stod((*it)[1]) / 1e8;
    F.c[2 * k + 1] = stod((*it)[2]) / 1e8;
  }
  if (!sep(F.c.data()))
    for (int j = 0; j < k; j++) {
      F.c[2 * j] *= 1.00000005;
      F.c[2 * j + 1] *= 1.00000005;
    }
  double r = eval(q, F.c.data());
  if (k == 0 || r > 1.0001 || !sep(F.c.data())) {
    printf("BAD SAMPLE k %d r %.6f\n", k, r);
    return -1;
  }
  polish(q, F);
  P.push_back(F);
  dedupe(P);
  return 0;
}
static bool readset(const string &fn, Q_ &q) {
  ifstream f(fn);
  if (!f) return false;
  q.x.clear();
  double x;
  while (f >> x) q.x.push_back(x);
  q.n = q.x.size() / 2;
  return q.n > 10;
}
// start: Bundo and Nakai's 43 points
static Q_ p43() {
  Q_ q;
  q.n = 0;
  double a = .25125;
  for (int i = -1; i <= 1; i++)
    for (int j = -4; j <= 4; j++) {
      q.x.push_back(a * j);
      q.x.push_back(a * i);
      q.n++;
    }
  for (int s = -1; s <= 1; s += 2)
    for (int j = -4; j < 4; j++) {
      q.x.push_back(a * (j + .5));
      q.x.push_back(2 * a * s);
      q.n++;
    }
  return q;
}
// start: n points of a random lattice inside a random oval
static Q_ lat(int n) {
  double b = U(.85, 1.02), a = U(.22, .30), sh = U() < .6 ? .5 : (U() < .5 ? 0 : U()), ox = U(), oy = U(),
         asp = U() < .5 ? 1 : U(1, 2.2), pw = U() < .5 ? 2 : 8;
  vector<array<double, 3>> L;
  for (int i = -14; i <= 14; i++)
    for (int j = -14; j <= 14; j++) {
      double x = a * (i + ox + sh * (j & 1)), y = a * b * (j + oy);
      L.push_back({pow(fabs(x) / asp, pw) + pow(fabs(y), pw), x, y});
    }
  sort(L.begin(), L.end());
  Q_ q;
  q.n = n;
  for (int i = 0; i < n; i++) {
    q.x.push_back(L[i][1]);
    q.x.push_back(L[i][2]);
  }
  return q;
}
static void drop(Q_ &q, Pool &P, int i) {
  q.x.erase(q.x.begin() + 2 * i, q.x.begin() + 2 * i + 2);
  q.n--;
  for (auto &f : P) f.sig.clear();
}

#include <filesystem>
namespace fs = std::filesystem;
int main(int c, char **v) {
  if (c < 5) {
    fprintf(stderr, "usage: chain SEED TARGET HOURS LOG.jsonl [CHAINS]\n");
    return 2;
  }
  int seed = atoi(v[1]), NT = atoi(v[2]);
  double H = atof(v[3]);
  R.seed(seed * 7919 + 13 + time(0));
  double T0 = now();
  DEAD = T0 + 3600 * H;
  TAG = "s" + to_string(seed);
  if (c > 5) CH = atoi(v[5]);
  FILE *f = fopen(v[4], "a");
  int run = 0;
  fs::create_directories("tmp");
  fs::create_directories("best");
  auto say = [&](const char *k, const Q_ &q, double r, const char *x = "") {
    printf("s%d run %d %s n %d r %.7f calls %d %.0fs %s\n", seed, run, k, q.n, r, calls, now() - T0, x);
    fflush(stdout);
  };
  auto rec = [&](const char *k, const Q_ &q, double r) {
    fprintf(f, "{\"seed\":%d,\"run\":%d,\"kind\":\"%s\",\"n\":%d,\"r\":%.9f,\"t\":%.0f,\"Q\":[", seed, run, k, q.n, r,
            now() - T0);
    for (int i = 0; i < q.n; i++) fprintf(f, "%s[%.6f,%.6f]", i ? "," : "", q.x[2 * i], q.x[2 * i + 1]);
    fprintf(f, "]}\n");
    fflush(f);
  };
  // climb, and settle every apparent success with the verifier; true if proved
  auto settle = [&](Q_ &q, Pool &P, V &w, double &r, double del, int it) {
    for (int z = 0; z < 40 && now() < DEAD; z++) {
      r = climb(q, P, w, del, it);
      if (r < 1 + 2e-5) return false;
      int s = certify(q, P);
      if (s == 1) return true;
      if (s < 0) return false;
      r = P[0].r;
      del = .01;
    }
    return false;
  };
  while (now() < DEAD) {
    run++;
    Pool P;
    V w;
    Q_ q;
    double r = 0;
    int gm = 99;
    vector<pair<int, string>> B;
    for (auto &e : fs::directory_iterator("best")) {
      string n = e.path().filename();
      int m = atoi(n.c_str());
      if (m > 10) {
        B.push_back({m, e.path()});
        gm = min(gm, m);
      }
    }
    vector<string> C;
    for (auto &b : B)
      if (b.first <= gm + (U() < .25)) C.push_back(b.second);
    bool fresh = C.empty() || U() < .2;
    if (fresh) {
      q = U() < .25 ? p43() : lat(max(gm < 99 ? gm : 43, NT) + R() % 4);
      for (auto &x : q.x) x += .01 * G();
    } else {
      auto rv = [](const string &x) { return atof(x.substr(x.find('_', x.rfind('/')) + 1).c_str()); };
      sort(C.begin(), C.end(), [&](const string &a, const string &b) { return rv(a) > rv(b); });
      if (!readset(C[(size_t)(C.size() * U() * U())], q)) continue;
      double s = LG(1e-5, .02);
      for (auto &x : q.x) x += s * G();
    }
    bool ok = settle(q, P, w, r, .02, 60);
    say(fresh ? "fresh" : "start", q, r, ok ? "proved" : "");
    int fail = 0;
    double best = r;
    bool good = ok;
    while (now() < DEAD) {
      if (ok) {
        char nm[99];
        snprintf(nm, 99, "best/%d_%.6f_s%d_%ld.txt", q.n, r, seed, (long)time(0));
        {
          ofstream o(string(nm) + ".t");
          o.precision(8);
          for (auto x : q.x) o << x << "\n";
        }
        if (q.n <= gm) {
          fs::rename(string(nm) + ".t", nm);
        } else
          fs::remove(string(nm) + ".t");
        say("PROVED", q, r);
        rec("proved", q, r);
        ok = false;
        good = true;
        gm = min(gm, q.n);
        if (q.n <= NT) break;
        vector<pair<double, int>> o;
        for (int i = 0; i < q.n; i++) o.push_back({w[i] * exp(.7 * G()), i});
        sort(o.begin(), o.end());
        drop(q, P, o[0].second);
        repolish(q, P);
        ok = settle(q, P, w, r, .03, 60);
        say("drop", q, r);
        best = r;
        fail = 0;
        continue;
      }
      if (!good && q.n > gm && best < .995) break;
      if (q.n < gm - 1) break;
      if (fail >= 30) {
        rec("end", q, best);
        say("end", q, best);
        break;
      }
      Q_ o = q;
      Pool P2 = P;
      if (U() < .5) {
        double s = LG(.003, .08);
        int m = 1 + R() % 8;
        for (int z = 0; z < m; z++) {
          int i = R() % o.n;
          o.x[2 * i] += s * G();
          o.x[2 * i + 1] += s * G();
        }
      } else {
        int i = 0;
        double b = 1e9;
        for (int j = 0; j < o.n; j++) {
          double e = w[j] * exp(G());
          if (e < b) {
            b = e;
            i = j;
          }
        }
        int j = R() % o.n;
        o.x[2 * i] = o.x[2 * j] + .2 * G();
        o.x[2 * i + 1] = o.x[2 * j + 1] + .2 * G();
      }
      repolish(o, P2);
      V w2;
      double r2 = 0;
      bool k2 = settle(o, P2, w2, r2, .02, 40);
      if (k2 || r2 > best + 1e-7) {
        q = o;
        P = P2;
        w = w2;
        best = r = r2;
        fail = 0;
        ok = k2;
        say("hop", q, r);
      } else {
        fail++;
        // families the trial met also bound the current set
        for (size_t z = 0; z < P2.size() && z < 60; z++) {
          Fam F = P2[z];
          polish(q, F, 8);
          if (F.r < P[0].r + .03) P.push_back(F);
        }
        dedupe(P);
        best = min(best, P[0].r);
        r = best;
      }
    }
  }
}
