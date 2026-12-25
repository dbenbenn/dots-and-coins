// Shared parts of free.cpp and shapes.cpp: search for small sets that lie in no shifted and turned copy of the densest
// packing (centers Z(2,0) + Z(1,sqrt 3), open unit disks).
//
// f(Q) = min over poses (angle, shift) of the largest distance of a point to its nearest center.
// Q lies in no copy iff f(Q) >= 1, so the programs move the points to make f(Q) large. scan() collects the local minima
// over all poses, climb() moves the points by an LP over them, dec() decides by branch and bound over all poses
// (double precision with a 1e-11 margin, not a proof).
#pragma once
#include <Highs.h>
#include <bits/stdc++.h>
#include <filesystem>
using namespace std;
namespace fs = filesystem;
typedef vector<double> V;
typedef vector<array<double, 2>> S;
const double S3 = sqrt(3.0), T60 = M_PI / 3;
static mt19937_64 R;
static double U(double a = 0, double b = 1) { return a + (b - a) * (R() >> 11) * 0x1p-53; }
static double G() {
  static normal_distribution<double> n;
  return n(R);
}
static double LG(double a, double b) { return a * pow(b / a, U()); }
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
// squared distance to the lattice Z(2,0) + Z(1,sqrt 3); (vx, vy) = the offset from the nearest lattice point
static inline double dl2(double x, double y, double *vx = nullptr, double *vy = nullptr) {
  double b = y / S3, a = (x - b) / 2, fa = floor(a), fb = floor(b), m = 1e9;
  for (int i = 0; i < 2; i++)
    for (int j = 0; j < 2; j++) {
      double u = x - 2 * (fa + i) - (fb + j), v = y - S3 * (fb + j), e = u * u + v * v;
      if (e < m) {
        m = e;
        if (vx) {
          *vx = u;
          *vy = v;
        }
      }
    }
  return m;
}
struct Pose {
  double t, x, y, r;
  V g;
}; // translation (x,y)
// largest squared distance of a point of Q to the lattice in the given pose; stops above cut
static double ev(const S &Q, double t, double x, double y, double cut = 1e9) {
  double c = cos(t), s = sin(t), m = 0;
  for (auto &q : Q) {
    m = max(m, dl2(c * q[0] - s * q[1] + x, s * q[0] + c * q[1] + y));
    if (m > cut) return m;
  }
  return m;
}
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
static double rad(const S &Q) {
  double m = 0;
  for (auto &q : Q) m = max(m, hypot(q[0], q[1]));
  return m;
}
// move one pose to a local minimum of the largest distance, by successive LPs; the multipliers give the gradient in Q
static void polish(const S &Q, Pose &P, int maxit = 20, double rho = .05) {
  int n = Q.size();
  double rr = max(1., rad(Q));
  P.r = sqrt(ev(Q, P.t, P.x, P.y));
  P.g.assign(2 * n, 0.);
  Highs &h = lp();
  for (int it = 0; it < maxit; it++) {
    double c = cos(P.t), s = sin(P.t);
    HighsLp L;
    L.num_col_ = 4;
    L.col_cost_ = {0, 0, 0, 1};
    L.col_lower_ = {-rho, -rho, -rho, 0};
    L.col_upper_ = {rho, rho, rho, 9};
    auto &A = L.a_matrix_;
    A.format_ = MatrixFormat::kRowwise;
    A.start_ = {0};
    vector<array<double, 3>> K;
    for (int i = 0; i < n; i++) {
      double u = c * Q[i][0] - s * Q[i][1], v = s * Q[i][0] + c * Q[i][1], a = 0, b = 0, d = sqrt(dl2(u + P.x, v + P.y, &a, &b));
      if (d < P.r - 4 * rho - 1e-6 || d < 1e-6) continue;
      a /= d;
      b /= d;
      A.index_.insert(A.index_.end(), {0, 1, 2, 3});
      A.value_.insert(A.value_.end(), {-(-v * a + u * b) / rr, -a, -b, 1.});
      A.start_.push_back(A.index_.size());
      L.row_lower_.push_back(d);
      L.row_upper_.push_back(kHighsInf);
      K.push_back({(double)i, a * c + b * s, -a * s + b * c});
    }
    L.num_row_ = K.size();
    h.clearSolver();
    h.passModel(L);
    h.run();
    if (h.getModelStatus() != HighsModelStatus::kOptimal) break;
    auto &o = h.getSolution();
    double pr = o.col_value[3];
    fill(P.g.begin(), P.g.end(), 0.);
    for (size_t z = 0; z < K.size(); z++) {
      double l = fabs(o.row_dual[z]);
      int i = K[z][0];
      P.g[2 * i] += l * K[z][1];
      P.g[2 * i + 1] += l * K[z][2];
    }
    if (P.r - pr < 1e-9) break;
    double t = P.t + o.col_value[0] / rr, x = P.x + o.col_value[1], y = P.y + o.col_value[2], r = sqrt(ev(Q, t, x, y));
    if (r < P.r - 1e-12) {
      double g = P.r - r;
      P.t = t;
      P.x = x;
      P.y = y;
      if (g < .25 * (P.r - pr))
        rho *= .3;
      else
        rho = min(.1, rho * 1.5);
      P.r = r;
    } else {
      rho *= .25;
      if (rho < 1e-9) break;
    }
  }
}
static void canon(Pose &p) {
  double b = p.y / S3, a = (p.x - b) / 2;
  a -= floor(a);
  b -= floor(b);
  p.x = 2 * a + b;
  p.y = S3 * b;
}
typedef vector<Pose> Pool;
static void dedupe(Pool &P, double win, size_t cap = 220) {
  sort(P.begin(), P.end(), [](const Pose &a, const Pose &b) { return a.r < b.r; });
  Pool O;
  for (auto &p : P) {
    if (O.size() >= cap || (O.size() > 20 && p.r > O[0].r + win)) break;
    bool d = false;
    for (int z = (int)O.size() - 1; z >= 0 && O[z].r > p.r - 1e-6; z--) {
      double dt = fabs(remainder(p.t - O[z].t, 2 * M_PI));
      if (dt < 1e-4 && dl2(p.x - O[z].x, p.y - O[z].y) < 1e-7) {
        d = true;
        break;
      }
    }
    if (!d) O.push_back(p);
  }
  P.swap(O);
}
// all local minima seen from a randomly offset grid, below min+win
static void scan(const S &Q, Pool &P, double win, double h = .13) {
  double rr = max(1., rad(Q));
  int nt = ceil(T60 * rr / h), na = ceil(2 / h), nb = ceil(2 / h);
  double o0 = U(), o1 = U(), o2 = U();
  vector<float> v(nt * na * nb);
  float mn = 9;
  double lo = 9;
  for (auto &p : P) lo = min(lo, p.r);
  double cut = pow(min(lo, 1.05) + win + .12, 2);
  for (int k = 0; k < nt; k++) {
    double t = (k + o0) * T60 / nt;
    S q = Q;
    double c = cos(t), s = sin(t);
    for (auto &p : q) p = {c * p[0] - s * p[1], s * p[0] + c * p[1]};
    for (int i = 0; i < na; i++)
      for (int j = 0; j < nb; j++) {
        double a = (i + o1) / na, b = (j + o2) / nb;
        float e = ev(q, 0, 2 * a + b, S3 * b, cut);
        v[(k * na + i) * nb + j] = e;
        mn = min(mn, e);
      }
  }
  for (int k = 0; k < nt; k++)
    for (int i = 0; i < na; i++)
      for (int j = 0; j < nb; j++) {
        float e = v[(k * na + i) * nb + j];
        if (e > cut) continue;
        bool ok = true;
        for (int d = 1; d < 27 && ok; d++) {
          int x = k + (d % 3 + 1) % 3 - 1, y = (i + (d / 3 % 3 + 1) % 3 - 1 + na) % na, z = (j + (d / 9 + 1) % 3 - 1 + nb) % nb;
          if (x >= 0 && x < nt) ok = v[(x * na + y) * nb + z] >= e;
        }
        if (!ok) continue;
        Pose p{(k + o0) * T60 / nt, 2 * (i + o1) / na + (j + o2) / nb, S3 * (j + o2) / nb, 0, {}};
        polish(Q, p, 12);
        if (p.r < lo + win) {
          canon(p);
          P.push_back(p);
        }
      }
  dedupe(P, win);
}
// branch and bound: 1 pose found (W), 0 refuted, -1 undecided
static double W[3];
static long nodes;
static int go(const S &Q, double th, double a, double b, double ht, double ha, int d) {
  nodes++;
  double c = cos(th), s = sin(th), tx = 2 * a + b, ty = S3 * b, dt = 2 * S3 * ha, m = 0;
  for (auto &q : Q) {
    double x = sqrt(dl2(c * q[0] - s * q[1] + tx, s * q[0] + c * q[1] + ty));
    m = max(m, x);
    if (x > 1 + hypot(q[0], q[1]) * ht + dt + 1e-11) return 0;
  }
  if (m < 1 - 1e-11) {
    W[0] = th;
    W[1] = tx;
    W[2] = ty;
    return 1;
  }
  if (!d) return -1;
  for (int k = 0; k < 8; k++) {
    int r = go(Q, th + (k & 1 ? ht : -ht) / 2, a + (k & 2 ? ha : -ha) / 2, b + (k & 4 ? ha : -ha) / 2, ht / 2, ha / 2, d - 1);
    if (r) return r;
  }
  return 0;
}
static int dec(const S &Q) {
  nodes = 0;
  for (int k = 0; k < 12; k++)
    for (int i = 0; i < 8; i++)
      for (int j = 0; j < 8; j++) {
        int r = go(Q, (k + .5) * T60 / 12, (i + .5) / 8, (j + .5) / 8, T60 / 24, 1. / 16, 18);
        if (r) return r;
      }
  return 0;
}
static void center(S &Q) {
  double x0 = 1e9, x1 = -1e9, y0 = 1e9, y1 = -1e9;
  for (auto &q : Q) {
    x0 = min(x0, q[0]);
    x1 = max(x1, q[0]);
    y0 = min(y0, q[1]);
    y1 = max(y1, q[1]);
  }
  for (auto &q : Q) {
    q[0] -= (x0 + x1) / 2;
    q[1] -= (y0 + y1) / 2;
  }
}
static double DEAD;
// enforced symmetry: SM-fold rotation, with mirror images if MIR; each orbit is stored as ord() consecutive points
static int SM = 1, MIR = 0;
static int ord() { return SM * (1 + MIR); }
static array<double, 2> act(int g, double x, double y) {
  if (g >= SM) {
    y = -y;
    g -= SM;
  }
  double t = 2 * M_PI * g / SM, c = cos(t), s = sin(t);
  return {c * x - s * y, s * x + c * y};
}
[[maybe_unused]] static void expand(S &Q) {
  int o = ord();
  if (o == 1) return;
  for (size_t i = 0; i + o <= Q.size(); i += o) {
    auto q = Q[i];
    for (int g = 0; g < o; g++) Q[i + g] = act(g, q[0], q[1]);
  }
  if (Q.size() % o) Q.back() = {0, 0};
}
// move the points to raise the smallest r over the pool of poses
static double climb(S &Q, Pool &P, V &w, double del, int maxit) {
  int n = Q.size();
  scan(Q, P, .05);
  double r = P.empty() ? 9 : P[0].r;
  for (int it = 0; it < maxit && now() < DEAD && del > 2e-5 && !P.empty(); it++) {
    int N = 2 * n;
    HighsLp L;
    L.num_col_ = N + 1;
    L.sense_ = ObjSense::kMaximize;
    L.col_cost_.assign(N + 1, 0.);
    L.col_cost_[N] = 1;
    L.col_lower_.assign(N + 1, -del);
    L.col_upper_.assign(N + 1, del);
    L.col_lower_[N] = 0;
    L.col_upper_[N] = 3;
    auto &A = L.a_matrix_;
    A.format_ = MatrixFormat::kRowwise;
    A.start_ = {0};
    vector<int> id;
    for (size_t j = 0; j < P.size(); j++)
      if (P[j].r < r + 2.5 * del + 1e-4) {
        for (int i = 0; i < N; i++)
          if (fabs(P[j].g[i]) > 1e-9) {
            A.index_.push_back(i);
            A.value_.push_back(-P[j].g[i]);
          }
        A.index_.push_back(N);
        A.value_.push_back(1);
        A.start_.push_back(A.index_.size());
        L.row_lower_.push_back(-kHighsInf);
        L.row_upper_.push_back(P[j].r);
        id.push_back(j);
      }
    {
      int o = ord();
      if (o > 1) {
        for (int i = 0; i + o <= n; i += o)
          for (int g = 1; g < o; g++) {
            auto e = act(g, 1, 0), f = act(g, 0, 1);
            for (int k = 0; k < 2; k++) {
              A.index_.insert(A.index_.end(), {2 * (i + g) + k, 2 * i, 2 * i + 1});
              A.value_.insert(A.value_.end(), {1., -e[k], -f[k]});
              A.start_.push_back(A.index_.size());
              L.row_lower_.push_back(0);
              L.row_upper_.push_back(0);
            }
          }
        if (n % o) { L.col_lower_[2 * n - 2] = L.col_upper_[2 * n - 2] = L.col_lower_[2 * n - 1] = L.col_upper_[2 * n - 1] = 0; }
      }
    }
    L.num_row_ = L.row_lower_.size();
    Highs &h = lp();
    h.clearSolver();
    h.passModel(L);
    h.run();
    if (h.getModelStatus() != HighsModelStatus::kOptimal) break;
    auto o = h.getSolution();
    double pr = o.col_value[N];
    w.assign(n, 0.);
    for (size_t z = 0; z < id.size(); z++) {
      double l = fabs(o.row_dual[z]);
      if (l > 1e-9)
        for (int i = 0; i < n; i++) w[i] += l * hypot(P[id[z]].g[2 * i], P[id[z]].g[2 * i + 1]);
    }
    if (pr < r + 1e-7) break;
    S q = Q;
    for (int i = 0; i < n; i++) {
      q[i][0] += o.col_value[2 * i];
      q[i][1] += o.col_value[2 * i + 1];
    }
    Pool P2 = P;
    for (auto &p : P2) polish(q, p, 5, .02);
    dedupe(P2, .05);
    double r2 = P2.empty() ? 9 : P2[0].r;
    if (r2 > r) {
      scan(q, P2, .05);
      r2 = P2[0].r;
    }
    if (r2 > r + 1e-8) {
      double g = r2 - r;
      Q = q;
      P.swap(P2);
      r = r2;
      if (g > .6 * (pr - r + g)) del = min(.12, del * 1.5);
      if (g < 2e-6 && it > 15) break;
    } else {
      for (auto p : P2) {
        polish(Q, p, 10);
        P.push_back(p);
      }
      dedupe(P, .1);
      r = min(r, P[0].r);
      del *= .5;
    }
  }
  return r;
}
// climb; an apparent success must survive the branch and bound, otherwise the pose found joins the pool
static bool settle(S &Q, Pool &P, V &w, double &r, double del, int it) {
  for (int z = 0; z < 20 && now() < DEAD; z++) {
    r = climb(Q, P, w, del, it);
    if (r < 1 + 2e-6) return false;
    for (auto &q : Q)
      for (double &x : q) x = round(x * 1e6) / 1e6;
    int s = dec(Q);
    if (s == 0) return true;
    if (s < 0) return false;
    Pose p{W[0], W[1], W[2], 0, {}};
    polish(Q, p);
    P.push_back(p);
    dedupe(P, .1);
    r = P[0].r;
    del = .01;
  }
  return false;
}
static bool rd(string f, S &Q) {
  ifstream i(f);
  double x, y;
  Q.clear();
  while (i >> x >> y) Q.push_back({x, y});
  return Q.size() > 5;
}
