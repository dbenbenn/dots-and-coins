// Free search for a small set in no shifted and turned copy of the densest packing (see common.hpp); found the 37 points.
// Starts are random patches, disks, pairs of disks and symmetric sets of about 44 points; after each success the least
// important point is dropped. Workers with the same OUTDIR share their sets (files N_f_sSEED_RUN.txt, "x y" per line).
// usage: ./free SEED HOURS OUTDIR [STARTFILE]
// build: g++ -O3 -march=native -std=c++20 -o free free.cpp -I$HIGHS/include/highs -L$HIGHS/lib -lhighs
#include "common.hpp"

int main(int c, char **v) {
  if (c < 4) {
    fprintf(stderr, "usage: free SEED HOURS OUTDIR [STARTFILE]\n");
    return 2;
  }
  int seed = atoi(v[1]);
  R.seed(seed * 7919 + 13);
  double t0 = now();
  DEAD = t0 + 3600 * atof(v[2]);
  string D = v[3];
  fs::create_directories(D);
  int run = 0;
  while (now() < DEAD) {
    run++;
    int gm = 99;
    vector<pair<double, string>> B;
    for (auto &e : fs::directory_iterator(D)) {
      string n = e.path().filename();
      if (n.size() < 4 || n.substr(n.size() - 4) != ".txt") continue;
      int m = atoi(n.c_str());
      double r = atof(n.substr(n.find('_') + 1).c_str());
      gm = min(gm, m);
      B.push_back({m * 10 - r, e.path()});
    }
    sort(B.begin(), B.end());
    S Q;
    bool fresh = B.empty() || U() < .4;
    string kind;
    if (c > 4 && run == 1 && seed % 2) {
      rd(v[4], Q);
      kind = "file";
    } else if (!fresh) {
      int k = min<int>(B.size(), 12);
      if (!rd(B[(int)(k * U() * U())].second, Q)) continue;
      double s = LG(1e-4, .05);
      for (auto &q : Q) {
        q[0] += s * G();
        q[1] += s * G();
      }
      kind = "best";
    } else {
      int n = gm < 99 ? min(gm + 4, 44) : 44;
      int ty = R() % 4;
      double Rm = LG(.8, 2.2), as = U(1, 2.5);
      if (ty == 0) { // random hex-ish patch
        double a = Rm * sqrt(M_PI * 1.15 / n), o = U(0, T60);
        vector<array<double, 3>> L;
        double ox = U(), oy = U();
        for (int i = -20; i <= 20; i++)
          for (int j = -20; j <= 20; j++) {
            double x = a * (i + ox + .5 * (j + oy)), y = a * S3 / 2 * (j + oy), X = (x * cos(o) - y * sin(o)) * sqrt(as),
                   Y = (x * sin(o) + y * cos(o)) / sqrt(as);
            L.push_back({x * x + y * y, X, Y});
          }
        sort(L.begin(), L.end());
        for (int i = 0; i < n; i++) Q.push_back({L[i][1] + .03 * G(), L[i][2] + .03 * G()});
        kind = "patch";
      } else if (ty == 1) {
        for (int i = 0; i < n; i++) {
          double r = Rm * sqrt(U()), t = U(0, 2 * M_PI);
          Q.push_back({r * cos(t), r * sin(t)});
        }
        kind = "disk";
      } else if (ty == 2) {
        double d = U(1, 4);
        for (int i = 0; i < n; i++) {
          double r = .9 * sqrt(U()), t = U(0, 2 * M_PI);
          Q.push_back({r * cos(t) + (i & 1 ? d / 2 : -d / 2), r * sin(t)});
        }
        kind = "two";
      } else {
        int sy = 2 + R() % 5;
        for (int i = 0; i < n / sy; i++) {
          double r = Rm * sqrt(U()), t = U(0, 2 * M_PI);
          for (int k = 0; k < sy; k++)
            Q.push_back({r * cos(t + 2 * M_PI * k / sy) + .002 * G(), r * sin(t + 2 * M_PI * k / sy) + .002 * G()});
        }
        kind = "sym" + to_string(sy);
      }
    }
    center(Q);
    Pool P;
    V w;
    double r;
    bool ok = settle(Q, P, w, r, .05, 60);
    double best = r;
    int fail = 0;
    auto say = [&](const char *k) {
      printf("s%d run %d %s %s n %zu r %.6f rad %.2f pool %zu %.0fs\n", seed, run, kind.c_str(), k, Q.size(), r, rad(Q), P.size(),
             now() - t0);
      fflush(stdout);
    };
    say(ok ? "start-ok" : "start");
    while (now() < DEAD) {
      if (ok) {
        ok = false;
        center(Q);
        char nm[200];
        snprintf(nm, 200, "%s/%zu_%.6f_s%d_%d.txt", D.c_str(), Q.size(), r, seed, run);
        if ((int)Q.size() <= gm) {
          ofstream o(string(nm) + ".t");
          o.precision(9);
          for (auto &q : Q) o << q[0] << " " << q[1] << "\n";
          o.close();
          fs::rename(string(nm) + ".t", nm);
          gm = Q.size();
        }
        say("OK");
        if (w.size() != Q.size()) w.assign(Q.size(), 1.);
        vector<pair<double, int>> o;
        for (size_t i = 0; i < Q.size(); i++) o.push_back({w[i] * exp(.5 * G()), (int)i});
        int k = min_element(o.begin(), o.end())->second;
        Q.erase(Q.begin() + k);
        P.clear();
        ok = settle(Q, P, w, r, .05, 60);
        best = r;
        fail = 0;
        if (!ok) say("drop");
        continue;
      }
      if ((int)Q.size() > gm + 3) break;
      if (best < .985 || fail >= 25) break;
      S q = Q;
      Pool P2;
      V w2;
      double r2 = 0;
      if (U() < .5) {
        double s = LG(.01, .15);
        int m = 1 + R() % 6;
        for (int z = 0; z < m; z++) {
          int i = R() % q.size();
          q[i][0] += s * G();
          q[i][1] += s * G();
        }
      } else {
        int i = 0;
        double b = 1e9;
        for (size_t j = 0; j < q.size(); j++) {
          double e = (w.size() == q.size() ? w[j] : 1) * exp(G());
          if (e < b) {
            b = e;
            i = j;
          }
        }
        int j = R() % q.size();
        q[i] = {q[j][0] + .25 * G(), q[j][1] + .25 * G()};
      }
      ok = settle(q, P2, w2, r2, .03, 40);
      if (ok || r2 > best + 1e-6) {
        Q = q;
        P = P2;
        w = w2;
        best = r = r2;
        fail = 0;
      } else
        fail++;
    }
    r = best;
    say("end");
  }
}
