# How the proof for 15 points was found

Working files of the search, as they were: programs, logs and notes. **None of this is part of the proof**, and nothing here is rigorous: the programs use floating point and sampling. They found the inequality, its quadratics and the certificate that the Lean proof in the folder above then checks with exact arithmetic. The notes record the state of knowledge on the day they were written; later notes correct earlier ones, and estimates in them were often wrong.

Where to start:

- `NOTES.md`: the first test (25 December 2026) of the inequality with quadratics in the counts M and N, and what failed (one-distance bounds for pairs, few angular modes, semidefinite quadratics, 16 points). Programs of that stage are in this folder: `q.cpp`, `lp.py` (the quadratics by linear programming against a pool of point sets), `tp3.py` (triangle certificate), `stress.py`, `check3.py`.
- `PLAN.md`, `PARTC.md`: the route to a rigorous proof and its cost estimates as they changed.
- `exact/`: bounds for pair averages from the ends of arcs ("strings"), first in double precision, then in integers shaped for Lean's kernel (`exact/int/`), and the measurements that led to compiled checkers (`exact/int/native/README.md`).
- `box/`: branch and bound over all triangles and the training of the certificate against tables (`box/README.md`, `box/RESUME.md`); `box/tab/` holds the last stage, trained against the bounds that Lean itself computed. `box/tab/cert-o31.pt` is the certificate of the proof; the earlier ones were left out to save space.
- `cert/`: the quadratics (`q15.npz`) and early certificates.
- `notes-lean/`: design notes of the Lean side (`CHECKER.md`, `PAIRBOUND.md`, `PARCELS.md`) and its log (`RESUME.md`, newest state first).

Paths in the programs are those of the machine they ran on. Some programs read files of the searches for 13 and 14 points (`../fourteen`, `../paper`), which are not here, and tables that were too large to keep (`*.npz`, `*.pt`, `*.bin` beyond those included). The programs need numpy, PyTorch and a C++ compiler.
