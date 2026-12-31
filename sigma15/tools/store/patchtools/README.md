Tools of the patch rounds (30 December), copied from `/tmp/sigma15-native`; they use paths there.
1. `now.sh`: finished patches (`finP*/plan.json`) join `fin/plan.json`, beelink's files are fetched, all rows -> `all.npz`, cells still to come -> `maskplan.json`.
2. `loopscan.py DIR N CERT1 CERT2 PLAN..`: table with the rows of `all.npz` without the cells of the plans, mining with both certificates, cells whose row is above the table g16 where Phi is high whatever the certificate; these are left out, and again, until nothing new comes. Result `DIR/list.json`.
3. `mkP7.py LIST OUT TAG [a,b ..]`: one more level of patches for these cells, set and steps one size finer than the last file with this cell -> `OUT/plan.json`; then `onepass.py run OUT 1 8`.
4. `rowv.py a,b ..`: where a row exceeds the table; `cmpp.py PATCH OLD`: gain of a patch; `tri1.py`: Phi and rows of single triangles.
Contact distance 2, cells (69,69) and (72,69): parts are narrower than the steps, `h` must be `0.002t` with `tang` 6e-6 (finP8).
