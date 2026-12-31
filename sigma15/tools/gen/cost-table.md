# Pairs: cost and loss of the settings (29 December)
Hours are planned CPU hours of `native/store/drive.py plan` with the times in `native/store/rule.py` (library smp7). Losses are Lean minus the table g3 (T0), in the unit of T, mean / worst mean / worst angle.

## The plan of the bulk run
`83 files, thread hours 500.5, longest file 11.53, at most 8.0 GB kept, memory of a file at most 19.8 GB` (kept strings at most 8 GB, chunks of 8 GB: `CHG=8 drive.py plan DIR box/tab/g3 rule.py 12 8`; files of at most 24 h: about 430 h before the last correction of the string times).
Sets with 5 hours or more. "repeated" = strings computed again because a band of the kept side is cut into several files; the rest of a set's hours in the plan is the repeated transforms of the kept side (one per chunk).
The graded cells next to the touching distances 2 and 3.46 (sets with x, y, z) take 47 of the 470 h.

| set | strings + products | strings | once each | repeated | products |
|---|---|---|---|---|---|
| DE2 | 73.5 | 54.7 | 26.7 | 28.0 | 18.8 |
| CA2 | 59.8 | 42.8 | 21.3 | 21.5 | 17.0 |
| A03 | 46.8 | 38.0 | 17.8 | 20.2 | 8.8 |
| CC2 | 26.6 | 20.8 | 15.9 | 4.9 | 5.7 |
| DC2 | 26.0 | 10.6 | 7.2 | 3.4 | 15.5 |
| BB4 | 20.7 | 12.5 | 9.6 | 2.9 | 8.2 |
| CB2 | 17.3 | 7.1 | 5.7 | 1.4 | 10.1 |
| DD2 | 15.1 | 10.1 | 9.2 | 0.9 | 5.0 |
| CC3 | 14.5 | 13.6 | 12.6 | 1.0 | 0.8 |
| BA1 | 13.4 | 8.5 | 6.8 | 1.7 | 4.8 |
| AA3 | 13.2 | 10.0 | 8.6 | 1.4 | 3.2 |
| BB2 | 9.8 | 7.5 | 6.7 | 0.8 | 2.3 |
| DE3 | 9.7 | 8.3 | 8.2 | 0.1 | 1.3 |
| DC4 | 8.9 | 6.8 | 6.8 | 0.0 | 2.1 |
| BB1 | 8.6 | 5.9 | 5.9 | 0.0 | 2.7 |
| BB3 | 8.5 | 4.9 | 4.9 | 0.0 | 3.6 |
| CB3 | 7.4 | 6.8 | 6.8 | 0.0 | 0.6 |
| CB3y | 7.1 | 6.9 | 6.9 | 0.0 | 0.3 |
| BB4x | 7.0 | 5.9 | 5.9 | 0.0 | 1.1 |
| DC5 | 6.0 | 5.1 | 5.1 | -0.0 | 0.9 |

## Single changes against the settings of the ladder ("today")
Files of at most 12 h. Columns: change, pairs measured, hours, hours saved, loss, change of the mean loss, hours saved per .01. K2: 2 tiles for an angle; n8 to n12: 2^n angles; gNU_NS: grid; pK: K parts of a cell; y5: s step .5; y1: one part for s.
**The losses are those of single string cells.** The need of a rectangle is the maximum over all its cells and is larger; this hid the loss of DC2 for s from 2.2 to 2.4 (2 parts: +.35 to +.50 in the mean; 4 parts: +.13 to +.20). Prefer the tables of the samples below.

| set | change | pairs | hours | saved | loss | change | h per .01 |
|---|---|---|---|---|---|---|---|
| CB2 | today | 8 | 42 | | 0.15 / 0.30 / 0.97 | | |
| | K2 | 8 | 32 | 10 | 0.27 / 0.50 / 1.23 | +0.12 | 0.8 |
| | g16_2 | 8 | 22 | 20 | 0.26 / 0.48 / 1.31 | +0.11 | 1.8 |
| | g32_1 | 8 | 22 | 19 | 0.21 / 0.42 / 1.17 | +0.06 | 3.2 |
| | n9 | 8 | 18 | 23 | 0.42 / 0.94 / 1.51 | +0.27 | 0.9 |
| | p2 | 8 | 37 | 5 | 0.20 / 0.42 / 1.19 | +0.05 | 0.9 |
| | y1 | 8 | 40 | 2 | 0.22 / 0.62 / 2.12 | +0.07 | 0.2 |
| | g32_1K2 | 8 | 17 | 25 | 0.37 / 0.68 / 1.54 | +0.22 | 1.1 |
| | g32_1p2 | 8 | 19 | 23 | 0.27 / 0.54 / 1.40 | +0.12 | 1.9 |
| DC2 | today | 8 | 52 | | -0.08 / -0.02 / 0.22 | | |
| | K2 | 8 | 42 | 10 | 0.01 / 0.09 / 0.40 | +0.09 | 1.1 |
| | n9 | 8 | 22 | 30 | 0.23 / 0.32 / 0.85 | +0.31 | 1.0 |
| | p2 | 8 | 46 | 6 | -0.04 / 0.02 / 0.27 | +0.04 | 1.5 |
| | y1 | 8 | 47 | 5 | -0.08 / -0.03 / 0.21 | +0.00 | - |
| | p2y1 | 8 | 43 | 9 | -0.04 / 0.02 / 0.26 | +0.04 | 2.3 |
| | p2y1K2 | 8 | 38 | 14 | 0.04 / 0.13 / 0.44 | +0.12 | 1.1 |
| | y5p2 | 8 | 26 | 26 | -0.02 / 0.02 / 0.39 | +0.06 | 4.4 |
| | y5p2K2 | 8 | 21 | 31 | 0.06 / 0.13 / 0.55 | +0.14 | 2.2 |
| BB4 | today | 6 | 73 | | 0.09 / 0.13 / 1.65 | | |
| | g32_2 | 6 | 35 | 38 | 0.11 / 0.18 / 1.91 | +0.02 | 19.0 |
| | g32_2n10 | 6 | 16 | 57 | 0.20 / 0.30 / 2.96 | +0.11 | 5.2 |
| | n10 | 6 | 31 | 42 | 0.17 / 0.27 / 2.70 | +0.08 | 5.3 |
| | p1 | 6 | 63 | 10 | 0.15 / 0.24 / 4.37 | +0.06 | 1.6 |
| AA3 | today | 6 | 33 | | 0.08 / 0.10 / 0.26 | | |
| | K2 | 6 | 23 | 9 | 0.13 / 0.17 / 0.39 | +0.05 | 1.9 |
| | g64_3 | 6 | 14 | 18 | 0.13 / 0.17 / 0.40 | +0.05 | 3.7 |
| | n8 | 6 | 13 | 19 | 0.14 / 0.17 / 0.64 | +0.06 | 3.2 |
| | n8g64_3 | 6 | 7 | 26 | 0.20 / 0.24 / 0.81 | +0.12 | 2.1 |
| | p2 | 6 | 25 | 8 | 0.10 / 0.13 / 0.30 | +0.02 | 3.9 |
| CC2 | today | 8 | 29 | | 0.05 / 0.15 / 1.39 | | |
| | K2 | 8 | 17 | 12 | 0.18 / 0.34 / 1.92 | +0.13 | 0.9 |
| | g16_2 | 8 | 14 | 15 | 0.15 / 0.28 / 2.09 | +0.10 | 1.5 |
| | g32_1 | 8 | 14 | 15 | 0.12 / 0.24 / 1.80 | +0.07 | 2.1 |
| | n9 | 8 | 12 | 17 | 0.65 / 0.94 / 4.39 | +0.60 | 0.3 |
| | p2 | 8 | 19 | 10 | 0.19 / 0.52 / 1.44 | +0.14 | 0.7 |
| BB3 | today | 6 | 36 | | 0.05 / 0.11 / 0.39 | | |
| | K2 | 6 | 24 | 12 | 0.10 / 0.16 / 0.46 | +0.05 | 2.4 |
| | g32_1 | 6 | 17 | 19 | 0.09 / 0.16 / 0.60 | +0.04 | 4.8 |
| | n10 | 6 | 15 | 21 | 0.10 / 0.17 / 0.31 | +0.05 | 4.3 |
| | p1 | 6 | 29 | 7 | 0.10 / 0.21 / 1.43 | +0.05 | 1.5 |
| BA3 | today | 6 | 24 | | 0.05 / 0.06 / 0.21 | | |
| | g32_2 | 6 | 11 | 13 | 0.07 / 0.09 / 0.27 | +0.02 | 6.5 |
| | g32_2n10 | 6 | 5 | 19 | 0.08 / 0.11 / 0.26 | +0.03 | 6.3 |
| | n10 | 6 | 10 | 14 | 0.06 / 0.09 / 0.19 | +0.01 | 14.3 |
| BB1 | today | 6 | 26 | | 0.07 / 0.12 / 0.38 | | |
| | K2 | 6 | 17 | 8 | 0.15 / 0.23 / 0.58 | +0.08 | 1.0 |
| | g16_2 | 6 | 13 | 12 | 0.17 / 0.27 / 0.62 | +0.10 | 1.2 |
| | g32_1 | 6 | 14 | 12 | 0.12 / 0.21 / 0.55 | +0.05 | 2.4 |
| | n9 | 6 | 12 | 14 | 0.24 / 0.39 / 0.66 | +0.17 | 0.8 |
| | p2 | 6 | 20 | 5 | 0.16 / 0.30 / 1.16 | +0.09 | 0.6 |
| DD2 | today | 8 | 15 | | -0.07 / 0.06 / 0.45 | | |
| | K2 | 8 | 11 | 5 | 0.02 / 0.22 / 0.72 | +0.09 | 0.5 |
| | n9 | 8 | 7 | 8 | 0.30 / 0.74 / 1.23 | +0.37 | 0.2 |
| | p2 | 8 | 11 | 5 | 0.03 / 0.26 / 0.98 | +0.10 | 0.5 |
| CA2 | today | 6 | 89 | | 0.11 / 0.23 / 0.56 | | |
| | g16_2K2 | 6 | 25 | 64 | 0.64 / 0.92 / 1.43 | +0.53 | 1.2 |
| | g16_2p4 | 6 | 29 | 61 | 0.40 / 0.56 / 1.07 | +0.29 | 2.1 |
| | n9 | 6 | 32 | 58 | 0.37 / 0.45 / 0.84 | +0.26 | 2.2 |
| A03 | today | 5 | 49 | | 0.12 / 0.26 / 1.17 | | |
| | K2 | 5 | 33 | 16 | 0.19 / 0.38 / 1.37 | +0.07 | 2.2 |
| | g64_12 | 5 | 22 | 27 | 0.31 / 0.65 / 1.82 | +0.19 | 1.4 |
| | g64_6 | 5 | 5 | 44 | 0.53 / 0.94 / 2.68 | +0.41 | 1.1 |
| DE2 | today | 8 | 113 | | -0.04 / 0.04 / 0.26 | | |
| | n11 | 8 | 78 | 35 | 0.08 / 0.19 / 0.47 | +0.12 | 2.9 |
| | n11K2 | 8 | 46 | 66 | 0.16 / 0.28 / 0.56 | +0.20 | 3.3 |
| | n11p2 | 8 | 46 | 67 | 0.22 / 0.35 / 0.74 | +0.26 | 2.6 |
| | p2 | 8 | 76 | 36 | 0.12 / 0.21 / 1.01 | +0.16 | 2.3 |

Taken: BB4 g32_2, BA3 g32_2n10, DC2 y5 with 2 parts for r and 4 for s, BB3 n10, CB2 g32_1, DE2 n11 with 4 tiles, BB1 g32_1, CA2 p4 (88 to 63 h with the old times, +.09), AA3 g64_3. Not taken: DD2 K2, CC2 g32_1, A03 K2.

## Need of whole rectangles minus the table g3 (Lean, random blocks)
First sample (settings of 05:47: DD2 with 2 tiles, AA3 on 64_6, DC2 with 2 parts for s), on beelink:
```
rows 9102 -> /tmp/sigma15-native/gen/bx_g3.npz
set    rows | need - table: mean, mean of the largest over angles | worst rectangle: mean, largest
AA2       3 | +0.322 +0.784 | +0.484 +1.329   blocks 3
AA3       3 | +0.157 +0.633 | +0.316 +0.999   blocks 3
BA1      54 | +0.389 +0.999 | +0.768 +2.657   blocks 9
BA1x     37 | +0.338 +0.833 | +1.635 +3.129   blocks 7
BA2     273 | +0.137 +0.404 | +0.221 +1.532   blocks 6
BA2x     66 | +0.453 +0.761 | +3.346 +6.364   blocks 3
BA3       2 | +0.074 +0.161 | +0.088 +0.163   blocks 2
BA3x    129 | +0.397 +0.557 | +2.444 +2.849   blocks 3
BB1    1275 | -0.032 +0.157 | +0.190 +0.508   blocks 6
BB1x     79 | +0.081 +0.237 | +0.226 +0.994   blocks 6
BB1y    251 | +0.082 +0.253 | +0.655 +1.814   blocks 6
BB1z     32 | +0.166 +0.458 | +0.213 +0.525   blocks 2
BB2     321 | +0.138 +0.409 | +0.474 +1.276   blocks 6
BB2x     65 | +0.054 +0.135 | +0.103 +0.209   blocks 2
BB2y     80 | +0.028 +0.235 | +0.218 +0.943   blocks 2
BB2z     32 | +0.234 +0.633 | +0.438 +1.043   blocks 2
BB3     513 | +0.160 +0.370 | +0.251 +0.927   blocks 6
BB3x    336 | +0.149 +0.408 | +0.225 +0.617   blocks 6
BB3y    421 | +0.220 +0.489 | +0.584 +1.505   blocks 6
BB3z     80 | +0.157 +1.155 | +0.279 +1.592   blocks 2
BB4     167 | +0.091 +0.468 | +0.143 +1.575   blocks 6
BB4x    195 | +0.089 +0.207 | +0.228 +1.087   blocks 6
BB4y     80 | +0.112 +0.293 | +0.198 +0.828   blocks 2
BB4z    128 | +0.104 +0.391 | +0.126 +0.802   blocks 2
CA2      30 | +0.546 +0.786 | +1.134 +2.160   blocks 15
CA3      33 | +0.347 +0.559 | +0.476 +0.899   blocks 3
CA4      32 | +0.152 +0.224 | +0.156 +0.231   blocks 2
CB2     161 | +0.218 +0.531 | +0.610 +1.361   blocks 11
CB2y     20 | +0.268 +0.512 | +0.445 +0.812   blocks 6
CB3     162 | +0.036 +0.231 | +0.205 +1.218   blocks 6
CB3y    115 | +0.050 +0.179 | +0.191 +0.541   blocks 6
CB4      65 | +0.142 +0.515 | +0.404 +1.041   blocks 2
CB4y     38 | +0.095 +0.306 | +0.304 +0.760   blocks 6
CB5      17 | +0.128 +0.402 | +0.243 +0.875   blocks 2
CB5y     80 | +0.084 +0.247 | +0.350 +1.246   blocks 2
CC3     162 | -0.242 +0.005 | +0.150 +0.618   blocks 6
CC4     140 | +0.021 +0.704 | +0.343 +2.915   blocks 6
CC5      80 | +0.057 +0.567 | +0.344 +3.231   blocks 2
DC2     615 | +0.097 +0.326 | +0.604 +1.943   blocks 20
DC3     384 | +0.021 +0.123 | +0.166 +0.611   blocks 6
DC4     480 | -0.007 +0.120 | +0.079 +0.552   blocks 6
DC5     321 | -0.042 +0.053 | +0.028 +0.427   blocks 6
DD2    1125 | +0.122 +0.414 | +0.412 +1.497   blocks 8
DD3     420 | -0.054 +0.208 | +0.332 +3.618   blocks 6
```
Second sample (settings of the plan), on bosgame:
```
rows 2189 -> /tmp/sigma15-native/gen/zs_g3.npz
set    rows | need - table: mean, mean of the largest over angles | worst rectangle: mean, largest
AA3      12 | +0.168 +0.465 | +0.415 +1.271   blocks 12
BA3      69 | +0.089 +0.192 | +0.117 +0.248   blocks 6
BA3x    129 | +0.407 +0.533 | +2.444 +2.849   blocks 3
BB1x    331 | +0.236 +1.300 | +0.717 +3.569   blocks 6
BB1y    422 | +0.184 +1.064 | +0.692 +4.645   blocks 6
BB3x    514 | +0.121 +0.403 | +0.430 +0.936   blocks 6
BB3z     80 | +0.181 +1.792 | +0.280 +2.200   blocks 2
BB4x    195 | +0.084 +0.191 | +0.177 +0.894   blocks 6
BB4y     68 | +0.106 +0.217 | +0.160 +0.378   blocks 5
BB4z     83 | +0.204 +1.559 | +0.374 +3.593   blocks 5
CB2y    109 | +0.328 +0.656 | +0.712 +1.149   blocks 6
DC2     177 | +0.144 +0.386 | +0.291 +0.856   blocks 6
```
The strips (s below .001) have single bad rectangles next to r = 2 and 3.46; finer strips are being tested by the lead.

## Times and memory
- Second sample: 16 files, 8 threads, user time 13426 s against 14938 s planned (0.90). Files of about an hour (`meas/mid.log`): CA2 1.53 (string times for r from 4 to 9.4 raised afterwards), DE2 .96, AA3 .77 of the plan.
- First sample on beelink: wall time x 8 threads, two files at a time, is about 1.5 of the plan.
- Memory with chunks of 8 GB: CA2 11.1, AA3 17.9, DE2 7.6 GB, with .3 to .5 GB kept. `mem` of a file in plan.json = kept + 1.2 x largest chunk + 2 GB, fitted to these three files; no file with 8 GB kept has been measured.
- The parts (strings, products, transforms) were timed one string cell at a time on a loaded machine: +-30 %; the raises of the rectangles were not timed separately. Data: `meas/bn/`.
