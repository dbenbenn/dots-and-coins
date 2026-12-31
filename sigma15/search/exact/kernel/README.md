# Kernel time per arc end (26 December 2026)
`python3 genends.py N MODE prims.lean > X.lean`, then compile X.lean and read "type checking took". MODE z = read the packed hints only, d = plus digits (`tri` at both cell ends, three grid angles each), dc = plus 41 Horner steps standing in for the
remainder check. Random input, no meaning. N = 4000: 67, 370, 710 microseconds per end; linear in N. A list of tuples instead of one packed number costs 1.1-1.6 ms per end just for reading.
Levers: one remainder check shared by all bands of a (disk, bin); larger files, so that strings are recomputed less often.
