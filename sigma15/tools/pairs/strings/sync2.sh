#!/usr/bin/env bash
# copies the Mathlib-free files of the string program here, imports without the prefix
cd "$(dirname "$0")"; for f in Num NumS NumU SxPNum SxPGeo SxPTan SxPReg SxPCell PrDef PrDefS SxPStr; do sed 's/import Solutions\.Sigma15\./import /; s/^import Mathlib.Data.Nat.Notation/import NatN/' ~/claude/prove2me_workspace/Solutions/Sigma15/$f.lean > .t; cmp -s .t $f.lean || cp .t $f.lean; done; rm -f .t
