#!/usr/bin/env bash
# copies the Mathlib-free files of the workspace here, imports without the prefix
cd "$(dirname "$0")"; for f in PrDef PrDefS PrFast PrHint "$@"; do sed 's/import Solutions\.Sigma15\./import /' ~/claude/prove2me_workspace/Solutions/Sigma15/$f.lean > .t; cmp -s .t $f.lean || cp .t $f.lean; done; rm -f .t
