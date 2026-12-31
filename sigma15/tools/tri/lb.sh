cd ~/claude/prove2me_workspace; LEAN_PRIORITY=8 lake build Solutions.Sigma15.$1 2>&1 | grep -v "^trace" | grep -E "^error|^info|Build c|⊢" -A${2:-14} | head -${3:-90}
