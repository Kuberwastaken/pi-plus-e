#!/bin/bash
# Tamper-resistant acceptance test for a candidate proof of Irrational (π + e).
# Candidate file must declare `theorem PiPlusE_main : Irrational (Real.pi + Real.exp 1)`.
# PASS only if: (1) no forbidden constructs in source, (2) compiles, (3) a SEPARATE clean
# checker file re-states the target with fully qualified Mathlib names and accepts the term,
# (4) #print axioms lists only propext / Classical.choice / Quot.sound.
set -u
exec 9>/tmp/lean.lock; flock 9   # serialize Lean runs across agents
cand=$(realpath "$1"); work=$(mktemp -d)
bad=$(grep -nE '(^|[^A-Za-z_])(axiom|sorry|admit|native_decide|implemented_by|extern|unsafe|opaque|macro|syntax|notation|infix|prefix|postfix|elab|macro_rules|initialize|builtin_initialize|run_cmd|run_elab|ofReduceBool|Lean\.Elab|set_option +debug|instance +:? *Irrational|def +Irrational|def +pi|abbrev +pi|local +notation)' "$cand")
if [ -n "$bad" ]; then echo "REJECT forbidden construct:"; echo "$bad" | head; exit 2; fi
cp "$cand" "$work/Cand.lean"
TT=${TARGET_TYPE:-'@Irrational (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) Real.pi (Real.exp 1))'}
cat > "$work/Verify.lean" <<'V'
import Cand
theorem verified_target : TARGET_TYPE := PiPlusE_main
#print axioms verified_target
V
sed -i "s|TARGET_TYPE|$TT|" "$work/Verify.lean"
cd /home/claude/mathlib && export PATH=/home/claude/lean/lean-4.33.1-linux/bin:$PATH
LP=$(lake env printenv LEAN_PATH)
out1=$(cd $work && LEAN_PATH=$LP:$work lean -o "$work/Cand.olean" "$work/Cand.lean" 2>&1)
if echo "$out1" | grep -q "error"; then echo "FAIL (candidate does not compile)"; echo "$out1" | grep -m5 error; exit 1; fi
out2=$(cd $work && LEAN_PATH=$LP:$work lean "$work/Verify.lean" 2>&1)
echo "$out2" | grep -q "error" && { echo "FAIL (statement mismatch or no PiPlusE_main)"; echo "$out2" | grep -m5 error; exit 1; }
ax=$(echo "$out2" | grep "depends on axioms" )
[ -z "$ax" ] && { echo "FAIL (no axiom report)"; exit 1; }
extra=$(echo "$ax" | sed 's/.*\[//; s/\]//' | tr ',' '\n' | tr -d ' ' | grep -vE '^(propext|Classical.choice|Quot.sound)$' | grep -v '^$')
[ -n "$extra" ] && { echo "REJECT non-standard axioms: $extra"; exit 2; }
echo "PASS: $ax"
