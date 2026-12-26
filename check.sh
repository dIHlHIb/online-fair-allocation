#!/bin/sh
# Run from the package root with the pinned toolchain.
set -eu
export CC=cc
work=.proof-check-$$
mkdir "$work"
trap 'rm -f "$work"/Test.lean "$work"/log "$work"/*.olean; rmdir "$work"' 0
trap 'exit 1' INT HUP TERM
run() {
    lean -j1 "$@"
}
run --version | grep -F 'version 4.19.0,'
export LEAN_PATH="$PWD/$work"
modules="Budget Potential Schedule Converse Dyadic Ledger Payment Families Weights Transition Round Invariant Start Accounts Algorithm Guarantee Ordered Dilation Projection FiniteTests RealBids RealRule Transport RealAccounts RealPlay RealRun RateBounds AnyRule TheoremOne Factors"
for src in lean/*.lean; do
    case " $modules " in
        *" $(basename "$src" .lean) "*) ;;
        *) echo "Unlisted source $src" >&2; exit 1 ;;
    esac
    if grep -En '^[[:space:]]*prefix[[:space:]:]|(^|[^[:alnum:]_])(sorry|sorryAx|admit|axiom|unsafe|implemented_by|implementedBy|allowUnsafeReducibility|native_decide|extern|opaque|syntax|macro|elab|notation|infix[lr]?|postfix|initialize|run_tac)([^[:alnum:]_]|$)' "$src"; then
        echo "Forbidden source construct in $src" >&2
        exit 1
    fi
done
for mod in $modules; do
    src=lean/$mod.lean
    test -f "$src"
    if ! run -DwarningAsError=true -o "$work/$mod.olean" "$src" >"$work/log" 2>&1; then
        cat "$work/log" >&2
        exit 1
    fi
    cat "$work/log"
    # Fail closed on unknown dependencies, multiline or unexpected output.
    awk '
      /^\047[[:alnum:]_.]+\047 does not depend on any axioms$/ { next }
      /^\047[[:alnum:]_.]+\047 depends on axioms: \[/ {
        sub(/^.*axioms: \[/,"")
        if (!sub(/\]$/,"")) exit 1
        n=split($0,a,", ")
        for(i=1;i<=n;i++)
          if (a[i]!="propext" && a[i]!="Quot.sound" && a[i]!="Classical.choice") exit 1
        next
      }
      { exit 1 }
    ' "$work/log"
    for name in $(sed -n 's/^#print axioms //p' "$src"); do
        grep -F ".$name'" "$work/log" >/dev/null || exit 1
    done
done
audit() {
    file=$1
    shift
    for name do
        grep -Fx "#print axioms $name" "lean/$file.lean" >/dev/null || exit 1
    done
}
mutate() {
    src=lean/$1.lean
    sed "$2" "$src" >"$work/Test.lean"
    if cmp -s "$src" "$work/Test.lean"; then
        echo "Mutation missed its target" >&2
        exit 1
    fi
    if run "$work/Test.lean" >"$work/log" 2>&1; then
        echo "Mutation survived: $3" >&2
        exit 1
    fi
    if ! grep -Ei 'error: (type mismatch|application type mismatch|unsolved goals|omega|tactic|failed to prove|invalid .*argument|invalid constructor|.*has type)' "$work/log" >/dev/null; then
        cat "$work/log" >&2
        exit 1
    fi
    echo "Rejected: $3"
}
audit Budget powerBudget enough prefixGrowth highWins lowWins exampleHigh exampleLow suffixProxy earlier partition validChoice exampleTies selectedPayment examplePayment
audit Potential nonprefixMass extra roundBound allRounds factor exampleRounds
audit Schedule bitsExact test existsFirst monotone previous rate exampleStart
audit Converse block many pad converse exampleTwo
audit Dyadic chord saving
audit Ledger independent suffix
audit Payment paid
audit Families skipped totalPerm
audit Weights other
audit Transition prefixStep
audit Round scheduled
audit Invariant changeUnit stepSafe
audit Start initial sorting
audit Accounts rescore result
audit Algorithm moveOK
audit Guarantee validWinner guarantee finiteRate exampleStream
audit Ordered mulLt
audit Dilation quarters
audit Projection projection
audit FiniteTests eFloor
audit RealBids eProduct
audit RealRule eWin
audit Transport advance scoreBound
audit RealAccounts preScore finalBound
audit RealPlay sorted common
audit RealRun runOK validWinner guarantee
audit RateBounds denominator upperScale
audit AnyRule simulate failure
audit TheoremOne upper synchronize lower theorem1 examplePrefix exampleLength
audit Factors achieves capAll rate optimumRate
mutate RealRun '/^theorem guarantee /,/ := by$/s/Schedule.radius n z.d + 1/Schedule.radius n z.d/' 'drop one from the PROP1 denominator'
mutate Dyadic '/^theorem chord /,/ := by$/s/D\*w D (a+u) ≤/D*w D (a+u) + 1 ≤/' 'tighten a sharp chord by one'
mutate TheoremOne '/^theorem examplePrefix /,/ := by$/s/(z.a 0).V = 3/(z.a 0).V = 4/' 'raise the exact example total by one'
mutate RealPlay '/^theorem sorted /,/ := by$/s/(x j = x i → i ≤ j)/(x j = x i → j ≤ i)/' 'reverse the order of tied agents'
mutate Schedule '/^theorem exampleStart /s/786433/786432/' 'lower the initial denominator by one'
mutate Potential '/^theorem factor /,/ := by$/s/((n+1)\*R+1)/((n+1)*R)/' 'drop the last unit of the factor denominator'
mutate Converse '/^theorem many /s/q^(q+1) < k+r/q^(q+1) ≤ k+r/' 'allow one fewer unit of surplus'
