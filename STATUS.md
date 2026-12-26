# Formal scope

The main theorem, Theorem 1, is proved in Lean in a finite form: explicit two-sided bounds with base-two logarithms rounded down, for every fixed n ≥ 2 and every m ≥ (n+1)(n^(n+1)+1). **Not** proved in Lean are the passage to Θ with real logarithms and m → ∞, the existence of the supremum α*(n,m), the refined leading constant of §5, a construction of the real numbers and the correspondence with the Python code.

The bounds hold over every Archimedean linearly ordered commutative ring. The reals satisfy these laws, but the only instance supplied is the integers, which also shows that the laws are consistent. No estimate about scores, transitions or input precision is assumed. A separate model accepts arbitrary rational numerators and positive denominators.

| Claim | Status | Lean declarations |
| --- | --- | --- |
| §§1,4 guarantee on every nonempty prefix for n ≥ 2 | PROVED | `Exact.guarantee`, `Exact.validWinner`, `Exact.runOK` |
| Theorem 1 matching orders, finite binary logarithms and explicit constants | PROVED | `Exact.theorem1`, `Exact.achieves`, `Exact.rate`, `Exact.optimumRate` |
| §5 Proposition 3 and restriction to natural-number inputs | PROVED | `Converse.converse`, `Exact.simulate`, `Exact.failure` |
| §5 upper order as a finite bound for every deterministic rule | PROVED | `Exact.lastBlock`, `Exact.upperScale`, `Exact.upper`, `Exact.capAll` |
| §§2,6 stable order, cutoff, earliest maximum and suffix proxy | PROVED | `Exact.sorted`, `Exact.Input.eWin`, `Ledger.independent`, `Ledger.suffix`, `Budget.partition`, `Budget.earlier` |
| §3 rational substitutes for the analytic bounds and prefix payment | PROVED | `Dyadic.chord`, `Dyadic.saving`, `Ledger.paid`, `Budget.enough`, `Budget.selectedPayment` |
| §§2–3 Lemma 2 | PROVED in part, only a sufficient variant with interpolated weights and L = R | `Families.skipped`, `Online.other`, `Online.prefixStep`, `Online.round` |
| §4 potential iteration, changing units, order, maxima and base | PROVED | `Online.scheduled`, `Online.symmetric`, `Online.initial`, `Online.changeUnit`, `Online.stepSafe`, `Exact.change`, `Exact.advance` |
| §4 singleton bound and final denominator | PROVED | `Exact.scoreBound`, `Exact.finalBound`, `Online.result`, `Potential.factor` |
| §§4,6 least d including equality, monotonicity and rate | PROVED | `Schedule.bitsExact`, `Schedule.test`, `Schedule.existsFirst`, `Schedule.monotone`, `Schedule.rate`, `Exact.denominator` |
| §6 rational model at all precisions and lengths | PROVED | `Online.guarantee`, `Online.validWinner`, `Online.sorting`, `Online.finiteRate` |
| Continuous logarithms and limits, existence of real suprema, refined leading constant in §5, Python correspondence and bit complexity | NOT covered | — |

## Reading the statements

In the Exact namespace, `Scalar` gives the ordered ring laws. `Exact.Arch.above` says multiples of any positive element exceed any given element. `sm k x` adds k copies of x. No division or analytic functions are assumed. The proof is polymorphic and does not construct a concrete Lean real-number type.

`Item` supplies nonnegative values indexed by naturals. Only indices below n are agents. Finite vectors extend by zero. The winner belongs to that range and the converse uses zero extensions. `Totals` stores V, B, U, H in original units. `next` updates B on a win and the outside maximum U on a loss. `run` folds the horizon-free rule. The theorems quantify over every list, including any realized prefix after adaptive arrivals. `algorithm` packages the rule with a `Fin n` winner. `synchronize` proves its externally recorded totals agree with its own state. The memory of a rule may be any type in the lowest universe. This includes the full list of past items, so no deterministic rule is excluded.

In `RealPlay`, D is a common positive denominator. Its update multiplies by all current maxima, using one at zero. `unitAt` omits the current row’s factor. Multiplying the raw positive part and bid by this quantity represents both ratios over the new D. `preScore` handles the change from the previous scale. The current maximum already includes the incoming item. A zero maximum forces the total and bid to vanish. A shift C of the binary logarithms, common to all prefixes, grows using only the current parameters. `Online.digit` chooses the unique least d passing the paper’s test. Both models are mathematical specifications using classical choice.

`Exact.Input.exponent` uses the shifted prefix logarithm in units of 1/D. `Exact.Input.power` takes two to the floor of this ratio, and `Exact.Input.proxy` takes the suffix maximum. The shift multiplies every proxy by the same factor, so negative original logarithms still receive the mathematical floor. Sorting is by descending score, then ascending original index. The large bidder wins equality at the decision test. Without a qualifying large winner the first maximizer wins, even when every product vanishes.

`Converse` uses zero-based agents and rows of natural numbers. The transition takes an arbitrary state and the current item and returns one winner and the new state. Initial state may encode m. A failure means V > q(B+U).

`Budget.selectedPayment` and the estimates in `Potential` are conditional lemmas. Their hypotheses are supplied for the actual weights by `Ledger`, `Payment`, `Transition` and `Round`. `Budget.exampleHigh`, `Budget.exampleLow`, `Budget.examplePayment` and `Potential.exampleRounds` satisfy those hypotheses as arithmetic data. `Schedule` uses a = n+6+ceil(log₂(s(s+1))) for s ≥ 1 and proves R floor(log₂ a) ≤ 2^(3n+1)(n+1)2(3n+1)a above the initial d. `Schedule.exampleStart` checks the initial denominator 786433.

## Proof map

* For an integer logarithm numerator a = Dk + r, 0 ≤ r < D, `Dyadic.w` uses (D+r) 2^k. Its slopes increase and shifting one unit doubles it exactly. `Ledger.row` uses D times the dyadic proxy. `Ledger.paid` bounds prefix growth, stopping the charge at n+1 units to handle large clipped scores. A smaller clipped winner is charged separately. For every nonprefix, adding a skipped agent or removing a later agent supplies a controlling neighbor.
* `Online.Safe` bounds four times the potential in units of the empty set by 6 − 1/(s+1). `Online.changeUnit` transports this invariant. `Online.guarantee` applies it directly to rational inputs. `Online.Value` stores the individual numerator and denominator, and the fields of `Online.Account` share row denominator q.
* `Exact.projection` uses two integer dilations far apart with matching quarter-unit floor residues on finitely many entries and their sums. The differences of ordinary floors preserve the requested additions and positive signs. `Exact.E` asserts a property for all maps accurate on some finite set. These tests can be combined. `Exact.eFloor` preserves integer floors, and `Exact.Input.eWin` transports the entire choice including ties. `Exact.Safe` applies the same rational invariant in those projections. It survives a change of common scale by precomposing the maps with multiplication.
* For m ≥ 4 put L = floor(log₂ m), l = floor(log₂ L), C(n) = `Exact.rateConstant n`. `Exact.lower` gives l V ≤ C(n) L (B+U). When m ≥ N(n) = (n+1)(n^(n+1)+1) as well, `Exact.upper` gives a stream of that exact length and an agent with L (B+U) < 5 l V. `Exact.Guarantees` uses a positive denominator and caps the factor at one. `Exact.rate` proves attainability and a universal upper bound without assuming a supremum. `Exact.optimumRate` applies those bounds to a least upper bound if supplied. The constants are explicit but large, for example C(2) = 9630732. The passage from these floor logarithms to conventional real asymptotic notation is external.

## Checking

`Exact.examplePrefix` has two positive valuations and the exact initial denominator 786433. `Exact.exampleLength` checks the joint range at n = 2 and m = 27. `Online.exampleStream` uses distinct rational denominators. `Budget.exampleTies` tests cutoff equality and zero products. `Converse.exampleTwo` instantiates the converse.

Run `sh check.sh` from the package root with Lean 4.19.0. The script compiles every file afresh, prints theorem dependencies, allows only `propext`, `Quot.sound` and `Classical.choice`, and requires seven altered statements to fail. They drop one from the PROP1 denominator in the guarantee and in the final accounting, lower the initial denominator, allow one fewer unit of surplus in the converse, tighten a sharp chord, change the first total and reverse the order of tied agents. No use of `native_decide`. No compilation to C is required.

Copyright 2026 dIHlHIb. Lean and shell code under MIT, exposition under CC BY 4.0 as in [LICENSE](LICENSE).
