# Formal scope

Theorem 1 is **not** proved in Lean. Proposition 3, the converse, is proved in full. The guarantee of the algorithm is covered only through the conditional steps marked below.

| Claim | Coverage | Declaration |
| --- | --- | --- |
| §5 Proposition 3 | PROVED for all m ≥ (q+1)(q^(q+1)+1), q ≥ n ≥ 2 | `Converse.converse`, `Converse.block`, `Converse.many`, `Converse.pad` |
| §2 winner selection | PROVED in part on ordered integer data, including earliest maximum, all-zero bids and weak inequality at the cutoff | `Budget.earlier`, `Budget.partition`, `Budget.select`, `Budget.choose`, `Budget.validChoice`, `Budget.exampleTies` |
| §§2–3 proxy, growth and payment | PROVED in part, integer masses in common units and local weight estimates supplied | `Budget.suffixProxy`, `Budget.prefixGrowth`, `Budget.highWins`, `Budget.lowWins`, `Budget.selectedPayment` |
| §3 constant 20 and payment coefficient | PROVED for every n ≥ 2, d ≥ 3 | `Budget.powerBudget`, `Budget.enough` |
| §§3–4 exceptional terms and iteration | PROVED in part, given neighbor, growth, clipping and transition bounds | `Potential.nonprefixMass`, `Potential.extra`, `Potential.roundBound`, `Potential.allRounds` |
| §4 PROP1 denominator | PROVED given the cleared singleton score bound and H ≤ B+U | `Potential.factor` |
| §§4,6 bit length and schedule (3) | PROVED including equality, existence of a least d and monotonicity | `Schedule.bitsExact`, `Schedule.test`, `Schedule.existsFirst`, `Schedule.monotone` |
| §4 rate | PROVED in part for d > 3, with a finite base-two logarithm bound | `Schedule.previous`, `Schedule.rate` |
| Theorem 1 as a real asymptotic statement, analytic estimates, executable Python equivalence | NOT covered | — |

### Reading the statements

`Converse` uses zero-based agents. Each item is a full vector of natural numbers. The transition takes an arbitrary state and the current item and returns one winner and the new state. Initial state may encode m. Any rule on real streams can be restricted to these inputs. `V`, `B`, `U` are total, received and maximum missed value, starting at zero. A failure means V > q(B+U). `Converse.exampleTwo` instantiates n = q = 2, m = 27.

`Budget` starts after sorting. Bid numerators share denominator D. Each line records old prefix mass p, proxy z and masses u and y before and after the winner discount, before clipping. Selection depends only on t and z. The proxy lemma takes the floor of the binary logarithm of a positive integer maximum. The two branch lemmas take the comparison test, local chord and savings bounds and relevant suffix inequalities as hypotheses. Given the split, `Budget.selectedPayment` uses the actual index computed by `select` and the estimates for that choice. `Budget.exampleHigh`, `Budget.exampleLow` and `Budget.examplePayment` satisfy these hypotheses as arithmetic data. Derivation for the actual exponential weights and a proof of sorting and rescaling are outside this model.

`Potential` charges exceptional masses supplied as old/new pairs. Its arbitrary-round induction assumes a common unit Q and replaces the infinite product with 4(s+1)P(s) + Q ≤ 6(s+1)Q. `Potential.exampleRounds` uses the constant 5 in units of 4. `Schedule` uses a = n+6+ceil(log₂(s(s+1))) for s ≥ 1 and proves R floor(log₂ a) ≤ 2^(3n+1)(n+1)2(3n+1)a above the initial d. `Schedule.exampleStart` checks the initial denominator 786433. The proofs do not restrict the number of rounds or bit lengths.

The negative tests reduce that initial denominator, omit the last unit in the PROP1 denominator, and allow one fewer unit of surplus in the block induction.

### Checking

Run `sh check.sh` from the package root with Lean 4.19.0. The optional `LEAN_QUEUE` environment variable names a launcher that takes the command and its arguments. Each file is self-contained. The script checks the sources, prints theorem dependencies, allows only `propext`, `Quot.sound` and `Classical.choice`, and requires three altered statements to fail. No use of `native_decide`. No compilation to C is required.

Copyright 2026 dIHlHIb. Lean and shell code under MIT, exposition under CC BY 4.0 as in [LICENSE](LICENSE).
