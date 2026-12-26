# Online proportionality up to one good without predictions

dIHlHIb · [Paper](paper.pdf) · [TeX source](paper.tex)

## Prior work and result

[Du and Sun, pp. 2–3](https://arxiv.org/pdf/2609.13650v2#page=2) asked for the tight deterministic guarantee with no extra information. They bounded the factor above by order log log m / log m and gave an algorithm of order 1 / log m for a fixed population. Closing that gap is the first open question in their conclusion.

Earlier, [Choo et al.](https://proceedings.mlr.press/v306/choo26a.html) studied approximate proportionality up to one good online, and [Neoh and Teh](https://arxiv.org/abs/2609.05310) ruled out any constant factor against adaptive arrivals. [Chen](https://arxiv.org/abs/2612.26547) treats algorithms with predictions. The paper gives a short proof of the known upper order for completeness. The new part is the matching algorithm.

The algorithm here attains **order log log m / log m for every fixed n ≥ 2**, with constants depending on n. Each of m indivisible goods is assigned immediately after its value vector is revealed. No advance totals or horizon are required. After every assignment each agent's value received plus the largest individual value outside their bundle is at least the stated fraction of their proportional share. The proof permits adaptive arrivals.

## Reproduction

Run in this folder with standard Python 3.9 or later.

```sh
python3 -B check.py
```

The [subset grid](grid.py) and [polynomial check](polynomial.py) evaluate 2,016 transitions independently. The tests also check 120 online decisions for the prefix guarantee, the first parameter change, geometric-block identities and regressions for integer input. The tests use exact rational upper bounds on fractional powers.

## Use the algorithm

[allocate.py](allocate.py) accepts nonnegative integers and Python Fraction objects. Supply one row of n values per good. The output uses zero-based agent indices with stable ties. The paper uses indices starting at one.

```python
from allocate import allocate

for winner in allocate(2, [(3, 4), (1, 7), (5, 0)]):
    print(winner)
```

## Limits

The theorem leaves optimal constants and the joint dependence on population and horizon open. The certified initial two-agent factor is only 2/786433. This is an asymptotic result with no practical crossover claim.

Proofs, programs and text were produced with heavy use of AI systems. Independent AI reviews re-derived the proofs. No human expert or journal has reviewed this work.

The [license](LICENSE) is MIT for code and CC BY 4.0 for the article and README. See [CITATION.cff](CITATION.cff) for citation details.

## Lean 4.19.0

The main theorem of the paper, Theorem 1, is proved in Lean in a finite form, with explicit constants and base-two logarithms rounded down. This includes the new part, the guarantee of the algorithm. **Not** formalized are the passage to Θ with real logarithms and m → ∞, the existence of the supremum α*(n,m), the real numbers themselves and the Python code.

`Exact.guarantee` in [RealRun.lean](lean/RealRun.lean) proves the factor n/((n+1)R+1) after every positive number of arrivals, for every n ≥ 2, with the least admissible d, exact floors and the tie rules of the paper. The algorithm is one state machine. It sees only the current item and its own memory, so neither the length nor later items can enter a decision. The theorem holds over every Archimedean linearly ordered commutative ring. The reals satisfy these laws, but only the integers are supplied as an instance. `Online.guarantee` in [Guarantee.lean](lean/Guarantee.lean) separately covers rational input with an arbitrary positive denominator per entry.

`Exact.theorem1` in [TheoremOne.lean](lean/TheoremOne.lean) and `Exact.rate` in [Factors.lean](lean/Factors.lean) give the two sides of Theorem 1 as finite inequalities. Put L = floor(log₂ m) and l = floor(log₂ L). The machine above guarantees the factor n l/(C(n) L) for every m ≥ 4, where C(n) is explicit and C(2) = 9630732. For every m ≥ (n+1)(n^(n+1)+1), no deterministic machine guarantees more than 5 n l/L, even if it knows m. `Exact.optimumRate` transfers both bounds to any least upper bound of the attainable factors.

[Converse.lean](lean/Converse.lean) proves Proposition 3, the short proof of the known upper order, for every deterministic state machine, with an integer stream of exactly the requested length. The other files prove the discrete schedule, the winner rule, and the prefix and potential estimates used in the guarantee. The proof of the guarantee replaces powers of two by a linear interpolation between them. Lemma 2 is therefore covered only by a sufficient variant with L = R.

Run `sh check.sh` with the pinned toolchain. Only core and Std are needed. See [STATUS.md](STATUS.md) for the statements and limits.

The Lean files were read and rebuilt in a separate AI review. No human expert has reviewed them.
