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

The new part of the paper, the guarantee of the algorithm in Theorem 1, is **not** proved in Lean. [Converse.lean](lean/Converse.lean) proves Proposition 3, the short proof of the known upper order, for every deterministic state machine, with an integer stream of exactly the requested length. The remaining Lean files prove the discrete schedule, a finite logarithmic bound, the winner rule on ordered integer data, and conditional prefix and potential estimates. The analytic link from real scores to these estimates and the full asymptotic theorem remain unformalized.

Run `sh check.sh` with the pinned toolchain. Only core and Std are needed. See [STATUS.md](STATUS.md) for the statements and limits.

The Lean files were read and rebuilt in a separate AI review. No human expert has reviewed them.
