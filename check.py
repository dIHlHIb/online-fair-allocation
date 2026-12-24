"""Run from this directory with Python 3.9+ and assertions enabled."""
from fractions import Fraction
from allocate import allocate, parameters
from grid import check
from polynomial import audit

if not __debug__:
    raise RuntimeError("Enable assertions")

data, histories = check()
assert len(data) == 2016
assert sum(len(winners) for _, winners in histories) == 120
audit(data, histories)
print("Prefix checks passed for 120 assignments")

# Integer input must not admit a floating zero in the prefix calculation.
H = 32 << (3 * (1 << 18))
stream = [(1, H), (1, 1), (1, 1)]
rational = [tuple(map(Fraction, pair)) for pair in stream]
assert list(allocate(2, stream)) == list(allocate(2, rational)) == [0, 1, 1]
for n in (113, 114, 256):
    assert list(allocate(n, [[1]*n])) == [0]
for item in [(0.0, 1), (-1, 1), (1,)]:
    try:
        next(allocate(2, [item]))
    except ValueError:
        continue
    raise AssertionError("Bad input accepted")
boundary = 1 << 196601
assert parameters(2, boundary - 1)[0] == 3
assert parameters(2, boundary)[0] == 4
print("Precision, input validation and schedule boundary passed")

for q in range(2, 65):
    for j in range(q+1):
        block = [q**r for r in range(j+1)]
        assert sum(block) - q*sum(block[:-1]) == 1
    assert (q**(q+1)+1) - q*q**q == 1
    for total in (0, 1, q, q**q):
        m = 1 + q*total
        assert total+(q+1)*m > q*(total+m)
print("Geometric block identities passed for q = 2 through 64")
