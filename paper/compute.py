"""Finite computations behind the paper on Collatz-type maps.

The drifts and clock coefficients are closed-form expressions in
logarithms, evaluated in floating point and rounded for printing. The
passage statistics are exact counts over every integer of a shell
[X, 2X): each orbit is iterated in exact integer arithmetic until it
reaches the stated height or a step cap. Means, variances and total
variation distances of these counts are then formed in exact rational
arithmetic and rounded only for printing.

Three further experiments use random starts, drawn by Python's generator
from the fixed seed SEED in the order paths, sample, drift. Their orbits are
iterated in exact integer arithmetic too. The page-one figure draws these
same three data sets (figures/make_hero.py imports them from here):

(a) PATHS starts, uniform on [X, 2X) with X = PATH_X. For t = i/200 with
    0 <= i <= 180 the first step at which log T^a(N) <= (1 - t) log X.
    There is no step cap; every start reaches every level.
(b) SAMPLE starts, uniform on [X, 2X) with X = SAMPLE_X. The passage time
    to sqrt(X) = 10^6, without cap; every start passes. The histogram
    has bars of three steps and shows the range SAMPLE_VIEW of
    (tau - L/(2v)) / sqrt(L).
(c) DRIFT_STARTS starts, uniform on [X, 2X) with X = DRIFT_X. The mean of
    log T^j(N) - log N over the starts, for 0 <= j <= DRIFT_STEPS, for the
    Collatz map and for 5x+1 from the same starts.

The Collatz data illustrate Theorem 2 at finite X. The map 5x+1 has v < 0,
so Theorem 2 does not cover it; it is run only for comparison. None of this
proves anything asymptotic.
"""
# Standard Library
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, log, sqrt
from random import Random

# First Party
from ouropen_emit import Emitter

COLLATZ = (2, 3, (0, 1), (0, 1))
FIVE = (2, 5, (0, 1), (0, 1))
CLOCK_SHELL = 10**5
LAND_SHELLS = (10**4, 10**5)
LAND_HEIGHT = 100
FIVE_SHELL = 10**4
FIVE_CAP = 200
SEED = 20261229
PATH_X, PATHS = 10**40, 8
PATH_MESH, PATH_LAST = 200, 180
PATH_GRID = [i / PATH_MESH for i in range(PATH_LAST + 1)]
SAMPLE_X, SAMPLE = 10**12, 20000
SAMPLE_VIEW = (-14, 24)  # range of the histogram, in units of sqrt(L)
DRIFT_X, DRIFT_STARTS, DRIFT_STEPS = 10**6, 400, 60


def admissible(table):
    """Check the congruence and positivity conditions on a period."""
    p, q, d, r = table
    for j in range(p):
        if (q**d[j] * j + r[j]) % p:
            return False
        if any(q**d[j] * n + r[j] <= 0 for n in range(j or p, 50 * p, p)):
            return False
    return len(set(d)) > 1


def drift(table):
    """Return mu, v and sigma of a table."""
    p, q, d, _ = table
    mu = sum(d) / p
    v = log(p) - mu * log(q)
    sigma = log(q) * sqrt(sum((x - mu)**2 for x in d) / p)
    return mu, v, sigma


def step(n, table):
    """Apply T once."""
    p, q, d, r = table
    j = n % p
    return (q**d[j] * n + r[j]) // p


def passage(n, y, table, cap):
    """Return (tau_y(n), H_y(n)), or (None, None) past the step cap."""
    a = 0
    while n > y:
        if a == cap:
            return None, None
        n = step(n, table)
        a += 1
    return a, n


def landing_law(x, y, table, cap):
    """Return the law of H_y(N), cut off at cap steps, for a uniform N.

    N is uniform on the integers of [x, 2x). A start that has not passed y
    within cap steps counts under the key None, whether it passes later or
    never; the two are not told apart. If no start gets None, this is the
    law of H_y(N). main() checks this for both laws before
    reporting their total variation distance.
    """
    counts = {}
    for n in range(x, 2 * x):
        _, h = passage(n, y, table, cap)
        counts[h] = counts.get(h, 0) + 1
    return {h: Q(c, x) for h, c in counts.items()}


def level_times(n, x, grid):
    """Return, for each t, the first a with log T^a(n) <= (1 - t) log x.

    The grid must not decrease, and the orbit of n must reach every level,
    for there is no step cap. Levels are compared through floating-point
    logarithms, so a value within rounding error of a level can be counted
    on the wrong side of it.
    """
    out, a = [], 0
    for t in grid:
        while log(n) > (1 - t) * log(x):
            n = step(n, COLLATZ)
            a += 1
        out.append(a)
    return out


@lru_cache(maxsize=None)
def experiments():
    """Return the data of (a), (b) and (c) of the module docstring."""
    rng = Random(SEED)
    paths = [level_times(rng.randrange(PATH_X, 2 * PATH_X), PATH_X, PATH_GRID)
             for _ in range(PATHS)]
    root = isqrt(SAMPLE_X)
    sample = [passage(rng.randrange(SAMPLE_X, 2 * SAMPLE_X), root, COLLATZ,
                      None)[0] for _ in range(SAMPLE)]
    starts = [rng.randrange(DRIFT_X, 2 * DRIFT_X)
              for _ in range(DRIFT_STARTS)]
    drifts = []
    for table in (COLLATZ, FIVE):
        mean = [0.0] * (DRIFT_STEPS + 1)
        for start in starts:
            n = start
            for j in range(1, DRIFT_STEPS + 1):
                n = step(n, table)
                mean[j] += (log(n) - log(start)) / DRIFT_STARTS
        drifts.append(mean)
    return paths, sample, drifts


def moments(times):
    """Return the exact mean and variance and the skewness of integers."""
    size = len(times)
    mean = Q(sum(times), size)
    var = Q(sum(t * t for t in times), size) - mean**2
    third = Q(sum(t**3 for t in times), size) - 3 * mean * var - mean**3
    return mean, var, float(third) / float(var)**1.5


def total_variation(a, b):
    """Return the supremum over events of the difference of two laws."""
    keys = set(a) | set(b)
    return sum(abs(a.get(k, 0) - b.get(k, 0)) for k in keys) / 2


def main():
    out = Emitter()
    for name, table in (('collatz', COLLATZ), ('five', FIVE)):
        out.check(f'{name} is a table', admissible(table))
    _, v, sigma = drift(COLLATZ)
    out.check('Collatz drift is log(4/3)/2', abs(v - log(4 / 3) / 2) < 1e-12)
    out.check('Collatz sigma is log(3)/2', abs(sigma - log(3) / 2) < 1e-12)
    out.emit('collatzv', round(v, 4), tex=f'{v:.4f}')
    out.emit('collatza', round(1 / v, 3), tex=f'{1 / v:.3f}')
    b = sigma / v**1.5
    out.emit('collatzb', round(b, 2), tex=f'{b:.2f}')
    _, v5, _ = drift(FIVE)
    out.check('5x+1 drift is negative', v5 < 0)
    out.emit('fivev', round(v5, 4), tex=f'{v5:.4f}')

    # The clock at the height sqrt(X) for every start in [X, 2X).
    x = CLOCK_SHELL
    root = isqrt(x)
    times = []
    for n in range(x, 2 * x):
        t, _ = passage(n, root, COLLATZ, 10**4)
        times.append(t)
    out.check('every start passes', None not in times)
    mean, var, skew = moments(times)
    half = log(x) / 2
    out.emit('clockshell', x, tex=r'10^{5}',
             note='input_param: the shell [X, 2X) of the clock count')
    out.emit('clockmean', round(float(mean), 1), tex=f'{float(mean):.1f}')
    out.emit('clockpred', round(half / v, 1), tex=f'{half / v:.1f}')
    out.emit('clockdiff', round(float(mean) - half / v, 1),
             tex=f'{float(mean) - half / v:.1f}')
    out.emit('clockskew', round(skew, 2), tex=f'{skew:.2f}')
    out.emit('clockvar', round(float(var)), tex=f'{float(var):.0f}')
    pred = sigma**2 * half / v**3
    out.emit('clockvarpred', round(pred), tex=f'{pred:.0f}')
    out.check('variance within 15 per cent of the prediction',
              abs(float(var) / pred - 1) < .15)

    # The landing law at a fixed height for two shells.
    laws = [landing_law(s, LAND_HEIGHT, COLLATZ, 10**4) for s in LAND_SHELLS]
    out.check('no start misses the cap', all(None not in law for law in laws))
    tv = total_variation(*laws)
    out.emit('landheight', LAND_HEIGHT, tex=str(LAND_HEIGHT),
             note='input_param: the fixed height of the landing law')
    out.emit('landtv', round(float(tv), 4), tex=f'{float(tv):.4f}')
    out.check('landing laws close', tv < Q(1, 20))

    # 5x+1: passage to sqrt(X) within the cap.
    x = FIVE_SHELL
    passed = sum(passage(n, isqrt(x), FIVE, FIVE_CAP)[0] is not None
                 for n in range(x, 2 * x))
    share = Q(passed, x)
    out.emit('fivecap', FIVE_CAP, tex=str(FIVE_CAP),
             note='input_param: step cap of the 5x+1 count')
    out.emit('fiveshare', round(100 * float(share), 1),
             tex=f'{100 * float(share):.1f}')

    # The random starts of the page-one figure.
    paths, sample, drifts = experiments()
    out.emit('seed', SEED, tex=str(SEED),
             note='input_param: seed of the random starts')
    out.emit('pathx', PATH_X, tex=r'10^{40}',
             note='input_param: the shell of the sampled clock paths')
    out.emit('paths', PATHS, tex=str(PATHS),
             note='input_param: number of sampled clock paths')
    out.emit('pathmesh', PATH_MESH, tex=str(PATH_MESH),
             note='input_param: mesh of the levels t = i/mesh')
    out.emit('pathlast', PATH_LAST, tex=str(PATH_LAST),
             note='input_param: last index of the levels')
    root_l = sqrt(log(PATH_X))
    spread = [abs(a - t * log(PATH_X) / v) / root_l / (b * sqrt(t))
              for path in paths for t, a in zip(PATH_GRID, path) if t]
    outside = Q(sum(r > 2 for r in spread), len(spread))
    out.emit('pathoutside', round(100 * float(outside), 1),
             tex=f'{100 * float(outside):.1f}')
    out.emit('samplex', SAMPLE_X, tex=r'10^{12}',
             note='input_param: the shell of the sampled passage times')
    out.emit('samplesize', SAMPLE, tex=str(SAMPLE),
             note='input_param: number of sampled passage times')
    mean, var, skew = moments(sample)
    half = log(SAMPLE_X) / 2
    out.emit('samplemean', round(float(mean), 1), tex=f'{float(mean):.1f}')
    out.emit('samplepred', round(half / v, 1), tex=f'{half / v:.1f}')
    out.emit('samplevar', round(float(var)), tex=f'{float(var):.0f}')
    pred = sigma**2 * half / v**3
    out.emit('samplevarpred', round(pred), tex=f'{pred:.0f}')
    low, high = SAMPLE_VIEW
    out.emit('viewlow', low, tex=str(low),
             note='input_param: left end of the histogram')
    out.emit('viewhigh', high, tex=str(high),
             note='input_param: right end of the histogram')
    unseen = sum(not low <= (t - half / v) / sqrt(2 * half) <= high
                 for t in sample)
    out.emit('sampleunseen', round(100 * unseen / SAMPLE, 1),
             tex=f'{100 * unseen / SAMPLE:.1f}')
    out.emit('sampleskew', round(skew, 2), tex=f'{skew:.2f}')
    out.emit('driftx', DRIFT_X, tex=r'10^{6}',
             note='input_param: the shell of the drift starts')
    out.emit('driftstarts', DRIFT_STARTS, tex=str(DRIFT_STARTS),
             note='input_param: number of drift starts')
    out.emit('driftsteps', DRIFT_STEPS, tex=str(DRIFT_STEPS),
             note='input_param: steps of the drift experiment')
    for name, mean, speed in zip(('three', 'five'), drifts, (v, v5)):
        out.emit(f'drift{name}', round(mean[-1], 2), tex=f'{mean[-1]:.2f}')
        out.emit(f'drift{name}pred', round(-speed * DRIFT_STEPS, 2),
                 tex=f'{-speed * DRIFT_STEPS:.2f}')
    out.save()


if __name__ == '__main__':
    main()
