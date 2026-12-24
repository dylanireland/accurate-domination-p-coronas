#!/usr/bin/env python3
"""Second check of the paper

    Accurate domination in P-coronas and projective planes

It shares no code with verify.py and uses other methods. Python 3, no other packages, only whole numbers.
Run it with  python3 second_check.py . The last line is CONFIRMED, or the program stops with an error.

A dominating set of the corona of a configuration is written as a pair (Y, Phi): a set Y of points and a set Phi of flags (point p, line
l), so that every point outside Y has a flag in Phi, and every line without a flag in Phi has all its points in Y.

Part 1, the Fano plane. The number of such pairs of every size comes from a formula with alternating signs, and the
pairs with at most 9 elements are also listed, line by line. For each of them the exact size of the smallest pair that is
disjoint from it is computed: go through the sets Y' of points outside Y, and cover what is still open by flags outside Phi. To touch w
given points and lines one needs w - r flags, where r is the size of a largest matching among them (Gallai).
Part 2, planes of order 3 and 4 and other configurations. Dominating sets of the graph itself with n + k - 1 vertices are
found by a random search that knows nothing about points and lines, and get the same treatment.
Part 3, sizes. The configurations that are used in Section 4 for all numbers of points up to 21, the powers of 2, planes.
Part 4, the coronas G o F. The formula of Section 5 in terms of the vertices that are not universal, against a search
through all sets of vertices in order of their size. Also the graphs that show that the computation is NP-hard.
"""
import itertools
import json
import math
import os
import random
import time

T0 = time.time()
DATA = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data.json')))


def note(text):
    print('%s  [%.0f s]' % (text, time.time() - T0), flush=True)


def translates(n, base):
    return [frozenset((b + s) % n for b in base) for s in range(n)]


def is_configuration(n, lines, k):
    """n points 0, ..., n-1. The table meet[p][q] counts the lines through p and q."""
    meet = [[0] * n for _ in range(n)]
    for l in lines:
        for p in l:
            for q in l:
                meet[p][q] += 1
    return len(lines) == n and all(meet[p][q] == k if p == q else meet[p][q] <= 1 for p in range(n) for q in range(n))


# ------------------------------------------------------------------ the smallest dominating set outside a given one

def largest_matching(left, right_of):
    """Number of pairs, by paths that improve the matching."""
    mate, size = {}, 0
    for start in left:
        parent, stack, end = {}, [start], None
        while stack and end is None:
            a = stack.pop()
            for b in right_of[a]:
                if b not in parent:
                    parent[b] = a
                    if b not in mate:
                        end = b
                        break
                    stack.append(mate[b])
        while end is not None:
            a = parent[end]
            previous = next((b for b, c in mate.items() if c == a), None)
            mate[end] = a
            end = previous
        size = len(mate)
    return size


def smallest_partner(n, lines, Y, Phi, goal):
    """The smallest number of elements of a dominating pair (Y', Phi') with Y' outside Y and Phi' outside Phi. The search stops
    as soon as it finds a pair with at most goal elements."""
    X = [p for p in range(n) if p not in Y]
    best = 10 * n
    for size in range(len(X) + 1):
        for Y2 in itertools.combinations(X, size):
            points = [p for p in range(n) if p not in Y2]
            open_lines = [j for j, l in enumerate(lines) if not l <= set(Y2)]
            at_point = {p: [j for j in range(n) if p in lines[j] and (p, j) not in Phi] for p in points}
            if any(not at_point[p] for p in points):
                continue
            if any(all((p, j) in Phi for p in lines[j]) for j in open_lines):
                continue
            wanted = set(open_lines)
            r = largest_matching(points, {p: [j for j in at_point[p] if j in wanted] for p in points})
            best = min(best, size + len(points) + len(open_lines) - r)
            if best <= goal:
                return best
    return best


# ------------------------------------------------------------------ part 1

def numbers_by_signs(n, lines, largest):
    """How many pairs (Y, Phi) have 0, 1, ..., largest elements: for given Y take all sets of flags, and subtract and add those that
    miss given points outside Y and given lines that are not inside Y."""
    flags = sum(len(l) for l in lines)
    total = [0] * (largest + 1)
    for y in range(n + 1):
        for Y in itertools.combinations(range(n), y):
            X = [p for p in range(n) if p not in Y]
            L = [l for l in lines if not l <= set(Y)]
            for a in range(len(X) + 1):
                for A in itertools.combinations(X, a):
                    A = set(A)
                    lost = [len(l - A) for l in L]        # flags that are lost if this line is missed as well
                    at_A = sum(len(l & A) for l in lines)
                    ways = {0: 1}                         # number of lost flags -> signed number of sets of missed lines
                    for x in lost:
                        new = dict(ways)
                        for v, c in ways.items():
                            new[v + x] = new.get(v + x, 0) - c
                        ways = new
                    for v, c in ways.items():
                        for f in range(largest + 1 - y):
                            total[y + f] += (-1) ** a * c * math.comb(flags - at_A - v, f)
    return total


def pairs_by_lines(n, lines, size):
    """All pairs (Y, Phi) with this number of elements. The flags are chosen line by line."""
    for y in range(size + 1):
        for Y in itertools.combinations(range(n), y):
            Yset, X = set(Y), [p for p in range(n) if p not in Y]
            least = [0 if l <= Yset else 1 for l in lines] + [0]
            for j in range(n - 1, -1, -1):
                least[j] += least[j + 1]                 # flags that the lines j, j+1, ... need at least

            def go(j, left, chosen):
                if left < least[j]:
                    return
                if j == n:
                    if left == 0 and all(any(f[0] == p for f in chosen) for p in X):
                        yield frozenset(chosen)
                    return
                for c in range(0 if lines[j] <= Yset else 1, min(left, len(lines[j])) + 1):
                    for ps in itertools.combinations(sorted(lines[j]), c):
                        yield from go(j + 1, left - c, chosen + [(p, j) for p in ps])
            for Phi in go(0, size - y, []):
                yield Yset, Phi


def part_1():
    lines = [frozenset(l) for l in DATA['fano_lines']]
    assert is_configuration(7, lines, 3)
    expected = numbers_by_signs(7, lines, 9)
    assert expected == [0] * 7 + [25, 1407, 23744]
    for size in (7, 8, 9):
        number, partner = 0, {}
        for Y, Phi in pairs_by_lines(7, lines, size):
            number += 1
            s = smallest_partner(7, lines, Y, Phi, 7)
            assert s <= size, 'an accurate dominating set'
            partner[s] = partner.get(s, 0) + 1
        assert number == expected[size]
        assert partner == {7: {7: 25}, 8: {7: 1407}, 9: {7: 21875, 8: 1869}}[size]
        note('Part 1: Fano plane, %d dominating sets with %d elements; smallest disjoint dominating set: %s'
             % (number, size, ', '.join('%d elements for %d of them' % (s, c) for s, c in sorted(partner.items()))))
    at_0 = {(0, j) for j in range(7) if 0 in lines[j]}
    assert len(at_0) == 3 and smallest_partner(7, lines, set(range(7)), at_0, 10) > 10
    note('Part 1: the set in Figure 2, all points and the flags at the point 0, has 10 elements and is accurate')


# ------------------------------------------------------------------ part 2

def corona_lists(n, lines):
    """The corona as lists of neighbors: first the points, then the flags. Two flags (p, A), (q, B) with A = l - p are joined if q is in A,
    p is in B and p, q are neighbors in G."""
    flags = [(p, j) for j, l in enumerate(lines) for p in sorted(l)]
    part = [lines[j] - {p} for p, j in flags]
    neighbors = [[n + i for i, f in enumerate(flags) if f[0] == p] for p in range(n)]
    for i, (p, j) in enumerate(flags):
        neighbors.append([p] + [n + h for h, (q, g) in enumerate(flags) if q in part[i] and p in part[h]])
    return flags, neighbors


def random_dominating_set(rng, neighbors, size):
    """Start with a random set and exchange vertices until everything is dominated."""
    N = len(neighbors)
    closed = [[v] + neighbors[v] for v in range(N)]
    while True:
        D = rng.sample(range(N), size)
        hits = [0] * N
        for v in D:
            for w in closed[v]:
                hits[w] += 1
        for _ in range(3000):
            missing = [w for w in range(N) if not hits[w]]
            if not missing:
                return set(D)
            new = rng.choice(closed[rng.choice(missing)])
            if new in D:
                continue
            for w in closed[new]:
                hits[w] += 1
            cost = [sum(hits[w] == 1 for w in closed[v]) for v in D]
            low = min(cost)
            i = rng.choice([i for i, c in enumerate(cost) if c == low or rng.random() < 0.02])
            for w in closed[D[i]]:
                hits[w] -= 1
            D[i] = new


def part_2():
    rng = random.Random(7)
    planes = DATA['perfect_difference_sets']
    tests = [('plane of order 3', 13, planes['3'], 400), ('plane of order 4', 21, planes['4'], 60), ('9_3', 9, [0, 1, 3], 1500),
             ('14_4', 14, [0, 1, 4, 6], 300), ('16_4 from powers of 2', 16, [1, 2, 4, 8], 200), ('7-gon', 7, [0, 1], 300)]
    for name, n, base, number in tests:
        lines, k = translates(n, base), len(base)
        assert is_configuration(n, lines, k)
        flags, neighbors = corona_lists(n, lines)
        assert all(len(set(a)) == k for a in neighbors) and all(v in neighbors[w] for v in range(len(neighbors)) for w in neighbors[v])
        count = {}
        for _ in range(number):
            size = n + rng.randrange(max(1, k - 2), k)
            D = random_dominating_set(rng, neighbors, size)
            Y, Phi = {v for v in D if v < n}, {flags[v - n] for v in D if v >= n}
            s = smallest_partner(n, lines, Y, Phi, n)
            assert s <= size and (s == n or (s == n + 1 and size == n + k - 1)), 'an accurate dominating set'
            count[size, s] = count.get((size, s), 0) + 1
        note('Part 2: %s, %d random dominating sets; (size, size of the smallest disjoint one): number  %s' % (name, number, count))


# ------------------------------------------------------------------ part 3

def part_3():
    def bound(n):
        d = 0
        while (d + 1) * d + 1 <= n:
            d += 1
        return d
    best = {}
    for n in range(3, 22):
        for name, base in list(DATA['short_rulers'].items()) + [('5', DATA['perfect_difference_sets']['4'])]:
            if len(set(b % n for b in base)) == len(base) and is_configuration(n, translates(n, base), len(base)):
                best[n] = max(best.get(n, 0), len(base))
        assert best[n] == bound(n) == (1 + math.isqrt(4 * n - 3)) // 2
    for k in range(2, 9):
        for n in range(2 ** k - 1, 2 ** k + 3):
            assert is_configuration(n, translates(n, [2 ** i for i in range(k)]), k)
    for q, base in DATA['perfect_difference_sets'].items():
        q = int(q)
        n = q * q + q + 1
        assert len(base) == q + 1 and max(base) - min(base) <= q * q + q and is_configuration(n, translates(n, base), q + 1)
        for m in range(2 * q * q + 2 * q + 1, 2 * q * q + 2 * q + 6):
            assert is_configuration(m, translates(m, base), q + 1)
    note('Part 3: configurations that reach the bound for all n from 3 to 21: k = %s; powers of 2 up to k = 8; planes of order %s'
         % (' '.join(str(best[n]) for n in range(3, 22)), ', '.join(DATA['perfect_difference_sets'])))


# ------------------------------------------------------------------ part 4

def closed_sets(vertices, edges):
    N = {v: {v} for v in vertices}
    for a, b in edges:
        N[a].add(b)
        N[b].add(a)
    return N


def dominates(N, S, target):
    return target <= set().union(*(N[v] for v in S)) if S else not target


def value_by_size(vertices, edges):
    """The accurate domination number: sets D in order of their size, then sets of the same size outside D."""
    N, everything = closed_sets(vertices, edges), set(vertices)
    for s in range(1, len(vertices) + 1):
        for D in itertools.combinations(vertices, s):
            if dominates(N, D, everything):
                outside = [v for v in vertices if v not in D]
                if not any(dominates(N, B, everything) for B in itertools.combinations(outside, s)):
                    return s


def m_by_subsets(vertices, edges):
    """m(F) = u + 1 + |A|, A a smallest set of vertices that are not universal, so that F has no dominating set with at most u + 1 + |A|
    elements that avoids A and the u universal vertices. If all vertices are universal, m(F) = u + 1."""
    N, everything = closed_sets(vertices, edges), set(vertices)
    R = [v for v in vertices if N[v] != everything]
    u = len(vertices) - len(R)
    assert u >= 1
    if not R:
        return u + 1
    for a in range(len(R) + 1):
        for A in itertools.combinations(R, a):
            rest = [v for v in R if v not in A]
            if not any(dominates(N, B, everything) for b in range(1, u + 1 + a + 1) for B in itertools.combinations(rest, b)):
                return u + 1 + a


def corona_of_family(edges, family):
    vertices = [(v, None) for v in range(len(family))]
    out = [((a, None), (b, None)) for a, b in edges]
    for v, (names, inner) in enumerate(family):
        vertices += [(v, x) for x in names]
        out += [((v, None), (v, x)) for x in names] + [((v, x), (v, y)) for x, y in inner]
    return vertices, out


def part_4():
    star = lambda r: (list(range(r + 1)), [(0, i) for i in range(1, r + 1)])
    complete = lambda r: (list(range(r)), list(itertools.combinations(range(r), 2)))
    wheel = (list(range(5)), [(0, i) for i in range(1, 5)] + [(1, 2), (2, 3), (3, 4), (4, 1)])
    paw = (list(range(4)), [(0, 1), (0, 2), (0, 3), (1, 2)])
    fan = (list(range(5)), [(0, i) for i in range(1, 5)] + [(1, 2), (2, 3), (3, 4)])
    diamond = (list(range(4)), [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)])
    family = {'K1': complete(1), 'K2': complete(2), 'K3': complete(3), 'K4': complete(4), 'path with 3 vertices': star(2),
              'star with 3 leaves': star(3), 'star with 4 leaves': star(4), 'wheel with 5 vertices': wheel, 'paw': paw, 'fan': fan,
              'diamond': diamond}
    m = {name: m_by_subsets(*F) for name, F in family.items()}
    assert all(m['K%d' % r] == r + 1 for r in (1, 2, 3, 4))
    done = 0
    for a, b in itertools.combinations_with_replacement(family, 2):
        if len(family[a][0]) + len(family[b][0]) <= 8:
            for edges in ([], [(0, 1)]):
                assert value_by_size(*corona_of_family(edges, [family[a], family[b]])) == 1 + min(m[a], m[b]), (a, b)
                done += 1
    for t in itertools.combinations_with_replacement(['K1', 'K2', 'K3', 'path with 3 vertices'], 3):
        for edges in ([], [(0, 1)], [(0, 1), (1, 2)], [(0, 1), (1, 2), (0, 2)]):
            assert value_by_size(*corona_of_family(edges, [family[x] for x in t])) == 2 + min(m[x] for x in t), t
            done += 1
    note('Part 4: the formula agrees with the definition for %d coronas. m(F): %s' % (done, m))
    F = DATA['example_F']
    F = (F['vertices'], [tuple(e) for e in F['edges']])
    assert m_by_subsets(*F) == 3
    N, everything = closed_sets(*F), set(F[0])
    assert dominates(N, ['c', 'b1'], everything)
    without_c = [v for v in F[0] if v not in ('z', 'c')]
    assert not any(dominates(N, B, everything) for s in (1, 2, 3) for B in itertools.combinations(without_c, s))
    checked = 0
    for r in range(2, 6):                                   # F = K_s joined to a graph Q without a universal vertex
        for chosen in itertools.product((0, 1), repeat=r * (r - 1) // 2):
            E = [e for e, c in zip(itertools.combinations(range(r), 2), chosen) if c]
            N = closed_sets(range(r), E)
            if any(len(N[v]) == r for v in range(r)) or (r == 5 and len(E) not in (0, 3, 4, 5)):
                continue
            gamma = next(s for s in range(1, r + 1) if any(dominates(N, B, set(range(r))) for B in itertools.combinations(range(r), s)))
            for s in (1, 2):
                K = list(range(r, r + s))
                joined = E + list(itertools.combinations(K, 2)) + [(a, b) for a in range(r) for b in K]
                assert (m_by_subsets(list(range(r)) + K, joined) == s + 1) == (gamma > s + 1)
                checked += 1
    note('Part 4: the example in Section 5, and the statement behind the NP-hardness for %d graphs' % checked)


if __name__ == '__main__':
    part_1()
    part_2()
    part_3()
    part_4()
    print('CONFIRMED')
