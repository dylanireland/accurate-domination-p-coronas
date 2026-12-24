#!/usr/bin/env python3
"""Checks the statements of the paper

    Accurate domination in P-coronas and projective planes

on small cases. Python 3, no other packages, only whole numbers and fractions. The examples are in data.json.
Run it with  python3 verify.py . The last line is CONFIRMED, or the program stops with an error.

The words. A set D of vertices of a graph is dominating if every vertex outside D has a neighbor in D. A dominating set D is
accurate if no other set with the same number of vertices, all of them outside D, is dominating too. The accurate
domination number is the size of the smallest accurate dominating set.

The graphs. A configuration is a list of n lines with k points each, on n points, so that every point is on k lines and
two points are never together on two lines. Its corona has one vertex for every point, and one vertex for every pair (point,
line through this point), called a flag. A point is joined to its k flags, and two flags are joined if they belong to the same line.

The claim (Theorem 1.1). The accurate domination number of this graph is n + k, for every configuration.
"""
import itertools
import json
import os
import random
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
START = time.time()


def say(*words):
    print(*words, ' [%.0f s]' % (time.time() - START), flush=True)


# ------------------------------------------------------------------ graphs from the definitions

def p_corona(neighbors, partitions):
    """The P-corona, word for word: the vertices are (v, None) and (v, A) for the parts A of the partition of v. The edges
    join (v, None) to (v, A), and (v, A) to (u, B) if u and v are neighbors, u is in A and v is in B."""
    for v in neighbors:
        assert all(partitions[v]) and sorted(u for A in partitions[v] for u in A) == sorted(neighbors[v]), 'not a partition'
    graph = {(v, None): set() for v in neighbors}
    graph.update({(v, A): set() for v in neighbors for A in partitions[v]})
    for v in neighbors:
        for A in partitions[v]:
            graph[v, None].add((v, A))
            graph[v, A].add((v, None))
            for u in neighbors[v]:
                for B in partitions[u]:
                    if u in A and v in B:
                        graph[v, A].add((u, B))
                        graph[u, B].add((v, A))
    return graph


def configuration(points, lines):
    """Tests the rules of a symmetric configuration. Returns k, the graph G of the collinear points and the partitions."""
    k = len(lines[0])
    assert len(points) == len(lines) and k >= 2
    assert all(len(set(l)) == k and set(l) <= set(points) for l in lines)
    assert all(sum(p in l for l in lines) == k for p in points)
    pairs = [frozenset(q) for l in lines for q in itertools.combinations(l, 2)]
    assert len(pairs) == len(set(pairs)), 'two points on two lines'
    neighbors = {p: {u for l in lines if p in l for u in l if u != p} for p in points}
    partitions = {p: [frozenset(l) - {p} for l in lines if p in l] for p in points}
    return k, neighbors, partitions


class Graph:
    """A graph whose sets of vertices are whole numbers: the vertex number i is the binary digit i."""

    def __init__(self, graph):
        self.names = list(graph)
        self.number = {v: i for i, v in enumerate(self.names)}
        self.closed = [sum(1 << self.number[u] for u in graph[v] | {v}) for v in self.names]
        self.size = len(self.names)
        self.everything = (1 << self.size) - 1
        self.largest = max(bin(N).count('1') for N in self.closed)

    def code(self, vertices):
        return sum(1 << self.number[v] for v in set(vertices))

    def is_dominating(self, D):
        return all(D & N for N in self.closed)

    def dominating_sets(self, size, allowed):
        """All dominating sets with exactly this number of vertices inside the set allowed, each of them once: take a vertex
        that is not yet dominated, and try all ways to dominate it."""
        closed = self.closed

        def extend(D, left, free, missing):
            if not missing:
                rest = [1 << i for i in range(self.size) if free >> i & 1]
                for more in itertools.combinations(rest, left):
                    yield D + sum(more)
                return
            if bin(missing).count('1') > self.largest * left:
                return
            todo, best, fewest = missing, 0, self.largest + 1
            while todo and fewest > 1:
                low = todo & -todo
                todo ^= low
                options = closed[low.bit_length() - 1] & free
                number = bin(options).count('1')
                if number < fewest:
                    best, fewest = options, number
            while best:
                low = best & -best
                best ^= low
                free ^= low
                yield from extend(D | low, left - 1, free, missing & ~closed[low.bit_length() - 1])
        return extend(0, size, allowed, self.everything)

    def disjoint_partner(self, D, size):
        """A dominating set outside D with at most this number of vertices, or None."""
        for s in range(1, size + 1):
            found = next(self.dominating_sets(s, self.everything & ~D), None)
            if found is not None:
                return found
        return None

    def is_accurate(self, D):
        size = bin(D).count('1')
        return self.is_dominating(D) and next(self.dominating_sets(size, self.everything & ~D), None) is None


def complete_check(H, sizes):
    """Lists all dominating sets of these sizes and stops with an error if one of them is accurate. Returns their numbers.
    A dominating set outside D with fewer vertices is as good as one with |D| vertices, because more vertices outside D can be
    added to it. The partners that were found are kept and tried first."""
    partners, numbers = [], []
    for size in sizes:
        assert H.size >= 2 * size
        number = 0
        for D in H.dominating_sets(size, H.everything):
            number += 1
            for i, other in enumerate(partners):
                if not D & other:
                    if i > 9:
                        partners.insert(0, partners.pop(i))
                    break
            else:
                other = H.disjoint_partner(D, size)
                assert other is not None, 'an accurate dominating set that is too small'
                assert H.is_dominating(other) and not D & other
                partners.append(other)
        numbers.append(number)
    return numbers


def girth(H):
    """Length of a shortest cycle, by a search from every vertex."""
    best = H.size + 1
    for start in range(H.size):
        distance, parent, queue = {start: 0}, {start: None}, [start]
        for a in queue:
            for b in range(H.size):
                if b != a and H.closed[a] >> b & 1:
                    if b not in distance:
                        distance[b], parent[b] = distance[a] + 1, a
                        queue.append(b)
                    elif parent[a] != b:
                        best = min(best, distance[a] + distance[b] + 1)
    return best


def cyclic_lines(n, base):
    return [[(s + b) % n for b in base] for s in range(n)]


# ------------------------------------------------------------------ the proof of Theorem 1.1 as a procedure

def matching(points, lines_at):
    """A largest set of flags (p, l) without a common point or line; lines_at[p] is the list of the lines that p may use."""
    partner = {}

    def place(p, seen):
        for l in lines_at[p]:
            if l not in seen:
                seen.add(l)
                if l not in partner or place(partner[l], seen):
                    partner[l] = p
                    return True
        return False
    for p in points:
        place(p, set())
    return {(p, l) for l, p in partner.items()}


def procedure(points, lines, k, Y, Phi, seen):
    """Y points, Phi flags (p, number of the line), together a dominating set with at most n + k - 1 elements. Follows Section 3
    and returns the points and the flags of a dominating set that is disjoint from them and not larger."""
    n = len(points)
    X = [p for p in points if p not in Y]
    e = len(Y) + len(Phi) - n
    assert 0 <= e <= k - 1
    at_point = {p: sum(f[0] == p for f in Phi) for p in points}
    at_line = {l: sum(f[1] == l for f in Phi) for l in range(n)}
    assert all(at_point[p] >= 1 for p in X)                                                     # condition (D1)
    assert all(at_line[l] or all(p in Y for p in lines[l]) for l in range(n))                   # condition (D2)
    assert sum(at_point[p] - 1 for p in X) + sum(at_point[p] for p in Y) == e                   # equation (3.1)
    free = [(p, l) for l in range(n) for p in lines[l] if (p, l) not in Phi]
    weight = {f: Fraction(1, k if f[0] in Y else k - 1) for f in free}
    assert all(sum(weight[f] for f in free if f[0] == p) <= 1 for p in points)
    assert all(sum(weight[f] for f in free if f[1] == l) <= 1 for l in range(n))
    assert sum(weight.values()) >= n - Fraction(e, k - 1)                                       # Lemma 3.1
    M = matching(points, {p: [f[1] for f in free if f[0] == p] for p in points})
    assert len(M) >= n - Fraction(e, k - 1)
    if len(M) == n:
        seen['n flags'] = seen.get('n flags', 0) + 1
        return set(), M
    assert len(M) == n - 1 and e == k - 1
    p = next(q for q in points if all(f[0] != q for f in M))
    l = next(j for j in range(n) if all(f[1] != j for f in M))
    on_l = [f for f in free if f[1] == l]
    if on_l:
        seen['n-1 flags'] = seen.get('n-1 flags', 0) + 1
        if p in Y:
            return set(), M | {on_l[0], next(f for f in free if f[0] == p)}
        return {p}, M | {on_l[0]}
    seen['full line'] = seen.get('full line', 0) + 1
    T = [j for j in range(n) if not at_line[j]]
    assert len(T) == len(Y) and all(j in T for j in range(n) for q in lines[j] if q in Y)
    M1 = matching(sorted(Y), {q: [j for j in T if q in lines[j]] for q in Y})
    assert len(M1) == len(Y)
    return set(X), M1


def random_dominating_sets(rng, points, lines, k, components, number):
    """Random dominating sets (Y, Phi) with at most n + k - 1 elements, of all kinds that the proof has to treat."""
    n, out = len(points), []
    flags = [(p, l) for l in range(n) for p in lines[l]]
    while len(out) < number:
        Y = {p for c in components for p in c if rng.random() < 0.5} if rng.random() < 0.1 else set()
        for c in components:
            if rng.random() < 0.5:
                Y |= set(c)
        for _ in range(rng.randrange(k + 1)):
            Y ^= {rng.choice(points)}
        to_cover = [l for l in range(n) if not set(lines[l]) <= Y]
        X = [p for p in points if p not in Y]
        rng.shuffle(X)
        choice = {p: [l for l in to_cover if p in lines[l]] for p in X}
        for p in X:
            rng.shuffle(choice[p])
        Phi = matching(X, choice)
        if rng.random() < 0.3:                                      # all flags of one line
            l = rng.choice(to_cover) if to_cover else 0
            Phi |= {(p, l) for p in lines[l]}
        for p in X:
            if all(f[0] != p for f in Phi):
                Phi.add(rng.choice([f for f in flags if f[0] == p]))
        for l in to_cover:
            if all(f[1] != l for f in Phi):
                Phi.add((rng.choice(lines[l]), l))
        for f in rng.sample(sorted(Phi), len(Phi)):                 # leave out what is not needed
            if len(Y) + len(Phi) > n and rng.random() < 0.7:
                rest = Phi - {f}
                if (f[0] in Y or any(g[0] == f[0] for g in rest)) and (set(lines[f[1]]) <= Y or any(g[1] == f[1] for g in rest)):
                    Phi = rest
        if len(Y) + len(Phi) > n + k - 1:
            continue
        for _ in range(rng.randrange(n + k - len(Y) - len(Phi))):
            if rng.random() < 0.5:
                Y.add(rng.choice(points))
            else:
                Phi.add(rng.choice(flags))
        out.append((Y, Phi))
    return out


def test_procedure(rng, name, points, lines, number):
    k, G, P = configuration(points, lines)
    n = len(points)
    H = Graph(p_corona(G, P))
    assert H.size == n * (k + 1) >= 2 * (n + k - 1) and set(bin(N).count('1') for N in H.closed) == {k + 1}
    vertex = {(p, l): (p, frozenset(lines[l]) - {p}) for l in range(n) for p in lines[l]}
    components, left = [], set(points)
    while left:
        part = {min(left)}
        while True:
            more = part | {u for v in part for u in G[v]}
            if more == part:
                break
            part = more
        components.append(sorted(part))
        left -= part
    best = H.code([(p, None) for p in points] + [(points[0], A) for A in P[points[0]]])
    assert bin(best).count('1') == n + k and H.is_dominating(best)
    assert any(N & ~best == 0 for N in H.closed)                      # it contains a closed neighborhood, so it is accurate
    seen = {}
    for Y, Phi in random_dominating_sets(rng, points, lines, k, components, number):
        D = H.code([(p, None) for p in Y] + [vertex[f] for f in Phi])
        assert H.is_dominating(D) and bin(D).count('1') == len(Y) + len(Phi)
        Y2, Phi2 = procedure(points, lines, k, Y, Phi, seen)
        D2 = H.code([(p, None) for p in Y2] + [vertex[f] for f in Phi2])
        assert H.is_dominating(D2) and not D & D2 and bin(D2).count('1') <= bin(D).count('1'), 'the proof fails'
    say('The proof as a procedure, %s: n=%d, k=%d, %d random sets D, cases %s' % (name, n, k, number, seen))


# ------------------------------------------------------------------ Section 5: the coronas G o F

def accurate_number(n, edges):
    """The accurate domination number from the definition, by going through all sets of vertices. inside[S] is the size of a smallest
    dominating set that is contained in S."""
    closed = [1 << i for i in range(n)]
    for a, b in edges:
        closed[a] |= 1 << b
        closed[b] |= 1 << a
    full = (1 << n) - 1
    never = n + 1
    size, inside, answer = [0] * (full + 1), [never] * (full + 1), never
    dominating = []
    for S in range(1, full + 1):
        covered, rest, best = 0, S, never
        size[S] = size[S & (S - 1)] + 1
        while rest:
            low = rest & -rest
            rest ^= low
            covered |= closed[low.bit_length() - 1]
            best = min(best, inside[S ^ low])
        if covered == full:
            dominating.append(S)
            best = min(best, size[S])
        inside[S] = best
    for D in dominating:
        outside = full ^ D
        partner = size[outside] >= size[D] and inside[outside] <= size[D]
        if not partner:
            answer = min(answer, size[D])
    return answer


def m(n, edges):
    """m(F) as in Section 5. F has the vertices 0, ..., n-1, and F+ has the additional vertex n, which is joined to all others."""
    closed = [1 << i | 1 << n for i in range(n)] + [(1 << (n + 1)) - 1]
    for a, b in edges:
        closed[a] |= 1 << b
        closed[b] |= 1 << a
    full = (1 << (n + 1)) - 1

    def dominates(S):
        covered = 0
        for i in range(n + 1):
            if S >> i & 1:
                covered |= closed[i]
        return covered == full
    for size in range(1, n + 2):
        for D in itertools.combinations(range(n + 1), size):
            outside = [i for i in range(n + 1) if i not in D]
            if not any(dominates(sum(1 << i for i in B)) for s in range(1, size + 1) for B in itertools.combinations(outside, s)):
                return size


def f_corona(n, edges, family):
    """G o F: every vertex v of G is joined to all vertices of its own copy of F_v."""
    out, at = list(edges), n
    for v, (r, inner) in enumerate(family):
        out += [(v, at + i) for i in range(r)] + [(at + a, at + b) for a, b in inner]
        at += r
    return at, out


def graphs_with_universal_vertex(largest):
    """One graph for each isomorphism class, with at most this number of vertices; the vertex 0 is joined to all others."""
    out = [(1, [])]
    for r in range(1, largest):
        pairs, seen = list(itertools.combinations(range(1, r + 1), 2)), set()
        for chosen in itertools.product((0, 1), repeat=len(pairs)):
            E = [q for q, c in zip(pairs, chosen) if c]
            key = min(tuple(sorted(tuple(sorted((g[a - 1], g[b - 1]))) for a, b in E)) for g in itertools.permutations(range(r)))
            if key not in seen:
                seen.add(key)
                out.append((r + 1, [(0, i) for i in range(1, r + 1)] + E))
    return out


def degree_data(n, edges):
    degree = [sum(i in q for q in edges) for i in range(n)]
    return sum(d == n - 1 for d in degree), min(degree)


# ------------------------------------------------------------------ the tests

def main():
    data = json.load(open(os.path.join(HERE, 'data.json')))
    rng = random.Random(2026)

    small = data['figure_1']
    G = {v: set(u) for v, u in small['neighbors'].items()}
    P = {v: [frozenset(A) for A in parts] for v, parts in small['partitions'].items()}
    H = Graph(p_corona(G, P))
    D = H.code([(v, None if A is None else frozenset(A)) for v, A in small['accurate_set']])
    assert H.size == 8 and bin(D).count('1') == 3 and H.is_accurate(D)
    assert all(next(H.dominating_sets(s, H.everything), None) is None for s in (1, 2))
    say('Figure 1: 8 vertices, the black set is accurate, the accurate domination number is 3')

    lines = data['fano_lines']
    assert [sorted(l) for l in lines] == [sorted((s + 2 ** i) % 7 for i in range(3)) for s in range(7)]
    k, G, P = configuration(list(range(7)), lines)
    H = Graph(p_corona(G, P))
    assert H.size == 28 and all(len(G[v]) == 6 for v in G)
    numbers = complete_check(H, [7, 8, 9])
    assert all(next(H.dominating_sets(s, H.everything), None) is None for s in range(1, 7)) and numbers == [25, 1407, 23744]
    D = H.code([(v, None) for v in range(7)] + [(0, A) for A in P[0]])
    assert bin(D).count('1') == 10 and H.is_accurate(D)
    say('Fano plane: %d dominating sets with 7, 8 and 9 of the 28 vertices, none of them is accurate; the set in Figure 2 with 10 '
        'vertices is' % sum(numbers))

    k, G, P = configuration(list(range(8)), cyclic_lines(8, [0, 1, 3]))
    H = Graph(p_corona(G, P))
    numbers = complete_check(H, [8, 9, 10])
    assert H.is_accurate(H.code([(v, None) for v in range(8)] + [(0, A) for A in P[0]]))
    say('Configuration 8_3: %d dominating sets with 8, 9 and 10 vertices, none of them is accurate; one with 11 is' % sum(numbers))

    other = data['not_a_configuration']
    G = {v: {u for u in range(7) if u != v} for v in range(7)}
    P = {v: [frozenset((v + a) % 7 for a in A) for A in other['blocks']] for v in range(7)}
    H = Graph(p_corona(G, P))
    numbers = complete_check(H, [7, 8, 9])
    assert H.is_accurate(H.code([(v, None) for v in range(7)] + [(0, A) for A in P[0]]))
    assert girth(H) == 6                                             # so it is not the corona of a configuration with k = 3
    say('The partitions of Z_7 in Section 6: %d dominating sets with 7, 8 and 9 vertices, none of them is accurate; one with 10 is'
        % sum(numbers))

    for n in (3, 5):
        test_procedure(rng, 'cycle', list(range(n)), cyclic_lines(n, [0, 1]), 100)
    for q in ('2', '3', '4', '5', '7'):
        base = data['perfect_difference_sets'][q]
        n = int(q) ** 2 + int(q) + 1
        test_procedure(rng, 'plane of order ' + q, list(range(n)), cyclic_lines(n, base), 300 if n < 40 else 60)
    test_procedure(rng, 'powers of 2', list(range(15)), cyclic_lines(15, [1, 2, 4, 8]), 300)
    test_procedure(rng, 'powers of 2', list(range(33)), cyclic_lines(33, [1, 2, 4, 8, 16]), 200)
    double = [[(c, p) for p in l] for c in range(2) for l in lines]
    test_procedure(rng, 'two Fano planes', [(c, p) for c in range(2) for p in range(7)], double, 600)
    mixed = [[(0, p) for p in l] for l in lines] + [[(1, p) for p in l] for l in cyclic_lines(9, [0, 1, 3])]
    test_procedure(rng, 'Fano plane and a 9_3', [(0, p) for p in range(7)] + [(1, p) for p in range(9)], mixed, 600)

    family = graphs_with_universal_vertex(5)
    value = {i: m(*F) for i, F in enumerate(family)}
    for i, F in enumerate(family):
        u, delta = degree_data(*F)
        assert u + 1 <= value[i] <= delta + 2
        assert accurate_number(*f_corona(1, [], [F])) == min(value[i], (F[0] + 1) // 2 + 1)
    done = 0
    for i, j in itertools.combinations_with_replacement(range(len(family)), 2):
        if family[i][0] + family[j][0] <= 9:
            for E in ([], [(0, 1)]):
                assert accurate_number(*f_corona(2, E, [family[i], family[j]])) == 1 + min(value[i], value[j]), 'Theorem 1.4'
                done += 1
    for t in itertools.combinations_with_replacement(range(len(family)), 3):
        if sum(family[i][0] for i in t) <= 7:
            for E in ([], [(0, 1)], [(0, 1), (1, 2)], [(0, 1), (0, 2), (1, 2)]):
                assert accurate_number(*f_corona(3, E, [family[i] for i in t])) == 2 + min(value[i] for i in t), 'Theorem 1.4'
                done += 1
    say('Theorem 1.4: the formula agrees with the definition for %d coronas on two and three vertices' % done)
    F = data['example_F']
    index = {v: i for i, v in enumerate(F['vertices'])}
    F = (len(index), [(index[a], index[b]) for a, b in F['edges']])
    assert m(*F) == data['example_F']['m'] == 3 and degree_data(*F) == (1, 2)
    assert accurate_number(*f_corona(2, [(0, 1)], [F, F])) == 4
    say('The example in Section 5: m(F) = 3, and for two copies the accurate domination number is 4 = 2 - 1 + 3')
    print('CONFIRMED')




if __name__ == '__main__':
    main()
