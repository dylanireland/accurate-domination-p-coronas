# Accurate domination in P-coronas and projective planes

By Dylan Ireland, December 2026. Not peer reviewed. Corrections are welcome: please open an issue.

The paper is on Hexagon: [hexagon:2612.10696](https://hexagonmath.org/2612.10696).

In 2019 J. Cyman, M. A. Henning and J. Topp asked whether a certain difference that belongs to graphs is always at
most some fixed number [1]. The paper in this repository, [paper.tex](paper.tex), shows that it is not. The examples
come from geometry, from sets of points and lines like the Fano plane.

## The question

Think of a graph as places, some of which are joined by roads. Put guards on some of the places so that every place
has a guard or is next to one. Such a choice of places is called dominating. It is called accurate if there is no
second team of the same size that could do the same job and uses none of the places of the first team. The accurate
domination number is the size of the smallest accurate choice.

An easy way to be accurate is to occupy one place and all its neighbors. Then no guard of a second team can be on this
place or next to it. The question is how much smaller an accurate choice can be.

The graphs in question are built from a smaller graph G. For every place v of G the neighbors of v are divided into
groups in some way. The new graph has a place for v and a place for each of its groups. The place v is joined to its
groups, and a group of v is joined to a group of u if each of the two contains the other place. This is called a
P-corona of G. If G has n places, then at least n guards are needed in the P-corona. In all examples in [1] the
accurate domination number is n, n + 1 or n + 2. Is it always at most n plus some fixed number?

## The answer

No. Take n points and n lines so that every line has k points, every point is on k lines, and two points are never
together on two lines. Two points are neighbors in G if they are on a line, and the neighbors of a point are divided
into groups by the lines through it. In the P-corona every line becomes k places that are all joined to each other, and
each of them is joined to one point of the line.

The theorem: the accurate domination number is then exactly n + k.

| Points and lines | n | k | Places in the P-corona | Accurate domination number |
| --- | --- | --- | --- | --- |
| a triangle | 3 | 2 | 9 | 5 |
| the Fano plane | 7 | 3 | 28 | 10 |
| the projective plane of order 3 | 13 | 4 | 65 | 17 |
| a projective plane of order q | q^2 + q + 1 | q + 1 | (q^2 + q + 1)(q + 2) | q^2 + 2q + 2 |

For the Fano plane you can take the points 0, 1, ..., 6 and the lines {1,2,4}, {2,3,5}, {3,4,6}, {4,5,0}, {5,6,1},
{6,0,2}, {0,1,3}. Projective planes are the best possible examples: if G has n places, the difference is never larger
than 1/2 + sqrt(n - 3/4), and the planes reach this number.

## The idea of the proof

Suppose that a team has at most n + k - 1 guards. One has to find a second team. Look at the pairs of a point and a
line through it. If one can choose n pairs that the first team does not use, so that every point and every line
occurs exactly once, these n pairs are places of the P-corona and form a second team. The proof gives every pair that is
not used a weight, 1/k or 1/(k-1), such that the weights at every point and on every line add up to at most 1. The sum of
all weights is at least n - 1. By an old theorem of Kőnig there are then n - 1 or n pairs without a common point or line.
If there are only n - 1, the second team needs a small change, and it has at most n + 1 guards.

## The second result

In the same paper [1] the authors ask for a formula for another kind of graph: every place v of G is joined to all
places of its own copy of a graph F_v. The case in which every F_v has a place that is joined to all others was open. The
paper gives a formula, the number of places of G minus 1 plus the smallest of certain numbers m(F_v). The number m(F) is
defined by a minimum over sets of places of F. Computing it is hard in general (NP-hard).

## Check it

    python3 verify.py

This needs Python 3.8 or later and no other packages, and it takes about ten seconds. The last line has to be CONFIRMED.
The program builds P-coronas from the definition. For the Fano plane it lists all 25176 dominating choices with at most
9 of the 28 places and finds a second team for each of them. For larger examples it carries out the proof step by step for
random teams. It also compares the formula of the second result with a search through all choices for 376 small graphs.

    python3 second_check.py

This takes about half a minute. It shares no code with the first program and tests the same statements with other methods.
Both programs run on GitHub after every change. The examples are in [data.json](data.json).

The programs only cover small cases. That the theorems hold in general rests on the proofs, which do not use them.

## Earlier work

- Cyman, Henning and Topp [1] proved that the accurate domination number of a P-corona is at least n and at most n plus the
  smaller one of two numbers: the smallest number of groups at a place, and 1 plus the size of the smallest group. The
  theorem here shows that for points and lines as above the upper bound is the true value.
- P-coronas were introduced by Dettlaff, Lemańska, Topp and Żyliński [2].
- Accurate domination was introduced by Kulli and Kattimani in 2000, see [1].
- For systems of points and lines with these properties, called symmetric configurations, see the survey [3].

How the work was made is stated in the Acknowledgments of the paper.

1. J. Cyman, M. A. Henning and J. Topp, [On accurate domination in graphs](https://doi.org/10.7151/dmgt.2182),
   *Discussiones Mathematicae Graph Theory* 39 (2019), 615-627.
2. M. Dettlaff, M. Lemańska, J. Topp and P. Żyliński, [Coronas and domination subdivision number of a
   graph](https://arxiv.org/abs/1603.08779), *Bulletin of the Malaysian Mathematical Sciences Society* 41 (2018), 1717-1724.
3. A. A. Davydov, G. Faina, M. Giulietti, S. Marcugini and F. Pambianco, [On constructions and parameters of symmetric
   configurations v_k](https://arxiv.org/abs/1203.0709), *Designs, Codes and Cryptography* 80 (2016), 125-147.

The paper has the full list of references.

## License and citation

Programs and data: MIT License. Paper and text: CC BY 4.0. See [LICENSE](LICENSE) and
[LICENSE-TEXT.md](LICENSE-TEXT.md). To cite this work, use [CITATION.cff](CITATION.cff) or the "Cite this
repository" button on GitHub.
