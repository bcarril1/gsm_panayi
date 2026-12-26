# Galois splitting models via Panayi's algorithm

Code accompanying my paper **[Finding Galois splitting models to compute local invariants](https://doi.org/10.1016/j.jnt.2024.02.010)**,
*Journal of Number Theory* 261 (2024), 241–251. Free version on [arXiv](https://arxiv.org/abs/2305.00357).

## About the paper
For a p-adic extension K/Qp, a Galois splitting model is an integer polynomial whose Galois group matches
that of K. With one in hand, invariants like the Galois slope content, Galois mean slope and inertia subgroup
become computable. The paper finds Galois splitting models for wildly ramified extensions of composite degree,
contributing data to the Jones–Roberts database of local fields (now part of the [LMFDB](https://www.lmfdb.org/padicField/)).

It introduces a technique combining generic polynomials with Panayi's p-adic root-finding algorithm.

## Contents
Written in [PARI/GP](https://pari.math.u-bordeaux.fr/) (GitHub labels `.gp` files as Gnuplot by mistake).

- `panayi.gp`: implementation of Panayi's p-adic root-finding algorithm
- `C3_example.gp`, `D5_example.gp`: worked examples from the paper
- `.gpalias`, `.magma`: helper definitions and settings

## Citation
Carrillo, B. (2024). Finding Galois splitting models to compute local invariants.
*Journal of Number Theory*, 261, 241–251. https://doi.org/10.1016/j.jnt.2024.02.010
