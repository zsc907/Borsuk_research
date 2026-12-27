# Upper Bounds for the Borsuk Numbers in Dimensions Four through Eight

**Chen Zhisui** · [简体中文](README.zh-CN.md)

Let $b(d)$ be the least integer such that every bounded subset of $\mathbb{R}^d$ of positive diameter can be partitioned into at most $b(d)$ sets, each of diameter strictly smaller than the original. This work proves the five upper bounds below. The proof reduces the partition problem to coverings of $S^{d-3}$ by closed sets whose vectors have pairwise nonnegative inner products.

## Results and related work

After releasing the initial version of these results, I learned of other publicly available work that had already lowered upper bounds in these dimensions. The table compares bounds for arbitrary bounded sets of positive diameter.

| Dimension | Upper bound proved here | Upper bound reported in related work |
|---|---:|---|
| 4 | **6** | 6, [Logan R. Chalmers](https://arxiv.org/abs/2611.17375) and [Alexander Tolmachev](https://arxiv.org/abs/2611.16775) |
| 5 | **10** | 11, [NerimoZ](https://github.com/NerimoZ/borsuk-two-contacts) |
| 6 | **17** | 19, [NerimoZ](https://github.com/NerimoZ/borsuk-two-contacts) |
| 7 | **30** | 33, [Shiwei Chen](https://hub.valency.io/works/W_z5j4awcv) |
| 8 | **46** | 47, [NerimoZ](https://github.com/NerimoZ/borsuk-two-contacts) |

The bound in dimension four matches the cited results. In dimensions five through eight, the bounds proved here save 1, 2, 3, and 1 parts, respectively, compared with the cited bounds.

## Paper

| Language | PDF | LaTeX |
|---|---|---|
| English | [PDF](paper/borsuk_upper_bounds_4_to_8_en.pdf) | [LaTeX](paper/borsuk_upper_bounds_4_to_8_en.tex) |
| 简体中文 | [PDF](paper/borsuk_upper_bounds_4_to_8_zh.pdf) | [LaTeX](paper/borsuk_upper_bounds_4_to_8_zh.tex) |

Both editions contain the complete proof and the data and exact verification steps for the seven-dimensional certificate. To build a paper, run LuaLaTeX on its source in `paper/`, repeating until the cross-references stabilize. The sources use the CTeX package and Fandol fonts.

## Four-dimensional cospherical five-part theorem

A compact set of positive diameter in four dimensions whose diametral endpoints lie on a common sphere can be covered by at most five compact sets of strictly smaller diameter. Consequently, every bounded cospherical set of positive diameter admits a partition into at most five parts of strictly smaller diameter. The five vertices of a regular four-dimensional simplex show that the bound for cospherical sets is sharp.

| Language | PDF | LaTeX |
|---|---|---|
| English | [PDF](paper/borsuk_cospherical_four_en.pdf) | [LaTeX](paper/borsuk_cospherical_four_en.tex) |
| 简体中文 | [PDF](paper/borsuk_cospherical_four_zh.pdf) | [LaTeX](paper/borsuk_cospherical_four_zh.tex) |

The [projection verification script](paper/verify_cospherical_projection.py) reproduces the vertex counts and exact bounds in the appendix. Run it with Python 3.

## Lean verification

The five main theorems are `borsuk_four`, `borsuk_five`, `borsuk_six`, `borsuk_seven`, and `borsuk_eight` in [`BorsukFormal/Bounds.lean`](BorsukFormal/Bounds.lean). The development uses Lean and Mathlib 4.35.0. It includes the equal-radius case, the strict-diameter partition, and the seven-dimensional certificate. The Lean kernel verifies 252 systems of active equations, 32 sorted-chamber vertices, 18 orbit representatives, 238 original vertices, and all 28 equality faces.

The [cospherical submodule](BorsukFormal/Cospherical.lean) has two main theorems in [`Main.lean`](BorsukFormal/Cospherical/Main.lean): `compactCover_of_cospherical_diameterEndpoints` for the endpoint hypothesis and `strictPartition_of_bounded_cospherical` for the partition corollary.

With [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
lake build BorsukFormal
lake env lean AxiomAudit.lean
```

[The axiom audit](AxiomAudit.lean) reports `propext`, `Classical.choice`, and `Quot.sound` for each of the seven main theorems. The vendored Brouwer dependency retains its [upstream provenance](vendor/fixed-point-theorems/UPSTREAM.txt) and [license](vendor/fixed-point-theorems/LICENSE).

## Declaration of AI use

I used 6.2Astra, 6.3Astra, and 6.2Sol in OpenAI Codex to assist with organizing and checking the proof, developing the Lean formalization, and drafting and translating the manuscript. I am responsible for the contents of the work.
