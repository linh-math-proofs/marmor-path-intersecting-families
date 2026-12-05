# Extremal Uniform $(\ell_1, \ell_2)$-Intersecting Families Have $\ell_1 = \ell_2$ Unless $n = 5$

**Author:** Linh V. H. Le · [Read the paper (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))

Marmor (*Tight lower bound for pattern avoidance and symmetric functions*, Israel J. Math. 270 (2025), 337–356; `arXiv:2210.11858`, Question 5.1) asked whether an extremal ($m = n$) $k$-uniform $(\ell_1, \ell_2)$-intersecting family with $\ell_1 \ne \ell_2$ exists for $n \ne 5$. We answer this in the negative: for every $n \ge 3$ with $n \ne 5$, every extremal $k$-uniform $(\ell_1, \ell_2)$-intersecting family of $n$ distinct subsets of $[n]$ has $\ell_1 = \ell_2$. The note gives a complete, self-contained proof; this repository also contains a sorry-free Lean 4 formalization.

## Build and Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`):

```bash
tectonic NOTE.tex
lake exe cache get
lake build
python3 scripts/verify_alt.py
```

`MarmorPathFamilies/Statement.lean` states the question (`marmor_question_5_1_no`, with `sorry` as the placeholder); `MarmorPathFamilies/Proof.lean` proves it, using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contact & License

Contact: `vhlinhle@gmail.com` · Licensed under [Apache-2.0](LICENSE).
