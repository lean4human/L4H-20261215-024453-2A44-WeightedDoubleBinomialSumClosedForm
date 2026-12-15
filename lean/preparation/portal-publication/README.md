# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Closed form for a centered double binomial sum with product weight

## Original statement

    Prove that for every nonnegative integer $n$,
    
    $$
    \sum_{i=-n}^{n}\sum_{j=-n}^{n}
    \binom{2n}{n+i}\binom{2n}{n+j}\lvert ij(i^2-j^2)\rvert
    = \frac{2n^3(n-1)}{2n-1}\binom{2n}{n}^{2}.
    $$

## Source or original work

    Richard P. Brent, Hideyuki Ohtsuka, Judy-anne H. Osborn and Helmut Prodinger, Some Binomial Sums Involving Absolute Values, arXiv:1411.1477v1 (6 November 2014), Section 5, p. 10, equation (5.12), poses the identity as a conjecture. The Journal of Integer Sequences version, 19 (2016), Article 16.3.7, Section 5.1, equation (30), gives the complete identity. Section 5 credits its proof to Alin Bostan, Pierre Lairez and Bruno Salvy, Multiple Binomial Sums, arXiv:1510.07487v1, Section 7.3.2, p. 31, entry [12, Eq. 5.12].

## Definitions and assumptions

    The integer indices $i$ and $j$ range independently over $[-n,n]$, including both endpoints. For integer $m,k$, $\binom{m}{k}$ is the ordinary binomial coefficient for $0\le k\le m$ and is zero if $k<0$ or $k>m$. The equality is in $\mathbb{Q}$. The denominator $2n-1$ is nonzero for each nonnegative integer $n$, and both sides are zero at $n=0$ and $n=1$.
