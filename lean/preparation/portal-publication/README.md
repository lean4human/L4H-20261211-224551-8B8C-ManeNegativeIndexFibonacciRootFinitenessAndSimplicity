# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mane’s conjecture on finite occurrence and simplicity of specified negative-index Fibonacci polynomial roots

## Original statement

    For each integer $k\ge 2$, consider all integers $n<0$ for which $F_{n,k}$ is a nonzero polynomial and there exist an integer $j$ and a complex number $z$ satisfying
    $$
    2\le j\le k+1,\qquad z^k=-j,\qquad F_{n,k}(z)=0.
    $$
    Is this set of indices finite for every $k$? For every such $k,n,j,z$, is $z$ a simple root of $F_{n,k}$, equivalently $F'_{n,k}(z)\ne 0$?

## Source or original work

    S. R. Mane, Identically vanishing k-generalized Fibonacci polynomials, arXiv preprint 2507.11596, fourth version, 2026. Section Six, the paragraph immediately following Equation Six dot Four, printed page nineteen.

## Definitions and assumptions

    Let $k\ge 2$ be an integer. Mane’s polynomials are initialized by $F_{1,k}(X)=1$ and $F_{n,k}(X)=0$ for $-(k-2)\le n\le 0$. Extend them to lower indices by
    $$
    F_{n,k}(X)=F_{n+k,k}(X)-\sum_{\ell=1}^{k-1}X^\ell F_{n+\ell,k}(X),\qquad n\le 1-k.
    $$
    Consider their roots over $\mathbb C$.
