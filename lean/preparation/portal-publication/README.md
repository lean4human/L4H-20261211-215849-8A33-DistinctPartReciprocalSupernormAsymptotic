# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Leading asymptotic of reciprocal supernorm sums for partitions into distinct parts

## Original statement

    For each natural number $n$, let $D(n)$ be the sum of reciprocal supernorms over the partitions of size exactly $n$ into distinct parts. For a partition with $r$ parts $\lambda=(\lambda_1,\ldots,\lambda_r)$, its supernorm is $\widehat N(\lambda)=\prod_{i=1}^r p_{\lambda_i}$. Thus
    
    $$
    D(n)=\sum_{\substack{\lambda\vdash n\\ \lambda_i\ne\lambda_j\ (1\le i<j\le r)}}\frac{1}{\widehat N(\lambda)}.
    $$
    
    Lagarias and Sun ask for the leading asymptotic of this sum and whether Euler's constant appears. Establish the explicit leading term
    
    $$
    D(n)\sim \frac{6e^\gamma}{\pi^2 n}\qquad(n\to\infty),
    $$
    
    where $\gamma$ is the Euler–Mascheroni constant. Equivalently, $nD(n)$ tends to $6e^\gamma/\pi^2$ along the natural numbers.

## Source or original work

    Jeffrey C. Lagarias and Chenyang Sun, Asymptotics of Reciprocal Supernorm Partition Statistics, first arXiv version, released in August 2023. Section Six, subsection Two, printed page twenty-two, immediately after Theorem Six dot One.

## Definitions and assumptions

    $p_k$ denotes the $k$-th prime in increasing order for $k\ge 1$, with $p_1=2$. Parts are positive integers and the empty partition of zero contributes one.
