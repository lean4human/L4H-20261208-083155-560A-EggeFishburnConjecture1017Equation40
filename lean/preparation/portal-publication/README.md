# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Egge’s Conjecture 10.17, equation (40), on four classes of 321-avoiding Fishburn permutations

## Original statement

    A permutation $\pi=\pi_1\cdots\pi_n$ of $\{1,\ldots,n\}$ is Fishburn if there are no indices $1\le i<i+1<j\le n$ with $\pi_i=\pi_j+1<\pi_{i+1}$. A permutation avoids a classical pattern if none of its subsequences has the same relative order as the pattern. Let $F_n(\sigma_1,\ldots,\sigma_k)$ be the set of length-$n$ Fishburn permutations that avoid each listed classical pattern. For every integer $n\ge 0$, Egge conjectured
    
    $$
    \begin{aligned}
    \lvert F_n(321,3142,2143)\rvert
    &=\lvert F_n(321,1423,2143)\rvert\\
    &=\lvert F_n(321,2143,3124)\rvert\\
    &=\lvert F_n(321,2143,4123)\rvert
    =\binom{n}{2}+1.
    \end{aligned}
    $$

## Source or original work

    Eric S. Egge. Pattern-Avoiding Fishburn Permutations and Ascent Sequences. arXiv:2208.01484v1 (2022). §10, Conjecture 10.17, equation (40), p. 39. §1, pp. 1 and 3, defines the Fishburn condition and classical pattern avoidance.

## Definitions and assumptions

    $n$ is a nonnegative integer. For $n=0$, the empty permutation belongs to all four sets, and $\binom{0}{2}=0$.
