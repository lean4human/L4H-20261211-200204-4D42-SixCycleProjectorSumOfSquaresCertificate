# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A first-level projector sum-of-squares certificate for the six-cycle

## Original statement

    Give an exact first-level projector sum-of-squares certificate for Quantum Max Cut on the unweighted six-vertex cycle $C_6$. Let $H=\sum_{i=0}^{5}P_{i,i+1}$, with indices taken modulo six, and let $\theta=\sum_{i=0}^{5}h_{i,i+1}$ be the corresponding formal objective. Find a finite family of affine linear polynomials $\psi_a$ in the projector symbols and a polynomial $\beta$ in the complex linear span of the degree-two relations below such that
    $$\lambda_{\max}(H)1-\theta=\sum_a\psi_a^\ast\psi_a+\beta.$$
    This identity certifies that the first-level projector relaxation attains the largest eigenvalue of $H$.

## Source or original work

    Jun Takahashi, Chaithanya Rayudu, Cunlu Zhou, Robbie King, Kevin Thompson, and Ojas Parekh, arXiv preprint 2307.15688, version three. Appendix D, opening paragraph and Hamiltonian decomposition, printed page thirty-five.

## Definitions and assumptions

    Each vertex carries one qubit. The cycle edges have unit weight and all other pairs have weight zero. For every unordered pair of distinct vertices, $P_{ij}=(I-\operatorname{SWAP}_{ij})/2$ is the physical singlet projector on the six-qubit space. The fifteen symbols $h_{ij}=h_{ji}$ are formal self-adjoint noncommuting generators, including the pairs of weight zero. The polynomial identity is in the free complex algebra on these generators with unit $1$.
    
    The defining degree-two relation polynomials are
    $$
    h_{ij}^2-h_{ij},\qquad
    h_{ij}h_{kl}-h_{kl}h_{ij},\qquad
    h_{ij}h_{jk}+h_{jk}h_{ij}-\tfrac12(h_{ij}+h_{jk}-h_{ik}).
    $$
    They range over all pairs of distinct vertices, all disjoint pairs, and all ordered triples of distinct vertices, respectively. The coefficients of each $\psi_a$ may be complex.
