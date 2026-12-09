# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Chen–Kato–Brandão Conjecture III.2 on uniform trace-norm CMI contraction

## Original statement

    Let $\mathcal E:C\to C'$ be a quantum channel with local trace-norm contraction coefficient
    
    $$\eta_{1,C}(\mathcal E)=
    \sup_{\rho_C\ne\sigma_C}\frac{\lVert\mathcal E(\rho_C)-\mathcal E(\sigma_C)\rVert_1}
    {\lVert\rho_C-\sigma_C\rVert_1}<1.$$
    
    The conjecture asserts that for each such channel there exists a real $\eta<1$ such that for every pair of auxiliary systems $A,B$ and every density state $\rho_{ABC}$,
    
    $$I_1(A:C'\mid B)_{(\mathrm{id}_{AB}\otimes\mathcal E)(\rho_{ABC})}
    \le \eta\, I_1(A:C\mid B)_{\rho_{ABC}}.$$
    
    Here the trace-norm conditional mutual information is Definition 2, equation (36),
    
    $$I_1(A:C\mid B)_{\rho_{ABC}}=
    \lVert\rho_{ABC}-\rho_A\otimes\rho_{BC}\rVert_1-
    \lVert\rho_{AB}-\rho_A\otimes\rho_B\rVert_1.$$

## Source or original work

    Chi-Fang Chen, Kohtaro Kato and Fernando G. S. L. Brandão, Matrix Product Density Operators: when do they have a local parent Hamiltonian? arXiv:2010.14682v3 (13 May 2023), Section III.C, Conjecture III.2, equations (47)–(48), PDF p. 17.

## Definitions and assumptions

    All systems are finite dimensional over $\mathbb C$. A quantum channel is completely positive and trace preserving. Its finite Kraus representation satisfies $\mathcal E(X)=\sum_i K_i X K_i^\dagger$ and $\sum_i K_i^\dagger K_i=I_C$. The local supremum ranges over distinct density matrices on $C$ and is taken as zero for a one-dimensional input. Density matrices are positive semidefinite of trace one, including singular states. Reduced states are partial traces and $\lVert X\rVert_1=\operatorname{Tr}\sqrt{X^\dagger X}$.
