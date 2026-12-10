# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ķēniņš–Kiselev Problem 2 on vanishing of generalized Vandermonde determinants

## Original statement

    Explain why the determinant vanishes in each case by exhibiting a nontrivial combination of rows that evaluates to zero at every column point.
    
    1. If $n_1=m_1=0$, show that $F(v_\beta)=0$ for every $\beta\in I$.
    2. If $|n|=|m|$ and $n_1=m_1$, find $a,b\in K$ with $(a,b)\ne(0,0)$ such that $(aF+bG)(v_\beta)=0$ for every $\beta\in I$.

## Source or original work

    Markuss G. Ķēniņš and Arthemy V. Kiselev, Explicit class of finite-dimensional polynomial algebras with Wronskians over $\mathbb{R}^d$ as $N$-ary Lie brackets: beyond $\mathfrak{sl}(2)$, arXiv:2605.27305v2, 10 July 2026. DOI 10.48550/arXiv.2605.27305. §2.3, Problem 2(i)–(ii), printed and PDF pp. 26–27, immediately after Eq. (52), including footnote 16.

## Definitions and assumptions

    Let $K$ be $\mathbb{R}$ or $\mathbb{C}$, and let $d\ge 2$ and $k\ge 1$ be integers. For $v\in\mathbb{N}_0^d$ write $|v|=\sum_{i=1}^d v_i$. Set $I=\{\alpha\in\mathbb{N}_0^d:|\alpha|\le k\}$, and let $e_1=(1,0,\ldots,0)$. Take arbitrary monomials $p=x^n$ and $q=x^m$ with $n,m\in\mathbb{N}_0^d$.
    
    In the family of column points indexed by $I$, replace the point $0$ by $m$ and the point $e_1$ by $n$. Retain every other point, so
    $$
    v_0=m,\qquad v_{e_1}=n,\qquad v_\beta=\beta\quad(\beta\in I\setminus\{0,e_1\}).
    $$
    The complete generalized Vandermonde matrix has rows and columns indexed by $I$, with entry $\prod_{i=1}^d(v_{\beta,i})^{\alpha_i}$ in row $\alpha$ and column $\beta$. A polynomial in $z=(z_1,\ldots,z_d)$ of total degree at most $k$ specifies a linear combination of these rows via its monomial coefficients.
    
    Put $S(z)=\sum_{i=1}^d z_i$ and write
    $$
    B_k(t)=\prod_{\ell=2}^k(t-\ell),\qquad
    F(z)=z_1 B_k(S(z)),\qquad G(z)=(S(z)-1)B_k(S(z)).
    $$
    For $k=1$ the product is $1$. The row combination associated with $aF+bG$ is nontrivial if $(a,b)\ne(0,0)$, since $F$ and $G$ are linearly independent by evaluation at $e_1$ and $0$.
