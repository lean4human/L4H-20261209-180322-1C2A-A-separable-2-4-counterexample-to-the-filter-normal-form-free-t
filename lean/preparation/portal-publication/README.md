# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A separable 2×4 counterexample to the filter-normal-form-free third-order bound

## Original statement

    Let $P_0=\begin{pmatrix}1&0\\0&0\end{pmatrix}$, $P_1=\frac15\begin{pmatrix}1&2\\2&4\end{pmatrix}$, $P_2=\frac15\begin{pmatrix}1&-2\\-2&4\end{pmatrix}$, let $E_{jj}=|j\rangle\langle j|$ on $\mathbb C^4$, and for $0\le t\le 1/200$ put $\rho_t=\frac{1-t}{3}\sum_{j=0}^2P_j\otimes E_{jj}+\frac t8 I_8$ on $\mathbb C^2\otimes\mathbb C^4$. The correlation matrix is $C_{ij}=\mathrm{tr}(\rho(A_i\otimes B_j))$ for Hilbert–Schmidt orthonormal Hermitian bases $\{A_i\}$, $\{B_j\}$ of the local matrix spaces; $C_h(C)$ is the matrix of $h\times h$ minors (increasing index order) and $\mathcal M_{h,p}(\rho)=\|C_h(C)\|_p$ is its Schatten $p$-norm ($p=\infty$: operator norm). Claim: for every such $t$ and every choice of bases, $\rho_t$ is separable, is not in filter normal form (both marginals maximally mixed), is positive definite when $t>0$, satisfies $\mathcal M_{3,\infty}(\rho_t)>\frac{3}{64\sqrt2}$, satisfies $\mathcal M_{3,p}(\rho_t)=\mathcal M_{3,\infty}(\rho_t)$ for all $1\le p\le\infty$ (so all exceed $3/(64\sqrt2)$), and $\mathcal M_{4,p}(\rho_t)=0$ for all $p$.

## Source or original work

    Mathesis: peled-teeni-carmi-cohen-2021-correlation-minor-norm-fnf, version 2.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23920609-refuting-peled-et-al-s-section-iv-conjectures-after-theorems-1-and-3-eqs-10/blob/59e3b6f7d59e76ac058145ef70ecb9c9048d2dfd/versions/v2/manuscript/note.tex
    Statement location: quote_1: bytes 5338..5526 sha256 4d022e129be0164822bbaace13c93620a507f5cc6f527ffb4dd85cd513ca845d; quote_2: bytes 8949..9154 sha256 11a5e45019d615a9804f242e64e1bbefbdb3bb82b88c1cfd0dc7c876885d8055; quote_3: bytes 5212..5289 sha256 ca904e740f9a090a6d2cf79a4c1b13a63c607b131fb54522a4e35b36b4e92de3
    Mathesis target: mathesis-papers/10.5281-zenodo.23920609-refuting-peled-et-al-s-section-iv-conjectures-after-theorems-1-and-3-eqs-10/direct-617536fb561e9500218b1ad8
    Source SHA-256: 9c76188530e821aadd0080f0f976e0e332ff82e3b6e1c062e87643b27c0eafa2
    Target SHA-256: 7c250a6c7c0ad9139981401bfec17873fae7c3982aa797c492576e54a06e88eb
    Public package SHA-256: a9033c1a8a34da56215994116b864e548507a6408b18ce398a1b8aa18e7af80c

## Definitions and assumptions

    definitions: $P_0=\begin{pmatrix}1&0\\0&0\end{pmatrix}$, $P_1=\frac15\begin{pmatrix}1&2\\2&4\end{pmatrix}$, $P_2=\frac15\begin{pmatrix}1&-2\\-2&4\end{pmatrix}$; $E_{jj}=|j\rangle\langle j|$ on $\mathbb C^4$; $\rho_t=\frac{1-t}{3}\sum_{j=0}^2P_j\otimes E_{jj}+\frac t8 I_8$. Correlation matrix $C_{ij}=\mathrm{tr}(\rho(A_i\otimes B_j))$ for Hilbert–Schmidt orthonormal Hermitian bases $\{A_i\}$ ($4$ elements) and $\{B_j\}$ ($16$ elements). $C_h(C)$ is the matrix of increasing-order $h\times h$ minors, $\mathcal M_{h,p}(\rho)=\|C_h(C)\|_p$ (Schatten norm; $p=\infty$ is the operator norm). Separable: finite convex combination of products of density matrices. FNF: both reduced density matrices maximally mixed.
    
    domains: $t\in\mathbb R$; states are $8\times8$ complex matrices on $\mathbb C^2\otimes\mathbb C^4$; $p\in[1,\infty]$; bases are arbitrary HS-orthonormal Hermitian bases (the norms are basis-independent, as the source notes).
    
    quantifiers: For all $t$ with $0\le t\le 1/200$: $\rho_t$ separable, positive definite if $t>0$, not FNF, and for all orthonormal Hermitian local bases: $\mathcal M_{3,\infty}(\rho_t)>3/(64\sqrt2)$, for all $p\in[1,\infty]$ $\mathcal M_{3,p}(\rho_t)=\mathcal M_{3,\infty}(\rho_t)$, and for all $p\in[1,\infty]$ $\mathcal M_{4,p}(\rho_t)=0$.
    
    assumptions: $0\le t\le 1/200$; for positive definiteness additionally $t>0$.
    
    boundaries: Both endpoints $t=0$ and $t=1/200$ included; $t=0$ is not positive definite (positive definiteness only claimed for $t>0$). The inequality is strict.
    
    nonvacuity: The interval $[0,1/200]$ is nonempty; orthonormal Hermitian bases exist (e.g. $(I,Z,X,Y)/\sqrt2$ and the matrix-unit basis used in the proof). The source's pinned witness is $t=1/1000$.
    
    prerequisites: Explicit computation of the correlation matrix $C=2^{-1/2}[B\mid0]$, rank-one structure of $C_3(C)$, entry bound $|N_{uv}|\le\|N\|_\infty$, basis invariance of Schatten norms of compounds, scalar inequality $512(4-t)(1-t)^2>2025$.
