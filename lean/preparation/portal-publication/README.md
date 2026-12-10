# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Polynomial certificates for separating weights of three graph operators

## Original statement

    For each of the following three operators, ask whether this analogue of Theorem 1.2 holds for every admissible support. For a fixed support $G$, let $E$ be its set of actual edges or arcs. Is there a nonzero homogeneous polynomial $P_G\in\mathbb Z[w_e:e\in E]$ of some degree $d\in\mathbb N$ such that for every $w\in(0,\infty)^E$, the weighting is separating for the operator if and only if $P_G(w)\ne 0$? Both the polynomial and its degree may depend on the support and the operator.
    
    1. **Symmetric normalized Laplacian.** For a connected simple undirected support, let $A$ be its weighted adjacency matrix and set $D_{ii}=\sum_j A_{ij}$. The operator is $I-D^{-1/2}AD^{-1/2}$. Condition S3 applies to eigenvectors orthogonal to $(\sqrt{D_{ii}})_i$.
    2. **Weighted adjacency matrix.** For a connected simple undirected support, the operator is $A$. Condition S3 applies to eigenvectors with eigenvalues strictly below the largest eigenvalue.
    3. **Receiving-degree Laplacian.** For a loopless directed support with a spanning out-arborescence, set $B_{ij}=w_{j\to i}$ when the arc $j\to i$ exists and zero otherwise. The operator is $\operatorname{diag}(\sum_j B_{ij})-B$, considered over the complex numbers. Condition S3 applies to eigenvectors with nonzero eigenvalues.
    
    Each question ranges over all of its admissible supports. The Lean target asserts that at least one of the three questions has an affirmative answer.

## Source or original work

    Santiago Pineda Montoya, Edisson Gallego González, Jaiberth Porras Barrera and Johan Heriberto Rúa Muñoz. Laplacian Eigenvectors of Generically Weighted Graphs Have Pairwise Distinct Coordinates. arXiv:2611.21979v1 (2026). Section 7, Question 7.5 (printed p. 14), referring to Definition 1.1 and Theorem 1.2 (p. 2).

## Definitions and assumptions

    The support has $n\ge 2$ vertices and stays fixed as the weights vary. Each actual unordered edge or directed arc has a strictly positive real weight. The undirected operators use real right eigenvectors, and the directed operator uses complex right eigenvectors. A spanning out-arborescence is a subgraph on all vertices with exactly one directed path in the tree from the root to each vertex.
    
    A weighting is separating when all three conditions hold.
    
    - **S1.** The characteristic polynomial of the operator has no repeated root.
    - **S2.** Every coordinate of every nonzero right eigenvector is nonzero, including eigenvectors at eigenvalue zero.
    - **S3.** Every nonzero right eigenvector in the modes specified for the operator has pairwise distinct coordinates.
