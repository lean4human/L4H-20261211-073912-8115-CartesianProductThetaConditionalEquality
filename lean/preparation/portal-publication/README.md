# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Conditional equality for Cartesian product theta

## Original statement

    For every finite simple graph $G$ on $n$ vertices and every real $k$ with $1\le k\le n$, does the following implication hold?
    
    $$
    \vartheta_k(G)=k\,\vartheta(G)\quad\Longrightarrow\quad
    \vartheta(G\square K_k)=\vartheta_k(G).
    $$
    
    Use the semidefinite-programming extension of the Cartesian product theta value described below for all admissible real parameters.

## Source or original work

    Carli Silva, Coutinho, Oliveira, and Tunçel, arXiv preprint 2609.06312, version one, Section Seven, Open questions, item two, conditional equality clause. The authors extend the integer-parameter conjecture of Sinjorgo and Sotirov to real parameters.

## Definitions and assumptions

    Let $G=(V,E)$ be a finite simple undirected graph, with $n=|V|$, and let $k\in\mathbb R$ satisfy $1\le k\le n$. Write $\mathbb S^V$ for the real symmetric matrices indexed by $V$, $A_G$ for the adjacency matrix, $I$ for the identity matrix, and $J$ for the all-ones matrix. Write $\circ$ for entrywise multiplication and $\langle J,X\rangle=\sum_{i,j\in V}X_{ij}$. The relation $B\succeq A$ means that $B-A$ is positive semidefinite.
    
    The Lovász theta number and the Narasimhan–Manber parameter are given by the following optimal values.
    
    $$
    \begin{aligned}
    \vartheta(G)
     &= \max\bigl\{\langle J,X\rangle:\ X\in\mathbb S^V,\ X\succeq0,\ 
       A_G\circ X=0,\ \operatorname{tr}X=1\bigr\},\\
    \vartheta_k(G)
     &= \max\bigl\{\langle J,X\rangle:\ X\in\mathbb S^V,\ 0\preceq X\preceq I,\ 
       A_G\circ X=0,\ \operatorname{tr}X=k\bigr\}.
    \end{aligned}
    $$
    
    The Cartesian product value is defined for the entire real interval by the following semidefinite program.
    
    $$
    \begin{aligned}
    \vartheta(G\square K_k)
     &= \max_{X,Y\in\mathbb S^V}\ 
        k\langle J,X\rangle+k(k-1)\langle J,Y\rangle\\
     &\quad \text{subject to}\quad X-Y\succeq 0,\quad X+(k-1)Y\succeq 0,\\
     &\qquad\qquad A_G\circ X=0,\quad I\circ Y=0,\quad k\,\operatorname{tr}X=1 .
    \end{aligned}
    $$
    
    For integer $k$ in this interval, this value is the Lovász theta number of the Cartesian product of $G$ with the complete graph $K_k$. For noninteger $k$, the notation denotes the displayed optimal value.
