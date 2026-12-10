# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s six-row antidiagonal array recurrence conjecture (OEIS A233261)

## Original statement

    For each integer $m\ge 1$, let $a(m)$ be the number of individual arrays of size $6\times m$ satisfying the conditions below. Prove the following equality over the integers for every integer $n>16$.
    
    $$
    \begin{aligned}
    a(n)={}& 1984a(n-1) - 1282048a(n-2) \\
    &+ 346292224a(n-3) - 27028094976a(n-4) - 6584184864768a(n-5) \\
    &+ 1907721393668096a(n-6) - 214149680718675968a(n-7) \\
    &+ 12624715655426342912a(n-8) - 384499321786383466496a(n-9) \\
    &+ 4759259971017064316928a(n-10).
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences (OEIS), A233261, entry dated 6 December 2013. A233261, revision 8 (25 September 2024), NAME (%N), OFFSET (%O) 1,1 and FORMULA (%F), the line beginning “Empirical: a(n) = 1984*a(n-1)” and ending “for n>16”. The date when the empirical formula was first added is unverified.

## Definitions and assumptions

    For each integer $m\ge 1$, an array $A$ has rows $0,\ldots,5$, columns $0,\ldots,m-1$ and entries in $\{0,1,2,3,4,5\}$. It must satisfy these conditions.
    
    - $A(0,0)=0$.
    - For $0\le r<6$ and $0\le j<m-1$, the entries at $(r,j)$ and $(r,j+1)$ are distinct and their sum differs from $5$.
    - For $0\le r<5$ and $0\le j<m-1$, the same condition holds for $(r,j+1)$ and $(r+1,j)$.
    - In row-major order (increasing $rm+j$), each occurrence of $2$, $3$ or $4$ has an earlier $1$, and each occurrence of $3$ has an earlier $2$. Colours may be absent.
