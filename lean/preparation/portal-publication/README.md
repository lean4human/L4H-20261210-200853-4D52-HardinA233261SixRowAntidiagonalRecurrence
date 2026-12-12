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

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A233261. The author credit is dated December 6, 2013. A233261, revision eight, dated September 25, 2024. See the sequence name, offset and the sole formula labeled empirical. This ten-lag recurrence applies to integer widths from seventeen onward. The date when the empirical formula was first added remains unverified.

## Definitions and assumptions

    For each integer $m\ge 1$, an array $A$ has rows $0,\ldots,5$, columns $0,\ldots,m-1$ and entries in $\{0,1,2,3,4,5\}$. It must satisfy these conditions.
    
    - $A(0,0)=0$.
    - For $0\le r<6$ and $0\le j<m-1$, the entries at $(r,j)$ and $(r,j+1)$ are distinct and their sum differs from $5$.
    - For $0\le r<5$ and $0\le j<m-1$, the same condition holds for $(r,j+1)$ and $(r+1,j)$.
    - In row-major order (increasing $rm+j$), each occurrence of $2$, $3$ or $4$ has an earlier $1$, and each occurrence of $3$ has an earlier $2$. Colours may be absent.

## Source attribution

Authors: R. H. Hardin

Location: A233261, revision eight, dated September 25, 2024. See the sequence name, offset and the sole formula labeled empirical. This ten-lag recurrence applies to integer widths from seventeen onward.

R. H. Hardin is credited as the author of the original OEIS entry, which labels the recurrence empirical. The cited Trureturing theorem proves the full ten-lag recurrence for the individual array counts at every integer width from seventeen onward.

Previous manuscript commit: `572ff4167604910d69e99f30f9143840dd6860de`

## 中文题面

对每个整数 $m\ge 1$，令 $a(m)$ 为满足下列条件的 $6\times m$ 数组的个数，每个数组分别计数。证明对每个整数 $n>16$，下列等式在整数中成立。

$$
\begin{aligned}
a(n)={}& 1984a(n-1) - 1282048a(n-2) \\
&+ 346292224a(n-3) - 27028094976a(n-4) - 6584184864768a(n-5) \\
&+ 1907721393668096a(n-6) - 214149680718675968a(n-7) \\
&+ 12624715655426342912a(n-8) - 384499321786383466496a(n-9) \\
&+ 4759259971017064316928a(n-10).
\end{aligned}
$$

## 中文假设

对每个整数 $m\ge 1$，数组 $A$ 的行编号为 $0,\ldots,5$，列编号为 $0,\ldots,m-1$，元素取自 $\{0,1,2,3,4,5\}$。数组满足以下条件。

- $A(0,0)=0$。
- 若 $0\le r<6$ 且 $0\le j<m-1$，则 $(r,j)$ 和 $(r,j+1)$ 处的元素互异，且其和不等于 $5$。
- 若 $0\le r<5$ 且 $0\le j<m-1$，则 $(r,j+1)$ 和 $(r+1,j)$ 处的两个元素互异，且其和不等于五。
- 按行优先顺序（即按 $rm+j$ 递增排列），每个 $2$、$3$ 或 $4$ 之前都出现过 $1$，每个 $3$ 之前也都出现过 $2$。允许某些颜色缺席。

## 中文来源说明

R. H. Hardin，《整数数列在线百科全书》A233261，作者署名日期为 2013 年 12 月 6 日。A233261 第八版，日期为 2024 年 9 月 25 日。参见数列名称、偏移和公式栏中唯一标为经验性的递推。这条递推含十个滞后项，适用于从十七起的所有整数宽度。经验递推首次加入条目的日期尚未核实。
