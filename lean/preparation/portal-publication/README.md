# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s OEIS A229632 recurrence for two-defect three-colour strips of width three

## Original statement

    For each positive integer $n$, colour the cells of an $n\times 3$ array with labels in $\{0,1,2\}$. Use bonds between $(i,j)$ and $(i,j+1)$, between $(i,j)$ and $(i+1,j+1)$, and between $(i,j+1)$ and $(i+1,j)$ whenever both cells lie in the array. A bond is a mistake if its two cells have the same label.
    
    Scan the cells row by row from left to right, starting with the top row. The labels, in order of first appearance, must form an initial segment of $0,1,2$. Let $a(n)$ count the arrays satisfying this rule and having exactly two mistakes.
    
    Does the following recurrence hold for every integer $n\ge 8$?
    
    $$
    a(n)=15a(n-1)-81a(n-2)+185a(n-3)-162a(n-4)+60a(n-5)-8a(n-6).
    $$

## Source or original work

    R. H. Hardin, OEIS A229632 (entry credited 27 September 2013), sequence name, OFFSET and the first FORMULA line.

## Definitions and assumptions

    The array has free boundaries. A colour may be unused. The recurrence is an equality of integers.
