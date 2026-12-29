# Fibonacci numbers in OEIS A263989

**Plain English.** Fill a grid with distinct numbered tiles and rearrange them so that each tile either stays put or
moves by one fixed step (one down and two right) or its reverse. Once the grid is long enough, each extra column
multiplies the number of rearrangements by a fixed Fibonacci number.

**Source.** https://oeis.org/A263989 (R. H. Hardin, Oct 31 2015). T(n,k) counts permutations of an
(n+1) X (k+1) array in which every element has index change (0,0), (1,2) or (-1,-2).

**Status when read (stored copies, fetched Dec 29 2026).** The page lists 14 recurrences, all marked "Empirical":

- columns k=1..7: T(n,k) = c T(n-1,k) with c = 1, 2, 4, 6, 9, 15, 25 (for k=6 and 7, only for n>2);
- rows n=1..7: T(n,k) = c T(n,k-1) with c = 2, 3, 5, 8, 13, 21, 34 (for n=2..7, only for k>3,5,7,9,11,13).

## Theorem

F(1)=F(2)=1. Put h = ceil((k+1)/2) and l = floor((k+1)/2). For all n,k >= 1:

1. T(n,k) = product of F(L+1) over all grid cells (r,c), 0<=r<=n, 0<=c<=k, with r=0 or c<=1, where
   L = min(n+1-r, ceil((k+1-c)/2)).
2. **Rows.** T(n,k) = F(n+2) T(n,k-1) for every k >= 2n (k >= 2). For n >= 2 this fails at k = 2n-1.
3. **Columns.** T(n,k) = F(h+1) F(l+1) T(n-1,k) for every n >= max(2, h-1). If h >= 4 it fails at n = h-2.

This gives all 14 empirical lines, extends them to every row and column, and shows that the stated starting points
cannot be improved.

## Proof

**Lemma.** The permutations p of {1,...,L} with |p(i)-i| <= 1 for all i number F(L+1), for L >= 0.
*Proof.* True for L=0,1. Let L>=2. If p(L)=L, the rest is such a permutation of {1..L-1}: F(L) ways. Otherwise
p(L)=L-1. The value L is then taken at some i with |i-L|<=1 and i != L, so p(L-1)=L. Hence p swaps L-1 and L and the
rest is such a permutation of {1..L-2}: F(L-1) ways. Sum: F(L+1). QED

**Part 1.** Let N=n+1 rows, M=k+1 columns, v=(1,2). Cut the grid into chains x, x+v, x+2v, ... taken as far as the
grid allows. A grid is convex, so each line in direction v meets a coset of Zv in one unbroken chain; every cell is in
exactly one chain. Each element moves by 0, v or -v, so it stays in its chain. An allowed permutation is therefore an
independent choice, on each chain, of a permutation moving positions by at most 1. By the Lemma a chain of L cells
contributes F(L+1). A chain starts at (r,c) exactly when (r-1,c-2) is outside the grid, that is r=0 or c<=1. Its
length is the number of t>=0 with r+t<=N-1 and c+2t<=M-1, which is min(N-r, ceil((M-c)/2)). QED

**Growth step.** Add one row or one column at the far end (last row or last column). No new cell is followed by
another new cell in its chain, because x+v lies outside the enlarged grid. So each new cell y becomes the last cell of
its chain, different new cells are in different chains, and nothing else changes. If the chain ending at y=(r,c) now
has length L = min(r, floor(c/2)) + 1, the count is multiplied by F(L+1)/F(L). (L=1 is a new chain, factor 1.)

**Part 2.** Add column c=M-1=k. The new cells are (r,k), r=0..N-1, with L=min(r, floor(k/2))+1. If floor(k/2) >= N-1=n,
that is k>=2n, then L=r+1 and the factor telescopes:
F(2)/F(1) * F(3)/F(2) * ... * F(N+1)/F(N) = F(N+1) = F(n+2).
If k=2n-1 with n>=2, then floor(k/2)=n-1, so the only changed cell is r=n: it has L=n, not n+1. The factor is
F(n+2) multiplied by q = [F(n+1)/F(n)] / [F(n+2)/F(n+1)] = F(n+1)^2/(F(n)F(n+2)). By Cassini
F(n+1)^2 - F(n)F(n+2) = (-1)^n, which is not 0, so q is not 1 and the recurrence fails. QED

**Part 3.** Add row r=N-1=n. The new cells are (n,c), c=0..M-1, with L=min(n, floor(c/2))+1. The largest floor(c/2) is
h-1. If n>=h-1, then L=floor(c/2)+1. The even columns (h of them) telescope to F(h+1) and the odd columns (l of them)
to F(l+1). If n=h-2>=2, only columns with floor(c/2)=h-1 change (one or two columns). Each multiplies the factor by
F(h)^2/(F(h-1)F(h+1)), which by Cassini is not 1; it is positive, so its square is not 1 either. QED

**The page's constants.** k=1..7 gives (h,l) = (1,1),(2,1),(2,2),(3,2),(3,3),(4,3),(4,4), hence F(h+1)F(l+1) =
1,2,4,6,9,15,25. The start max(2,h-1) is 2 for k<=5 and 3 for k=6,7, as listed. Rows n=1..7 give F(n+2) =
2,3,5,8,13,21,34 with start k>=2n, that is k>2n-1, as listed (row 1 holds from k=2, the first possible place).

**Remark (any step).** For a step (p,q) with p,q>=1 the proof is unchanged. With N rows, adding column number M
multiplies the count by the product of F(ceil((N-i)/p)+1) over 0<=i<min(p,N), whenever M-1 >= q*floor((N-1)/p).
Reason: the new cell (r,M-1) ends a chain of length floor(r/p)+1; telescope over each residue class of r mod p.

## What the computer checks cover (`python3 verify.py`)

The proof does not depend on them. They compare: the lemma for L<=8; the formula with a test of all permutations for
each grid of at most 9 cells; the formula with a second count that does not use chains, for grids up to 7 X 9 with at
most 42 cells; the formula with the first 120 terms of the OEIS b-file; parts 2 and 3, with their starting points, for
n<=60, k<=160 and for k<=80, n<=99; and the remark for p,q<=3 on small grids.

## Caveats

- The page's wording is terse: "+-(.,.) 0,0 or 1,2". It is read here as steps (1,2) and (-1,-2), not (1,-2). The
  agreement with 120 published terms supports that reading.
- The argument is short and uses standard ideas. No earlier proof for A263989 was found in the places searched
  (see candidates.md); that is not a claim of novelty.
