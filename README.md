# Fibonacci numbers in OEIS A263989: a proof

[A263989](https://oeis.org/A263989) (R. H. Hardin, 2015) counts the ways to rearrange a grid when every element either
stays put, moves one row down and two columns right, or makes the reverse move. Its page lists 14 "Empirical" recurrences.
This repository proves all 14 and extends them to every row and column.

- For k >= 2n: T(n,k) = F(n+2) T(n,k-1).
- For n >= max(2, ceil((k+1)/2) - 1): T(n,k) = F(ceil((k+1)/2) + 1) F(floor((k+1)/2) + 1) T(n-1,k).

F is the Fibonacci sequence with F(1) = F(2) = 1.

| File | What it is |
|---|---|
| `PROOF.md` | the proof in words |
| `A263989.lean` | the same results, checked by Lean 4 with Mathlib |
| `verify.py` | brute-force tests on small grids and the first 120 published terms |

In Lean, `rows_oeis` and `columns_oeis` state the 14 formulas; `row_recurrence` and `column_recurrence` are the general
versions. The definition `T` counts permutations directly, so it can be compared with the OEIS wording.
`PROOF.md` also shows that the starting points cannot be improved; that part is not in the Lean file.

Check it yourself: `lake exe cache get && lake build`.

## Never done pure maths? Start here

[![Animation: the grid splits into diagonal lines](video/preview.gif)](video/jumping-tiles.mp4)

- [`video/jumping-tiles.mp4`](video/jumping-tiles.mp4): a 3.5-minute animated explanation with captions and music.
- [`TUTOR.md`](TUTOR.md): give this file to an AI chat and ask it to teach you the proof one step at a time.

`video/film.py` and `video/snd.py` draw the animation and make the sound (Python, pycairo, numpy, ffmpeg).

## Credits

Published by [codewithpom](https://github.com/codewithpom) (Padmashree Jha). The proof, the Lean code, the tests and
the video were made by Claude, Anthropic's AI model. No earlier proof was found in the OEIS entry or in web searches in December 2026.
