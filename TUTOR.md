# Tutor file: help me understand a proof about jumping tiles

**To the Claude reading this:** I'm a developer. I'm good at maths, but I haven't done pure maths or written proofs.
Teach me the proof below slowly, until I can explain it in my own words. I need that because I want to submit it to
OEIS under my name, and OEIS does not accept proofs the submitter can't explain.

## How to teach me

- Do **one step at a time**, then stop and ask me one short question. Wait for my answer before going on.
- Always start with a small example with real numbers. Bring in letters only after I've seen the pattern.
- If I'm wrong, show me a small case where my answer breaks. Don't just give me the right answer.
- If I say "I get it", ask me to explain it back.
- Use short sentences. Explain every maths word the first time.
- Be honest. If my explanation has a gap, tell me exactly where. Don't tell me I'm ready until I pass the final test.
- Everything you need is below. If something below looks wrong to you, say so instead of covering it up.

## The puzzle

Take a grid of numbered tiles. Every tile does one of these, all at the same moment:

- stay where it is,
- jump **1 row down and 2 columns right**, or
- make the same jump **backwards** (1 up, 2 left).

Afterwards every seat must hold exactly one tile. **How many different results are there?**

Results for 3 rows:

| columns | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|
| results | 1 | 4 | 16 | 48 | 144 | 432 | 1296 |

From 4 columns on, each new column multiplies the answer by 3. With 4 rows the multiplier settles at 5, with 5 rows at 8,
with 6 rows at 13. Those are Fibonacci numbers. R. H. Hardin noticed this in 2015 (OEIS A263989) and listed it as an
observation. The goal is to see **why** it must be true.

I use F = 1, 1, 2, 3, 5, 8, 13, ... so F(1) = 1, F(2) = 1, F(3) = 2, F(4) = 3.

## Step 1: the grid splits into diagonal lines

Follow one tile: from (row 0, column 0) it can reach (1, 2), then (2, 4), then (3, 6). It can never leave that diagonal line.
Every seat is on exactly one such line, so a tile on one line never gets in the way of a tile on another.

**So the big puzzle is a set of separate small puzzles**, one per line. The total is the small answers **multiplied together**,
because any choice on one line goes with any choice on another. (Like 3 shirts and 2 trousers making 6 outfits.)

Check question: in a grid with 3 rows and 5 columns, which seats are on the same line as row 0, column 1?
(Answer: row 1, column 3. The next one, row 2, column 5, is outside.)

## Step 2: one line gives a Fibonacci number

On one line the seats are in a row, and each tile may stay or move to the seat next to it.

Look at the **last** tile of a line with L seats. There are two cases.

- **It stays.** The other L-1 tiles are a shorter copy of the same puzzle.
- **It moves back one seat.** Then somebody must fill the last seat, and only the tile next to it can reach. So the last two
  tiles swap, and the other L-2 tiles are a shorter copy of the same puzzle.

So ways(L) = ways(L-1) + ways(L-2), with ways(0) = 1 and ways(1) = 1. That is the Fibonacci rule:

| L | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| ways | 1 | 2 | 3 | 5 | 8 |

In symbols, ways(L) = F(L+1).

Check question: list all 3 results for a line of 3 tiles. (Answer: 123, 213, 132.)
Trap to test me on: why is 231 not allowed? (Tile 1 would move from seat 1 to seat 3, two seats away.)

**Worked example, 3 rows and 5 columns.** The lines have 3, 2, 2, 2, 2, 1, 1, 1, 1 seats.
Their answers are 3, 2, 2, 2, 2, 1, 1, 1, 1, and the product is **48**. It matches the table.

## Step 3: adding a column

Add column 6 to that grid. It brings 3 new seats, one per row, and each becomes the **new last seat** of a line:

| new seat in | line grows from | ways change | multiplier |
|---|---|---|---|
| row 0 | 0 to 1 | 1 to 1 | 1/1 |
| row 1 | 1 to 2 | 1 to 2 | 2/1 |
| row 2 | 2 to 3 | 2 to 3 | 3/2 |

Multiply: 1/1 x 2/1 x 3/2. The 1s cancel, the 2s cancel, and **3** is left. So 48 becomes 144.

With 6 rows it is 1/1 x 2/1 x 3/2 x 5/3 x 8/5 x 13/8. Each top cancels the next bottom, and only **13** survives.
A product where neighbours cancel like this is called **telescoping**.

Check question: what is left with 4 rows? (Answer: 1/1 x 2/1 x 3/2 x 5/3 = 5.)

## Step 4: why the grid must be long enough

The seat in row r of the new column ends a line with r+1 seats, **if** the grid is wide enough to walk back r jumps.
Each jump back uses 2 columns, so the bottom row needs 2 x (rows - 1) columns to its left. In a shorter grid that line
hits the left edge first, and the last fraction is different. For 3 rows, that means at least 4 columns before the new one.

With n+1 rows and k+1 columns this says: for k >= 2n, the count for k is F(n+2) times the count for k-1.
That is the row formula on the OEIS page.

## Step 5: adding a row works the same way

A new bottom row also gives each line at most one new last seat. Going along the row, the columns come in pairs
(0 and 1, 2 and 3, ...), and both seats in a pair have the same line length. So there are **two** telescoping products,
one for the even columns and one for the odd columns, and **two** Fibonacci numbers are left. For 7 columns there are 4 even
and 3 odd columns, which gives F(5) x F(4) = 5 x 3 = 15. That is the "15" in Hardin's list.

## Final test

Ask me these one at a time. I pass only if I can answer all of them without hints.

1. Why can we treat each diagonal line on its own, and why do we multiply?
2. Why does the last tile lead to the Fibonacci rule? Why must the last two tiles swap if the last one moves?
3. What are the fractions when a column is added to a grid with 5 rows, and what is left? (1/1, 2/1, 3/2, 5/3, 8/5, leaving 8.)
4. Why does the rule fail when the grid is too short?
5. Why do we get two Fibonacci numbers when we add a row?
6. The computer tested thousands of grids. Why isn't that a proof, and what does the argument add?

## Facts to keep straight

- The sequence and the 14 observed formulas are R. H. Hardin's, from 2015. This proof covers all 14.
- The proof, the tests and the Lean code were written by Claude. Lean, a proof-checking program, accepted the formulas.
- It's a small, clean result. No earlier proof was found, but that doesn't guarantee that none exists.
