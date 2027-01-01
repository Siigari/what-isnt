# What Isn't

**Some things pass the test for existing, and still can't exist. This is a paper about eight of them.**

Take four quantum systems, one of them a qubit. For some sizes they can be perfectly entangled, all of them at once. Physicists call that an *absolutely maximally entangled* (AME) state. For other sizes it's impossible. A known test rules many sizes out. Eight more pass that test and still can't exist:

> 2×2×2×2 · 2×2×2×3 · 2×2×3×3 · 2×2×3×5
> and their mirror images 2×2×2×6 · 2×2×2×5 · 2×2×3×9 · 2×2×3×7

The first three were known. The paper shows why none of the eight can exist.

![A map of the sizes 2 x b x c x d up to 12. Dark squares: the state exists. White squares: it fails the test. Eight orange squares: it passes the test and still does not exist.](map.png)

It began with an orange. I asked why it holds together, and kept asking why.

- **Read it:** [what-isnt.pdf](what-isnt.pdf), 44 pages. The first three say what it's about.
- **See it:** [davidpietz.com/what-isnt](https://davidpietz.com/what-isnt)

## What is proven

| | how |
|---|---|
| The eight can't exist. | By hand, and checked again by the proof assistant Lean ([`lean/`](lean)) |
| With two qubits there is no ninth, whatever the size. | In the paper, one part with a computer, done twice with separate programs |
| If the three big sizes are all 12 or more, there is no hole at all. New in version 2. | In the paper, small cases with a computer |
| Up to size 12, all 286 combinations are settled: 239 exist, 47 don't. | One by one, with the reason for each in [`all/box12.txt`](all/box12.txt) |

What is left is a part where the smallest of the three is 3 to 11. There it's a guess. A computer search tried 352 combinations that pass the test, and it found a state for every one of them.

## Break it

No human expert has checked this yet. If you find a mistake, or if you know a source that I missed, please [open an issue](../../issues/new/choose) or write to math@davidpietz.com.

You can also run everything yourself:

    python run_all.py 4

That's up to 222 checks in about 40 minutes, one line for each. [WHAT-PROVES-WHAT.md](WHAT-PROVES-WHAT.md) says what you need for it, and which program belongs to which theorem. The output from my computer is in `results.txt`. The best use of these files is to change something and see whether the checks notice.

## What is where

| | |
|---|---|
| [`what-isnt.pdf`](what-isnt.pdf), [`what-isnt.tex`](what-isnt.tex) | the paper and its source |
| [`lean/`](lean) | the proofs that Lean has checked |
| [`all/`](all), [`knots/`](knots), [`edge/`](edge), [`two-qubits/`](two-qubits), [`last-row/`](last-row), [`window/`](window) | the programs, by topic |
| [`second-claude/`](second-claude), [`mara/`](mara), [`other-ways/`](other-ways) | the notes and programs of the other two AI systems, as I got them |
| [`version-1/`](version-1) | the paper as it was in version 1 |

## Who did it

I'm not a physicist. I asked the questions, decided what to chase, and carried ideas back and forth. The mathematics, the programs and the text were made by three AI systems: two instances of Claude (Anthropic) that worked separately, and ChatGPT (OpenAI). What one of them found, the others tried to break. Section 12 of the paper says who found what and who checked what.

David Pietz · [davidpietz.com](https://davidpietz.com)

## License

The paper, the notes and the picture: [CC BY 4.0](LICENSE-PAPER.md). Share them, with my name on them. The programs and the Lean proofs: [MIT](LICENSE).
