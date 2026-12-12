# Six-Seven

**Joke conjectures about the digits of π, posed in Lean, as stepping stones toward normality.**

The first joke: after some finite prefix, the digits of π read

`6 7 66 77 666 7777 6666 77777777 …`

with one more six each time and twice as many sevens. It is [refuted in Lean](SixSeven/Refutation.lean), in decimal, in hex and in every other base. The ladders below are the next jokes. Latest news: [UPDATES.md](UPDATES.md).

## How the first joke fell

A long run of one digit makes a number very close to a fraction: the one you get by cutting the number off and repeating that digit forever. Yin-Kai Yu, building on OpenAI's work on π, proved that π is never unusually close to fractions of that kind. As a consequence, far enough out, no run of one digit can be even a fixed small fraction as long as all the digits before it. In the joke, each run of sevens is about half as long as everything before it.

## The ladders

Every statement is posed in decimal and in hex, in [`SixSeven/Ladder.lean`](SixSeven/Ladder.lean). The two bases are separate conjectures, and refuting either counts. Use whichever you like: hex has the BBP formula, decimal has nothing to translate.

**Ladder 1: all sevens, with a six at each position in a set.** Positions are counted from the end of the prefix.

| Sixes at | Run of sevens near position n | Lean | Status |
|---|---|---|---|
| the first joke | about n/2 | `not_sixSeven`, `not_sixSeven_decimal` | refuted |
| perfect cubes | about 3n^(2/3) | `cubes_dec`, `cubes_hex` | next frontier |
| perfect squares | about 2n^(1/2) | `squares_dec`, `squares_hex` | open |
| ⌊m^(3/2)⌋ | about n^(1/3) | `three_halves_dec`, `three_halves_hex` | open |
| about every log n positions | about log n | `log_gaps_dec`, `log_gaps_hex` | open |
| a fixed period | bounded | | refuted (π is irrational) |
| a Sturmian pattern (any rotation word) | bounded | `not_sturmianTail` in [`a7/A7.lean`](a7/A7.lean) | refuted (separate package, see [`a7/README.md`](a7/README.md)) |

From the cubes down, the runs are a vanishing fraction of the position, so Yu's theorem as it stands does not apply. Each rung needs a sharper version of it, and each rung down needs a sharper one than the last. Fourth powers and higher have longer runs, so they need a weaker bound than the cubes.

**Ladder 2: which digits and words occur.** These avoid long runs, so Yu's theorem says nothing about them.

| Joke | Refuting it means proving | Lean |
|---|---|---|
| eventually only two digits occur | a third digit occurs infinitely often | `three_digits_dec`, `three_digits_hex` |
| some digit eventually stops | every digit occurs infinitely often | `every_digit_dec`, `every_digit_hex` |
| some finite word never occurs | π is disjunctive | `disjunctive_dec`, `disjunctive_hex` |
| some digit has the wrong frequency | π is simply normal | `simply_normal_dec`, `simply_normal_hex` |
| some word has the wrong frequency | π is normal | `normal_dec`, `normal_hex` |

Ladder 2 is open: no proof or refutation of any rung is known to us. That describes the literature we know, not how hard a rung is. The first joke was also open until someone attacked it.

The ladders are our guess at the way up, not a map. If you see a better stepping stone, propose it.

## Where to start

1. **Lean, easy:** generalize the refutation. If the gaps between sixes are at least εn infinitely often, the tail is impossible. The key lemma is in Yu's library.
2. **Effective version:** an explicit rate in Yu's theorem, even a weak one, attacks Ladder 1.
3. **Literature:** the squares joke makes π a rational combination of Σ b^(−m²), a theta value at a rational point. Does any known transcendence result separate the two?

## Build

```bash
lake update && lake exe cache get && lake build
```

The first build compiles Yu's library and takes a while. A clean build prints the axioms of `not_sixSeven` and `not_sixSeven_decimal` as `[propext, Classical.choice, Quot.sound]`, and warns `sorry` only on the ladder statements.

The proof uses Yu's Lean formalization, pinned in `lakefile.lean`: [`YinkaiYu/pi-base-b-irrationality-exponent`](https://github.com/YinkaiYu/pi-base-b-irrationality-exponent), which includes OpenAI's theorem and Mathlib. Neither paper is refereed yet; the build checks their proofs too. The refutation is ineffective: it does not say where the joke breaks.

[BACKGROUND.md](BACKGROUND.md) has the mathematics and references.

## Contribute

Refuted a rung, made partial progress, or have a better joke? [Open an issue](https://github.com/Sio-MLST/Six-Seven/issues) or a pull request. We'll look at it and update the ladders.

Using Claude Code? [`CLAUDE.md`](CLAUDE.md) has the setup.
