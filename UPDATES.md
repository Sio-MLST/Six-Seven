# Updates

Newest first.

## Update 1 (12 Dec 2026): the first goalpost fell

The [audio overview](How_a_Meme_Weaponized_Pi_s_Digits.mp3) of this project was made before this update. It describes the original conjecture as something nobody can disprove. That is no longer true.

### What happened

The original conjecture said that after some point, the hex digits of π read 6, 7, 66, 77, 666, 7777, and so on, with each block of sixes one longer and each block of sevens twice as long. It looked untouchable: the usual tools for bounding how well π can be approximated by fractions are too weak to see it.

It is now refuted in Lean: [`not_sixSeven`](SixSeven/Refutation.lean). It builds, and its axioms are only the three standard ones.

### What moved the needle

A recent result by Yin-Kai Yu, *The base-b irrationality exponent of π is one* ([arXiv:2612.06532](https://arxiv.org/abs/2612.06532)), which builds on an OpenAI result about approximating π. It says that fractions with a denominator of the form 16ⁿ cannot approximate π well: not even slightly better than you would expect by chance.

Why that matters: if π's digits ever repeat one digit for a stretch as long as a fixed fraction of the digits so far, that stretch gives a fraction with a power-of-16 denominator that approximates π far too well. The original conjecture has such stretches (the sevens in each block are about half as long as everything before them), so the theorem rules it out.

The general tools bound approximation by *any* denominator, and are far weaker. The new result is special to denominators that are powers of the base. That is what makes it a breakthrough for this problem.

Caveats, plainly: both results are unrefereed and AI-assisted, the Lean code is the check, and the argument gives no explicit bound on where the contradiction happens. [DEPENDENCIES.md](DEPENDENCIES.md) has the details.

### The goalpost moves

Now the conjecture is: after some point, the n-th hex digit of π is 6 if n is a perfect square, and 7 otherwise.

The theorem kills runs whose length is a fixed fraction of the position. In the new conjecture the runs of sevens grow like twice the square root of the position, which is much shorter, so the theorem says nothing. Killing it needs a sharper version of the same theorem. That is [`rungA_squares`](SixSeven/Ladder.lean), and nobody knows how.

Before the squares there are easier, still open stepping stones in the [ladder](README.md#the-ladder): put the sixes at gaps of about n/log n, or at the cubes. They need a weaker improvement of Yu's bound, so they are the natural next targets.

### Disjunctive versus normal

The ladder's other axis is about which digits and words π uses. Two notions come up, and they are different:

- **Disjunctive:** every finite string of digits appears somewhere in the expansion. No frequencies, just existence.
- **Normal** (Borel): every string of length ℓ appears with the frequency you would expect from random digits, which is 1 in 16^ℓ in hex. This also covers the frequency of single digits, but is much stronger.

Normal implies disjunctive, but not the other way around: you can have every string appear while a favorite digit shows up half the time.

Each conjecture about "poor" digit statistics falls to some step on the way up: a third digit occurs infinitely often, then every digit, then every word of length ℓ, then disjunctive, then normal. Nobody knows even the first step for π.

### Why hex, and does the base matter?

Hex is not what makes the problem hard. The audio can give that impression, but it is the other way round. Hex was picked because π has a special formula there (BBP) that computes the n-th hex digit directly, so it is the base where we know the most about π's digits, and where we hoped for the most help. The refutation did not use it.

The approximation argument does not care about the base, so the original conjecture is false in base 10 as well, and in every base from 8 up (so that 6 and 7 are digits). That is also proved in Lean: [`not_sixSeven_decimal`](SixSeven/Decimal.lean). The squares goalpost should behave the same way, but the two bases are logically independent statements, so a proof for one has to be checked for the other.

### Road ahead and other paths

The ladder is our best guess at stepping stones toward normality of π, not the only possible one. The first goalpost fell to something that nobody thought was within reach, so we expect other paths nobody has thought of. If you see a ridiculous-sounding conjecture whose refutation would still teach us something about π's digits, propose it. We prefer a wrong conjecture to silence.

We hope to post more updates, and we don't want the project to sit on the squares for long. If it stalls, the plan is to work on the easier rungs before it, or add new ones.
