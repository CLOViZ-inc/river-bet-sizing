# Which Bet Sizes Can a Poker Solver Drop?

**Sharp Discretization Bounds and a Certificate for One-Bet Rivers**

Masaki Kitsugi · Preprint, 23 December 2026 · v1.0 · [日本語](README.ja.md)

[Paper (PDF)](paper/paper-en.pdf) · [Lean 4 proofs by theorem](lean/README.md) · [Worked examples](examples/README.md) · [日本語解説 PDF](paper/paper-ja.pdf)

Can one bet size be worth more than three? On the river **3♣ 4♣ 7♣ 9♦ K♠**, with the ranges in Table 2 and two pots left to bet, the following values are exact. Checking is always available. Both players re-optimise for each menu.

| Available bets | IP value, in pots | Loss, in pots |
| --- | ---: | ---: |
| Every amount up to 200% | 11/13 | 0 |
| 100% alone | 11/13 | 0 |
| 25%, 50%, 200% | 313/390 | 17/390 |

The last menu omits the one critical size in this game. Adding actions to a menu while keeping all its existing actions can never reduce the bettor’s value. [See the exact claim](lean/BetSizing/Statements.lean#L266-L277) and [its proof](lean/BetSizing/Examples.lean#L216).

## What the paper proves

The baseline model is a heads-up river after a check. IP can check or bet, and OOP can call or fold. There is no rake. Loss is measured against the value of allowing any real bet up to the stack.

* **How large can the loss be?** Theorems 2, 3 and 5 give sharp worst-case bounds for menus containing the largest size. With independent deals, a common ranking and no ties, the optimal worst-case menu spaces bets equally in the angle $\arcsin(s/(1+s))$. At a stack of two pots, three sizes come out to roughly 32%, 88% and 200% of the pot. The worst-case loss is about 1.47% before rounding the sizes.
* **What changes with blockers?** The worst case over general hand compatibility relations is first order in the size gap. For fixed compatibility and showdown matrices, retaining finitely many critical sizes recovers a quadratic bound (Theorem 16). The unrestricted worst case need not be attainable with ordinary two-card hands.
* **What if the caller may raise?** Section 4 studies one raise under independence and no ties. With all raises up to the stack allowed, checking and shoving suffice at a stack of one pot or less. The result does not cover standard minimum-raise rules in general.
* **How much could all the missing bets be worth?** Theorem 18 extends a call strategy between adjacent sizes. Its closed-form upper bound, together with a lower bound from IP play, brackets the continuous value in the one-bet model.

## What was measured

Section 7 compares menus on 120 synthetic rivers with card removal and ties. With three sizes, mean losses as a percentage of the initial pot were 0.67% for equal spacing, 0.28% for geometric pot growth and 0.24% for equal angle. These are numerical estimates for the study sample. The separate [POKER Q’z article (Japanese)](https://pokerqz.com/ja/blog/solver-accuracy-bet-sizes-3) uses the same sample for an additional experiment on removing the least-used size.

## Reading and checking this release

1. Read the [English preprint](paper/paper-en.pdf) for the hypotheses and complete proofs. The [Japanese companion](paper/paper-ja.pdf) explains the main results and derives the article’s 45% example.
2. Start with [the game definitions](lean/BetSizing/Model.lean) and [the formal statements](lean/BetSizing/Statements.lean). The [proof index](lean/README.md) links each statement to its proof and gives build and axiom checks.
3. Run `python3 examples/check.py` for selected calculations. The [Typst sources](paper/README.md) include the tables and plots needed for the PDFs. The research solver, full experimental pipeline listed in Appendix B and raw runs are outside this release.

All numbered lemmas, theorems, propositions and corollaries are formalised in Lean 4. This does not certify floating-point experiments, the implementation of Algorithm 1, or the article’s additional calculations. Appendix C lists further exclusions and proof differences. Generative AI was used extensively in research, writing, programming and proofs. The preprint has not been peer reviewed.

**Citation** · Masaki Kitsugi (2026). *Which Bet Sizes Can a Poker Solver Drop? Sharp Discretization Bounds and a Certificate for One-Bet Rivers.* [Version 1.0](https://github.com/CLOViZ-inc/river-bet-sizing/releases/tag/v1.0).
