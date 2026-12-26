# Lean 4 proof index

Start with the [game and definitions](BetSizing/Model.lean), then read [the statements](BetSizing/Statements.lean). [Main.lean](BetSizing/Main.lean) checks each proof against its statement and guards the expected axiom output. The following links point to the statement and the proof separately.

| Paper | Formal statement | Proof in Lean |
| --- | --- | --- |
| §2 · Value | [Value](BetSizing/Statements.lean#L22) | [value_theorem](BetSizing/Value.lean#L95) |
| §4 · Value with raises | [ValueR](BetSizing/Statements.lean#L31) | [valueR_theorem](BetSizing/ValueR.lean#L196) |
| §2 · Common ranking | [RankingNeeded](BetSizing/Statements.lean#L262) | [rankingNeeded](BetSizing/Ranking.lean#L90) |
| Lemma 1 | [BorelStrategy](BetSizing/Statements.lean#L43) | [borelStrategy](BetSizing/Borel.lean#L255) |
| Theorem 2 | [General](BetSizing/Statements.lean#L55) | [general](BetSizing/GeneralSharp.lean#L396) |
| Theorem 3 | [Independent](BetSizing/Statements.lean#L63) | [independent](BetSizing/Independent.lean#L528) |
| Corollary 4 | [EqualAngle](BetSizing/Statements.lean#L71) | [equalAngle](BetSizing/EqualAngle.lean#L222) |
| Corollary 4 | [EqualAngleUnique](BetSizing/Statements.lean#L81) | [equalAngleUnique](BetSizing/EqualAngleUnique.lean#L13) |
| Theorem 5 | [Ties](BetSizing/Statements.lean#L86) | [ties](BetSizing/TiesSharp.lean#L332) |
| Theorem 5 · Single gap | [GapOnly](BetSizing/Statements.lean#L93) | [gapOnly](BetSizing/GapOnly.lean#L101) |
| Corollary 6 | [Geometric](BetSizing/Statements.lean#L102) | [geometric](BetSizing/Geometric.lean#L265) |
| Corollary 7 · Short menus | [OptimalShort](BetSizing/Statements.lean#L117) | [optimalShort](BetSizing/OptimalShort.lean#L596) |
| Corollary 7 · Asymptotics | [OptimalLong](BetSizing/Statements.lean#L126) | [optimalLong](BetSizing/OptimalLong.lean#L879) |
| Lemma 8 | [Balanced](BetSizing/Statements.lean#L143) | [balanced](BetSizing/Balanced.lean#L137) |
| Theorem 9 | [Raise](BetSizing/Statements.lean#L157) | [raise](BetSizing/RaiseFinal.lean#L17) |
| Proposition 10 | [RaiseSharp](BetSizing/Statements.lean#L167) | [raiseSharp](BetSizing/RaiseSharp.lean#L395) |
| Theorem 11 | [SmallBets](BetSizing/Statements.lean#L176) | [smallBets](BetSizing/RaiseFinal.lean#L20) |
| Corollary 12 | [RaiseMenus](BetSizing/Statements.lean#L192) | [raiseMenus](BetSizing/RaiseFinal.lean#L23) |
| Proposition 13 | [Fractions](BetSizing/Statements.lean#L205) | [fractionsBound](BetSizing/Fractions.lean#L149) |
| Corollary 14 | [RaiserMenu](BetSizing/Statements.lean#L211) | [raiserMenu](BetSizing/RaiserMenu.lean#L714) |
| Theorem 16 | [Restore](BetSizing/Statements.lean#L222) | [restore](BetSizing/Restore.lean#L433) |
| Proposition 17 | [NoCritical](BetSizing/Statements.lean#L229) | [noCritical](BetSizing/NoCritical.lean#L169) |
| Theorem 18 | [Certificate](BetSizing/Statements.lean#L237) | [certificate](BetSizing/Certificate.lean#L142) |
| Table 2 · 13 deals | [Thirteen](BetSizing/Statements.lean#L274) | [thirteen](BetSizing/Examples.lean#L216) |

## Verification

Install elan and run the following commands from this directory. The toolchain is Lean 4.37.1, with Mathlib v4.37.1 and dependency revisions pinned in [lake-manifest.json](lake-manifest.json).

```sh
lake exe cache get
lake build
lake env lean Audit.lean > actual.txt
diff -u axioms.txt actual.txt
```

On the release build all 24 declarations reported only `propext`, `Classical.choice` and `Quot.sound`. The [audit file](Audit.lean) prints the dependencies after importing the built library. Compare with [the captured output](axioms.txt).

The abstract games and theorems are specified in Lean. Checking the interpretation of those definitions against the [paper](../paper/paper-en.pdf) is a separate task. Appendix C discusses differences between the arguments on paper and in Lean. In particular, the solver implementation, timings, rounded values and the article’s additional experiments are outside this formalisation.
