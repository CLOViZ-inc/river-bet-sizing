import BetSizing.Value
import BetSizing.ValueR
import BetSizing.Borel
import BetSizing.GeneralSharp
import BetSizing.Independent
import BetSizing.EqualAngleUnique
import BetSizing.TiesSharp
import BetSizing.GapOnly
import BetSizing.Geometric
import BetSizing.OptimalShort
import BetSizing.OptimalLong
import BetSizing.Balanced
import BetSizing.RaiseFinal
import BetSizing.Fractions
import BetSizing.RaiserMenu
import BetSizing.Restore
import BetSizing.NoCritical
import BetSizing.Certificate
import BetSizing.Ranking

/-!
# All results of the paper

`Statements.lean` says what is proved, `Model.lean` defines the words it uses. This file checks that every statement has
a proof, and that the proofs use no axioms but the three of Lean and Mathlib: `lake build` fails otherwise.
-/

namespace BetSizing

/-- The value of a menu is a minimax value (section 2). -/
example : Statements.Value := value_theorem

/-- The same with one raise (section 4). -/
example : Statements.ValueR := valueR_theorem

/-- Example without a common ranking (section 2). -/
example : Statements.RankingNeeded := rankingNeeded

/-- Lemma 1. -/
example : Statements.BorelStrategy := borelStrategy

/-- Theorem 2. -/
example : Statements.General := general

/-- Theorem 3. -/
example : Statements.Independent := independent

/-- Corollary 4. -/
example : Statements.EqualAngle := equalAngle

/-- Corollary 4, uniqueness. -/
example : Statements.EqualAngleUnique := equalAngleUnique

/-- Theorem 5. -/
example : Statements.Ties := ties

/-- Theorem 5 for a single gap. -/
example : Statements.GapOnly := gapOnly

/-- Corollary 6. -/
example : Statements.Geometric := geometric

/-- Corollary 7, up to three sizes. -/
example : Statements.OptimalShort := optimalShort

/-- Corollary 7, many sizes. -/
example : Statements.OptimalLong := optimalLong

/-- Lemma 8. -/
example : Statements.Balanced := balanced

/-- Theorem 9. -/
example : Statements.Raise := raise

/-- Proposition 10. -/
example : Statements.RaiseSharp := raiseSharp

/-- Theorem 11. -/
example : Statements.SmallBets := smallBets

/-- Corollary 12. -/
example : Statements.RaiseMenus := raiseMenus

/-- Proposition 13. -/
example : Statements.Fractions := fractionsBound

/-- Corollary 14. -/
example : Statements.RaiserMenu := raiserMenu

/-- Theorem 16. -/
example : Statements.Restore := restore

/-- Proposition 17. -/
example : Statements.NoCritical := noCritical

/-- Theorem 18. -/
example : Statements.Certificate := certificate

/-- The 13-deal river (section 5). -/
example : Statements.Thirteen := thirteen

end BetSizing

/-- info: 'BetSizing.value_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.value_theorem

/-- info: 'BetSizing.valueR_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.valueR_theorem

/-- info: 'BetSizing.rankingNeeded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.rankingNeeded

/-- info: 'BetSizing.borelStrategy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.borelStrategy

/-- info: 'BetSizing.general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.general

/-- info: 'BetSizing.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.independent

/-- info: 'BetSizing.equalAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.equalAngle

/-- info: 'BetSizing.equalAngleUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.equalAngleUnique

/-- info: 'BetSizing.ties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.ties

/-- info: 'BetSizing.gapOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.gapOnly

/-- info: 'BetSizing.geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.geometric

/-- info: 'BetSizing.optimalShort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.optimalShort

/-- info: 'BetSizing.optimalLong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.optimalLong

/-- info: 'BetSizing.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.balanced

/-- info: 'BetSizing.raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.raise

/-- info: 'BetSizing.raiseSharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.raiseSharp

/-- info: 'BetSizing.smallBets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.smallBets

/-- info: 'BetSizing.raiseMenus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.raiseMenus

/-- info: 'BetSizing.fractionsBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.fractionsBound

/-- info: 'BetSizing.raiserMenu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.raiserMenu

/-- info: 'BetSizing.restore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.restore

/-- info: 'BetSizing.noCritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.noCritical

/-- info: 'BetSizing.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.certificate

/-- info: 'BetSizing.thirteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BetSizing.thirteen
