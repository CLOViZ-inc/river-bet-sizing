import BetSizing.RaiseMain
import BetSizing.SmallBetsStar
import BetSizing.RaiseSplit
import BetSizing.Bridge
import BetSizing.RaiseSharp
import BetSizing.RaiseMenus

/-! # Theorems 9 and 11 and Corollary 12

`raise_of` and `smallBets_of` with the two lemmas `Split.raiseSplit` and `Split.bridge`, and Corollary 12 from them and
Proposition 10.
-/

namespace BetSizing

/-- Theorem 9. -/
theorem raise : Statements.Raise := raise_of Split.raiseSplit Split.bridge

/-- Theorem 11. -/
theorem smallBets : Statements.SmallBets := smallBets_of Split.bridge

/-- Corollary 12. -/
theorem raiseMenus : Statements.RaiseMenus := raiseMenus_of raise raiseSharp smallBets

end BetSizing
