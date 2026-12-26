#import "defs.typ": *
#import "nums.typ": *
#show: d => paper(
  title: "Which Bet Sizes Can a Poker Solver Drop?\nSharp Discretization Bounds and a Certificate\nfor One‑Bet Rivers",
  authors: [Masaki Kitsugi \ #text(size: 9pt)[Draft, 23 December 2026. Not peer reviewed.]],
  abstract: [
    Solvers for no-limit poker replace the continuum of legal bets by a short menu. We study how much this costs when both players re-optimise for the menu, in the one-bet river game: one player checks or bets any amount up to $B$ pots, the other calls or folds. For a gap $(l,u)$ between neighbouring sizes we give the worst-case loss exactly in three settings. With an arbitrary compatibility relation between hands, which includes card removal, it is $(u-l)\/(sqrt(2+2u)+sqrt(1+2l))^2$ pots, first order in the gap. For independent deals without ties it is $sin^2((theta(u)-theta(l))\/2)$ with $sin theta(s)=s\/(1+s)$, second order in the gap; the worst-case optimal menu is therefore equally spaced in the angle $theta$. With ties the worst case has a closed form in which larger sizes of the menu also matter; geometric pot growth is much better than equal spacing and close to the best menu, but not optimal even for long menus. If the caller may also raise once, to any amount up to the stack, the loss for independent deals without ties stays second order and becomes smaller, and bets below $(1+B)\/(2B)$ pots are not needed at all; where the set of possible raises changes inside a gap, we show examples with a much larger loss. For a fixed one-bet game with card removal the loss is second order again once finitely many _critical sizes_ are kept, generalised eigenvalues of the pencil formed by the showdown and compatibility matrices. We also give a closed-form certificate that bounds the value of all omitted sizes from the strategies at hand, and an algorithm that adds sizes where the certificate says they are missing. On #nEval synthetic full-range rivers it encloses the value of the continuous game in an interval of about 0.005% of the pot in a median of #refSec seconds. The equal-angle menu with three sizes loses #eaThree% of the pot on average, against #geoThree% for geometric and #eqThree% for equal spacing. All theorems are formally proved in Lean 4.
  ],
  d)

= Introduction

A no-limit player may bet any amount. A solver works with a few sizes. If a size is left out, both players adapt: the bettor shifts hands to other sizes and the caller changes frequencies. The question of this paper is what remains lost _after_ this adaptation, that is, the difference between the equilibrium value with all sizes and with the menu. This differs from the loss of a fixed strategy, and from the exploitability of a strategy whose owner must respond to sizes it has not studied.

We answer the question for the smallest game in which it is interesting: the river, one bet, no raise, and in part for the same game with one raise. The contributions are as follows.
+ *Worst-case bounds* (@bounds). For each of three classes of games we bound the worst-case loss of a menu by a maximum over its gaps. All three bounds are best possible for every menu. Leaving independent deals is what turns the loss from second into first order. Without ties the optimal menu is equally spaced in the angle $theta(s)=arcsin s/(1+s)$. With ties geometric pot growth is provably better than equal spacing, and we give the optimal menu for up to three sizes and in the limit of many.
+ *A raise* (@raises). If OOP may raise and IP then calls or folds, the worst-case loss for independent deals without ties is bounded by $sin^2 (omega(u)-omega(l))$, with a new angle $omega$ that depends on the stack. This holds for every menu if all raise amounts are allowed. For $B>1$ bets below $s^*=(1+B)\/(2B)$ are then superfluous, and for menus that contain $s^*$ the bound is exact, which gives the best menus of this kind. For $B<=1$ all-in is the only size that matters. If the set of possible raises changes inside a gap, the loss can be far larger.
+ *Critical sizes* (@critical). For a fixed game there is a finite set of sizes, independent of the range weights, such that menus containing it lose only $O(Delta^2)$. The set is empty for independent deals. We separate three notions that are easily confused: critical, sufficient to keep, and costly to drop.
+ *A certificate and an algorithm* (@algorithm). Pseudo-harmonic interpolation of the caller's strategy yields a closed-form upper bound on the value of the game with all sizes. It separates errors that more sizes can fix from errors that more iterations can fix.
+ *Formal proofs* (@lean). Every lemma, theorem, proposition and corollary of the paper is proved in Lean 4 with Mathlib, from the definition of the game to the final statement.
+ *Experiments* (@exp) on random small games, where we tried to refute the claims, and on #nEval full-range rivers not used for design.

The starting point was an internal research note with the 13-deal example of @thirteen, a bound of $Delta^2\/2$ for independent deals without ties, and a proof sketch of @restore for games without ties. We checked these independently, repaired and extended them; @audit lists the outcome claim by claim.

#include "theory.typ"

= Experiments <exp>

All code is written for this paper. Small games use a hand evaluator, exact rational linear programs, and best-response rescoring that share no code with the original note. Large games use predictive CFR#super[+] @farina2021 with alternating updates and quadratic averaging. All values below are in per cent of the pot.

== The 13-deal river

#figure(
  table(columns: 7, align: (left, center, center, center, center, center, center), stroke: none, inset: (x: 7pt, y: 3.2pt),
    table.hline(stroke: .7pt),
    [IP \\ OOP], [weight], [8♣T♣], [2♣T♣], [A♣7♥], [9♠9♥], [5♣6♣], table.hline(stroke: .4pt),
    [A♣K♣], [1], [win], [win], [–], [win], [lose],
    [2♣9♠], [1/2], [lose], [–], [win], [–], [lose],
    [8♣9♥], [1/2], [–], [lose], [win], [–], [lose],
    [T♣J♦], [1/2], [–], [–], [lose], [lose], [lose],
    table.hline(stroke: .4pt), [OOP weight], [], [1], [1], [1], [1], [1/5], table.hline(stroke: .7pt)),
  caption: [The river 3♣4♣7♣9♦K♠ with 13 possible deals, from the point of view of IP. A dash marks pairs that share a card. $B=2$.]) <thirteen>

Both exact values, $11\/13$ for all sizes and $313\/390$ for ${25%,50%,200%}$, were reproduced with matching primal and dual solutions in rational arithmetic, and the upper bound for all real sizes was verified symbolically. When 100% is replaced by $1 plus.minus h$ in a menu that otherwise holds the multiples of 25%, the exact loss divided by $h$ is $0.02848$, $0.02600$, $0.02569$ at $h=2^(-4),2^(-7),2^(-10)$, consistent with a limit of $1\/39=0.02564$.

== Attempts to refute the theorems

*Order of convergence.* We drew #nRandom random games with 3 to 5 hands per side from real cards with frequent card sharing, computed every critical size exactly, and compared menus with and without them. Only #nWithK of these games have a critical size at all, and none of the optimal strategies we computed used one. A second search kept only card structures that have critical sizes (200 structures) and chose among 40 random weightings, spread over three orders of magnitude, the one where omitting them hurt most. Over the 210 games with critical sizes, the _additional_ loss from omitting them, divided by the gap, was at most $1.8 dot 10^(-3)$ at gaps of $1\/32$ and $5.6 dot 10^(-4)$ at $1\/64$. For the nine most suspicious games we refined further, and it fell to at most $4 dot 10^(-6)$ at $1\/512$, so we saw no first-order loss. One of the nine had been flagged by our automatic test for first-order behaviour; its loss is the same with the critical size kept, so the omission is not the cause. With critical sizes kept, the loss at gaps of $1\/32$ and $1\/64$ stayed below $0.2 Delta^2$. First-order losses are real, as the 13-deal river shows, but we had to be handed that example; random search did not find one.

*Constants.* Hill climbing over range weights and strength orders (51 runs per class, over three gaps) never exceeded @general, @indep or @ties; #atkPar The extremal games of @indep attain the bound to $10^(-15)$ in an independent linear program, also with further sizes in the menu. Those of @ties attain it exactly in rational arithmetic for 60 random menus. The window games of @general approach $rho(b)$ as the number of hands grows. All numbered results of this paper are also proved in Lean 4 (@lean).

*Raises.* #raisePar

== Full ranges: how good are small menus?

*Rivers.* We generated random boards with three kinds of ranges: _uniform_ (all 1081 hands), _betting line_ (wide preflop ranges filtered by a turn bet and a turn call), and _noisy_ (tilted by hand strength with log-normal weights). $B$ is 1, 2 or 4. After removing hands with negligible weight, #mMin to 1081 hands remain for IP and #nMin to 1081 for OOP. Twelve rivers were used to choose the details of the algorithm; the results are for #nEval others. No production data were used.

*Reference.* For each river @certsize computes an interval for $V([0,B])$. Its median width is 0.0050% of the pot and its largest 0.0076%, with #refSizes sizes in the median. The target was 0.005%; ten runs reached the work limit first. These runs started from $S={B}$. Times quoted for them and in the comparison of menus below were taken with twelve rivers running in parallel, so they are pessimistic; @figtime was measured separately. So the loss of a menu is known up to about 0.01% of the pot; we report the unfavourable end.

#figure(tabMenus, caption: [Loss of menus with $k$ sizes, mean over #nEval rivers and 90th percentile in brackets, in % of the pot. The first three rules cost nothing and do not look at the ranges. They contain $B$ and coincide for $k=1$. The others need not contain $B$.]) <menus>

#figure(image("fig_menus.svg", width: 100%), caption: [Mean loss by number of sizes, 40 rivers per panel. Logarithmic vertical axis.]) <figmenus>

The equal-angle rule beats equal spacing on #winEq% of the rivers with three sizes, and geometric spacing on #winGeo%, while geometric spacing is strictly better on #loseGeo% (@menus, @figmenus). With six sizes geometric and equal-angle menus are equally good. These rivers have both card removal and ties, so @indep does not apply to them. Even so, its bound was never exceeded by an equal-angle menu in #nChecks tests; the largest loss was #ratioMax times the bound and the mean #ratioMean times.

Menus adapted to the river are better still: with three sizes @certsize followed by merging and coordinate search loses #cpThree% and takes #cpTime s; a plain coordinate search from the equal-angle menu loses #locThree% and takes #locTime s. This comparison is less clear than the means suggest: the certificate-based menu is better on #cpWin% of the rivers and slightly worse on #cpLose%. The paired difference has mean #dMean% in its favour (bootstrap 95% interval #dLo% to #dHi%) but median #dMed% against it, and ranges from #dWorst% against to #dBest% in favour; #dTop% of the total gain comes from 12 of the #nEval rivers. So it helps on a few rivers and not on the typical one. We have not tested whether bad local optima of the plain search are the reason. Neither search has to keep $B$, and the certificate-based one drops it on #noB rivers, a freedom that the first three rules do not have. Its largest loss with three sizes was #cpMaxThree% (river #cpMaxThreeName).

== Time

#timePar

#figure(image("fig_time.svg", width: 100%), caption: [Median over #nTime rivers against wall-clock time, search for sizes included, one single-threaded process. Left: loss of the best strategy so far, measured from the upper end of the reference interval; this overstates every method by the same amount, at most the width of that interval (median 0.005%). Right: width of the interval that the method itself can prove. Fixed menus are equal-angle.]) <figtime>

= Related work <related>

*Bounds for discretised actions.* Kroer and Sandholm @kroer2015 @kroer2018 gave the first bounds on solution quality for discretised action spaces in extensive-form games. They bound the $epsilon$ of an equilibrium of the discretised game when it is mapped back, for a general class of trees, by sums of payoff differences, which are linear in the gap. We treat one small game, but the difference of equilibrium values itself, with sharp constants, and the change from first to second order. Kroer @kroer2018 also remarks that his bounds point to uniform spacing whereas strong programs use sizes close to a geometric progression, and that the reason is unclear. For one bet, @menu and @geo give a reason.

*Semi-infinite programming.* A menu is a discretisation of a linear semi-infinite program. Still @still2001 proved that the error is $O(Delta)$ in general and $O(Delta^2)$ under smoothness and if the grid contains suitable points. Once the structure of the cones is known, @restore can be seen as an instance of this principle. What is specific here is the identification of a sufficient set of points as eigenvalues, their absence for independent deals, and a constant that is uniform in the range weights.

*Choosing sizes.* Hawkin et al. @hawkin2011 @hawkin2012 and Brown and Sandholm @brown2014 adapt sizes during a solve. Brown and Sandholm @brown2015 add actions to an abstraction while solving it, with a criterion based on regret, and compute exploitability in a continuous game by combining the pseudo-harmonic mapping @ganzfried2013 with payoffs that are functions of the bet. @cert is close in spirit. New are the closed form for games with arbitrary ranges and card removal, the use as a bound for the value of all omitted sizes, and the split of the error. Martin and Sandholm @martin2024 adjust finite supports in general continuous-action games without such bounds.

*Continuous poker.* One-bet games with hands from $[0,1]$ go back to von Neumann and Morgenstern @vnm1944; Newman @newman1959 solved the version with arbitrary bets, and Spears @spears2026 one with limits on the size. These models have independent deals. They do not address the loss from a finite menu.

We searched for earlier statements of the constants in @bounds and of the equal-angle rule and found none. This is not a proof of priority.

= Limitations

- *One bet and one raise.* Re-raises, bets on earlier streets, a bet by the player who acts first, rake and tournament payoffs are not covered. The results on raises need independent deals without ties. We have no analogue of @restore and no certificate for games with raises, no theorem for the rule that a raise must double the bet, and no exact worst case for menus without the size $s^*$.
- *Worst case and typical case.* The first-order lower bound of @general uses an abstract compatibility relation with long windows. We do not know the worst constant for relations that come from two-card hands.
- *Critical sizes at scale.* We computed them only for small games. For full ranges we rely on the certificate, which needs no critical sizes but whose rate we only observed.
- *Rounding.* Certificates for full ranges are evaluated in double precision without interval arithmetic. The rounding error is far below the reported widths, but it is not itself certified.
- *Synthetic ranges.* The rivers are not taken from actual play or from a full solve of earlier streets.
- *Timing.* Fixed menus and @certsize share the same solver code; no commercial or external solver was compared.

= Conclusion

For one bet, the worst-case cost of a short menu has a closed form in each of three settings. For independent deals without ties it is governed by the angle $arcsin s/(1+s)$, and three sizes equally spaced in this angle, chosen without looking at the ranges, cost a quarter of a per cent of the pot on average in our tests. Card removal can break the second-order behaviour, but in a given game only at finitely many sizes and, as far as we have seen, rarely. When certainty matters, a certificate computed from the solver's own strategies bounds what all missing sizes together can be worth, and shows in which gaps another size may help. A raise by the caller to any amount changes the angle but not the order of the loss, and it makes bets below $(1+B)\/(2B)$ pots superfluous in this model. The most valuable next step is a certificate for rivers with raises and card removal, which must interpolate raise strategies as well as calls.

#heading(numbering: none)[Statement on the use of AI]
The research note, the code, the proofs and this draft were produced with extensive use of generative AI. All numbered results are proved in Lean, also with generative AI (@lean); the numerical claims are checked by the scripts in @repro. A separate AI pass, given only the statements and proofs and writing its own code, was used as a referee; it found a missing hypothesis and an overstated remark, both corrected here. A second review by a different AI system proposed the exact form of @ties, with its proof and extremal games, in place of our earlier bound @Tbound, and pointed out several overstatements in the text. We checked that proof line by line and with separate code before adopting it; @optties was added afterwards. A further AI pass, again given only the statements and proofs, refereed both results with its own code; it could not refute them, and it corrected the example on rankings in @model and several imprecise steps. @raises was added last. It was refereed by one more AI pass under the same conditions, which found no error in the results but several missing hypotheses, corrected here. It also noticed that a rule on small bets which we had rejected holds if OOP may raise to $s^*$. We then proved part (2) of @smallbets, the extension of @raise to all raise amounts and @raisemenus. The same referee checked these proofs in a second round and confirmed them; it found one more missing hypothesis, now in the first line of @smallbets, and noticed that part (2) needs less than we had assumed. For the Lean version one more AI pass, which had no part in the proofs, compared the formal statements with the text. It found that the condition $B>1\/2$ was missing in part (3) of @smallbets and that @raisesharp claimed more than was proved; both are corrected here. The paper has not been refereed by a human expert.

#bibliography("refs.bib", style: "association-for-computing-machinery")

#counter(heading).update(0)
#set heading(numbering: "A.1")
= Audit of the original note <audit>
#tabAudit

= Reproduction <repro>
#tabRepro

= Formal proofs <lean>
The directory `lean/` contains a proof in Lean 4 with Mathlib of every numbered result. To rely on it one has to read two files: `Model.lean`, which defines the game, its value and the functions in the bounds, and `Statements.lean`, which states the results. The other files contain only proofs. Lean's kernel checks them, and the build fails if a result uses an axiom beyond the three on which Mathlib is built (`propext`, `Classical.choice`, `Quot.sound`).

#table(columns: (1.6fr, 1fr), align: left, stroke: none, inset: (x: 5pt, y: 3pt),
  table.hline(stroke: .7pt), [*Result*], [*Lean theorem*], table.hline(stroke: .4pt),
  [Value of a menu as a minimax value (@model), with one raise (@raises)], [`value_theorem`, `valueR_theorem`],
  [Example without a common ranking (@model)], [`rankingNeeded`],
  [@finite], [`borelStrategy`],
  [@general], [`general`],
  [@indep], [`independent`],
  [@menu], [`equalAngle`, `equalAngleUnique`],
  [@ties and its version for a single gap], [`ties`, `gapOnly`],
  [@geo], [`geometric`],
  [@optties], [`optimalShort`, `optimalLong`],
  [@balanced], [`balanced`],
  [@raise], [`raise`],
  [@raisesharp], [`raiseSharp`],
  [@smallbets], [`smallBets`],
  [@raisemenus], [`raiseMenus`],
  [@fraction], [`fractionsBound`],
  [@raisemenu], [`raiserMenu`],
  [@restore], [`restore`],
  [@nocrit], [`noCritical`],
  [@cert], [`certificate`],
  [13-deal river (@thirteen): the critical size, $11\/13$ and $313\/390$], [`thirteen`],
  table.hline(stroke: .7pt))

Some proofs differ from the ones given here.
- In @raise the split of the value hands is chosen as the least minimiser for each $y$, which is shown to be monotone, and its bound comes from the minimax theorem of Sion instead of the dual form.
- The proof of @restore uses no extreme rays. It decomposes a vector of the cone step by step into signed minors.

Not formalised are the numbers in the experiments, rounded numbers in the text, @certsize as a program, and remarks outside the numbered results. Among the latter are the cost of an uncovered top, the exact ties example with real cards, the rate $1\/39$ and the slack $1\/4490$ in the 13-deal river, the formula for the first-order loss at a critical size, the examples in which the possible raises change inside a gap, and the remark that the factor $1+s$ in @raisemenu cannot be improved.
