# Checking the examples

Run `python3 examples/check.py` from the repository root with Python 3.9 or newer. No external packages are required. The script checks the subtraction in Table 2, evaluates the formulas in Corollaries 4 and 6, and computes the following article example. The exact values in Table 2 are [proved in Lean](../lean/BetSizing/Examples.lean#L216).

## Why 45%? A worked example from the article

On 2♠ 4♥ 7♦ 9♣ K♠, IP has A♠A♥ with probability $p$ and 6♥5♥ otherwise. Independently, OOP has K♦K♥ with probability $q=200/841$ and Q♦Q♣ otherwise. The pot is one and the stack is two. There are no raises.

For each unit of AA betting $s$, the IP bettor can add $s/(1+s)$ units of bluffs before QQ prefers to call. While QQ folds, each extra bluff gains $1-q(1+s)>0$ for $0<s\le 2$. Once QQ calls, the next bluff loses $s$. A set always calls. Compared with checking, the gain per unit of AA at that threshold is

$$g(s)=(1-q)\frac{s}{1+s}-qs\left(1+\frac{s}{1+s}\right)=\frac{s}{1+s}-\frac{400}{841}s.$$

There are enough bluffs for every allocation of AA when $p\le 1/2$. Consequently one can put all AA at the size with largest gain. The derivative vanishes at $s=9/20$, and the gain is strictly concave. Of 33% and 75%, the former is better.

| AA probability | Exact loss in pots | Loss as a percentage of the pot |
| --- | ---: | ---: |
| 50% | 288/111853 | 0.257481% |
| 10% | 288/559265 | 0.051496% |

The value-maximising size stays fixed while the loss scales with $p$. This example accompanies [Figure 6 of the article](https://pokerqz.com/ja/blog/solver-accuracy-bet-sizes-3). It is separate from the formal results in the paper.
