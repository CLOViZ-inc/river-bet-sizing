"""Recompute selected examples with Python 3.9+ and the standard library."""
from fractions import Fraction as F
from math import asin, sin


def angle(s):
    return asin(s / (1 + s))


def equal_angle(stack, count):
    for i in range(1, count + 1):
        u = sin(i * angle(stack) / count)
        yield u / (1 - u)


def bound(menu):
    # Theorem 3 only: independent deals, common ranking and no ties.
    return max(sin((angle(r) - angle(l)) / 2) ** 2
               for l, r in zip([0] + menu, menu))


def gain(s):
    # Article, Fig. 6. Change from checking per unit of AA mass.
    # OOP has a set with probability 200/841 and QQ otherwise.
    return s / (1 + s) - F(400, 841) * s


def main():
    # Section 7.1. Exact values proved in BetSizing.thirteen.
    assert F(11, 13) - F(313, 390) == F(17, 390)
    print(f"13 deals: {F(17, 390)} pots")
    # Corollary 4. The displayed percentages are rounded after evaluation.
    sizes = list(equal_angle(2, 3))
    print("Equal angle:", ", ".join(f"{s:.3%}" for s in sizes))
    print(f"Worst loss: {bound(sizes):.4%} of pot")
    assert abs(bound(sizes) - sin(angle(2) / 6)**2) < 1e-14
    # Geometric spacing, Corollary 6, with ties permitted.
    print(f"Geometric, ties allowed: {0.5 * (1 - 5**(-1/6))**2:.4%} of pot")
    # Supplement to the article, not a claim about typical rivers.
    best = F(45, 100)
    assert (1 + best)**2 * F(400, 841) == 1
    options = [F(0), F(33, 100), F(75, 100)]
    chosen = max(options, key=gain)
    assert chosen == F(33, 100)
    for weight in [F(1, 2), F(1, 10)]:
        loss = weight * (gain(best) - gain(chosen))
        print(f"AA {float(weight):.0%}, loss: {loss} = {float(loss):.6%} of pot")


if __name__ == "__main__":
    main()
