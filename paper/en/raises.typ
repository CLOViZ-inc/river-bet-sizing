#import "defs.typ": *
#import "nums.typ": raiseMenu, raiseEx, raiseMin

= Allowing a raise <raises>

We now let OOP raise. After a bet $s$ OOP folds, calls, or raises to a total amount $r$ from a set $R_s subset (s,infinity)$ for which $R_s union {s}$ is compact, so that each player who stays has put $r$ into the pot. Then IP folds or calls; IP cannot raise again. Deals are independent without ties in this whole section. $V(S)$ is what IP can guarantee with the menu $S$, and $V([0,B])$ the supremum over finite menus. If the sets $R_s$ are finite, $V(S)$ is the equilibrium value, by the minimax theorem. Fix $s$ and let $x$ be the hands with which IP bets it. For each $r$ IP chooses the part $c_r <= x$ that calls the raise. An OOP hand that beats the mass $a$ of $x$ and the mass $a_r$ of $c_r$ leaves IP the infimum of
$ |x|, quad (1+s)|x|-(1+2s)a, quad -s|x|+(1+s+r)|c_r|-(1+2r)a_r quad (r in R_s), $ <raisepay>
for a fold, a call and a raise. Write $G(s,x)$ for the best total over the choice of $(c_r)$. It is again concave and positively homogeneous in $x$, hence superadditive, so bets of different size can be treated one at a time.

== Balanced play

In _balanced play_ at $s$ the weakest fraction $alpha(s)$ of $x$ are bluffs, the others value hands, and the strongest $g_r |x|$ hands call a raise to $r$, with $g_r=(1+s)/(1+s+r)$. Then a raise with a hand that beats no caller is worth the same as a fold. Measured per unit of value hands the callers are
$ kappa_r (s)=(1+2s)/(1+s+r). $

#lemma[
  For every $x$, every bet $b$ and every choice of callers there is a part $f$ of $x$, its weakest hands, such that checking $f$ and betting $x-f$ with balanced play is at least as good for IP against every OOP hand.
] <balanced>
#proof[
  For given $|c_r|$ the strongest hands are the best callers against every OOP hand, since they make $a_r$ smallest. Let $phi=sup_r (|x|-|c_r|\/g_r)^+$, let $f$ be the weakest hands of mass $phi$, and $X=|x|-phi$. Then $g_r X<=|c_r|$ for all $r$. If $phi>0$, then $X=inf_r |c_r|\/g_r$, and as the raise to $r$ leaves at most $-b|x|+(1+b)|c_r|\/g_r$, IP had at most $-b|x|+(1+b)X=|x|-(1+b)phi$. Consider an OOP hand that beats the weakest hands of mass $a$.

  If $a<=phi$, it beats no bet, so IP now gets $X$ from the bets and $phi-a$ from the checks, together $|x|-a$. Before, IP had at most $|x|$ if $phi=0$ (and then $a=0$), and at most $|x|-(1+b)phi$ otherwise.

  If $a>phi$, IP now gets the smallest of three terms. The first is $X$, which is at least what IP had by the same remark. The second is $(1+b)X-(1+2b)(a-phi)=(1+b)|x|-(1+2b)a+b phi$, at least the old value of a call. The third is $X-(1+2r)(a-|x|+g_r X)$ for some $r$ for which the bracket is positive. The old value of this raise, as a function of $|c_r|>=g_r X$, has slope $(1+b+r)-(1+2r)<0$, so it was at most its value at $|c_r|=g_r X$, which is the third term minus $b phi$.
]

In balanced play with one unit of value hands and $tau(s)=s\/(1+s)$ units of bluffs, an OOP hand that beats all bluffs and all but a share $y$ of the value hands leaves IP $1+tau(s)-E_s (y)$, where by @raisepay
$ E_s (y)=max_(r in {s} union R_s) (1+2r)(kappa_r (s)-y), quad 0<=y<=1. $ <take>
The call is the case $r=s$, with $kappa_s (s)=1$. A hand that beats only bluffs leaves IP $1+tau(s)$.

== The bound

#theorem[
  Let $R subset (0,B]$, closed in $(0,B]$, be the set of amounts to which OOP may raise: a bet $s$ can be raised to every $r in R$ with $r>s$. Suppose that $B in R$ and that $R$ contains, for each gap of $S$, either all amounts strictly inside it or none. Then
  $ V([0,B])-V(S)<=max_("gaps" (l,u)) sin^2 (omega(u)-omega(l)), quad sin^2 omega(s)=(B(1+2s))/((1+2B)(1+s)). $
  So the bound holds for every menu $S in.rev B$ if all raise amounts up to $B$ are allowed, and also if $R subset S$. It is less than the bound of @indep for the same menu, and tends to it as $B->infinity$ with $l$ and $u$ fixed.
] <raise>
#proof[
  By @balanced we may start from balanced play at some $b in (l,u)$, with one unit of value hands. Put
  $ W_l=((u-b)(1+B+l))/((u-l)(1+B+b)), quad W_u=((b-l)(1+B+u))/((u-l)(1+B+b)), $
  so that $W_l+W_u=1$ and $sum_s W_s\/(1+B+s)=1\/(1+B+b)$; sums over $s$ are over ${l,u}$. IP moves value hands of mass $W_s$ and bluffs of mass $W_s tau(s)$ to $s$, plays balanced there, and checks the other bluffs. Their mass is
  $ beta=tau(b)-sum_s W_s tau(s)=sum_s W_s/(1+s)-1/(1+b)=(B(b-l)(u-b))/((1+l)(1+u)(1+b)(1+B+b))>=0. $
  Which value hands go where is still open. An OOP hand that beats only bluffs costs IP at most $beta$. For a hand that beats all bluffs and is beaten by the share $y$ of the value hands, let $y_s$ be the mass at $s$ of the value hands that beat it. The loss is
  $ beta+sum_s W_s E_s (y_s\/W_s)-E_b (y). $ <raiseloss>
  If $l=0$, IP just checks there and OOP takes $1-y_0\/W_0$ per unit, not more than $E_0$, so @raiseloss is an upper bound.

  _Choice of the split._ $E_s$ is convex and decreasing. The smallest value of $sum_s W_s E_s (y_s\/W_s)$ under $sum_s y_s=y$ is found by using up both functions in order of steepness. So one choice of $y_l,y_u$, increasing in $y$, is best for all $y$ at once, and it defines a split of the value hands. We show that with this split the sum is at most $E_b (y)$, so that @raiseloss is at most $beta$.

  _Dual form._ For $lambda>=0$ let $h_s (lambda)=min_(0<=y<=1) (E_s (y)+lambda y)$, a concave function with $E_s (y)=max_(lambda>=0) (h_s (lambda)-lambda y)$. The minimum of the sum above is $max_(lambda>=0) (sum_s W_s h_s (lambda)-lambda y)$. So it is enough that $sum_s W_s h_s<=h_b$. Write $Lambda_r=1+2r$ and $H(c,d)=2c d\/(c+d)$ for the harmonic mean. The line of $r$ in @take has slope $-Lambda_r$ and value $Lambda_r kappa_r (s)=H(Lambda_r,Lambda_s)$ at $y=0$. As $H$ is concave in $Lambda_r$, all these lines appear in $E_s$. Hence $h_s (lambda)=lambda$ for $lambda<=Lambda_s$, $h_s (Lambda_r)=H(Lambda_r,Lambda_s)$ for $r in R$, $r>s$, between neighbouring points of this list $h_s$ is linear, and it is constant beyond $C=Lambda_B$.

  _The inequality._ For all $c$ and $d$
  $ 1/H(c,d)=1/H(C,d)+1/2 (1/c-1/C), $
  so for $c<=C$ the function $H(c,dot)$ is an increasing concave function of $H(C,dot)$. By the choice of the weights $sum_s W_s H(C,Lambda_s)=H(C,Lambda_b)$, because $kappa_B (s)=2-(1+2B)\/(1+B+s)$. Jensen's inequality gives
  $ sum_s W_s H(c,Lambda_s)<=H(c,Lambda_b), quad c<=C. $ <jensen>
  Let $c=Lambda_r$ with $r in R$, $r>=b$. Then $h_b (c)=H(c,Lambda_b)$. Moreover $h_s (c)<=H(c,Lambda_s)$, with equality if $r>=s$, and because $h_s (c)=c<=H(c,Lambda_s)$ if $r<s$. So $sum_s W_s h_s (c)<=h_b (c)$ by @jensen. The same holds beyond $C$. If two elements of $R$ from $u$ on are neighbours in $R$, all three functions are linear between the corresponding slopes, and the inequality holds there too. It remains to look at $lambda$ below the first slope $c_1$ that belongs to an element of $R$ not less than $u$. If $R$ contains the whole gap, it also contains $u$, because it is closed. Then $c_1=Lambda_u$, the slopes from $Lambda_b$ to $Lambda_u$ have been treated, and only $lambda<=Lambda_b$ is left, where $h_b (lambda)=lambda>=h_s (lambda)$. If $R$ contains nothing inside the gap, then on $[0,c_1]$ each of the three functions has at most one kink and is
  $ h_s (lambda)=min{lambda, (c_1+lambda)/(2c_1) H(c_1,Lambda_s)}. $
  The sum of minima is at most the minimum of the sums, and @jensen for $c=c_1$ finishes the proof of $sum_s W_s h_s<=h_b$.

  _The constant._ The loss is at most $beta$ per unit of value hands, that is, per unit of betting mass
  $ rho_B (b)=(1+b)/(1+2b) beta=B/(1+B+b) dot ((b-l)(u-b))/((1+l)(1+u)(1+2b)), $
  the quantity in the proof of @indep times $B\/(1+B+b)<1$. Since $cos^2 omega(s)=(1+B+s)\/((1+2B)(1+s))$, one finds $sin^2 omega(b)-sin^2 omega(l)=B(b-l)\/((1+2B)(1+l)(1+b))$, and with $t=sin^2 omega(b)$, $delta=omega(u)-omega(l)$
  $ rho_B (b)=((t-sin^2 omega(l))(sin^2 omega(u)-t))/(t(1-t))=sin^2 delta-(t cos delta-sin omega(l) sin omega(u))^2/(t(1-t)). $
  The last form is at most $sin^2 delta$, with equality for one $b$ in the gap. For $B->infinity$ we have $cos 2omega=-tau$, so $omega=pi\/4+theta\/2$.
]
The factor $B\/(1+B+b)$ is the share of the bets that fold to an all-in raise. The threat of a raise makes every single size worth less, and with it the size that is missing.

#proposition[
  Let $(l,u)$ be a gap of the menu $S$ in @raise with $(B+(1+4B)l)(1+B+u)<=(1+2B)^2 l(1+u)$. Then there is a game with two IP hands and two OOP hands in which $S$ loses at least the bound $sin^2 (omega(u)-omega(l))$ of this gap. So @raise is sharp for $S$ if a gap with the largest bound satisfies the condition. If $B>1$, all gaps with $l>=s^*=(1+B)\/(2B)$ satisfy it.
] <raisesharp>
#proof[
  Let $b$ be the maximiser of $rho_B$. IP holds a weak hand with probability $b\/(1+2b)$ and a strong one otherwise. OOP holds a hand between them, or with probability $t=((1+B+l)(1+B+u))\/((1+2B)^2 (1+l)(1+u))<1$ a trap that beats both. We bound $V(S)$ by letting OOP raise only all-in. Betting without the strong hand gains nothing over checking. Consider betting $s$ with $zeta$ units of the weak hand per unit of the strong hand. More calls of the raise with the strong hand than are needed to make the middle hand indifferent between the raise and its better alternative do not help, and as $t<=((1+B)\/(1+2B))^2<=(1+B+s)\/(1+2B)$, neither do fewer. With just enough calls the gain over checking is concave and piecewise linear in $zeta$, not positive at $zeta=0$, decreasing beyond $zeta=tau(s)$, and there equal to
  $ g(s)=tau(s)+t-t(1+2B)kappa_B (s). $
  In $z=1\/(1+B+s)$ the function $kappa_B$ is linear and $tau=1-z\/(1-B z)$ concave, so $g$ is concave in $z$. The value of $t$ makes $g(l)=g(u)$, so no size outside $(l,u)$ gains more than $max{0,g(l)}$, and $g(l)>=0$ is the condition of the statement. With $b$ added, IP plays balanced at $b$ and gains $g(b)$ whatever OOP does, because by @take and the monotonicity of $H$ the best raise of the trap is all-in and the other hand gains nothing by any raise. As $kappa_B$ is linear in $z$, $g(b)-g(l)=beta$. Finally $(1+B+u)\/(1+u)$ decreases in $u$, so the condition is hardest at $u=l$, where it reads $4B l^2-2l-(1+B)>=0$.
]
For small $l$ the bound is not sharp, because there checking and larger bets already do much of the work. If OOP may raise freely, small bets are even not needed at all.

#theorem[Small bets][
  Let $B$ be the stack: OOP may raise every smaller bet to $B$, and no raise exceeds $B$. Let $0<b<B$.
  + If $B<=1\/2$ or $b<=1\/(2B-1)$, a bet $b$ can be replaced by checking and betting $B$ without loss, in every game. In particular $V([0,B])=V({B})$ if the stack is at most the pot.
  + Let $B>1$ and $b<s^*=(1+B)\/(2B)$. If OOP may raise $b$ to $s^*$ and to every amount to which $s^*$ may be raised, the bet $b$ can be replaced by checking and betting $s^*$ and $B$ without loss, in every game.
  + If $B>1\/2$ and $1\/(2B-1)<b<B$, there is a game in which the menu ${B}$ gains nothing over checking and the size $b$ does.
] <smallbets>
#proof[
  Start from balanced play at $b$, with $C=1+2B$ and $D=1+2s^*=C\/B$. IP splits the value hands with weights $W_0$, $W_*$ and $W_B$ between checking, $s^*$ and $B$, with bluffs in the ratios $tau(s^*)$ and $tau(B)$ that use up all bluffs, so that $beta=0$. As before it is enough that
  $ F(lambda)=h_b (lambda)-W_0 min{lambda,1}-W_* h_(s^*)(lambda)-W_B min{lambda,C}>=0, $
  where the first minimum belongs to a true check. $F$ vanishes on $[0,1]$ and is constant beyond $C$.

  _(1)_ Take $W_*=0$ and $W_B=tau(b)\/tau(B)$. On $[1,C]$ the subtracted part is linear and $h_b$ concave, so $F(C)>=0$ is enough. As $h_b (C)=C kappa_B (b)$, multiplication by $(1+b)(1+B+b)$ turns $F(C)$ into $(B-b)(1-(2B-1)b)$. If $B<=1$, this is not negative for any $b<=B$.

  _(2)_ By (1) let $b>1\/(2B-1)$. The weights with sum one, $beta=0$ and $F(C)=0$ are
  $ W_0=((B-b)(1+B-2B b))/((B-1)(1+b)(1+B+b)), quad W_B=((1+B)(1+B-2B b)^2)/((B-1)^2 (1+2B)(1+b)(1+B+b)), $
  $ W_*=((B-b)(1+B)(1+3B)((2B-1)b-1))/((B-1)^2 (1+2B)(1+b)(1+B+b)), $
  all positive for $1\/(2B-1)<b<s^*$. On $[1,D]$ the subtracted part is linear, so $F(D)>=0$ is enough there, and
  $ F(D)=((1+B-2B b)((1+B)^3-(4B^2+B-1)b(1+b)))/(B(B-1)(1+b)(1+B+b)(1+3B+2B b))>=0, $
  because the second factor decreases in $b$ and equals $(1+B)(B-1)^2 (1+2B)^2\/(4B^2)$ at $b=s^*$. On $[D,C]$ the function $h_(s^*)$ interpolates $H(dot,D)$ linearly between $D$ and the slopes of the amounts to which $s^*$ may be raised. There $h_b$ equals $H(dot,Lambda_b)$ by assumption, and in between it is concave. So it is enough that $hat(F)(c)=H(c,Lambda_b)-W_0-W_* H(c,D)-W_B c>=0$ on $[D,C]$. Now $(c+Lambda_b)(c+D)hat(F)(c)=(C-c)q(c)$ with a quadratic $q$ whose leading coefficient is $W_B>0$ and whose value at $0$ is negative. So $q$ has one positive zero, and $q(D)>=0$ implies $q>=0$ on $[D,C]$.

  _(3)_ Take the game in the proof of @raisesharp, with this $b$ and $t=1\/(2(1+B))$, which also satisfies the condition on $t$ used there. Then $g(B)=tau(B)-2B t=0$, and with $W=tau(b)\/tau(B)$ we have $g(b)=t(1-W+W C-C kappa_B (b))>0$ by the computation in (1).
]
For $B=2$ the threshold in (1) is a third of the pot and $s^*$ is 75% of it. For deep stacks $s^*$ tends to half the pot. The condition in (2) holds if the raise amounts are the same for all bets, as in @raise, and include $s^*$. It also holds for $b<=s^*\/2$ under the usual rule that a raise must at least double the bet unless it is all-in. The raise to $s^*$ matters: if all-in is the only raise, there is for $B=8$ a game in which the menu ${s^*,B}$ loses 0.97% of the pot without the size 0.35.

Together the results settle the menus that contain $s^*$.

#corollary[
  Let $B>1$ and let OOP be allowed to raise to every amount up to $B$. For a menu $S in.rev s^*,B$ the worst-case loss is exactly the largest $sin^2 (omega(u)-omega(l))$ over the gaps above $s^*$. Among the menus with $k>=2$ sizes that contain $s^*$ and $B$ it is smallest if the sizes from $s^*$ to $B$ have equal steps in $omega$, and then equals
  $ sin^2 ((arctan sqrt(B)-arctan sqrt(2B\/(1+B)))/(k-1)). $
] <raisemenus>
#proof[
  Each bet outside $S$ is replaced separately, those below $s^*$ by @smallbets and the others as in the proof of @raise, and by superadditivity the losses add up to at most the largest one per unit of betting mass. The gaps above $s^*$ have $l>=s^*$, so @raisesharp gives sharpness. The formula for $omega$ is $tan^2 omega(s)=B(1+2s)\/(1+B+s)$.
]
#raiseMenu Solvers do use small bets on real rivers. This alone does not contradict @smallbets, since a bet that is not needed may still be used at equal value. Where a solver gains from small bets, the reason must lie in what this model leaves out: ties, card removal, limits on the raises of OOP, a second raise by IP, or a player who bets first and may face a bet after checking.

== When the available raises change with the bet

In @raise the raise amounts are the same for all bets. In solvers they are usually given as fractions of the pot. This is harmless as long as the stack plays no role.

#proposition[Raises as fractions of the pot][
  Let $B$ be the largest bet that IP may make, now smaller than the stack. Let $X$ be a finite set of positive numbers and let OOP raise a bet $s$ to $s+x(1+2s)$, $x in X$, that is, by the fraction $x$ of the pot after the call. If the stack is at least $B+x(1+2B)$ for all $x in X$, the bound of @indep holds.
] <fraction>
#proof[
  Here $1+s+r=(1+2s)(1+x)$ and $1+2r=(1+2s)(1+2x)$, so $E_s (y)=(1+2s)e(y)$, where $e$ does not depend on $s$. Use @balanced and the linear weights $W_l=(u-b)\/(u-l)$, $W_u=(b-l)\/(u-l)$, and split the value hands in proportion. Then $sum_s W_s E_s (y)=E_b (y)$, and the loss is $beta=tau(b)-sum_s W_s tau(s)$ as in @indep. If $l=0$, a true check gives OOP only $1-y<=e(y)$.
]

Both results need the raises to be the same, or to scale, on the whole gap. Otherwise the loss can be much larger. #raiseEx In both examples the loss of the game appears to be proportional to the gap, not to its square; we have not proved this.

The usual rule of play, that a raise must at least double the bet unless it is all-in, lies in between. #raiseMin So the practical reading is: a menu needs, besides well-spaced sizes, those at which the possible raises change abruptly, such as the size from which on a raise is all-in, and the raise amounts themselves if OOP has only a few.

== The raiser's menu

OOP's raise sizes are themselves a menu.

#corollary[
  Fix IP's menu. For each bet $s$ let OOP raise by fractions $x in X_s$ of the pot after the call, where $X_s$ contains the largest raise that is allowed at $s$. Compared with all raises up to the largest one, IP can guarantee at most the following amount more:
  $ max_s (1+s) max_("gaps" (l,u) "of" X_s union {0}) sin^2 (theta(u)-theta(l))/2. $
] <raisemenu>
#proof[
  After the bet $s$ the pot is $1+2s$ once OOP calls. OOP's calls are the checks and the raises the bets of the game of @indep in this pot, with IP to call or fold. Take a strategy that is optimal up to an arbitrarily small error and uses finitely many raises, and move the raises as in the proof of @indep, but fold the superfluous bluffs instead of calling with them. The terms that depend on the hand of IP cancel as before. OOP's bluffs and value hands paid IP $s$ and claimed the pot $1+2s$, so what is lost is $1+s$ times the mass of the superfluous bluffs against every IP hand.
]
So the equal-angle rule also applies to raises, with sizes measured in the pot after the call. The factor $1+s$ cannot be improved for a given range with which IP bets $s$: if IP has to bet, the ranges of @indep, with a trap of probability $(1+s)\/(2(1+2s)(1+l)(1+u))$, attain it. Whether IP would choose such a range is another matter.

