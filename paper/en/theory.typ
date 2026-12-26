#import "defs.typ": *
#import "nums.typ": tabTies

= Model <model>

The river has been dealt and the out-of-position player (OOP) has checked. The in-position player (IP) checks or bets $s in (0,B]$, measured in pots; OOP calls or folds. There are no raises. IP holds hand $i in {1,…,m}$ with weight $p_i>0$, OOP holds $j in {1,…,n}$ with weight $q_j>0$, and the pair $(i,j)$ is dealt with probability $p_i q_j N_(i j)\/M$, where $N_(i j) >= 0$ and $M=sum p_i q_j N_(i j)>0$. For card removal $N_(i j) in {0,1}$. Let $E_(i j) in [0,N_(i j)]$ be OOP's share of the pot at showdown times $N_(i j)$: $0$ if IP wins, $N_(i j)$ if OOP wins, $N_(i j)\/2$ for a tie. Write $P=sum p_i$, $Q=sum q_j$.

We speak of _independent deals_ if $N equiv 1$ and $E$ comes from a common ranking: every hand of either player has a strength, the stronger hand wins, and equal strengths tie. Deals are _without ties_ if no IP hand has the strength of an OOP hand. The ranking is essential, even with $N equiv 1$. Let IP hold five hands and OOP six, all with equal weights; let OOP hand $j<=5$ beat just IP hand $j$ and the sixth beat every hand. For $B=1$ the menu ${100%}$ then loses at least $1\/9$ of the pot, the gain from adding the size $1\/3$, while the bounds of @indep and @ties would be $0.067$ and $0.089$.

If IP bets $s$ with hand weights $x in RR^m_(>=0)$, OOP hand $j$ faces mass $n_j (x)=sum_i N_(i j) x_i$ and holds equity $e_j (x)=sum_i E_(i j) x_i$. A fold gives IP $n_j$; a call gives $(1+s)n_j-(1+2s)e_j$. OOP picks the smaller, so the bet is worth
$ G(s,x)=sum_j q_j min{n_j, (1+s)n_j-(1+2s)e_j}. $ <G>
At $s=0$ this is $sum_j q_j (n_j-e_j)$, the showdown value, so *checking is the bet of size zero*. A menu is a finite $S subset (0,B]$; checking is always allowed. Its value is
$ V(S)=1/M max{ sum_(s in S union {0}) G(s,x^s) : x^s>=0, sum_s x^s=p }. $
By the minimax theorem this is the equilibrium value when both players re-optimise for $S$. The quantity of interest is the loss $V([0,B])-V(S)$.

Three facts are used throughout. (i) $G(s,dot)$ is concave and positively homogeneous, hence superadditive: $G(s,x+y)>=G(s,x)+G(s,y)$. Merging bets that arrive at the same size never costs IP anything. (ii) $G(s,dot)$ is Lipschitz in the $ell_1$ norm with constant $(1+s)Q max N$. (iii) A hand folds exactly when $e_j<= alpha(s) n_j$, with $alpha(s)=s\/(1+2s)$ the pot odds, and
$ G(s,x)=sum_j q_j (n_j-(1+2s)(e_j-alpha(s) n_j)^+). $ <Gplus>

#lemma[
  Let $V([0,B])$ be the supremum of $V(F)$ over finite $F subset (0,B]$. OOP has a Borel strategy $c_j (s) in [0,1]$ that holds IP to $V([0,B])$ against every mixture over $[0,B]$, continuous or not.
] <finite>
#proof[
  Let $g_i (s,c)$ be the payoff of hand $i$ betting $s$ against call probabilities $c$, and $Lambda(s)={lambda in [0,(1+B)Q max N]^m : exists c in [0,1]^n, g_i (s,c)<=lambda_i "for all" i}$, a compact set. By LP duality $M V(F)=min{p dot lambda : lambda in inter.big_(s in F union {0}) Lambda(s)}$. The compact sets $Lambda(s) inter {p dot lambda <= M V([0,B])}$ have the finite intersection property, so some $lambda^*$ lies in all of them. The set of $c$ that witness $lambda^* in Lambda(s)$ is a compact polytope whose data are continuous in $s$; its lexicographic minimum is a Borel selection.
]
So it is enough to treat finitely supported play, and no measurable decomposition of continuous mixtures is needed.

= Sharp worst-case bounds <bounds>

Fix a menu $S in.rev B$. A _gap_ is a pair $l<u$ of consecutive elements of $S union {0}$. All bounds have one form: take the weights $x$ that IP bets at some $b in (l,u)$, move them to $l$ and $u$, and bound the change of $G$ hand by hand. By superadditivity the moves for different $b$ can be made at the same time.

== Any card removal, any ties

#theorem[
  For every game of @model and every menu $S in.rev B$,
  $ V([0,B])-V(S) <= max_("gaps" (l,u)) R(l,u), quad R(l,u)=(u-l)/(sqrt(2+2u)+sqrt(1+2l))^2 <= (3-2sqrt(2))(u-l). $
  For every menu the bound is best possible: the supremum of the loss over all games equals the right-hand side. Games without ties suffice, either with $N_(i j) in {0,1}$ and a common ranking of the hands or with $N equiv 1$ and no common ranking.
] <general>
#proof[
  Let $D=(u-l)(1+2b)+(b-l)$ and $mu=(u-b)(1+2b)\/D in [0,1]$, so $1-mu=2(b-l)(1+b)\/D$. For one OOP hand with $n_j=1$, $e_j=e$ put $h_s (e)=1-(1+2s)(e-alpha(s))^+$ and
  $ phi(e)=h_b (e)-mu h_l (e)-(1-mu)h_u (e). $
  As $alpha(l)<alpha(b)<alpha(u)$, $phi$ vanishes on $[0,alpha(l)]$, is linear and increasing on $[alpha(l),alpha(b)]$, and is convex on $[alpha(b),1]$, because its only concave kink is at $alpha(b)$. So its maximum is $phi(alpha(b))$ or $phi(1)$, and both equal
  $ rho(b)=((b-l)(u-b))/((u-l)(1+2b)+(b-l)). $
  Summing over $j$, $G(b,x)-mu G(l,x)-(1-mu)G(u,x)<= rho(b) sum_j q_j n_j (x)$. Hence moving _all_ of $x$ to the better of $l$ and $u$ loses at most $rho(b) sum_j q_j n_j (x)$, and the total mass bet is at most $M$. With $A=sqrt(1+2l)$, $C=sqrt(2+2u)$,
  $ R(l,u)-rho(b)=(A C(A+C)-2(A+C)b-2A-C)^2/(4(A+C)^2 D)>=0, $
  with equality for one $b$ in the gap.

  _Sharpness._ Take $b in (l,u)$ rational and integers $w>ell>=1$ with $ell\/(w+ell)=alpha(b)$. IP holds $i=0,…,H-1$ uniformly. OOP holds $j=-w,…,H+ell-1$ with weight $(1-a)\/(w+ell)$ each and one more hand, the trap, with weight $a=(b-l)\/D$. IP hand $i$ can meet $j$ only if $i-w<j<=i+ell$; it wins if $j<=i$ and loses if $j>i$. The trap meets and beats every hand. If IP bets everything at $b$, every $j$ outside the two ends is exactly indifferent, and the ends contribute $O(1\/H)$, so $V([0,B])>=(1-a)-a b-O(1\/H)$. Let OOP always call with the trap and with every other hand call sizes $s<=l$ and fold to sizes $s>=u$. By translation invariance all IP hands then have the same payoff, which is increasing in $s$ on $[0,l]$ and decreasing on $[u,infinity)$, so
  $ V(S)<=max{(1-a)(1+l-(1+2l)alpha(b))-a l, (1-a)-a u}=(1-a)-a b-rho(b). $
  Let $H->infinity$ and let $b$ tend to the maximiser of $rho$. Strength increases with $i$ and $j$ here, so these games have a common ranking. For $N equiv 1$ close the windows to a cycle: $i$ and $j$ run through the integers modulo $w+ell$, all pairs can meet, and OOP wins with $j$ against $i$ if $i+j mod (w+ell) <ell$. Then there are no ends, and the same two estimates hold without the term $O(1\/H)$.
]

The bound is linear in the gap and cannot be improved in this class: a general compatibility relation can make the loss first order for any menu. The losses we observe with real decks are much smaller (@exp).

== Independent deals

#theorem[
  Let deals be independent without ties and put $theta(s)=arcsin s/(1+s)$. For every menu $S in.rev B$,
  $ V([0,B])-V(S) <= max_("gaps" (l,u)) sin^2 (theta(u)-theta(l))/2, quad sin^2 (theta(u)-theta(l))/2=(sqrt(1+2u)-sqrt(1+2l))^2/(4(1+l)(1+u)). $
  For every menu the bound is attained by a game with two hands on each side.
] <indep>
#proof[
  Order IP's hands by strength. Let $w$ be the weakest fraction $alpha(b)$ of the mass $|x|$ bet at $b$ (splitting one hand if necessary) and $v$ the rest, so $|v|=(1+b)/(1+2b)|x|$ and $|w|=tau(b)|v|$, where $tau(s)=s\/(1+s)$. Move the value hands linearly in the size, $xi v$ to $l$ and $(1-xi)v$ to $u$ with $xi=(u-b)\/(u-l)$; let a scaled copy of $w$ go along with each so that the ratio of bluffs to value is $tau(l)$ and $tau(u)$; check the rest of $w$. This is feasible because $tau$ is concave.

  An OOP hand either beats a fraction $a$ of $w$ and nothing in $v$, or all of $w$ and a fraction $z$ of $v$. By @Gplus the gain of betting $s$ over checking, per unit of value mass bet at ratio $tau(s)$, is $a tau(s)$ in the first case and $tau(s)-2s z$ in the second. The term $2s z$ is linear in $s$ and cancels. The loss is at most
  $ |v| (tau(b)-xi tau(l)-(1-xi)tau(u))=|v| ((b-l)(u-b))/((1+l)(1+b)(1+u))=|x| ((b-l)(u-b))/((1+l)(1+u)(1+2b)). $
  Finally $4(b-l)(u-b)\/(1+2b)<=(sqrt(1+2u)-sqrt(1+2l))^2$, because the difference times $1+2b$ is $(1+2b-sqrt((1+2l)(1+2u)))^2$. The angle form follows from $sin theta=tau$ and $cos theta=sqrt(1+2s)\/(1+s)$.

  _Sharpness._ Let $1+2b=sqrt((1+2l)(1+2u))$. IP holds a strong hand with probability $(1+b)/(1+2b)$ and a weak one otherwise. OOP holds a hand between them, or with probability $z=1\/(2(1+l)(1+u))$ a trap that beats both. A bet without the strong hand gains nothing over checking. Per unit of strong hand, betting $s$ gains at most $max{0,g(s)}$ with $g(s)=(1-z)tau(s)-z s(1+tau(s))$, reached with $tau(s)$ units of the weak hand. The function $g$ is concave in $tau$, $g(0)=0$ and $g(l)=g(u)$, so $g(l)>=0$ and no size outside $(l,u)$ gains more than $g(l)$, while $b$ gains $g(b)$. The difference $(1+b)/(1+2b)(g(b)-g(l))$ equals the bound.
]

#corollary[Equal-angle menu][
  Let $A=arcsin B/(1+B)$. Among menus of $k$ sizes that contain $B$, the worst-case loss over independent deals without ties is minimised by
  $ s_i=(sin(i A\/k))/(1-sin(i A\/k)), quad i=1,…,k, $
  and equals $sin^2 (A\/2k)$. No other menu of $k$ sizes reaches this value. For every stack depth it is below $sin^2 (45 degree\/k)<=(pi\/4k)^2$.
] <menu>
#proof[
  The $k$ gaps have total angle $A$, so one of them has angle at least $A\/k$, and more than that unless all are equal. @indep is sharp for that gap.
]
For $B=1$ the best three sizes are 21%, 52% and 100% of the pot, with a guaranteed loss of at most 0.76% of the pot; for $B=2$ they are 32%, 88% and 200%, with 1.47%. The condition $B in S$ matters slightly: the uncovered top $(l,B]$ of a menu costs up to $(B-l)/((1+2B)(1+l))$, so a largest size a little below the stack would balance the two terms better.

== Independent deals with ties

With ties the loss in a gap also depends on the larger sizes of the menu. For $0<=l<=u$ and $s>0$ put
$ H_s (l,u)=(1+4(1+s)(l+u-l u\/s))/(2(1+2s)), quad H_S (l,u)=max{l+u, max_(s in S, s>=u) H_s (l,u)}. $ <Hdef>
Since $H_u (l,u)=u+1/2$, always $H_S (l,u)>=max{l+u,u+1/2}$.

#theorem[
  Let deals be independent and hands ranked with ties. For every menu $S in.rev B$,
  $ V([0,B])-V(S) <= max_("gaps" (l,u)) (sqrt(1+2u)-sqrt(1+2l))^2/(4 H_S (l,u)). $
  For every menu the bound is attained by a game with two IP hands and at most three OOP hands.
] <ties>
#proof[
  Write $tau=tau(s)=s\/(1+s)$. Then
  $ H_s (l,u)=(s(l+u)-l u+tau\/4)/(s-tau\/2)=s+1/2-((s-l)(s-u))/(s-tau\/2). $ <Hforms>

  _Reduction to pairs of hands._ Sort OOP's hands by strength, so $e_1<=e_2<=dots$ for every $x$. For given $x$ at $b$ the hands $1,…,j_0$ fold and the others call, so $G(b,dot)$ is linear on the cone ${x'>=0 : e_(j_0)(x')<=alpha(b)|x'|<=e_(j_0+1)(x')}$. If both constraints are tight at an extreme ray, IP has no mass at or between the two positions, so the constraints coincide on the support. So extreme rays have at most two hands in the support. By superadditivity it is enough to bound the loss on each ray per unit of its mass. On a single hand, checking is at least as good as betting. On a strong and a weak hand, a tight constraint says that the weak share is $alpha(b)$, or that half of it is, since a hand that ties the strong one has equity at least $1\/2>alpha(b)$. The ratio of weak to strong is therefore $tau(b)$ or $2b$.

  _Ratio $tau(b)$._ The proof of @indep applies, with $(a,z)$ also in ${(1\/2,0),(1,1\/2)}$, and gives the bound with $(1+l)(1+u)$ in place of $H_S (l,u)$. This is smaller, because $H_s (l,u)<=1+l+u$ for $s>=u$: the difference times $s-tau\/2$ is $tau(1/4+s-(l+u)/2)+l u>=0$.

  _Ratio $2b$._ Take one unit of the strong hand. An OOP hand that loses to both hands gains or loses nothing, so we may condition on the other four types: it ties the weak hand; it lies between; it ties the strong hand; it beats both. Let $q_1,…,q_4$ be their probabilities, $a=q_1+q_2-q_4<=1$ and $d=2(1-q_1)$. The gain of betting $s$ over checking is concave and piecewise linear in the ratio of weak to strong, with kinks at $tau(s)$ and $2s$ only, not positive at ratio $0$, and not increasing beyond $2s$. At the two kinks it is
  $ (a-1)s+(1/2+d/4)tau(s) quad "and" quad a s-d s^2. $ <gains>
  So the best use of the pair on the menu is a linear program with one unit of the strong hand, $2b$ units of the weak hand and two columns for each $s in S$. Let $lambda,mu>=0$ be optimal dual prices of the strong and the weak hand, so that its value is $lambda+2b mu$, and put $a'=a-2mu<=1$. Dual feasibility gives, for all $s in S$,
  $ lambda>=a's-d s^2, quad lambda>=(a'-1)s+(1/2+d/4)tau(s)+mu(2s-tau(s))>=(a'-1)s+(1/2+d/4)tau(s). $ <dual>
  The loss on the pair is $f(b)$ with $f(s)=a's-d s^2-lambda$. Suppose $f(b)>0$. As $f(0)<=0$, $f(l)<=0$ and $f(u)<=0$, we have $d>0$ and $f$ has roots $x,y$ with $l<=x<b<y<=u$. So $a'=d(x+y)$, $lambda=d x y$ and $f(b)=d(b-x)(y-b)$. Now $a'<=1$ reads $d(x+y)<=1$, and the second part of @dual reads $d H_s (x,y)<=1$. Hence
  $ f(b)<=min{((b-x)(y-b))/(x+y), min_(s in S, s>=u) ((b-x)(y-b))/(H_s (x,y))}. $
  Each quotient grows if $x$ decreases or $y$ increases. For the first this is immediate. For the others let $n(x,y)=s(x+y)-x y+tau\/4$ be the numerator of $H_s$. It is non-decreasing in $x$, since $y<=s$, and $(y-b)\/n(x,y)$ has a derivative in $y$ of the sign of $s x+b(s-x)+tau\/4>0$. So $f(b)<=(b-l)(u-b)\/H_S (l,u)$. Divide by the mass $1+2b$ of the pair and maximise over $b$ as in the proof of @indep.

  _Sharpness._ Take a gap where the maximum is attained and $1+2b=sqrt((1+2l)(1+2u))$, and write $H=H_S (l,u)$, $d=1\/H$, $a=d(l+u)$, $lambda=d l u$. IP holds strong and weak in ratio $1:2b$, and the four types have probabilities
  $ q_1=1-d/2, quad q_2=(a+d-1)/2, quad q_3=0, quad q_4=(1-a)/2. $
  They sum to one and are not negative, because $max{l+u,u+1/2}<=H<=1+l+u$. Moreover $a=q_1+q_2-q_4$ and $d=2(1-q_1)$. The prices $(lambda,0)$ are dual feasible: $a s-d s^2-lambda=-d(s-l)(s-u)<=0$ outside the gap, and the second part of @dual is $H_s (l,u)<=H$, true by definition for $s>=u$ and for $s<=l$ by the last form in @Hforms, which gives $H_s (l,u)<=s+1/2<=H$. So the menu gains at most $lambda$ per unit of the strong hand, while betting both hands at $b$ gains $lambda+d(b-l)(u-b)$.
]
The games that attain the bound exist in a real deck. On 3♣4♣7♣9♦K♠ let IP hold Q♦Q♥ and 5♦5♠, and OOP 5♣5♥, J♦J♥ and A♦A♥. No two of these hands of different players share a card, and they have the required ranking; only the weights depend on the menu.

A bound that needs only the gap follows from $H_S (l,u)>=max{l+u,u+1/2}$:
$ V([0,B])-V(S) <= max_("gaps" (l,u)) T(l,u), quad T(l,u)=(sqrt(1+2u)-sqrt(1+2l))^2/(2(2u+max(1,2l)))<=(u-l)^2/2. $ <Tbound>
It is exact for the first gap $(0,s_1)$ of every menu, as $H_s (0,u)<=u+1/2$ for $s>=u$. This is enough to compare spacings. For $l<=1\/2$, $T(l,u)=1/2 (1-sqrt((1+2l)\/(1+2u)))^2$ depends only on the ratio of $1+2l$ to $1+2u$, and $T$ is smaller than this expression for $l>1\/2$.

#corollary[Geometric against equal spacing][
  Over independent deals, ties allowed, the worst-case loss of the menu with _geometric pot growth_, $1+2s_i=(1+2B)^(i\/k)$, is exactly $1/2 (1-(1+2B)^(-1\/(2k)))^2$. The worst-case loss of equal spacing, $s_i=i B\/k$, is at least $1/2 (1-(1+2B\/k)^(-1\/2))^2$, which is larger for every $k>=2$. As $k->infinity$ the ratio of these two expressions tends to $(2B\/ln(1+2B))^2$.
] <geo>
#proof[
  For the geometric menu all gaps have the same value of the expression above, which bounds $T$ and equals it for the first gap, where @Tbound is exact. For equal spacing use the first gap. By Bernoulli's inequality $(1+2B)^(1\/k)<1+2B\/k$ for $k>=2$.
]
For $B=2$ and three sizes the worst case is 2.77% of the pot for geometric and 5.96% for equal spacing. Geometric spacing is good but not optimal, and the ratio of its loss to the best one does not tend to one for long menus.

#corollary[Optimal menus with ties][
  Consider independent deals with ties and menus of $k$ sizes that contain $B$. For $k<=3$ there is exactly one menu with the smallest worst-case loss, the one for which all gaps have equal loss in @ties. For $k->infinity$ the smallest worst-case loss is $(c(B)^2+o(1))\/k^2$, where
  $ c(B)=integral_0^B (dif v)/(2 sqrt((1+2v) H^* (v))), quad H^* (v)=max{2v, max_(v<=s<=B) H_s (v,v)}. $
  The menu with $integral_0^(s_i)=i c(B)\/k$ for this integrand attains the limit. For geometric pot growth the corresponding constant is $ln^2 (1+2B)\/8>c(B)^2$.
] <optties>
#proof[
  _Three sizes_ $x<y<B$. The loss of $(0,x)$ is $T(0,x)$, increasing in $x$. That of $(y,B)$ depends on $y$ only and is decreasing. That of $(x,y)$ is decreasing in $x$ and increasing in $y$, by the monotone quotients in the proof of @ties; for $s=y$ the quotient is $(b-x)(y-b)\/(y+1/2)$, which has the same monotonicity. All this is strict: for fixed $b$ inside the gap $b-x$ is strictly decreasing in $x$ and the derivatives in $y$ are positive, and the quotients share the maximiser $1+2b=sqrt((1+2x)(1+2y))$, which lies inside the gap. Follow the curve on which the first two are equal to $e$. As $e$ grows from $0$, $x$ increases and $y$ decreases until they meet, and the loss of $(x,y)$ falls from a positive value to $0$, so all three are equal exactly once. A menu that is at least as good has a smaller or equal $x$ and a larger or equal $y$, hence a larger loss on $(x,y)$ unless it is the same menu. For two sizes only the first and the last gap occur, and one size leaves no choice.

  _Many sizes._ By @Hdef, $H_s (l,u)$ extends to a continuous function on the compact set $0<=l<=u<=s<=B$, with $l u\/s:=0$ at $s=0$, so it is uniformly continuous there. As $H_S<=1+2B$, a loss that tends to zero forces the largest gap to tend to zero. Then $H_S (l,u)=H^* (v)+o(1)$ uniformly for $l<=v<=u$, and the square root of the loss of the gap is $(1+o(1)) integral_l^u dif v\/(2 sqrt((1+2v)H^* (v)))$. The $k$ roots sum to $(1+o(1))c(B)$, so one of them is at least $(1+o(1))c(B)\/k$, with equality for the menu in the statement. For geometric growth use @geo. The inequality holds because $H^* (v)>v+1/2$ for $0<v<B$: at $s=v$ the function $s|->H_s (v,v)$ has the value $v+1/2$ and the derivative $1$, by @Hforms.
]
#figure(tabTies, caption: [Independent deals with ties, $B=2$: worst-case loss in % of the pot, from @ties. The optimal menus for $k>=4$ were found numerically; in all of them the gaps have equal loss.]) <tieopt>

For three sizes and $B=2$ the optimum is ${34.1%,91.6%,200%}$ with 2.62% (@tieopt); rounding to ${34%,92%,200%}$ gives 2.66%. For $B=1$ it is ${22%,54%,100%}$ with 1.39%. Kroer @kroer2018 notes that his general bounds point to uniform spacing although strong programs use sizes close to a geometric progression. For one bet, @menu, @geo and @optties show that uniform spacing is provably the worse choice in the worst case, and that geometric spacing is close to the best one, about 23% above it for long menus with $B=2$.

#include "raises.typ"

= Which sizes must stay <critical>

From here on there are no raises again. @general is linear in the gap, @indep and @ties are quadratic. For a fixed game the transition is governed by finitely many sizes. Let $D(b)=(1+2b)E^top-b N^top$, the $n times m$ matrix of fold minus call.

#definition[
  $b in (0,B)$ is _critical_ if some square submatrix of $D$ whose determinant is not identically zero is singular at $b$. The critical set is $cal(K)$.
]
Equivalently, $alpha(b)$ is a generalised eigenvalue of a regular square sub-pencil of $(E^top,N^top)$. $cal(K)$ is finite and depends only on who beats whom and which pairs can be dealt, not on the range weights.

#theorem[
  There is a constant $C$ depending only on $(E,N,B)$ such that for every choice of range weights and every menu $S supset.eq cal(K) union {B}$ with largest gap $Delta$,
  $ V([0,B])-V(S)<= C (P Q)/M Delta^2. $
] <restore>
#proof[
  Let $U$ be a component of $(0,B) without cal(K)$. For a set $I$ of IP hands and a set $J$ of $|I|-1$ OOP hands let $c_(J I)(b) in RR^I$ be the vector of signed maximal minors of $D_(J I)(b)$, which spans the kernel whenever $D_(J I)(b)$ has full rank. Discard the pairs with $c_(J I) equiv 0$ and divide the others by the greatest common divisor of their entries. The resulting polynomial vectors $hat(c)_(J I)$ vanish at no real $b$. On $U$ their entries, and the products $D_j hat(c)_(J I)$ for every row $j$, are minors of $D$ up to sign and up to the common divisor. So each is identically zero or has constant sign on $U$.

  _Rays._ Fix $b in U$ and one of the cones on which the signs of $D(b)x$ are constant and $G(b,dot)$ is linear. An extreme ray with support $I$ has $|I|-1$ independent tight rows $J$, so it is spanned by $hat(c)_(J I)(b)$. By constancy of signs, the finite set $cal(R)$ of pairs whose vector is non-negative up to a global sign, and the cone each belongs to, are the same for all $b in U$. Put $v_r=hat(c)_r\/|hat(c)_r|_1$ for $r in cal(R)$. The denominator does not vanish on the closure $overline(U)$, so $v_r$ and $g_r (b)=G(b,v_r (b))$ extend smoothly to $overline(U)$.

  _Interpolation._ Since $cal(K) subset S$, every gap $(l,u)$ lies in one $overline(U)$. For $b$ in the gap write $x=sum_r a_r v_r (b)$ with $a_r>=0$ in one cone; then $sum_r a_r=|x|_1$. Send $a_r (u-b)/(u-l) v_r (l)$ to $l$ and $a_r (b-l)/(u-l) v_r (u)$ to $u$. By the error formula for linear interpolation, $G$ decreases by at most $|x|_1 max_r norm(g''_r)_infinity Delta^2\/8$, and the use of each hand changes by at most $|x|_1 max_r norm(v''_r)_infinity Delta^2\/8$. Summed over all bets, $|x|_1$ is at most $P$.

  _Repair._ Remove from the bets whatever a hand uses beyond $p_i$ and check whatever is left over. At most $m P max_r norm(v''_r)_infinity Delta^2\/8$ is removed, and by (ii) this costs at most $(1+B)Q max N$ times as much. Also $norm(g''_r)_infinity<=Q C'$ with $C'$ depending on $(E,N,B)$ only. Divide by $M$.
]

#proposition[
  For independent deals, with or without ties, $cal(K)=emptyset$.
] <nocrit>
#proof[
  A singular square submatrix at $b$ gives $x!=0$ on $k$ IP hands with $e_j (x)=alpha sigma$ for $k$ different OOP hands, where $sigma=sum x_i$ and $alpha=alpha(b) in (0,1\/2)$. We may assume the $k$ IP hands have distinct strength and the $k$ rows are distinct, as otherwise the determinant is identically zero. Let $F_0=0,F_1,…,F_k=sigma$ be the partial sums of $x$ in order of strength and $f_t=F_t-alpha sigma$. A row says $f_t=0$ for some $0<=t<=k$, or $f_(t-1)+f_t=0$ for a tie. If $sigma=0$, the equations do not involve $alpha$ and the determinant is identically zero. If $sigma=1$, then $f_0=-alpha$ and $f_k=1-alpha$. View the ties as edges of the path $0,1,…,k$ and let there be $r$ of them, leaving $k+1-r$ components. The components of $0$ and $k$ contain no $t$ with $f_t=0$. They are different, since otherwise $1-alpha=plus.minus alpha$. So the $k-r>=1$ rows $f_t=0$ lie in the other $k-1-r$ components. If there is no other component this is a contradiction; otherwise two of the rows lie in one component. These two rows and the ties between them are linearly dependent for every $alpha$, so the determinant is identically zero.
]

*Critical sizes can cost first order.* The 13-deal river of @thirteen has $cal(K)={1}$. Its value over $[0,2]$ is $11\/13$, already attained by the single size 100%. The menu ${25%,50%,200%}$ has value $313\/390$ and loses $17\/390$, or 4.36% of the pot. If 100% is replaced by $1 plus.minus h$ in the menu of all multiples of 25%, the loss divided by $h$ tends to about $1\/39$ (@exp).

*Critical does not mean costly.* For a finite menu $S in.rev B$ and $b in.not S$, let $kappa$ be the right derivative at $h=0$ of the loss $V(S union {b})-V(S union {b-h,b+h})$ caused by replacing $b$ with two neighbours. By Mills' theorem @mills1956 on perturbed matrix games, $-kappa$ is a max–min of the derivative of the payoff over the optimal strategies of the game in which $b$ is listed twice, which is a linear program. If $V(S union {b})=V([0,B])$, then $kappa>=0$, and $kappa>0$ implies $b in cal(K)$: otherwise the interpolation in the proof of @restore, used at $b$ only, bounds the loss by $O(h^2)$. The converse fails, as @exp shows.

= A certificate and an algorithm <algorithm>

Enumerating minors is hopeless for a thousand hands, and by the last remark mostly pointless. Instead one can bound, for the strategies at hand, what every omitted size is worth.

Let $0=s_0<s_1<dots<s_r=B$ and let $c^k in [0,1]^n$ be any call probabilities for $s_k$, with $c^0=1$. Between $l=s_(k-1)$ and $u=s_k$ extend them by the _pseudo-harmonic_ rule of Ganzfried and Sandholm @ganzfried2013,
$ c(b)=f c^(k-1)+(1-f)c^k, quad f=((u-b)(1+l))/((u-l)(1+b)). $ <ph>
The rule was introduced to translate a bet that is missing from an abstraction. Here it is useful for another reason: it makes $(1+b)c(b)$ affine in $b$.

#theorem[
  Let $g_i (s_k)$ be the payoff of hand $i$ betting $s_k$ against $c^k$, let $lambda_i=max_k g_i (s_k)$, let $W_(i j)=N_(i j)-E_(i j)$ and $omega_i=sum_j q_j W_(i j)(c^(k-1)_j-c^k_j)$. Against @ph the payoff of betting $b in [l,u]$ is
  $ g_i (b)=((u-b)g_i (l)+(b-l)g_i (u))/(u-l)+((b-l)(u-b))/((u-l)(1+b)) omega_i. $
  Hence $M V([0,B])<=sum_i p_i max_(b in [0,B]) max(lambda_i,g_i (b))$, and each maximum has a closed form.
] <cert>
#proof[
  A call contributes $1+b c$ when IP wins, $1-(1+b)c$ when it loses and $1-c\/2=1-1/2 ((1+b)c-b c)$ for a tie. The term $(1+b)c$ is affine in $b$, and $b c$ exceeds its chord by $((b-l)(u-b))/((u-l)(1+b))(c^(k-1)-c^k)$. Maximising chord plus correction is a quadratic equation in $1+b$. The inequality is weak duality.
]
With hands sorted by strength, all $g_i (s_k)$ and $omega_i$ are prefix sums corrected for the two cards IP holds @johanson2011, so the certificate costs $O((m+n)r)$, the order of one solver iteration.

The certificate splits the total error of a solve into two parts that call for different remedies. Let $L$ be the value of the current IP strategy against a best response, $U_S$ the value of the current OOP strategy against the best response within the menu, and $U$ the bound of @cert. Then
$ underbrace(U-L, "total")=underbrace(U-U_S, "missing sizes and slack")+underbrace(U_S-L, "missing iterations"). $
The first part also contains the slack of the interpolation, which can be positive when no size is missing. In the 13-deal river with $S={100%,200%}$, for example, nothing is missing, but with $c^0=1$ every choice of $c^1,c^2$ leaves $U$ at least $1\/4490>2.2 dot 10^(-4)$ above the value $11\/13$. Here the slack comes from the convention $c^0=1$ for the first gap. @cert and its proof hold for any $c^0 in [0,1]^n$ if $lambda_i$ also includes the payoff of checking. With $c^0$ free there is no slack in this example: in the order of @thirteen, $c^0=(23/40,23/40,1/2,7/10,1)$, $c^1=(1/4,1/4,1/4,1/4,1)$ and $c^2=(7/120,7/120,0,4/15,1)$ give $U=11\/13$. Both statements were checked in rational arithmetic. Adding the size 50% removes the slack too. We have no proof that the algorithm below always stops; in our runs it did, up to the work limit stated in @exp.

#algorithm[CertSize][
  Input: a river, $B$, a tolerance $epsilon$. Start with the equal-angle menu of four sizes.
  + Run a block of CFR iterations on $S$; compute $L$, $U_S$, $U$ for the average strategies.
  + Stop if the best $U$ minus the best $L$ so far is at most $epsilon$.
  + If $U-U_S>U_S-L$, insert a size into each of the up to four gaps that contribute most to $U-U_S$, at the weighted median of the maximisers of $g_i (b)$. Start OOP's new response from @ph and keep all other regrets.
  + Repeat.
] <certsize>
When it stops it returns an interval of width at most $epsilon$ that contains the value of the game with _every_ size in $[0,B]$ allowed. The two ends may come from different iterations; for each it returns the strategy and the menu that prove it. To obtain a small menu of $k$ sizes for later use, sizes are merged greedily: keep the mix of hands at a size, move it to a neighbouring size, and do the merge that costs least. The result competes with the equal-angle menu of @menu, and the better one can be improved by coordinate search.
