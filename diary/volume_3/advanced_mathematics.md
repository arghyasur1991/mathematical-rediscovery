# Volume 3: Advanced Mathematics (2007-2009)

⚠️ **IMPORTANT DISCLAIMER** ⚠️

This is the **most advanced** of the three research diaries, written during ages 16-18 (Class 11-12, post-RMO/INMO). It represents the integration of independent research with formal mathematical education.

**Context & Quality Notes:**
- Written **after** participating in Mathematical Olympiads (RMO 2008, INMO 2009)
- Uses **classical terminology** (Quadratic Reciprocity, Zeta function, Fermat's Last Theorem)
- Still includes **personal notation** from earlier independent work
- Most mathematically mature of the three volumes
- Transcribed by AI (Gemini 3.0 Pro) - may contain **transcription errors**

**What Makes This Volume Unique:**
- **Graduate-level topics** at age 17-18 (quadratic reciprocity, zeta function, abstract algebra)
- **Hybrid approach:** Classical names + original notation showing integration
- **Research ambition:** Attempts on Fermat's Last Theorem (unsolved until 1995!)
- **Original extensions:** Fuzzy logic applied to complex analysis

**Reading Recommendation:**
- Read [Volume 1](/diary/volume_1/math_research_diary.md) first (independent discoveries)
- Then [Volume 2](/diary/volume_2/raw_research_notebook.md) (computational thinking)
- This volume shows the culmination - classical mastery with original thinking
- Use the [Analysis Document](/analysis/MATHEMATICAL_ANALYSIS_VOLUME3.md) as guide

**For Researchers:** This documents how independent discovery integrates with formal mathematical education - the transition from prodigy to mathematician.

---

# Derivation of $q^{\frac{P-1}{2}} R_p$
Where $q$ is odd prime.

We know, (from prev. diary) that
$q^{qn} R_p = \frac{[\frac{a_1 P - 1}{q}]_p \dots [\frac{a_n P - n}{q}]_p \dots [\frac{a_{q-1} P - (q-1)}{q}]_p}{[n]_p}$ --- (i)

$t = \frac{8PS + (q-1)(3q-1)}{8q}$
$= (-1)^{PS + \frac{(q-1)(3q-1)}{8}} S + \frac{(q-1)(3q-1)}{8}$
$= (-1)^{(\because q \text{ is odd})}$

Since we've to find $q^{\frac{P-1}{2}} R_p$
we need to choose $n$ such that $qn$ is as close as to $\frac{P-1}{2}, n \in N$

1) If $^P R_q = r$ is odd, then $n = \frac{P-r}{2q} \in N$
and $qn = \frac{P-r}{2}$

2) If $^P R_q = r_1$ is even we've $n = \frac{P+q-r_1}{2q} = \frac{P+r}{2q} \in N$ ($q-r_1 = r$ odd)
$\implies qn = \frac{P+r}{2}$

Thus we've two cases as above and we need to simplify R.H.S of (i) in each case.

# Case I
When $n = \frac{P-r}{2q}$ where $r$ is odd.

Here $n = \frac{P-r}{2q}$

R.H.S $\frac{q^{-1}}{[\frac{P-r}{2q}]_p} \prod_{m=1}^{q-1} [\frac{a_m P - m}{q}]_p$
$= t_1 \prod [\frac{P(2a_m - 1) + r - 2m}{2q}]$ (say)

By Simplifying R.H.S we mean that all factorials should be transformed in $[\dots]_p$ to $(-1)^k$ form $q^{\frac{P-1}{2}} R_p = (-1)^k \cdot 1$

To do this, obviously we need to find complement factorials $T_m$ and $T_n$ so that $T_m + T_n = P-1$ or close to $P-1$ by a constant amount.
But for that to happen, $T_m + T_n = P(\frac{(2a_m - 1) + 2a_n - 1}{2q}) + \frac{2r - 2(m+n)}{2q}$

$= P(\frac{(a_m + a_n - 1) + r - m - n}{q})$
So that $T_m + T_n$ is as close to $P-1$, we need that $a_m + a_n - 1 = q$

---
(Right side of spread)

Now if $q = F(a_m P - m)$
$\implies q = F(a_n P - n)$
$\implies q = F((a_m + a_n) P - m - n)$
if $q = a_m + a_{n-1} \implies a_m + a_n = q+1$

$\therefore q = F(P - m - n)$
$= F(r - m - n)$ ($\because ^P R_q = r$)
$\because r, m, n < q$, there are only 2 possibilities either $m+n = r$
when $m < r$
or $m+n = r+q$, when $m > r$ ($\because n < r$)

Thus when $m < r$, we've the following complementary pairs:
| m | n | ($\because m+n=r$) |
| :--- | :--- | :--- |
| 1 | r-1 | |
| 2 | r-2 | |
| ... | ... | |
| $\frac{r-1}{2}$ | $\frac{r+1}{2}$ | ($\because r$ is odd) |

and $T_m + T_n$
$= \frac{P q + 0}{q} = P$ ($\because a_m + a_{n-1} = q, m+n=r$)

$\therefore [T_m T_n]_p = [T_m (P - T_m)]_p$
$= [T_m (P - 1 - T_m) (P-T_m)]_p$
$= (-1)^{T_m} (-1) (-T_m)$

# When $m, n > r$, we've the following pairs
| m | n | ($\because m+n = q+r$) |
| :--- | :--- | :--- |
| r+1 | q-1 | |
| r+2 | q-2 | |
| ... | ... | |
| $\frac{q+r-1}{2}$ | $\frac{q+r+1}{2}$ | |

Here $T_m + T_n = \frac{Pq - q}{q} = P - 1$ ($\because a_m + a_{n-1} = q, m+n = q+r$)
$\therefore [T_m T_n] = (-1)^{T_m - 1}$

When we assemble all the pairs we find $T_r$ and $T_{\frac{q+r}{2}}$ sitting isolated.

Now $q = F(\frac{a_{\frac{q+r}{2}} P - \frac{q+r}{2}}{q})$
$= F(\frac{2a P - r}{2})$ where $a = a_{\frac{q+r}{2}}$
$= F(\frac{(2a-1)P + P - r}{2})$
$= F(2a - 1)$ ($\because q - F(P-r)$)
$\because a < q$, obviously $q = 2a - 1$
or, $a = \frac{q+1}{2}$

$\therefore T_{\frac{q+r}{2}} = \frac{Pq + r - q - r}{2q}$
$= \frac{P-1}{2}$

Again, $a_r = 1 \therefore q = F(1 \cdot P - r)$
$\therefore T_r = \frac{P-r}{2q}$

---
(Right side of spread)

$\therefore$ R.H.S
$= t [\frac{P-r}{2}] [\frac{P-1}{2}] [\frac{P-r}{2q}] \dots (-T_1)(-T_2) \dots (-T_{\frac{r-1}{2}})$
where $k = \sum_{m=1}^{\frac{n-1}{2}} (T_m - 1) + \sum_{m=r+1}^{\frac{q+r-1}{2}} (T_{m-1}) \cdot (-1)^k$

Inside $[\dots]_p$ $T_m$ becomes $\frac{r-2m}{2q}$
$\therefore$ let $t(-1)^k = t_1$. Then $[R.H.S]_p$
$= t_1 (\frac{-r}{2q}) (\frac{r-2}{2q}) \dots$
$= (\frac{r-2}{2q}) (\frac{r-4}{2q}) \dots (\frac{1}{2q}) (-1)^{\frac{r-1}{2}} \cdot t_1$
$\frac{(\frac{P-1}{2}) (\frac{P-3}{2}) \dots (\frac{P-r+2}{2})}{(\frac{P-1}{2}) (\frac{P-3}{2}) \dots (\frac{P-r+2}{2})}$

$= \frac{1}{q^{\frac{r-1}{2}}} \frac{(\frac{P-1}{2}) (\frac{P-3}{2}) \dots (\frac{P-r+2}{2}) \cdot t_1}{(\frac{P-1}{2}) (\frac{P-3}{2}) \dots (\frac{P-r+2}{2})}$

$= \frac{t_1}{q^{\frac{r-1}{2}}}$
$\therefore [q^{\frac{P-r}{2}} + \frac{r-1}{2}]_p = t_1$
$\implies q^{\frac{P-1}{2}} R_p = t_1$

To simplify $t_1$ :-
$t_1 = t(-1)^k$

# Calculation of k
$k = \sum_{m=1}^{\frac{r-1}{2}} T_m + \sum_{m=r+1}^{\frac{q+r-1}{2}} T_m - n$
where $n = \frac{r-1}{2} + \frac{q-r}{2} - 1$
$= \frac{q-3}{2} - n$

$\implies k = \frac{q-3}{2} + \frac{P(2 \sum_{m=1}^{\frac{r-1}{2}} a_m + 2 \sum_{m=r+1}^{\frac{q+r-1}{2}} a_m) + r (\frac{q-3}{2})}{2q} - 2(\sum m)$
$= \frac{q-3}{2} + \frac{2 P K_1 - q \cdot 3 (\frac{P-r}{2}) - \sum m}{2q}$
$= K_1 + (\frac{q-3}{2}) (\frac{P-r}{2} - 1) - \sum m$

Where, $\sum m = \sum_{m=1}^{\frac{r-1}{2}} m + \sum_{m=r+1}^{\frac{q+r-1}{2}} m$
$= \frac{(r-1)(r+1)}{8} + \frac{(q+3r)(q-r-2)}{8}$

and $K_1 = \sum_{m=1}^{\frac{r-1}{2}} a_m + \sum_{m=r+1}^{\frac{q+r-1}{2}} a_m$

Now, $t = (-1)^{s + \frac{(q-1)(3q-1)}{8}}$

---
(Right side of spread)

$\therefore t_1 = t(-1)^k$
$= (-1)^{s + \frac{(q-1)(3q-1)}{8} + (\frac{q-3}{2})(\frac{P-r-2}{2}) - \Sigma m + K_1}$
$= (-1)^{s + K_1 + P}$


Simplifying more and removing confined even and odd quantities, we can find the following:-
$q^{\frac{P-1}{2}} R_p = (-1)^{S + K_1 - 1 + \frac{(q-1)(P-1)}{2} (\frac{P-1}{2})}$

# Case II
$2q = F(P+r)$, where $r$ is odd.

Here $T_m = \frac{a_m P - m}{q} - \frac{P+r}{2q}$
$= \frac{P(2a_m - 1) - r - 2m}{2q}$

Again finding complementary pairs, we can find
when $m < q-r$
$T_m + T_n = P-1$
and when $m > q-r$
$T_m + T_n = P-2$

For the 2nd case
$[T_m T_n] = [T_m (P-2-T_m)]$
$= [T_m (P-1-T_m - 1)]$
$= [T_m (P-1-T_m)] = \frac{(-1)^{T_m-1}}{T_n}$

Again, $qn = \frac{P+r}{2}$
And,
$T_{q-r} = \frac{P-1}{2}, T_{2q-r} = \frac{P+r}{2q} - 1$
$\therefore [R.H.S]_p = t [\frac{P+r}{2q}] [\frac{P-1}{2}] \dots (-1)^k$
$\frac{P+r}{2q} \prod T_m$

where $m$ varies from $q-r+1$ to $\frac{q-r+1}{2}$

---
(Right side of spread)

If we simplify aside $[\cdot]_p$ we can see that all the terms except $t \cdot (-1)^k \frac{q^{\frac{r+1}{2}}}{q^{\frac{r-1}{2}}}$ gets cancelled.
$L.H.S = q^{\frac{P+r}{2}} q^{\frac{P-1}{2}} R_p = t \cdot (-1)^k$

Again simplifying as in case I for R.H.S we shall again end up finding that
$q^{\frac{P-1}{2}} R_p = (-1)^{S + K_1 - 1 + (\frac{q-1}{2})(\frac{P-1}{2})}$

Here $S = \sum_{m=1}^{q-1} a_m$
and $K_1 = \sum_{m=1}^{\frac{q-r-1}{2}} a_m + \sum_{m=q-r+1}^{\frac{q+r-1}{2}} a_m$

Since in this case $^P R_q = q-r$ replacing $q-r$ with $r$ where $^P R_q = r$ we get
$K_1 = \sum_{m=1}^{\frac{r-1}{2}} a_m + \sum_{m=r+1}^{q} a_m$

We can prove that $(-1)^{K_1}$ is constant for a given $q$.

Proof: Case I: when $r$ is odd :-
$K_1 = \sum_{m=1}^{\frac{r-1}{2}} a_m + \sum_{m=r+1}^{\frac{q+r-1}{2}} a_m$

# 12 Tuesday
Now, $a_m + a_{r-m}$
$= q+1$
$(\because q = F(a_m P - m)$
$\implies q = F(a_{r-m} P - r + m)$
$\implies q = F(P(a_m + a_{r-m}) - r)$
$= F(a_m + a_{r-m} - 1)$ $(\because a_t < q)$
$\therefore a_m + a_{r-m} = q+1$)

Again when $m > r$
$a_m + a_{q+r-m} = q+1$ (Similar reason)

$\therefore$ If we denote $b_1, b_2, \dots b_{\frac{q-3}{2}}$ as the 'a's under consideration, then
then there's a complement $c_m$ for each $b_m$
such that $b_m + c_m = q+1$
Again $c_m \neq b_n$ for any $n$.
Thus, we can say that
$b_1 = 1$ or $q$ (Both odd)
$b_2 = 2$ or $q-1$ (Both even)

$b_{\frac{q-3}{2}} = \frac{q-3}{2}$ or $\frac{q+5}{2}$ * Both either odd or even

Thus $K_1 = \sum_{m=1}^{\frac{q-3}{2}} b_m$ is constant
$(-1)$ $(-1)$ constant for a given $q$.

---
(Right side of spread)

It is equal to $(-1)^{1 + 2 + \dots + \frac{q-3}{2}}$
$= (-1)^{\frac{q-3}{2} (\frac{q-1}{8}) (q+1) - 1}$
$= (-1)$

It can be similarly proved Case II where $r$ is even.
Thus, we have for both cases the following formula -
If $q$ is odd prime,
$q^{\frac{P-1}{2}} R_p = (-1)^{\frac{(q-1)(P-1)}{4} + \frac{(q-1)(q+1)}{8} + S}$
where $S = \sum_{m=1}^{q-1} a_m$, $a_m < q$
where $q = F(a_m P - m)$

or, $q^{\frac{P-1}{2}} R_p = (-1)^{\frac{(q-1)(2P+q-1)}{8} + S}$ --- (1)

This formula is true also when $q$ is odd but composite.
If $P_1$ and $P_2$ are two prime nos. such that $P_1 R_q = P_2 R_q$, then we have $S_1 = S_2 = S$.

$\therefore$ If $q^{\frac{P_1-1}{2}} R_{P_1} = r_1$ and $q^{\frac{P_2-1}{2}} R_{P_2} = r_2$ then
$\frac{r_1}{r_2} = (-1)^{\frac{(q-1)}{8} (2P_1 + q - 1 - 2P_2 - (q-1))}$
$= (-1)^{\frac{(q-1)(P_1 - P_2)}{4}}$
If $r_2$ is known, $r_1$ can be found out.

# To find S:-

We have, $S = a_1 + a_2 + \dots + a_{\frac{q-1}{2}}$
If we find $S$ for $a_1$ being even,
we can find $S$ for $a_{q-1}$
Since $S_{q-a_1} = q(\frac{q-1}{2}) - S_{a_1}$

As a power of $(-1)$, however, R.H.S can be written as $\frac{q-1}{2} - S_{a_1}$

Now let $a_1$ is even.
We can see that $a_r = ^r R_q a_1 \dots r < q$ (correction: $a_r = \text{rem}(r a_1, q)$)
Let $q_r = r a_1 \Theta_q$ (modulo q)
$\therefore$ if $r < q$, $q_r < a_1$
Let $f_0, f_1, \dots, f_{a_1-1}$ be the frequency distribution of $q_r$, where $1 \le r \le \frac{q-1}{2}$ and $0 \le q_r \le a_1 - 1$
i.e. $q_r = 0$ occurs $f_0$ times
$= 1$ occurs $f_1$ times
...
$= a_1 - 1$ occurs $f_{a_1-1}$ times

---
(Right Column)

consecutively by $a_1$ (even), hence when $q_r=1$, $a_r$ is odd. Similarly when $q_r=3$, $a_r$ is odd and so on.
$\therefore$ When $q_r$ is odd, $a_r$ is odd and when $q_r$ is even, $a_r$ is even.
$\therefore$ as a power of $(-1)$, $q_r$ equals $a_r$.
Hence, $(-1)^S = (-1)^{q_1 + q_2 + \dots + q_{\frac{q-1}{2}}} = (-1)^{S_1}$

Now, $q_{\frac{q-1}{2}} = \frac{a_1(q-1)}{2} \Theta_q$
$= (\frac{a_1}{2}q - \frac{a_1}{2}) \Theta_q$
$= \frac{a_1}{2} - 1$ $(\because q(\frac{a_1}{2}-1) < \frac{a_1(q-1)}{2} < q(\frac{a_1}{2}))$

and $q_{\frac{q+1}{2}} = \frac{a_1(q+1)}{2} \Theta_q$
$= \frac{a_1}{2}$

$\therefore q_r = \frac{a_1}{2}-1$ ends at $\frac{q-1}{2}$ when $a_1$ is even.

$\therefore S_1 = q_1 + \dots + q_{\frac{q-1}{2}} = 0f_0 + 1f_1 + \dots + (\frac{a_1}{2}-1)f_{\frac{a_1}{2}-1}$
($\because q_r = m$ occurs $f_m$ times)

---
(Bottom Note)

Now, $f_n = k_n + k_{n+1}$ where
$k_n = 0$, if $^{qn} R_{a_1} \le ^{q(n-1)} R_{a_1}$
and, $k_n = 1$, if $^{qn} R_{a_1} > ^{q(n-1)} R_{a_1}$

# 16 Saturday
$\Rightarrow S_1 = 0 \cdot 1 (k_0 + k_1) + 1 \cdot (k_1 + k_2) + \dots + (\frac{a_1}{2}-1)(k_{\frac{a_1}{2}-1} + k_{\frac{a_1}{2}})$
where $S = \sum q_r$

$\Rightarrow S_1 = k_1 + 2k_2 + \dots + (\frac{a_1}{2}-1)k_{\frac{a_1}{2}-1} + (\frac{a_1}{2}-1)(k_{\frac{a_1}{2}})$

As a power of $(-1)$, $2k_2, 4k_4$ etc. can be removed and only those value of $k$ for which $k_n = 1$ are left then let no. of such $n$ be $K$.

$\therefore S_1 = \frac{K a_1 (a_1-2)}{8} + K$ [odd]
where $K$ is the no. of $n$'s such that $^{qn} R_{a_1} > ^{q(n-1)} R_{a_1}$
where $n \le \frac{a_1}{4}-1$

When $S_1$ is known for $a_1$ (even), it is known for $q-a_1$ (odd) by the formula, $S_{q-a_1} = \frac{q-1}{2} - S_{a_1}$

In relational $f^n$ notation, $k$ can be written as
$K = \sum f_n g_n$, where
$f_n = (^{q(2n+1)} R_{a_1} > ^{q(2n-1)} R_{a_1})_f$, and
$g_n = (n \le \frac{a_1}{4}-1)_g$ ($\because 2n+1 < \frac{a_1}{2}-1$ To be odd.)


# 16 Saturday
An important theorem:-

If $y = f(x)$, then if $y_n = f^{(n)}(x)$,
$y - xy_1 + \frac{x^2}{12} y_2 - \frac{x^3}{13} y_3 + \dots$ to $\infty = C$
, if $\lim_{n \to \infty} (\int \frac{y_n x^n}{n} dx) = 0$

Proof: let $I = \int x f(x) dx$
Taking $f(x)$ as the 1st fn and $x$ as the 2nd fn, we've
$I = \frac{x^2}{2} f(x) - \int \frac{x^2}{2} f'(x) dx + C_1$ (arb. constant)
$= \frac{x^2}{2} f(x) - \frac{x^3}{\lfloor 3} f'(x) + \int \frac{x^3}{\lfloor 3} f''(x) dx + C_1$
...
$= \frac{x^2}{2} f(x) - \frac{x^3}{\lfloor 3} f'(x) + \frac{x^4}{\lfloor 4} f''(x) \dots + (-1)^n \frac{x^n}{\lfloor n} f^{(n-2)}(x)$
$+ (-1)^{n+1} \int \frac{x^n}{\lfloor n} f^{(n-1)}(x) dx + C_1$ --- (i)

Again taking $x$ as the 1st fn and $f(x)$ as the 2nd fn, we've,
$I = x \int f(x) dx - \int (\int f(x) dx) dx + C_2$ --- (ii)
Let $y = \int (\int f(x) dx) dx$.

---
(Left side of spread)

$y_1 = \int g(x) dx$
$y_2 = g(x)$
$y_3 = g'(x)$
$y_n = g^{(n-2)}(x)$.

$\therefore$ (i) becomes,
$I = \frac{x^2}{12} y_2 - \frac{x^3}{\lfloor 3} y_3 + \dots - \frac{x^4}{\lfloor 4} y_4 \dots + (-1)^n \frac{x^n}{\lfloor n} y_n + (-1)^{n+1} \int \frac{x^n}{\lfloor n} y_{n+1} dx$

If $\lim_{n \to \infty} (\int \frac{x^n}{\lfloor n} y_{n+1} dx) = 0$,
$I = \frac{x^2}{12} y_2 - \frac{x^3}{\lfloor 3} y_3 + \dots \text{to } \infty + C_1 \dots (iii)$

and from (ii),
$I = xy_1 - y + C_2 \dots (iv)$

Subtracting (iv) from (iii) and making $C_1 - C_2 = C$ we have,
$y - xy_1 + \frac{x^2}{\lfloor 2} y_2 - \frac{x^3}{\lfloor 3} y_3 + \dots = C (\text{a constant})$ --- (1)
if $y = f(x)$ and $\lim_{n \to \infty} (\int \frac{x^n}{\lfloor n} y_{n+1} dx) = 0$
Hence proved.


# Remark:-
Putting $x=0$, in (1), we've
$[y]_0 - 0 (\dots) = C$
or $C = f(0)$
If $f(0)$ doesn't exist, eq$^n$ (1) is not consistent.

2) If $g(x) = f^{-1}(x)$, then graph of $g(x)$ is the mirror image of $f(x)$ about the line $y=x$.

Proof: Let $P(x_1, y_1)$ is a point on $f(x)$.
$y_1 = f(x_1)$
$\Rightarrow x_1 = g(y_1)$
$\therefore Q(y_1, x_1)$ is a point on $g(x)$.

Also slope of $PQ = \frac{y_1 - x_1}{x_1 - y_1} = -1$
$\therefore PQ \perp l$, where $l \Rightarrow y=x$
and midpoint of $PQ = R(\frac{x_1+y_1}{2}, \frac{x_1+y_1}{2})$
lies on $y=x$.
$\therefore Q$ is the mirror image of $P$ along line $y=x$. Since for every point $P$ on $f(x)$ there is one and only image of it on $g(x)$, $g(x)$ is the mirror image of $f(x)$ about line $y=x$.
Hence proved.

# 3) If u and v are fn's of x, then
if $\lim_{n \to \infty} (\int u_{n+1} v^n dx) = 0$
We've, $\int u v_1 dx = uv - u_1 v^1 + u_2 v^2 - u_3 v^3 + \dots + C$
If $\lim_{n \to \infty} (\int u_{n+1} v^n dx) \neq 0$, we've
$\int u v_1 dx + (-1)^n \int u_{n+1} v^n dx = \int (u v_1 + (-1)^n u_{n+1} v^n) dx$
$= uv - u_1 v^1 + u_2 v^2 \dots + (-1)^n u_n v^n + C$ --- (2)

Proof is directly obtained by applying integration by parts repeatedly, treating $u$ as the 1st $f^n$ and $v_1$ as the 2nd $f^n$.
If $u = y_1$, and $v = x$, we get (1)
Thus (1) is a special case of (2).

$\longleftrightarrow$

---
(Right side of spread)

# Power of (-1).
$c \in Z$
We already know that $(-1)^a$ gives only two results i.e., $-1$ and $1$ depending on whether $a$ is odd or even. Let $E$ be an expression and $k = (-1)^E$. When we modify $E$ so as to simplify it up, we can denote $E$ by $\langle E \rangle$.
Thus $\langle E \rangle$ is a modifiable entity so that $(-1)^{\langle E \rangle}$ remains same.

Properties of $\langle E \rangle$ :- ($E \in Z$)
These properties enable us to simplify $E$.
i) $\langle E \rangle = \langle E \pm 2n \rangle$, where $n \in Z$

ii) $\langle E \rangle = \langle (\frac{2n+1}{2n+4}) E \rangle$, where $n \in Z$, if $2n+1 = F(E)$

iii) $\langle E_1 \pm E_2 \pm \dots \pm E_n \rangle = \langle \langle E_1 \rangle \pm \langle E_2 \rangle \pm \dots \langle E_n \rangle \rangle$

iv) $\langle E_1 + E_2 \rangle = \langle E_1 - E_2 \rangle = \langle \langle E_1 \rangle - \langle E_2 \rangle \rangle$
$(\because \langle E_1 + E_2 \rangle = \langle E_1 + E_2 - 2E_2 \rangle = \langle E_1 - E_2 \rangle)$

v) $\langle \frac{E_1}{E_2} \rangle \neq \frac{\langle E_1 \rangle}{\langle E_2 \rangle}$, if $E_2 = F(E_1)$

vi) $\langle E_1 E_2 \rangle = \langle \langle E_1 \rangle \langle E_2 \rangle \rangle$

vii) $\langle E_1 \rangle = \langle - E_1 \rangle$

viii) $\langle \frac{E_1 E_2}{E_3} \rangle = \langle \langle \frac{E_1}{E_3} \rangle \langle E_2 \rangle \rangle$
if $E_3 = F(E_1)$

# ix) If $\langle E_1 \rangle = \langle E_2 \rangle$
then $E_2 \pm E_1$ is even
and, If $\langle E_1 \rangle \neq \langle E_2 \rangle$,
then $E_2 \pm E_1$ is odd

Shortest positive value of $\langle E \rangle$ is denoted by $\langle E \rangle_s$. It is obvious that $\langle E \rangle_s$ can have one of the two values - 0 or 1.
If $E$ is even, $\langle E \rangle_s = 0$
is odd, $\langle E \rangle_s = 1$
Thus an expression is even or odd can be expressed as $\langle E \rangle_s = 0$ or $1$.
Its properties are same as of $\langle E \rangle$ just that $\langle \frac{E_1}{E_2} \rangle_s = \frac{\langle E_1 \rangle_s}{\langle E_2 \rangle_s}$, if $\langle E_2 \rangle_s \neq 0$.
i.e. $E_2$ is odd.

Note: $\langle E \rangle_s$ can attain only two values 0 and 1. We can compare it with the logical and relational operations which also give two values 0 and 1.

$(-1)^n$ in term of cosine and sine.

$(-1)^n = i^{2n}$
$= (\cos \frac{\pi}{2} + i \sin \frac{\pi}{2})^{2n}$
$= \cos n\pi + i \sin n\pi$ ... (i)
If $n \in Z$, $\sin n\pi = 0 \therefore (-1)^n = \cos n\pi$

---
(Right side of spread)

let $n_1$ and $n_2$ be two exp. $(n_1, n_2) \in Z$.
Then
$(-1)^{n_1 + n_2} = \cos (n_1 + n_2) \pi$
$\Rightarrow (-1)^{n_1} \cdot (-1)^{n_2} = \cos n_1 \pi \cos n_2 \pi$
For finite no. of expressions, $E_1, E_2, \dots E_n$ we've
$(-1)^{E_1 + E_2 + \dots + E_n} = (\cos E_1 \pi) (\cos E_2 \pi) \dots (\cos E_n \pi)$

But if $E \in R$ and also has a decimal part $d$ in addition to integral part $I$ then $(-1)^E$ is a complex no. In this case $E = I + d$.
and $\langle E \rangle = \langle I + d \rangle$
In this case $\langle E \rangle_s$ is defined as the value of $\langle E \rangle$ when $-1 < \langle E \rangle \le 1$
or $\langle E \rangle_s \in (-1, 1]$
If $I$ is odd, $\langle E \rangle_s \in (-1, 0) \cup \{1\}$
$I$ is even, $\langle E \rangle_s \in [0, 1)$
We shall denote $\langle E \rangle_s$ as $s$ for clarity.
Since, $(-1)^E = (-1)^s$
$\Rightarrow (-1)^s = \cos s\pi + i \sin s\pi$
$s$ is related to $d$ as
$s = d$, if $I$ is even
$= d - 1$, if $I$ is odd
In terms of $d$ and $I$,
$(-1)^E = (-1)^I (-1)^d$
$= \cos I\pi (\cos d\pi + i \sin d\pi)$

# Chapter 2 - Modifiable Entity

# In Remainder Brackets!

Let $E$ be an expression and we've to simplify or modify $E$ in such a way that its remainder on division by a constant remains constant. Then the modifiable entity corresponding to $E$ can be denoted by
$\Psi(E)$ or $M_a(E)$ or $\Delta(E)$, $E \in Q$
Thus, according to definition,
$\Delta(E) = \Delta(E_1) \iff a = F(E - E_1) \iff E_{Ra} = E_{1Ra}$

It is easy to see $\langle E \rangle$ is nothing but $\Delta_2(E)$

Properties of $\Delta(E)$
1. $\Delta(E) = \Delta(E \pm an)$, $n \in Z$
2. $\Delta(E) = \Delta( (an+1)E )$, $n \in Z$
3. $\Delta(E_1 \pm E_2 \pm \dots \pm E_n) = \Delta(\Delta(E_1) \pm \Delta(E_2) \pm \dots \Delta(E_n))$
4. $\Delta(\frac{E_1 E_2 \dots E_n}{E_{n+1} E_{n+2} \dots E_{n+m}}) = \Delta(\frac{\Delta(E_1) \Delta(E_2) \dots \Delta(E_n)}{\Delta(E_{n+1}) \dots \Delta(E_{n+m})})$
where $(\Delta(E_{n+1}), \Delta(E_{n+2}) \dots \Delta(E_{n+m})) \neq 0$

---
(Right side of spread)

5. $\Delta(f(E)) = \Delta(f(\Delta(E)))$
if $f(E)$ is an algebraic polynomial of $E$.

Remarks:-
1) In this regard, $\Delta_s(E)$ denotes the shortest positive value of $\Delta(E)$ and is thus equal to $E_{Ra}$.

2) By prop. (4) and (1), we can calculate $\Delta(\frac{E_1}{E_2})$ even when $E_2 \neq F(E_1)$
as $\Delta(\frac{E_1}{E_2}) = \Delta(\frac{an + E_1}{E_2})$ if $HCF(E_1, E_2) = HCF(a, E_2)$
We choose $n$ such that now $E_2 = F(E_1 + an)$
When $a \neq F(E_2)$, R.H.S
$= \Delta(\frac{\Delta_s(E_1 \oplus an)}{\Delta_s(E_2)})$
$= \Delta(\frac{E_{1Ra} \oplus an}{E_{2Ra}})$
Such that $E_{Ra} = F(E_{1Ra} \oplus an)$

3) By applying $\Delta()$ function both sides we can remove all the presence of multiples of $a$ and simplify; It is because $\Delta(an) = \Delta(an - an) = 0$ (By (1))

4) $\Delta(E)$ doesn't imply $E \in Z$ but that $E \in Q$. if $a \in Z$ and $E \in R$, if $a(R \neq Z)$
But $\Delta_s(E) \in Z^+$
If in an eq$^n$ we've, $\Delta(E_1) = \Delta(\frac{E_2}{E_3})$
then we can write
$\Delta(E_1 E_3) = \Delta(E_2)$ and simplify.
But we must take care that $(a, E_3) \in P$.

# 5) We cannot associate with a real no. with a modifiable entity, i.e. if $b \in R$, then
$b^{\Delta(E)}$, $\log_b \Delta(E)$,
$\sin(b + \Delta(E))$ etc. has no meaning.

But expressions involving real no. and modifiable entities make sense when their value remains constant when the entity is modified. for e.g. $(-1)^{\Delta(E)}$ is meaningful.
Since whatever happens to the mod. entity, the value of expression remains same.
Similarly, if $a = ^b N_P$, $(b, P) \in Z$
(i.e. $P = F(b^a - 1)$ or $(^b R_P = 1)$
then $(b^{\Delta(E)})R_p$ is meaningful since whatever be the value of $\Delta(E)$, the value of expression remains constant.
Again, $\sin(b + \pi \Delta(E))$ is meaningful.
In general, if $y = f(E)$ is a periodic function of period $T$ then
$f(\Delta(E))$ is meaningful.

Note that $\Delta_s(E)$ is not modifiable but a fixed value. Therefore it can be treated as a general no.

---
(Right side of spread)

If $f(E)$ is not periodic it can be said to be subjected to $f(\Delta(E))$.
Thus if $E$ is not modifiable, it is equal to $\Delta(E)$.
Properties
Now lets comeback to Remark (4) once more we see that
if $\Delta(E_1) = \Delta(\frac{E_2}{E_3}) \Rightarrow \Delta(E_1 E_3) = \Delta(E_2)$
Is this always true. No.
It is true only when $(a, E_3) \in P$.
For sake of simplicity, we take only $E_1$ and $E_2$
$\Delta(\frac{E_1}{E_2}) = \Delta(\frac{\Delta E_1}{\Delta E_2})$
Is this always true. No. $HCF(a, E_2) = HCF(a, E_{2Ra})$
It is true only when $(a, E_2) \in P$.
To prove this, lets take $E_2$ such that $HCF(a, E_2) = b$, $b \neq 1$ and $HCF(E_1, E_2) = c$.
Then By prop (2), (i.e. we should've)
$\Delta(\frac{E_1}{E_2}) = \Delta(\frac{E_1}{E_2} \cdot \frac{a}{b} + \frac{E_1}{E_2})$
$= \Delta( \frac{E_1}{b} (\frac{a}{E_2} + \frac{1}{b}) )$ (crossed out)
$= \frac{1}{b} \Delta(\frac{E_1}{\frac{E_2}{b}} + \frac{a}{b})$ (crossed out)

# For sake of simplicity, we consider only $E_1$ and $E_2$.
then $\Delta(\frac{E_1}{E_2}) = \Delta(\frac{\Delta(E_1)}{\Delta(E_2)})$
should be the case by prop 4.
But this is only here if $(a, E_2) \in P$.
This can be proved easily. $(a, E_1, E_2)$ are mutually coprime.
let $HCF(a, E_2) \neq 1$
By property (4), we should've
$\Delta(\frac{E_1}{E_2}) = \Delta(\frac{E_1+a}{E_2})$
But by definition,
$a = F(\frac{E_1+a}{E_2} - \frac{E_1}{E_2})$
$= F(\frac{a}{E_2})$
This is true only if $HCF(E_2, a) = 1$.
Hence it is proved.
In another way, let
$\Delta(\frac{E_1}{E_2}) = \Delta(\frac{E_1}{E_2+a})$
$\therefore a = F(\frac{E_1}{E_2+a} - \frac{E_1}{E_2})$
$= F(\frac{-aE_1}{E_2(E_2+a)})$
$\therefore (E_2 \to a)$ must $\in P$

---
(Right side of spread)

If $f(E)$ is a periodic function of period $T$ then $f(\Delta(E))$ does not implement property (4). In this case only prop 1, 2 and 3 are followed.

Conditions:- If $a = F(b)$ then it implies the following :-
i) if $b$ is an integer and $a \in Z$ then $\frac{b}{a} \in Z$
ii) If $a \in Z$ but $b \in Q$, then let $b = \frac{p}{q}$, $q \neq 0$
then $a = F(p)$ and if $HCF(a, q) = 1$, then $b = F(\frac{p}{a})$ (crossed out: $a=b$)
iii) If $a = \frac{p}{q}$, $q \neq 0$ then $p = F(bq)$
iv) If $a \in (R-Q)$, then $b \in (R-Q)$ and $HCF(\frac{a}{b}, a) = 1$ and $\frac{b}{a} \in Q$ most

All these properties are not true for most periodic functions. Only prop (i) is true for all functions.

Note:- When a function doesn't give a single value but a set of values then too $\Delta()$ $f^n$ can be used when the domain of $f^n$ differs from each other by a constant quantity.
for e.g. $\Delta(\theta)$ returns the set of all even nos.

# In De Moivre's Theorem,
$\cos(\frac{n\theta}{n}) + i \sin(\frac{n\theta}{n})$ returns the $n$th roots of $\cos \theta + i \sin \theta$ etc.
How can we know whether $f(\Delta E)$ implements prop (4) or not.
Lets understand why prop (4) works for certain functions. This is because the all prop. of factors applies to them. i.e.
$\frac{a}{b}$, $a, b \in Z$ is considered to be a multiple of $a$ when only integral multiples of $a$ are considered, prop (4) is not implemented.

Note:- In general multiples are of three types -
1) Integral multiples - If $b$ is an IM of $a$ then $a, b \in Z$ and $(\frac{b}{a} \in Z)$

2) Rational multiples - If $b$ is R.M. of $a$, pair $a$ and $b$ satisfies properties (i) and (ii) of factor theorem.

3) Algebraic multiples - If $x$ and $y$ are variable expressions and $y$ is AM of $x$ then $y = \frac{x}{k}$ where $k$ is not any type of multiple of $k$.
Infact $(k \to x)$ must $\in P$

---
(Right side of spread)

In regard to A.M. it is worth mentioning that until and unless a value for $x$ is specified, it cannot be a multiple of constant real no. i.e. $6$ is a factor of $x$ has no meaning except if this is a condition and not a statement.
eg of (1) 18 is an IM of 3, 2, 6, etc.
(2) (a) $\frac{3}{4}$ is as RM of 3
(b) 3 is a RM of $\frac{3}{4}$
Note that $\frac{3}{(\frac{3}{4})} = 4 \in Z$ but 3 is not IM of $\frac{3}{4}$ because according to prop. of I.M both $(a, b) \in Z$

(3) (a) $x^2(x+1)(x+2)$ is an AM of $x, x(x+1), x(x+2)$ etc.
(b) $x(x+1)$ is an AM of $\frac{x}{8}$
In (b), $x(x+1) = \frac{x}{8} \cdot 8(x+1)$
$= \frac{x}{8(x+1)}$ (error in handwriting, intended division?)
and $\frac{1}{8(x+1)}$ is not a factor of $\frac{x}{8}$
But $x(x+1)$ is $\neq$ AM of $8x$ because $\frac{x}{x+1}$ has a factor $8$ in common to $8x$.

# 5 Friday
Thus if $b$ is not any type of multiple of $a$ we say that $b \neq M(a)$.
If $b$ and $a$ doesn't have any CF between them, we say $(a \rightarrow b) \in P$.
or $HCF(a, b) = 1$.
If we talk of integral factors (reverse of IM), we say $HCIF(a, b) = 1$.
Similarly in case of AF and RF (Note that if $b = M(a) \iff a = F(b)$) then we say $HCAF(a, b) = 1$ or $HCRF(a, b) = 1$ respectively.

General theorem of multiplicity
If $b = M(a)$ and if $b = \frac{a}{k}$ such that $HCF(a, k) = 1$. Obviously if $k$ and $a$ have a common factor $>1$ then both num. and deno. is divided by that CF and $b$ is no longer $M(a)$. But the weakness of this theorem is that it implements the theorem itself to define it. Since rules of HCF is described by the theorem of multiplicity only, hence the definition itself implements the theorem in an indirect way.
These theorems are known as recursive theorems.

---
(Right side of spread)

* Symbolically, since statement P can be obtained from P only, one say that $P = f(P)$.

Thus recursive theorems are those theorems whose definition implements the theorem itself.

Other examples of Recursive (R-) theorems/statements
i) Consider the statement P:-
A no. is odd only if all its integral factors are odd.
Thus we see that the condition of a no. to be odd lies with the fact whether all its factors are odd itself. Thus it is a recursive statement.
ii) Similarly, a statement Q: 'a no. is even if at least one of its IFs is even' is a R-statement.

Conversion of a R-statement to a non R-statement -
As you can see, R-statement are not much useful as the conclusion of the statement leads to the statement itself and it is cycled round and round. Thus no definite result or explanation can be obtained if the statement is recursive. Thus it is needed to convert a R-statement to a non R-statement. But it is not always simple. Let us start with the above two examples only.

# Not necessary
$N_p \neq F(\frac{P-1}{2})$

No. of $m < P$ such that
$^m N_p = F(\frac{P-1}{2})$ is equal to $\frac{P-1}{2}$

If $P-1 = 2^k a$, where $a$ is odd then
basically if $^m N_p = F(P-1)$ and $m N_p \neq F(\frac{P-1}{2})$ then
$2^k = F(^m N_p)$ then also $N = ^m N_p \neq F(\frac{P-1}{2})$ as
$2^k \neq F(\frac{P-1}{2})$. No we hold that no. of $m < P$ for $^m N_p = k$ is $C_k$.

$\therefore$ Required no. = $\sum C_n i$ where $2^k M = F(i)$ and $i = F(P-1)$

Now let $n_1 = 2^k b$ where $b$ is odd.
then $C_i = C_{2^k b}$
Since $2^k$ and $b$ are coprime to each other, therefore $C_{2^k b} = C_{2^k} \cdot C_b$
$= 2^{k-1} C_b$
$\therefore \sum C_d = 2^{k-1} \sum C_b$ where $b = F(a)$
Since $b = F(a)$ and $b$ is odd.
Now we know, If $a$ is any no. and $F_i$ are the factors of $a$ then $\sum C_{F_i} = a$.
$\therefore \sum C_b = a$.
$\therefore$ Reqd. no. of $m < P$ such that $^m N_p \neq F(\frac{P-1}{2})$ is $2^{k-1} a$. Therefore if $^m N_p = F(\frac{P-1}{2})$, no. of $m$ is $P-1 - 2^{k-1} a$
$= 2^{k-1} a$
Thus both are equal in no.

---
(Right side of spread)

In other words, no. of $m < P$ such that $^{m} N_p = F(\frac{P-1}{2})$ is equal to $\frac{P-1}{2}$.

Now let $P_1$ is another prime no. $< P$ such that $P_1 = F(P-1)$ let $P-1 = P_1^n a$ where $n > 0$ and $P_1 \neq F(a)$
Then no. of
$m < P$ such that $N = ^m N_p \neq F(\frac{P-1}{P_1})$
which we denote by $K$ can be obtained in a similar way.
$K = P-1 - C_{P_1^n} \sum C_{F_i}$ where $F_i = F(a)$
$= P-1 - a P_1^{n-1} (P_1 - 1)$
$= P_1^n a - a P_1^{n-1} (P_1 - 1)$
$= P_1^{n-1} (a)$
$= \frac{P-1}{P_1}$

The above two results are very easily obtained otherwise. If $k$ is any no. less than $P$ such that $k = F(P-1)$ then
$N = \text{no. of } m < P \text{ such that } ^m N_p = F(k)$
$= k$
Since in the R-series of $m$ there are $k$ nos. whose N-function is a factor of $k$.

Factor theorem on Complex no. system.
If $(x, y) \in C$ then
$x = F(y) \iff |x| = F(|y|)$

# 10 Wednesday
Now let $y, x \in R$.
$x = |x|$.
$\therefore$ if $y \in C$, and $x = F(y)$
then $x = F(|y|)$
or $x = F(y - |y|)$
or $x = F(y A + B |y|)$
Similarly $x = F(y A + B |y|)$
where $HCF(x, \frac{1}{A}) = 1$
and $HCF(x, \frac{1}{B}) = 1$

Using prop. of Modifiable Identity we can denote the following :-

1) $\triangle m^{\frac{1}{n}}$, where $N = ^m N_p$ and $n = F(N)$
$= \triangle (m^{\frac{1}{n}})$
$= \triangle (\triangle (m^n)^{\frac{1}{n}})$ (By prop (5))
$= \triangle (\triangle (1)^{\frac{1}{n}})$
$= \triangle (\triangle (\cos 2 \pi + i \sin (0))^{\frac{1}{n}})$
$= \triangle (\cos \frac{\triangle (0)}{n} + i \sin \frac{\triangle (0)}{n})$
$\therefore \triangle (x)$ where $x \in Z$ and $x = (m^{\frac{1}{n}}) R_p$
$= P = F(x - \cos \frac{\triangle (0)}{n} + i \sin \frac{\triangle (0)}{n})$
$= F((x - \cos \frac{\triangle (0)}{n})^2 + \sin^2 \frac{\triangle (0)}{n})$

---
(Right side of spread)

From now on, we shall denote $\triangle ()$ by $\triangle$ only.
$\therefore P = F(x^2 - 2x \cos \frac{\triangle}{n} + 1) \iff \triangle (\cos \frac{\triangle}{n}) = \triangle (\frac{x^2+1}{2x})$

2) $\triangle_p m^{\frac{1}{n}}$ where $n \in Z$
$= \triangle_p (\triangle (m)^{\frac{1}{n}})$ (By prop (5))
$= \triangle_p (m + Pq)^{\frac{1}{n}}$ Such that $(m+Pq)^{\frac{1}{n}} \in Z$
$\because P = F(m^{\frac{1}{n}})$
implies $P = F((m+Pq)^{\frac{1}{n}})$
where RHS $\in Z$

Instance of mod identity.
Since $\triangle (E)$ is a modifiable entity it returns not a single value but a set of infinite values. One such value under consideration is called the instance of mod-identity. Obviously $\triangle_s (E)$ is an instance. Instances of $\triangle (E)$ are denoted by
$I_n (E)_a$ or simply $I_n (E)$ when only one mod. identity is present. $n$ is the $n^{th}$ instance no. If only one instance is considered, the suffix $n$ can be discarded.

Factor Theorem and mod-entity.
We already know, that if $a = F(b)$
it implies $\triangle_s (b) = 0$

# 12 Friday
or, $\triangle (b) = \triangle (0) = \triangle$
$\therefore \triangle$ represents the set of multiples of $a$.
Now we shall prove that if $c = F(a)$
then $\triangle (c) = \triangle$, if $c \neq 1$
Let $\frac{a}{c} = d$ then $d = F(a)$
Now $\triangle (a) = \triangle (cd)$
$= \triangle (c) \triangle (d) = \triangle (0)$
$\therefore$ either $\triangle (c)$ or $\triangle (d) = \triangle (0)$
But there is no preference because say both $\triangle (c)$ and $\triangle (d) = \triangle$, if $c=1$, however this is not true.

Now we shall prove the General factor theorem which states that if $a = F(b)$
then $b = \frac{a}{q}$ where $HCF(a, q) = 1$.
Let $a = F(b)$.
if $b = \frac{a}{q}$, then $\triangle (\frac{a}{q}) = \triangle (\frac{a}{q})$ *
L.H.S $= \triangle (\frac{\triangle (a)}{\triangle (q)})$
$= \triangle (\frac{\triangle (0)}{\triangle (q)})$
Now L.H.S will be $\triangle (0)$ if $\triangle (q) \neq 0$.
But if $HCF(a, q) \neq 1$ then $\triangle (q) = 0$
$\therefore$ L.H.S $\neq \triangle (0) \neq$ R.H.S
Hence $HCF(a, q)$ must be 1 if $a = F(b)$.

---
(Right side of spread)

If $y \in C$ and $x \in R$ then to find $\triangle (^y R_x)$
Let $y = a + ib$, $(a, b) \in R$
let $^y R_x = r_1$
and $^y R_x = r_1$ (correction: likely intended different notation or repetition)
$x = F(a - r + ib)$ ... (i)
and $x = F(\sqrt{a^2+b^2} - r_1)$
$= F(a^2 + b^2 - r_1^2)$ ($\because$ if $\sqrt{a^2+b^2} = C$, $c^2 - r_1^2 = (c-r_1)(c+r_1)$) ... (ii)
From (i) $x = F((a-r)^2 + b^2)$ ($\because x = F(y) \iff x = F(|y|)$) ... (iii)
$\therefore$ Subtracting (iii) from (ii), we get
$x = F(2ar - r^2 - r_1^2)$
or $\triangle (x) \triangle (2ar - r^2 - r_1^2) = \triangle (0)$
$\therefore \triangle (r) = \triangle (\frac{2a \pm \sqrt{4a^2 - 4r_1^2}}{2})$
$= \triangle (a \pm \sqrt{a^2 - r_1^2})$
if $|r_1| \le a$, $r \in R$.

If $r_1 > a$ however this formula don't work. It implies that $r \in C$ which in turn contradicts eqn (iii). To find a general solution for $r$ therefore we need to treat $r$ as complex.
Let $r = c + id$, $(c, d) \in R$
Then $x = F(a - r + ib)$
$= F((a-c)^2 + (b-d)^2)$
After required simplification we get

# 15 Monday
$\triangle (c) = \triangle (a \pm \sqrt{a^2 - r_1^2 + d(2b-d)})$
Obviously for different values of $d$ we get different values for $c$. But since $(c, d) \in R$,
$a^2 - r_1^2 + 2bd - d^2 \ge 0$
or $b - \sqrt{a^2 + b^2 - r_1^2} \le d \le b + \sqrt{a^2 + b^2 - r_1^2}$
or, $d \in [b - \sqrt{m^2 - r_1^2}, b + \sqrt{m^2 - r_1^2}]$, $m = |y|$
If $b < \sqrt{m^2 - r_1^2} < 0$
$d = 0$ also falls in the range.
Hence $\triangle (c) = \triangle (x) = \triangle (a \pm \sqrt{a^2 - r_1^2})$
as obtained earlier.
Are the conditions different? No.
$b - \sqrt{m^2 - r_1^2} < 0$
$\Rightarrow b < \sqrt{m^2 - r_1^2}$
$\Rightarrow b^2 < a^2 + b^2 - r_1^2$
$\Rightarrow a^2 > r_1^2$
$\Rightarrow |r_1| < a$
which was the earlier condition.

* General factor theorem states that if $HCF(a, b) > 1$ then
$\triangle (b) = \triangle (0)$
Proof: Let $HCF(a, b) = c > 1$
$b = cq$ (say) and $c = F(a)$
$\therefore \triangle (b)$
$= \triangle (\triangle (c) \triangle (q))$
$= \triangle (0)$ ($\because \triangle (F_a) = \triangle (0)$)

---
(Right side of spread)

So, $\triangle (b) = 0$ doesn't imply that $a = F(b)$.
But since Prime nos. have only two factors 1 and no. itself and irrational factors only (for e.g. $\sqrt{P}$ is a factor of $P$) Hence
$\triangle (b) = 0 \Rightarrow P = F(b)$
if $\sqrt{P} \neq F(b)$, $n > 1$
(For others, if $a = P_1 \cdot P_2 \dots P_n$
$P_1 \neq P_2 \neq \dots \neq P_n$
then $a = F(b)$ if $\triangle (b) = 0$ for all $1 \le i \le n$)
if $P_1^e = F(a)$, $e > 1$
then we cant confirm whether $a = F(b)$ by this method.
In this article however we'll deal with the case of mod. entity being prime nos. only.

Now $x = F(y) \Rightarrow |x| = F(|y|)$
But the converse is not true
For eg. Let $|y| = \sqrt{a^2 + b^2}$
$\therefore y = a + ib$ or $a - ib$ (any one)
$\therefore x = F(a \pm ib)$
If $b \neq 0$, and $x = F(a + ib)$
$\Rightarrow x \neq F(a - ib)$
So, if $y = a - ib$, $x \neq F(y)$
even if $|x| = F(|y|)$

# 17 Wednesday
Example :- let $P=13, a=2, b=3$
$\therefore P = F(a^2 + b^2)$
$\Rightarrow 13 = F(13)$
$\therefore P = F(a \oplus ib) = \triangle (a \oplus ib) = \triangle$
L.H.S $\Rightarrow \triangle (2 \oplus 3 \sqrt{-1})$
$\Rightarrow \triangle (2 \pm 3 \sqrt{12})$ (crossed out)
$\Rightarrow \triangle (2 \oplus 3a)$
where $a \in Z$ and $a = \sqrt{-1}$ or 8.
$\therefore \triangle (14) = \triangle (\pm 5)$
$\triangle (26) = \triangle (0) = \triangle (13)$ (crossed out)

If $a=8$, then $\oplus = +$
If $a=5$, then $\oplus = -$

Theorem - If $P = F(y)$
and $|y| = F(z)$
then $y = F(z)$

Here $\triangle (i) = \triangle (\sqrt{P-1})$
Now let $m \in Z$ and $m^2+1 = M(P)$
Also $(P-m)^2 + 1 = M(P)$
$\therefore \triangle (\sqrt{P-1}) = \triangle (\pm m) = \triangle (i)$
$\therefore$ if $P = F(a^2 + b^2)$
$= F((a+ib)(a-ib))$
$= F((a+mb)(a-mb))$

---
(Right side of spread)

Similarly, $\triangle (\sqrt{x}) = \triangle (\pm y)$
if $P = F(y^2 - x)$
$\Rightarrow \triangle (a + \sqrt{x}) = \triangle (0)$
$\Rightarrow \triangle (y) = \triangle$
Also, in any way $P = F(a + \sqrt{x})$
$= F(a^2 - x)$
$= F(a^2 - y^2)$
$= F((a+y)(a-y))$
$= F(a \pm y)$

In general if we've to find $\triangle (\sqrt[n]{a})$ then we've to find it for all $n$ possible values of $\sqrt[n]{a}$. Since $\sqrt[n]{a}$ has $n$ values (real or complex), hence $\triangle (\sqrt[n]{a})$ has $n$ values.
When $I(E) \in Z$ then that $I(E)$ is called the integer equivalent of $E$. But this integer equivalent may not be unique if Surds are present in the expression. If the degrees of all the surds are $n_1, n_2, \dots n_m$ then no. of I.E (integer equivalents) is $LCM(n_1, n_2, \dots n_m)$ if all the surds can be seperately converted to integer. In this respect, if an Expression $E$ can give integer equivalent, $E$ is called Perfect expression.
So if all the surds are seperately perfect exp., the whole expression is perfect.

# 19 Friday
To find $\sqrt[n]{a}$
let $b = \sqrt[n]{a}$
And let $k$ be a known value of $\sqrt[n]{a}$. Then
$k = \sqrt[n]{a} - b$ (crossed out)
$\Rightarrow b^n = k^n = a$
$\Rightarrow (\frac{b}{k})^n = 1$
$\Rightarrow \frac{b}{k} = \sqrt[n]{1}$
$\Rightarrow \frac{b}{k} = \cos \frac{2\pi}{n} + i \sin \frac{2\pi}{n}$
$\Rightarrow b = k (\cos \frac{2\pi}{n} + i \sin \frac{2\pi}{n})$

$(\cos \theta + i \sin \theta)^n = \cos n\theta + i \sin n\theta$, $n \in N$
$\Rightarrow \cos^n \theta - ^n C_2 \cos^{n-2} \theta \sin^2 \theta + ^n C_4 \cos^{n-4} \theta \sin^4 \theta \dots$
$\dots + (-1)^r \cdot ^n C_{2r} \cos^{n-2r} \theta \sin^{2r} \theta + \dots$
$= \cos n\theta$ --- (i)
and
$^n C_1 \cos^{n-1} \theta \sin \theta - ^n C_3 \cos^{n-3} \theta \sin^3 \theta + \dots$
$+ (-1)^r \cdot ^n C_{2r+1} \cos^{n-2r-1} \theta \sin^{2r+1} \theta$
$+ \dots$
$= \sin n\theta$ --- (ii)
equating real and complex part

---
(Right side of spread)

In summation notation, if $n \in N$
$\cos n\theta = \sum_{r=0} (-1)^r \cdot ^n C_{2r} (\cos^{n-2r} \theta) (\sin^{2r} \theta)$ --- (i)
and
$\sin n\theta = \sum_{r=0} (-1)^r \cdot ^n C_{2r+1} (\cos^{n-2r-1} \theta) (\sin^{2r+1} \theta)$ --- (ii)

Now let $m \in Z$ and $\triangle (n \sqrt[n]{R}) = \triangle (k)$
or $\triangle (\sqrt[n]{n}) = \triangle (mt)$ where $k \in Z$
where $t = \sqrt[n]{1}$
$= \cos \frac{2\pi}{n} + i \sin \frac{2\pi}{n}$

If $T = t_1, t_2, \dots t_k$ (say)
then suppose
$\triangle (a + b \cdot \sqrt[n]{n}) = \triangle (0)$
Here $\triangle (\sqrt[n]{n}) = \triangle (m t_r)$ where $r$ is a particular no. in $[1, k]$, $r \in N$
Thus, $\triangle (a + b m t_r)$ where $r$ is particular for values of $a$ and $b$.
Now let $E_1 = a + b \cdot \sqrt[k]{n}$
and $E_2 = c + d \cdot \sqrt[k]{n}$
If $\triangle (E_1) = \triangle$
$\Rightarrow \triangle (a + b m t_{r_1}) = \triangle$
and if $\triangle (E_2) = \triangle$
$\Rightarrow \triangle (c + d m t_{r_2}) = \triangle$
Then if $r_1 = r_2$, we say $E_1$ and $E_2$

# 22 Monday
are multiples in the same phase.
If $r_1 \neq r_2$, we say $E_1$ and $E_2$ are multiples in different phase. Thus if both $E_1$ and $E_2$ contains equal surds, the particular value of surds determines the equality of phase.
Similar in the case of complex nos.
$\sqrt{-1}$ has two value $i$ and $-i$.
if $P = F(m^2+1)$, $m$ and $-m$
So if $\triangle (a+mb) = \triangle$
and $\triangle (c+md) = \triangle$
we say $E_1 = a+ib$ and $E_2 = c+id$ are in same phase.
Now $\triangle (c+md) = \triangle (c - (-m)d) = \triangle$
$\therefore E_1 = a+ib$ and $E_3 = c-id$ are in different phase.
Theorem - If $E_1 = a+ib$ and $E_2 = c+id$
Such that $\triangle (E_1) = \triangle (E_2) = \triangle$
then $\triangle (a+ib) = \triangle (c+id)$ iff
$c^2 + d^2 = F(a^2+b^2)$ and $E_1$ and $E_2$ are in same phase.

Proof: If $E_1$ and $E_2$ are in same phase.
$\Rightarrow$ there exists $m$ such that
$P = F(a+mb)$
$= F(c+md)$ where $P = F(m^2+1)$
Now, $\frac{a+ib}{c+id}$
$= \frac{(a+ib)(c-id)}{c^2+d^2}$

---
(Right side of spread)

$= \frac{ac+bd + i(bc-ad)}{c^2+d^2}$
If $a, b, c, d \in Z$ then $c+id = F(a+ib)$
if $\|\frac{a+ib}{c+id}\|^2 \in Z$
$\because (\frac{ac+bd}{c^2+d^2})^2$

Theorem: If $E_1 = a+ib$ and $E_2 = c+id$
and if $E_1$ and $E_2$ are in same phase then
$P = F((a-c)^2 + (b-d)^2)$
If $E_1$ and $E_2$ are multiples in diff phase
then $P = F((a-c)^2 + (b+d)^2)$
or $P = F((a+c)^2 + (b-d)^2)$

Proof: $\triangle (a+ib) = \triangle (c+id) = \triangle$
$\Rightarrow \triangle ((a-c) + i(b-d)) = \triangle$ (if $E_1$ and $E_2$ are in same phase)
$\Rightarrow \triangle ((a-c) + i(b+d)) = \triangle$ (if phases are diff)
This is because if $E_1$ and $E_2$ are in diff. phase, $E_1$ and $\overline{E_2}$ are in same phase.
Also $E_1$ and $-E_2$ are in same phase.
$\therefore \triangle ((a+c) + i(b-d)) = \triangle$
Hence the results
$(\because \triangle (y) = \triangle \Rightarrow \triangle (|y|^2) = \triangle)$

# 24 Wednesday
Thus $\triangle (E_1) = \triangle (E_2)$ doesn't necessarily imply that $\triangle (E_1 - E_2) = \triangle$ if they contains surds. Only if $E_1$ and $E_2$ are in same phase it is true. $E_1$ may not be a multiple as such.
If $E_1 = a + b \cdot \sqrt[k]{n}$
and $E_2 = c + d \cdot \sqrt[k]{n}$
then $\triangle (E_1) = \triangle (a + b \cdot mt_{r_1}) = \triangle (a + b m t_{r_1})$
and $\triangle (E_2) = \triangle (c + d m t_{r_2})$
if $\triangle (E_1) = \triangle (E_2) = \triangle$
then $\triangle (E_1 - E_2) = \triangle$
if $r_1 = r_2$
If $r_1 \neq r_2$,
we've $\triangle (a - c + m(b t_{r_1} - d t_{r_2}))$
$= \triangle$

Thus if $E_1 = a + b \cdot \sqrt[k]{n}$
and $E_2 = c + d \cdot \sqrt[k]{n}$
and $\triangle (E_1) = \triangle (E_2)$
$\Rightarrow \triangle (a + b m t_1) = \triangle (c + d m t_2)$
Such that $\triangle (t_1^k) = \triangle (t_2^k) = \triangle (1)$
If $t_1 = t_2$, $E_1$ and $E_2$ are in same phase
$\neq t_2$, " " " " diff. "

If an expression $E$ has an integer equivalent with respect to $P$, then $E$ is called a pseudo integral expression w.r.t $P$ or simply P.I.E w.r.t $P$.

---
(Right side of spread)

Theorem 1 :- If $E$ is a rational expression of form $\frac{a}{b}$, $a, b \in Z$ such that $\triangle (\frac{a}{b}) \neq \triangle (\infty)$ (i.e. $\triangle (b) \neq \triangle$)
then $E$ is a P.I.E. w.r.t $P$
Proof: let $E = \frac{a}{b}$ where $a, b \in Z$ and $\triangle (b) = \triangle$
then $\triangle (\frac{a}{b}) = \triangle (\frac{a+P_n}{b})$
Now, we know there exists $n \in N$ in $[0, b)$ such that
$b = F(a+P_n)$ if $P \neq F(b)$
$\therefore \frac{a+P_n}{b} \in Z$ for some $n \in N$ in $[0, b)$
Thus $\frac{a+P_n}{b}$ is I.E. of $E$ and hence $E$ is PIE.
Proved.

Theorem 2 :- If $E$ is a linear combination of $n$ perfect surds and rest are rational then $E$ is PIE iff all the individual surds are PIE.
Let $E = Q + R$
where $R$ is the irrational part and $Q$ is the rational part.
Now $\triangle (E) = \triangle (Q+R)$


# 26 Friday
$1999 \therefore \triangle(R) = \triangle(\triangle(Q) + \triangle(R))$
Now $\triangle(Q)$ is a PIE as proved in theorem 1.
So $E$ is PIE if $R$ is PIE.
Now, let $R = a_1 s_1 + a_2 s_2 + \dots + a_n s_n$
where $s_r$ is a perfect surd and $a_r \in Q$
$\therefore \triangle(R) = \triangle(\sum_{r=1}^n a_r s_r)$
$= \triangle(\sum_{r=1}^n (\triangle(a_r) \triangle(s_r)))$

Now $\triangle(a_r)$ is a PIE for all $r \in [1, n]$.
If $s_r$ is a PIE, for all $r \in [1, n]$
we've $\triangle(a_r s_r)$ is a PIE
$\therefore R$ is a PIE.
Otherwise $R$ is not PIE. Hence proved.

Thus if $E_1$ and $E_2$ be two PIEs, then we've
1) $E_1 \pm E_2$ is a PIE
2) $E_1 E_2$ is a PIE
3) $\frac{E_1}{E_2}$ is a PIE, if $\triangle(E_2) \neq \triangle$

The reasons are obvious.
To be contd.

---
(Right side of spread)

This is under research and not confirmed yet (13.05.2008)

# Chapter 3
# An Hypothesis on matrix and determinants

In this concept, I've treated matrix as an ordered collection (array of $m$ rows and $n$ columns) of $mn$ elements where elements may be scalars (real nos. or complex nos) or matrices themselves. Thus in my concept, these are all matrices --
$\begin{bmatrix} 1 & 2 & 3 \\ 7 & 9 & 6 \end{bmatrix}$, $\begin{bmatrix} [1 & 2] & \begin{bmatrix} 3 & 4 & 5 \\ 6 & 8 & 1 \end{bmatrix} \\ 5 & 4 \cos \theta \end{bmatrix}$, $\begin{bmatrix} \begin{bmatrix} 1 & 3 \\ 4 & 7 \end{bmatrix} & \begin{bmatrix} 7 & 9 \\ 2 & 1 \end{bmatrix} \\ \begin{bmatrix} 1 & 3 & 5 \\ 4 & 6 & 9 \end{bmatrix} & \begin{bmatrix} 1 \\ 2 \end{bmatrix} \end{bmatrix}$

No. of rows/columns can't be
i) negative ii) 0
ii) fractional, but only natural nos.

A matrix if contains only scalars, can also be written in a way such that it contains matrices for eg.
If $A = \begin{bmatrix} 1 & 5 & 6 \\ 4 & 3 & 1 \end{bmatrix}$, $A$ can be written as
$B = \begin{bmatrix} \begin{bmatrix} 1 & 5 \\ 4 & 3 \end{bmatrix} & \begin{bmatrix} 6 \\ 1 \end{bmatrix} \end{bmatrix}$
Both $B$ and $A$ are same though no. of elements in $A$ and $B$ are diff.
Also $B$ is a square matrix but $A$ is not.

# Proof of Theorem 1 for all $n$

Property 1
If $C$ is the previous matrix and $D$ is another matrix of order $n^2$ formed by multiplying each element of $A$ with $B$ then $|C| = |D| = (|A||B|)^n$

Proof: If any two rows or columns are interchanged, the determinant reverses in sign. Now we can see that in $C$, $a_i$ comes as a coefficient after a constant interval ($n$) in both rows and column. So to bring them together we've to perform equal no. of operations (interchanging rows/columns) in both rows and columns. Thus total no. of Also with those operations, $b_i$ becomes ($n$) interval apart. And finally we get the matrix $D$. If the total no. of operations in rows and columns each is $q$, then total no. of operations to get $D$ from $C$ is $2q$.
$\therefore |D| = (-1)^{2q} |C|$
$= |C|$

Note :-
If we take $a_i, b_i$ as one unit then the order of $|C| = 2n^2$. Since each element is of degree 2 and $C$ is of order $n^2$.
Also $AB$ is order 2 and $|A|^n |B|^n$ is of order $n(n) + n(n) = 2n^2$.
Thus degree satisfies for the theorem.

---
(Left side of spread - Page 26 is actually the left page in the image sequence, but contextually follows 25)

# 27 Monday
Thus $A$ matrix has more than one form with properties completely different from one another.

Theorem 1: Let $A$ and $B$ be two square matrices of order $n$. Then if $C$ is a matrix of order $n^2$ formed by multiplying each element of $B$ with matrix $A$ then
$|C| = (|A||B|)^n$
$= (|AB|)^n$

Thus if say $A_{2 \times 2} = \begin{bmatrix} a_1 & a_2 \\ a_3 & a_4 \end{bmatrix}$
and $B = \begin{bmatrix} b_1 & b_2 \\ b_3 & b_4 \end{bmatrix}$

Then
$C = \begin{bmatrix} a_1 b_1 & a_2 b_1 & a_1 b_2 & a_2 b_2 \\ a_3 b_1 & a_4 b_1 & a_3 b_2 & a_4 b_2 \\ a_1 b_3 & a_2 b_3 & a_1 b_4 & a_2 b_4 \\ a_3 b_3 & a_4 b_3 & a_3 b_4 & a_4 b_4 \end{bmatrix}$

Then the theorem states that
$|C| = (|A||B|)^2$
$= (a_1 a_4 - a_2 a_3)^2 (b_1 b_4 - b_2 b_3)^2$

We see that $AB$ (by scalar mult.)
This theorem is verified for order 2 and 3.

# 3 Wednesday
* For $R_i$ the oper. will be $R_i \to R_i - \frac{B_{1i}}{B_{11}} R_1$

Thus $|C| = \begin{vmatrix} C_1 & C_2 & \dots & C_n \\ b_1 A & b_2 A & \dots & b_n A \\ k_{n+1} A & \dots & \dots & \dots \\ \dots & \dots & \dots & \dots \\ k_{n^2-n+1} A & \dots & \dots & b_{n^2} A \end{vmatrix} \begin{matrix} R_1 \\ R_2 \\ \dots \\ R_n \end{matrix}$

Keeping $R_1$ constant we can induce all $C_1$ elements except $C_{11}$ to zero by suitable row operations*. When we've got $(n-1)$ zeroes we can have all $R_1$ elements except $C_{11}$ to be zero by suitable column operations.
For $j^{th}$ col., oper. would be
$C_j \to C_j - \frac{B_{1i}}{B_{11}} C_1$

Similarly keeping $R_2$ and $C_2$ constant now we get $(n-1)$ zeros in $R_2$ and $C_2$ and soon.
Thus finally, we get a determinant with only the diag. elements present along with a new coefficient which we shouldn't worry about at present. Thus

$|C| = k \begin{vmatrix} A & O & O & \dots & O \\ O & A & O & \dots & O \\ O & O & A & \dots & O \\ \dots & \dots & \dots & \dots & \dots \\ O & O & O & \dots & O & A \end{vmatrix}$

---
(Left side of spread)

If we divide $C$ in $n^2$ equal parts and each part is treated as a $n \times n$ square matrix we get
$C = [ [ b_{ij} A ]_{n \times n} ]$

$\therefore |C| = | b_{ij} A |_{n \times n}$
$= |A|^n |B|$ ($\because A |B|$ is matrix we got to take $| \cdot |$)
$= |A|^n |B|^n$

So, if we take whether we treat $C$ as a matrix of matrices or as a matrix of nos., $|C|$ remains same in this case.

We can easily see that while doing $n$ row/column operations on $n$ consecutive rows/columns containing a full set of $A$ elements is same as doing a single row/column operation on a row/column of matrices ($b_{ij} A$).

# 5 Friday
If at present $A$ is replaced by the original matrix and $O$ by a null matrix of order $n$ then from $R_1$ to $R_n$ we can take $|A|$ common leaving behind $1$ in the diagonal. Similarly $|A|$ can be taken common from other set of rows.
Thus
$|C| = k |A|^n \begin{vmatrix} 1 & 0 & 0 & \dots & 0 \\ 0 & 1 & 0 & \dots & 0 \\ \dots & \dots & \dots & \dots & \dots \\ 0 & 0 & 0 & \dots & 0 & 1 \end{vmatrix}$
$= k |A|^n$
Thus $|A|^n$ is a factor of $|C|$.

Now, $|C| = |D|$ where $D$ is $(a_{ij} B)_{n \times n}$
We can similarly prove that $|B|^n$ is a factor of $|D|$, i.e $F(|C|)$

Since $|A|^n$ and $|B|^n$ are independent of each other we get
$|C| = k |A|^n |B|^n$
But order of degree of $|C| = 2n^2$
and that of $|A|^n |B|^n = 2n^2$
$\therefore k = 1$.
$\therefore |C| = |A|^n |B|^n$
Hence proved.

---
(Right side of spread)

Theorem 2 :- If $A$ and $B$ are square matrices of orders $m$ and $n$ respectively and $C$ is a matrix of order $mn$ obtained by multiplying each element of $A$ with $B$ then
$|C| = |A|^n |B|^m$

Proof is exactly similar as in case of Theorem 1. First we prove that $|C| = |D|$ where $D$ is the other way round matrix and then we prove that $|C| = M(|A|^n) = M(|B|^m)$
$= M(|A|^n |B|^m)$
$= |A|^n |B|^m$ ($\because$ degrees are same no other factor possible)
Hence proved.

If we think $C$ as a $n \times n$ matrix each element of which is a $m \times m$ matrix of form $b_{ij} A$,
then $|C| = |A|^n |B|$
$= |A|^n |B|^m$
Thus in this case, $|C|$ is same whether we think of it as a matrix of matrices or a matrix of nos.

---
(Left side of spread)

# 8 Monday
# A
Thus determinant of a matrix of matrices is obtainable only in the following condition or
i) If all the element matrices are of the same order and square.
ii) If all element matrices can be expressed as a scalar multiple of a particular matrix $B$. Then if the coefficients of $B$ in each element matrix constitute the matrix $C$ then
$|A| = |B|^m |C|^n$
where $B$ is of order $n$ and order of $A$ and $C = m$.

The determinant can be found by usual rule as we've proved it doesn't matter.
Since $B$ is multiplied with each element of $C$ to get $A$, we can logically relate this to the fact that a scalar can be multiplied to each element of a matrix.
Thus $A = BC$ (logically relating scalar product (not matrix product))

We must remember that matrix product is not same as scalar product. While
Differences :-
1) While matrix multiplication (MM) may or may not be conformable, scalar multiplication (SM) is always

# 9 Tuesday
valid for any two matrices of any order.
3) MM yields a matrix of scalars.
SM yields a matrix of matrices.

Equalities :-
1) Both MM and SM are not commutative.
2) Both
3) SM of $A$ and $B$ denoted by $A \times B$ and MM denoted by $AB$ observe the following property -
$|A \times B| = |B \times A|$ (if $A$ and $B$ are sq. matrices)
$|AB| = |BA| = |A||B|$ (if $A$ and $B$ are sq. mat of order $n$)

Theorem 3 :-
If $C = A+B$ where $A, B, C$ are sq. matrices of order $n$, then say
$C = \begin{bmatrix} C_1 & C_2 & \dots & C_n \\ C_{n+1} & \dots & \dots & \dots \\ \dots & \dots & \dots & C_{n^2} \end{bmatrix}$, $A = \begin{bmatrix} a_1 & a_2 & \dots & a_n \\ a_{n+1} & \dots & \dots & \dots \\ \dots & \dots & \dots & a_{n^2} \end{bmatrix}$
and,
$B = \begin{bmatrix} b_1 & b_2 & \dots & b_n \\ b_{n+1} & \dots & \dots & \dots \\ \dots & \dots & \dots & b_{n^2} \end{bmatrix}$

---
(Left side of spread)

# 10 Wednesday
then
$|C| = |A| + \begin{vmatrix} a_1 & a_2 & \dots & a_n \\ a_{n+1} & \dots & \dots & \dots \\ b_{2n+1} & \dots & \dots & b_{3n} \\ \dots & \dots & \dots & \dots \\ a_{n^2-n+1} & \dots & \dots & a_{n^2} \end{vmatrix} + \dots$

Proof not required.
Verification
for $n=2$ and $3$ is given. For all orders the method remains Same.
$\begin{vmatrix} a_1 & a_2 & a_3 & \dots & a_n \\ a_{n+1} & a_{n+2} & \dots & \dots & \dots \\ b_{2n+1} & b_{2n+2} & \dots & \dots & \dots \\ c_{3n+1} & \dots & \dots & \dots & \dots \\ \dots & \dots & \dots & \dots & C_{n^2} \end{vmatrix}$

$|C| = \begin{vmatrix} a_1 & a_2 & a_3 & \dots & a_n \\ a_{n+1} & a_{n+2} & \dots & \dots & \dots \\ b_{2n+1} & b_{2n+2} & \dots & \dots & \dots \\ c_{3n+1} & \dots & \dots & \dots & \dots \\ \dots & \dots & \dots & \dots & C_{n^2} \end{vmatrix} + \dots$

$\begin{vmatrix} a_1 & a_2 & \dots & a_n \\ a_{n+1} & \dots & \dots & \dots \\ a_{n^2} \end{vmatrix}$
$\begin{vmatrix} a_1 & a_2 & \dots & a_n \\ b_{n^2-n+1} & \dots & \dots & b_{n^2} \end{vmatrix} - (i)$


# 11 Thursday
For $n=2$, we've
$|C| = \begin{vmatrix} c_1 & c_2 \\ c_3 & c_4 \end{vmatrix}$
$= \begin{vmatrix} a_1+b_1 & a_2+b_2 \\ a_3+b_3 & a_4+b_4 \end{vmatrix}$
$= \begin{vmatrix} a_1 & a_2 \\ a_3+b_3 & a_4+b_4 \end{vmatrix} + \begin{vmatrix} b_1 & b_2 \\ a_3+b_3 & a_4+b_4 \end{vmatrix}$
$= \begin{vmatrix} a_1 & a_2 \\ a_3 & a_4 \end{vmatrix} + \begin{vmatrix} a_1 & a_2 \\ b_3 & b_4 \end{vmatrix} + \begin{vmatrix} b_1 & b_2 \\ a_3 & a_4 \end{vmatrix} + \begin{vmatrix} b_1 & b_2 \\ b_3 & b_4 \end{vmatrix}$
or $|C| - |A| = \begin{vmatrix} a_1 & b_2 \\ a_3 & b_4 \end{vmatrix} + \begin{vmatrix} b_1 & a_2 \\ b_3 & a_4 \end{vmatrix}$
Hence for $n=2$, (1) is true.

For $n=3$, $|C| = \begin{vmatrix} c_1 & c_2 & c_3 \\ c_4 & c_5 & c_6 \\ c_7 & c_8 & c_9 \end{vmatrix} = \begin{vmatrix} a_1+b_1 & a_2+b_2 & a_3+b_3 \\ a_4+b_4 & a_5+b_5 & a_6+b_6 \\ a_7+b_7 & a_8+b_8 & a_9+b_9 \end{vmatrix}$
$= \begin{vmatrix} a_1 & a_2 & a_3 \\ a_4+b_4 & a_5+b_5 & a_6+b_6 \\ a_7+b_7 & a_8+b_8 & a_9+b_9 \end{vmatrix} + \begin{vmatrix} b_1 & b_2 & b_3 \\ a_4+b_4 & a_5+b_5 & a_6+b_6 \\ a_7+b_7 & a_8+b_8 & a_9+b_9 \end{vmatrix}$
$= \begin{vmatrix} a_1 & a_2 & a_3 \\ a_4 & a_5 & a_6 \\ a_7+b_7 & a_8+b_8 & a_9+b_9 \end{vmatrix} + \begin{vmatrix} a_1 & a_2 & a_3 \\ b_4 & b_5 & b_6 \\ c_7 & c_8 & c_9 \end{vmatrix} + \begin{vmatrix} b_1 & b_2 & b_3 \\ a_4 & a_5 & a_6 \\ c_7 & c_8 & c_9 \end{vmatrix} + \dots$
$= |A| + \begin{vmatrix} a_1 & a_2 & a_3 \\ a_4 & a_5 & a_6 \\ b_7 & b_8 & b_9 \end{vmatrix} + \begin{vmatrix} a_1 & a_2 & a_3 \\ b_4 & b_5 & b_6 \\ c_7 & c_8 & c_9 \end{vmatrix} + \begin{vmatrix} b_1 & b_2 & b_3 \\ b_4 & b_5 & b_6 \\ b_7 & b_8 & b_9 \end{vmatrix}$ (error in handwriting: $c_7, c_8, c_9$ should be $a/b$)

---
(Left side of spread)

# 12 Friday
Thus (1) is true for $n=3$.
Similarly it can be shown that (1) is true for all $n \in N$.

Theorem 4: If $A$ is a $(m \times n)$ matrix $AA^T$ is conformable So does $A^T A$ and both $AA^T$ and $A^T A$ are square matrices of order $m$ and $n$ respectively. (Proof is obvious)
Thus determinant of $AA^T$ and $A^T A$ is obtainable. We know $|AB| = |A||B|$ when both $A$ and $B$ are square matrices of same order. The eq$^n$ $|A A^T| = |A| |A^T|$ also holds under certain conditions even if $A$ is not a square matrix.
To be contd.

# Chapter 4: Puzzles
# 1: Fifteen's Puzzle
squares 1 to 15
It is a $4 \times 4$ grid with nos. 1 to 15 placed on it along with an empty place.
| 1 | 2 | 3 | 4 |
|---|---|---|---|
| 5 | 6 | 7 | 8 |
| 9 | 10 | 11 | 12 |
| 13 | 14 | 15 | |
Fig 1.

As a startup, the position of no. 15 and no. 14 is interchanged. The solver is asked to make it straight. As is obvious, the sqs. can be slided into the vacant position to start.
In this chapter we'll denote sq. no. $x$ as $[x]$* and the positions by $A_1, A_2, B_3$ etc. (Re Fig 1)
This puzzle has 4 rows $(R_1, R_2, R_3, R_4)$ and 4 columns $(C_A, C_B, C_C, C_D)$ or simply $(A, B, C, D)$.

Rectangle of importance (subgrid)
Suppose we're considering only a definite portion of the grid form which is in the form of a sub-grid. Say for eg. The subgrid may be the rectangle consisting $B_2, B_3, C_3, D_3, D_2, B_2$ as squares. Since this subgrid has 3 columns and 2 rows its order is $2 \times 3$.

---
(Left side of spread)

# 15 Monday
Moreover to denote a subgrid it is enough to write the position of any two non-adjacent corners. For eg. in the above eg., the subgrid can be denoted as $S(B_2, D_3)$ or $S(D_2, B_3)$.
A subgrid may also consist of only one row or one column. In that case only the endpoints of the subgrid may be mentioned. For eg. $S(B_2, B_4)$ represents a vertical subgrid consisting of $B_2, B_3, B_4$.

Subgrid of motion/progression -
To each $[x]$ of the grid there's a unique rectangle (subgrid) on each move which is called the rect. of prog. $S_x$ for that move $[x]$ in that move. In that rectangle, $[x]$ can move either clockwise or anticlockwise.
$S_x$ is defined as the smallest subgrid consisting of $[x]$ at one corner and $[ ]$ at the opposite corner. The other elements of $S_x$ are of no importance. For eg. $S_1$ may look like
| | B | C | D |
|---|---|---|---|
| 2 | 4 | 15 | 1 |
| 3 | | 3 | 2 |

The elements in $B_2, C_2, C_3$ and $D_2$ are

# 16 Tuesday
of no importance. But since $D_2$ is $[1]$, so $B_3$ (opposite corner) must be $[ ]$ if $S(D_2, B_3)$ is a subgrid of progression for $[1]$.
$S_n$ is the smallest subgrid in which $[x]$ can move without disturbing the position of other elements outside the subgrid.

Distance between two positions*
let $(i, j)$ be a position in the grid. This implies the position of $i^{th}$ row and $j^{th}$ column. (Remember $A$ is $1^{st}$, $B$ is $2^{nd}$ col. and so on).
Then the shortest distance between $(i_1, j_1)$ and $(i_2, j_2)$ indicates the shortest route by which $[x]$ located at $(i_1, j_1)$ can reach $(i_2, j_2)$ provided it is free to do so. Let this distance be denoted by $k_m$. Let us find the expression for $k_m$.
Now from $(i_1, j_1)$ to reach the $(i_2, j_1)$, $[x]$ has to move $|i_1 - i_2|$ places. Then from $(i_2, j_1)$ to reach $(i_2, j_2)$ it has to move $|j_1 - j_2|$ places. Hence total no. of places to move from $(i_1, j_1)$ to $(i_2, j_2)$
$= k_m = |i_1 - i_2| + |j_1 - j_2|$
This is the shortest distance.

* Distance bet. two points $P$ and $Q$ is defined as the no. of places moved by $[x]$ to reach $Q$ from $P$.

# 17 Wednesday
$1999$ But it may not be possible to reach $Q(i_2, j_2)$ from $P(i_1, j_1)$ in the shortest route. It may take $[x]$ to move through a larger route to reach $Q$ from $P$.
Here's a very useful theorem regarding this :-
Theorem 1 :- If $k$ is the distance of any route from $P$ to $Q$ and $k_m$ is the distance of shortest route from $P$ to $Q$, then $k - k_m$ is an even no.

Proof: Suppose $[x]$ is at $P$. Now it wants to come back at $P$. It cannot do so in only one move. Because in the first move, it can advance in any direction and in the $2^{nd}$ move it will come back at $P$ from the new position. Thus to reach back in whatever way we want, a step for advance must be complimented by another step ($2^{nd}$) in the reverse direction. Thus total no. of steps to comeback at $P$ from $P$ must be a multiple of 2, i.e an even no. It is the same when we reach $Q$ from $P$. Suppose we've reached $Q$ in the shortest route possible taking $k_m$ steps. Now remove the $k_m^{th}$ step. Then $[x]$ is one step behind $Q$. From here let this position be $R$. Then from we can

---
(Right side of spread)

again reach $R$ in an even no. of steps, say $2m$. Now if we add the $k_m^{th}$ step between any of the extra $2m$ steps we'll reach $Q$ instead of $R$ such that no. of steps is $k_m + 2m$. Similarly if we at first remove $k_m^{th}, (k_m-1)^{th} \dots (k_m-n)^{th}$ steps and add them in the extra $2m$ steps we'll again reach $Q$ in $k_m + 2m$ steps. If we consider $k$ is the total no. of steps, we've $k = k_m + 2m$
or $k - k_m = 2m$ = an even no.
Hence Proved.

Symbols that'll be used for different steps
| Symbol | Step |
| :--- | :--- |
| i) $\uparrow$ | up one position |
| ii) $\downarrow$ | down one position |
| iii) $\rightarrow$ | right one position (clockwise) |
| iv) $\leftarrow$ | left one position (anticlockwise) |

1) Clockwise and anticlockwise movement
(i) If $\rightarrow$ is followed by $\downarrow$ and preceeded by $\uparrow$, the movement is clockwise.
(ii) If $\leftarrow$ is followed by $\uparrow$ and preceeded by $\downarrow$, the movement is clockwise.
(iii) $\downarrow \rightarrow \uparrow$ is anticlockwise
(The symbols in order denote the route)

(iv) $\uparrow \leftarrow \downarrow$ is anticlockwise.

# 19 Friday
$1999$ Now let's suppose that $[x]$ is at $P(i_1, j_1)$ and we've to move it to $Q(i_2, j_2)$
We can only do it when we've the blank space to move to. let the blank space be at $R(i_3, j_3)$. Then the smallest subgrid containing $P, Q$ and $R$ is called the one in which we can make movements without disturbing elements outside the subgrid.
For eg. (i) let $P(1, 3)$, $Q(2, 2)$ and $R(3, 1)$. Then the subgrid $S$ will look like
| | 1 | 2 | 3 |
|---|---|---|---|
| 1 | | P | |
| 2 | | Q | |
| 3 | R | | |

ii) if $P(1, 2)$, $Q(2, 3)$, $R(1, 3)$ then
$S =$
| | 2 | 3 |
|---|---|---|
| 1 | P | R |
| 2 | | Q |

We can easily see that in such subgrids (We'll denote it by $S(P, Q, R)$ where $R$ is the blank space position) atleast one of $P, Q$ or $R$ has to occupy a corner position. It is because there are 2 extreme rows and 2 extreme columns. If there is none of $P, Q$ and $R$ in any of the extreme row/column, it can be removed as $S$ is smallest. Thus $P, Q$ and $R$ together occupy all 4 extreme rows & columns. But since they are three in no. atleast one of them is present in both extreme row & column i.e. at a corner position.

---
(Right side of spread)

# Chapter 5
# Fermat's last Theorem (My proceedings) (Integers)

Let $a, b, c$ be three natural nos. and $P$ be a prime no. $> 2$ satisfying $a^P + b^P = c^P$. We've to prove such triplets of $a, b, c$ do not exist.
Here $a^P + b^P = c^P$
$\Rightarrow \Delta(a^P + b^P) = \Delta(c^P)$
$\Rightarrow \Delta(a+b) = \Delta(c)$ ... (0) ($\because \Delta(a^P) = \Delta(a)$)
or, $P = F(a+b-c)$
or, $a+b = c+Pq$ --- (1), $q \in Z$

Also, $a^P + b^P = (a+b)(a^{P-1} - a^{P-2}b + \dots + b^{P-1})$
We know if $(a^{P-1} - a^{P-2}b + \dots + b^{P-1})$ is divided by $a+b$, remainder $= P b^{P-1} = P a^{P-1}$

$\therefore c^P = (a+b) (k(a+b) + P b^{P-1})$ --- (2), $k \in Z$

Now $(a+b), b^{P-1} \in P$, since if it had a common factor, that means both $a$ and $b$ have a common factor in themselves and so does $c$ and we'll get a new set of triplets upon division by that factor. Thus we must assume that $a, b$ and $c$ are relatively prime.
Thus $d \rightarrow R(a+b) + P(b^{P-1})$ is coprime to $(a+b)$ if not $P = F(a+b)$

# 22 Monday
$1999$ Thus for $\Delta(a+b) = \Delta$
or, $\Delta(c) = \Delta$ ($\because \Delta(a+b) = \Delta(c)$)
or, $P = F(c)$ ... (3)

Again, $c^P - a^P = b^P$
or, $(c-a) (k_1(c-a) + P a^{P-1}) = b^P$ ... (4)
Also $\Delta(c-a) = \Delta(b)$
if again $\Delta(c-a) = \Delta$
$\Rightarrow \Delta(b) = \Delta$
or both $c$ and $b$ and hence $a$ has common factor as $P$ which contradicts our assumption. Also $c^P - a^P = b^P$ takes the original form if $a$ is replaced by $-d$.
Thus $P = F(a+b)$ results in contradiction.
Thus we can proceed by thinking $P \neq F(a+b)$

$\therefore (a+b) \rightarrow (\frac{c^P}{a+b}) \in P$ ... (5)

Thus if $m = F(a+b)$
then $m \neq F(\frac{c^P}{a+b})$

But $m^P = F(c^P)$
Thus $m^P = F(a+b)$
Similarly we can argue for other factors of $a+b$.
Thus $a+b = m^P$ in general
such that $(m \rightarrow \frac{c}{m}) \in P$

---
(Right side of spread)

But $P = F(a+b-c)$
$= F(m^P - m \cdot \frac{c}{m})$
$= F(m(m^{P-1} - \frac{c}{m}))$
$= F(\frac{c}{m} - 1)$ ($\because P \neq F(m) \text{ and } P=F(m^{P-1}-1)$)
$= F(c-m)$
To be contd.

# By applying Biot Savart's Law, prove that magnetic field due to a current carrying straight conductor of finite length is given by
$B = \frac{\mu_0}{4\pi} \cdot \frac{I}{a} (\sin \phi_1 + \sin \phi_2)$
where $\phi_1$ and $\phi_2$ are the angles which the lines joining the observation point with the two ends of the conductor make with the normal to the conductor from the observation point.

# 24 Wednesday
$1999$ Biot Savart's law,
$dB = \frac{k I dl \sin \theta}{r^2}$ --- (1)
where $I$ is the current flowing through conductor,
$k = \frac{\mu_0}{4\pi}$
$dl$ is an elementary portion in the conductor,
$\theta$ is the angle made by the line joining $P$ and $dl$ with AB.
and $r$ is the length of PC
where $C$ is the midpoint of $dl$.


$\angle OPC = \theta - \frac{\pi}{2}$
($\because \angle OPC + \frac{\pi}{2} + (\pi - \theta) = \pi$)

---
(Right side of spread)

Consider the elementary portion $PCR$.
Let $RC = dl$
and $CM = du$ where $CM \perp PR$ (produced)
$\therefore \frac{du}{r} \approx \sin d\theta \approx d\theta$ ... (2)

Also $\angle CRM = \theta + d\theta$
$\therefore \frac{du}{dl} = \sin(\theta + d\theta) = \sin \theta + \cos \theta d\theta$ ... (3)
or $du = dl \sin \theta + \cos \theta d\theta dl$
$d\theta dl$ can be neglected.
$\therefore du = dl \sin \theta$ ... (4)
or $r d\theta = dl \sin \theta$ ... (5)

$\therefore dB = \frac{k I r d\theta}{r^2} = \frac{k I d\theta}{r}$ from (1)

Also $\frac{a}{r} = \cos(\theta - \frac{\pi}{2}) = \sin \theta$
$\therefore dB = \frac{k I}{a} \sin \theta d\theta$

Now total magnetic field due to AB can be found by integrating $dB$ and do in proper limits.

# 26 Friday
$1999$ $\theta$ at $B$ is $\frac{\pi}{2} - \phi_2$ and at $A$ is $\frac{\pi}{2} + \phi_1$
$\therefore B = \int dB = \int_{\frac{\pi}{2}-\phi_2}^{\frac{\pi}{2}+\phi_1} \frac{kI}{a} \sin \theta d\theta$
$= \frac{kI}{a} [-\cos \theta]_{\frac{\pi}{2}-\phi_2}^{\frac{\pi}{2}+\phi_1}$
$= \frac{kI}{a} (\sin \phi_1 + \sin \phi_2)$

Similarly magnetic field due to OB can be obtained as $\frac{kI}{a} \sin \phi_2$
$\therefore$ Total magnetic field due to AB is $\frac{kI}{a} (\sin \phi_1 + \sin \phi_2)$
$= \frac{\mu_0}{4\pi} \frac{I}{a} (\sin \phi_1 + \sin \phi_2)$
Hence proved.

If $AB$ is infinitely long, $\phi_1, \phi_2 \approx \frac{\pi}{2}$
$\therefore B = \frac{\mu_0}{4\pi} \cdot \frac{I \cdot 2 (\sin \frac{\pi}{2})}{a}$
$= \frac{\mu_0}{4\pi} \cdot \frac{2I}{a}$

---
(Right side of spread)

# Chapter 4 Contd.
Let $S(P, Q, R)$ be a such a subgrid.
Let $P(i_1, j_1), Q(i_2, j_2), R(i_3, j_3)$. Then if $S$ is an $(m \times n)$ subgrid, then $m$ and $n$ are given by,
$m = \max (|i_1 - i_2|, |i_1 - i_3|, |i_2 - i_3|)$
$n = \max (|j_1 - j_2|, |j_2 - j_3|, |j_1 - j_3|)$

Obviously the no. of rows/columns must be equal to the biggest difference.
To be contd.

# Chapter 1 Contd.
Let $q$ be any no. Let $P_1$ and $P_2$ be two prime nos. such that $P_1 + P_2 = 2q$ (Acc. to Goldbach's conjecture, such pair exists for every no. $q$) Then, lets find $\frac{r_1}{r_2}$ where
$r_1 = q^{\frac{P_1-1}{2}} R_{P_1}$
$r_2 = q^{\frac{P_2-1}{2}} R_{P_2}$

Now since $P_2 = 2q - P_1$
Case I: if $q$ is odd,
Since $P_2 = 2q - P_1 \Rightarrow ^P R_q = q - ^{P_1} R_q$
If $q^{\frac{P_1-1}{2}} R_{P_1} = r_1 = (-1)^{\frac{(q-1)(2P_1+q-1)}{8} + S_1}$
and $r_2 = (-1)^{\frac{(q-1)(2P_2+q-1)}{8} + S_2}$

Then $<S_2> = <\frac{q-1}{2} + S_1>$

# 29 Monday
$1999 \therefore \frac{r_2}{r_1} = (-1)^{\frac{n(P_2^2 - P_1^2)}{8}} (\dots <S_2-S_1> = <\frac{q-1}{2}>)$
where $n = q-1$
$= (-1)^{n \frac{(P_1+P_2)(P_1-P_2)}{8}} \cdot (-1)^{\frac{q-1}{2}}$
$= (-1)^{n \cdot \frac{2q \cdot m}{8}} (2^{n+1}m - 2P_2)$ ($\because P_1 + 2q - P_2$)
$= (-1)^{n \cdot 2q \cdot m \frac{(2^n m - P_2)}{8}}$

Now $m$ is odd and $2^n m - P_2$ is odd.
$\therefore \frac{r_2}{r_1} = (-1)^{n \cdot 2^{n-1}} = (-1)^{\frac{n \cdot q}{2m}} = (-1)^{\frac{nq}{2}}$
If $n=1$, $\frac{r_2}{r_1} = -1$, If $n > 1$, $\frac{r_2}{r_1} = 1$
Thus $\frac{r_2}{r_1} = (-1)^{\frac{q}{2}}$ ... (ii)

Generalization -
1) If $q$ is any no. such that $P_1 - P_2 = 2mq$ then to find $\frac{r_2}{r_1}$

Case I :- If $q$ is odd, $m$ is even
We've $\frac{r_2}{r_1} = (-1)^{\frac{(q-1)(P_1-P_2)}{4}} = (-1)^{\frac{m(q-1)}{4}}$

---
(Right side of spread)

$\therefore \frac{r_2}{r_1} = (-1)^{\frac{n(P_2^2 - P_1^2)}{8}}$
$= (-1)^{\frac{n(P_1+P_2)(P_1-P_2)}{8}}$
$= (-1)^{n \cdot \frac{2q(m)}{8} (2^{n+1}m - 2P_2)}$ ($\because P_1 = 2q - P_2$) (error in handwriting: should be $P_1 = 2q - P_2$, substituting $P_1 - P_2 = 2q - 2P_2$)
$= (-1)^{\frac{n \cdot 2q \cdot m(2^n m - P_2)}{8}}$

Case II :- If $q$ is even, say $q = 2^n a$
$\therefore r_1 = (-1)^{\frac{(P_1^2-1)}{8} + \frac{(a-1)(a+2P_1-1)}{8} + S}$
$r_2 = (-1)^{\frac{K(P_2^2-1)}{8} + \frac{(a-1)(2P_2+a-1)}{8} + S}$

# 31 Wednesday
$1999$ $\frac{r_2}{r_1} = (-1)^{\frac{n(P_1+P_2)(P_1-P_2)}{8} + \frac{(a-1)(P_1-P_2)}{4}}$
$= (-1)^{\frac{nmq(mq+2P_2)}{8} + \frac{mq(a-1)}{4}}$
$= (-1)^{\frac{mq(nmq+2nP_2+2a-1)}{8}}$
$= (-1)^{m \cdot 2^{n-1} \frac{(a n m \cdot 2^n + nP_2 - a + 1)}{2}}$

Alternate proof :-
1. To prove that if $q_{r_1} = ^r a_1 Q_q$
and $q_r = ^r a_1 R_q$
then $<\sum_1^{\frac{q-1}{2}} (q_{r_1})> = <\sum_1^{\frac{q-1}{2}} (q_r)> + <(\frac{q^2-1}{8})a_1>$

Denote LHS by $S_1$ and RHS by $S_2$
Now, $q \cdot q_1 + a_1 = a_1$
$q \cdot q_2 + a_2 = 2a_1$
...
$q \cdot q_{\frac{q-1}{2}} + a_{\frac{q-1}{2}} = (\frac{q-1}{2}) a_1$
$\therefore q S_1 + S_2 = (\frac{q^2-1}{8}) a_1$
$\therefore <q S_1> = <S_2 + (\frac{q^2-1}{8}) a_1>$
$\Rightarrow <S_1> = <S_2 + (\frac{q^2-1}{8}) a_1>$
(as $q$ is odd)

---
(Right side of spread)

If $a_1$ is even, $a_1(\frac{q^2-1}{8})$ is even.
$\therefore <S_1> = <S_2>$
This was exactly as obtained earlier.
2. $S_{^2 R_q} = \frac{1}{2} (\frac{q^2-1}{8})$, i.e. $\Delta(S_1) = \Delta(\frac{1}{2} (\frac{q^2-1}{8}))$
$= \Delta(\frac{-1}{8n})$
where $G = F(a_m - m)$

Proof :-
$S_2 = a_1 + a_2 + \dots + a_{\frac{q-1}{2}}$
$\therefore \Delta(S_2) = \Delta(\frac{1}{r} (a_1 r_1 + a_2 r_2 + \dots + a_{\frac{q-1}{2}} r_{\frac{q-1}{2}}))$
$= \Delta(\frac{1}{r} (1 + 2 + \dots + \frac{q-1}{2}))$
($\because \Delta(a_m r) = \Delta(m)$)
$= \Delta(\frac{1}{r} (\frac{q^2-1}{8}))$
$= \Delta(\frac{-1}{8r})$

Alter :- We've $q S_1 + S_2 = a_1 (\frac{q^2-1}{8})$
$\therefore \Delta(q S_1 + S_2) = \Delta(a_1 (\frac{q^2-1}{8}))$
or, $\Delta(S_2) = \Delta(\frac{1}{r} (\frac{q^2-1}{8})) (\because \Delta(q) = \Delta(r))$
$= \Delta(\frac{-1}{8r})$

# 2 Friday
$1999$ Note: has the similar meaning as $^m R_{a_1} + ^q R_{a_1} = a_1 + ^{q(m+1)} R_{a_1}$
Proof: $q(a_1-1) R_{a_1} = -q R_{a_1} = a_1 - ^q R_{a_1}$
$\Rightarrow ^q m R_{a_1} > a_1 - ^q R_{a_1}$
$\Rightarrow ^q m R_{a_1} + ^q R_{a_1} > a_1$
Now $\Delta(^q m R_{a_1} + ^q R_{a_1}) = \Delta(^q(m+1) R_{a_1})$
$\Rightarrow a_1 = F(^q m R_{a_1} + ^q R_{a_1} - ^{q(m+1)} R_{a_1})$
Since $a_1 < ^q m R_{a_1} + ^q R_{a_1} < 2a_1$
$^q m R_{a_1} + ^q R_{a_1} - ^{q(m+1)} R_{a_1} = a_1$

or, $^q m R_{a_1} + ^q R_{a_1} = a_1 + ^{q(m+1)} R_{a_1}$ ... (1)
Also, $^q m R_{a_1} - ^{q(m+1)} R_{a_1} = a_1 - ^q R_{a_1} > 0$
$^q m R_{a_1} > ^{q(m+1)} R_{a_1}$ ... (2)
Now let $^q R_{a_1} = r \therefore ^{r(m+1)} R_{a_1} + a_1 - r$
$\Rightarrow ^q m R_{a_1} + r > ^{r(m+1)} R_{a_1}$
$\Rightarrow ^q m R_{a_1} - ^{q m} > ^{r(m+1)} R_{a_1} - ^{r(m+1)}$

$\therefore$ Now $a_1 - ^{rm} R_{a_1} > a_1 - ^{r(m+1)} R_{a_1}$
$\Rightarrow ^{r(m+1)} R_{a_1} > ^{rm} R_{a_1}$
$= ^{rm} R_{a_1} + 1$

---
(Right side of spread)

$\therefore$ When $f_m = ^q R_{a_1} + 1$
when $^{r(m+1)} R_{a_1} > ^{rm} R_{a_1} + 1$
Lets denote $^{rn} R_{a_1}$ by $t_n$.
Then if $g_0, g_1, \dots, g_{r-1}$ be the frequency distribution of $t_n$, i.e. $t_n = i$ occurs $g_i$ times
then, for $n = g_0 + 1$, $t_n = 1 = t_{n-1} + 1$
for $n = g_0 + g_1 + 1, t_n = 2 = t_{n-1} + 1$
... for $n = g_0 + g_1 + \dots + g_m + 1$, $t_n = m+1 = t_{n-1} + 1$
$\therefore$ for $m = a_1-1$, however, the formulae fails.
Thus $f_t$ where $t = g_0 + g_1 + \dots + g_m, m \neq a_1-1$
$= ^q R_{a_1} + 1 = Q+1$

Again in our present context,
$S_1 = \frac{Q a_1 (a_1-2)}{8} + K$
where $K = \sum t g_t$, such that $f_t = Q+1$ and $t$ is odd
If $t = \sum_0^i g_i$, $f_t = Q+1$ (as obtained earlier)
Since, $q$ is odd and $a_1$ is even
$r$ is odd.
Since $t \le \frac{a_1}{4} - 1$, we've
$i < \frac{r-1}{2}$ ($\because g_0 + g_1 + \dots + g_{\frac{r-3}{2}} + \frac{1}{2} g_{\frac{r-1}{2}} = \frac{a_1}{2}$ if $r$ is odd)

# 21 Monday
$\dots \therefore S_0 + S_1 + \dots + S_{\frac{r-3}{2}} \le \frac{a_1}{2} - 1$
$= \frac{1}{2} (a_1 - 2 \delta_{\frac{r-1}{2}})$
$i=0$ to $\frac{r-3}{2}$
$K = \sum_{i=0}^{\frac{r-3}{2}} (\sum_0^i \delta_i)$ --- (3)
$S_1 = a_1 (a_1-2) + \sum_{i=0}^{\frac{r-3}{2}} (\sum_0^i \delta_i)$
Now $\frac{a_1 (a_1-2)}{8}$ is even as $\frac{a_1}{2} \in N$.
and $a_1-2$ is even
$\therefore S_1 = \sum_{i=0}^{\frac{r-3}{2}} (\sum_{m=0}^i \delta_m) + \frac{a_1(a_1-2)}{8}$

where $\delta_i$ is the frequency of $i$.
$n \ ^q R_{a_1}$ to be equal to $i$.
$K = \sum_{i=0}^{\frac{r-3}{2}} (\sum_{m=0}^i \delta_m) = (\frac{r-1}{2}) \delta_0 + (\frac{r-3}{2}) \delta_1 + \dots + \delta_{\frac{r-3}{2}}$
$= \sum_{m=0}^{\frac{r-3}{2}} \delta_m (\frac{r-1}{2} - m)$
$= \frac{r-1}{2} (\sum_{m=0}^{\frac{r-3}{2}} \delta_m) - \sum_{m=0}^{\frac{r-3}{2}} (m \delta_m)$
$= \frac{r-1}{2} (\sum \delta_m) - \sum_{m=0}^{\frac{r-3}{2}} m \delta_m$
$= (\frac{r-1}{2}) (a_1 - \delta_{\frac{r-1}{2}}) - (\frac{r-1}{4})(a_1 - \delta_{\frac{r-1}{2}})$

---
(Right side of spread)

# 20 Tuesday
Now $\sum_{m=0}^{\frac{r-3}{2}} (m \delta m) = \sum_{n=1}^{\frac{a_1}{2}} q_n$
Where $q_n = \ ^n R_{a_1}$
and $r(t+1) a_1 > \frac{r-3}{2} = r t a_1$
Obviously $t = \delta_0 + \delta_1 + \dots + \delta_{\frac{r-3}{2}}$
$= \frac{1}{2} (a_1 - \delta_{\frac{r-1}{2}})$
$\therefore K = (\frac{r-1}{4}) (a_1 - \delta_{\frac{r-1}{2}}) - \sum_{n=1}^{\frac{1}{2} (a_1 - \delta_{\frac{r-1}{2}})} (\ ^n R_{a_1})$

Now since $\delta_{\frac{r-1}{2}}$ is even, we've $\delta_{\frac{r-1}{2}} = a_1 Q_r$ if R.H.S is even
$= a_1 Q_r + 1$, if R.H.S is odd
We denote $\frac{1}{2}(a_1 - \delta_{\frac{r-1}{2}}) = m$ (a known quantity)
$\therefore K = m(\frac{r-1}{2}) - \sum_{n=1}^m (\ ^n R_{a_1}) \dots (4)$
where $r = \ ^q R_{a_1}$

A very important theorem :-
If $\triangle (r_m) = \triangle (\frac{m}{a_1})$
And then $<\sum_{m=1}^{q-1} r_m> = <\sum_{m=1}^{q-1} a_m>$

# 23 Wednesday
$1999$ i.e. if $S_1 = r_1 + r_2 + \dots + r_{\frac{q-1}{2}}$
and $S_2 = a_1 + a_2 + \dots + a_{\frac{q-1}{2}}$
then $<S_1> = <S_2>$
Proof: We've $r_n = \ ^{na_1} R_q$ and $a_n = \ ^{na_1} R_q$
$q = F(n a_1 - a_n)$
$\Rightarrow 2 F(n r_1 a_1 - a_n r_1)$
$\Rightarrow F(a_n r_1 - n)$ ($\because a_1 r_1 = \ ^q R_{a_1} = 1$)
$\therefore r_{a_n} = n$
Thus if $r_m = k$, then $a_k = m$
Now let $a_1, a_2, \dots a_{\frac{q-1}{2}}$. Among them say $t$ nos. $(a_m)'s$ are $> \frac{q-1}{2}$. Then $q-a_m \le \frac{q-1}{2}$
$\therefore$ let's denote $b_m$ by a no. such that
$b_m = a_m$ if $a_m \le \frac{q-1}{2}$
$= q - a_m$, if $a_m > \frac{q-1}{2}$
Thus $<S_2> = <q t + (b_1 + b_2 + \dots + b_{\frac{q-1}{2}})>$ *
Now obviously $b_1, b_2, \dots, b_{\frac{q-1}{2}}$ consists
Since $b_m \le \frac{q-1}{2}$ always.

---
(Right side of spread)

# 22 Thursday
all the nos. from $1$ to $\frac{q-1}{2}$.
$\therefore b_1 + b_2 + \dots + b_{\frac{q-1}{2}} = 1 + 2 + \dots + \frac{q-1}{2} = \frac{q^2-1}{8}$
$\therefore <S_2> = <\frac{q^2-1}{8} + q t> \dots (1)$
Now $r_{b_m}, r_{b_2}, \dots$ . Now, $b_m = a_m$, if $a_m \le \frac{q-1}{2}$
$= a_{q-m}$, if $a_m > \frac{q-1}{2}$
($\because q - a_m = a_{q-m}$)
$\therefore r_{b_m} = r_{a_m} = m$, if $a_m \le \frac{q-1}{2}$
$= r_{a_{q-m}} = q-m$, if $a_m > \frac{q-1}{2}$
where $1 \le m \le \frac{q-1}{2}$

Now total no. of $m$ for which $a_m > \frac{q-1}{2}$ is $t$.
$\therefore <r_{b_1} + r_{b_2} + \dots + r_{b_{\frac{q-1}{2}}}> = <r_1 + r_2 + \dots + r_{\frac{q-1}{2}}>$
$= <q t + (1 + 2 + \dots + \frac{q-1}{2})>$ ($\because m \text{ varies from } 1 \text{ to } \frac{q-1}{2}$)
or $<S_1> = <q t + \frac{q^2-1}{8}> \dots (2)$
from (1) and (2) we get $<S_1> = <S_2>$
Hence proved.

# 25 Friday
$1999$ Hence from now on we can Write
$q^{\frac{P-1}{2}} R_p = (-1)^{\frac{(q-1)(2P+q-1)}{8} + S - \frac{(q-1)}{2} S_{a=1}}$
where $S = r_1 + r_2 + \dots + r_{\frac{q-1}{2}}$
where $r_1 = \ ^P R_q$
Also all the properties that were obtained for $a$, will be applicable for $r_1$ also.
Now $S_1 = <\sum_1^{\frac{q-1}{2}} q_n> + <\sum_1^{\frac{q-1}{2}} a_n> + <(\frac{q^2-1}{8}) a_1>$
as in the case of $a_1$.
Now $S = \ ^n R_q + ^{2n} R_q + \dots + ^{n(\frac{q-1}{2})} R_q$
$= \ ^P R_q + ^{2P} R_q + \dots + ^{P(\frac{q-1}{2})} R_q$
Now let $S_1 = \ ^P Q_q + ^{2P} Q_q + \dots + ^{P(\frac{q-1}{2})} Q_q$
$\therefore q S_1 + S = \sum_{m=1}^{\frac{q-1}{2}} (q \ ^{Pm} Q_q + \ ^{Pm} R_q)$
$= \sum_{m=1}^{\frac{q-1}{2}} P m = P(1 + 2 + \dots + \frac{q-1}{2})$
$= P(\frac{q^2-1}{8})$
$\therefore <q S_1 + S> = <P(\frac{q^2-1}{8})>$
or, $<S_1> = <S + \frac{q^2-1}{8}> \dots (1)$

---
(Right side of spread)

# 24 Saturday
Now $<8> = <q t + \frac{q^2-1}{8}> \dots (2)$
$\therefore <S_1> = <q t> = <t>$
$\therefore$ If $t$ is the no. of $m \le \frac{q-1}{2}$ such that $r_m > \frac{q-1}{2}$ then
$\Rightarrow <t> = <\ ^P Q_q + ^{2P} Q_q + \dots + ^{(\frac{q-1}{2}) P} Q_q>$

* We earlier used $t$ for $a_m > \frac{q-1}{2}$. But if we consider $r_m$ as $a_m$ and use $t$ as such we'll get the same expression for $S$ in terms of $t$
If we put $S_1 + \frac{q^2-1}{8}$ in place of $S$ in expression for $M$, we've
$<M> = <\frac{(q-1)(2P+q)}{8} + \frac{q^2-1}{8} + S_1>$
$= <\frac{(q-1)(P+q)}{4} + S_1>$
$\therefore q^{\frac{P-1}{2}} R_p = (-1)^{\frac{(q-1)(P+q)}{4} + S_1} \dots (4)$
where $S_1 = \ ^P Q_q + ^{2P} Q_q + \dots + ^{P(\frac{q-1}{2})} Q_q$

To be contd.

# 26 Monday
# Chapter 6
# Principle of Mathematical Induction in proving Theorems (An useful technique in Proving inequalities)

---
(Right side of spread)

# 27 Tuesday
1. To prove $\sum_{m=1}^n a_m \ge n (\prod_{m=1}^n a_m)^{\frac{1}{n}}$
where $a_m > 0$ i.e. $AM \ge GM$
$P(1)$ is obviously true (self explanatory)
let $P(k)$ be true.
$\sum_{m=1}^k a_m \ge k (\prod_{m=1}^k a_m)^{\frac{1}{k}}$ --- (1)
Let LHS be $k_1$, RHS be $k_2$ $\therefore k_1 \ge k_2$
Now $P(k+1)$ in terms of $k_1, k_2$ and $a = a_{k+1}$ is
$\frac{k_1 + a}{k+1} \ge (k_2^k a)^{\frac{1}{k+1}}$ --- (2)
This is to be proved for all values of $k_2$ and $a$.
In such problems, where we've two arbitrary variables ($k_2$ and $a$) related to each other in an inequality we adopt the following technique.
Here $k_1 \ge k_2 \therefore$ If we can prove
$\frac{k_2 + a}{k+1} \ge (k_2^k a)^{\frac{1}{k+1}}$, (2) is proved
For this let $c = k_2^k a$ and $y = \frac{k_2 + a}{k+1}$
We chose $c$ and $y$ as such that R.H.S $= f(c)$ and LHS $= g(y)$
Now we assume that $c$ remains same

# 28 Wednesday
$1999$ (i.e. it retains same value) as $y$ varies.
$\therefore c = k_2^k a \Rightarrow a = \frac{c}{k_2^k}$
$\therefore y = k_2 + \frac{c}{k_2^k}$ (correction: denominator should be $k+1$ based on context, but transcribed as written $k_2^k$ or similar)
Now $\frac{dy}{dk_2} = r + - \frac{r c}{k_2^{r+1}} = r (1 - \frac{c}{k_2^{r+1}})$ (where $r = \frac{1}{k+1}$?)
and $\frac{d^2 y}{dk_2^2} = r(r+1) \frac{c}{k_2^{r+2}} > 0$
as $(r, c, k_2) > 0$
$\therefore$ If $\frac{dy}{dk_2} = 0$, $c = k_2^{r+1}$
i.e. $y$ is minimum at $c = k_2^{r+1}$ and minimum value of $y$ is $k_2 r + \frac{k_2^{r+1}}{k_2^r}$
$= k_2 (r+1) = c^{\frac{1}{r+1}} (r+1)$
$\therefore y \ge (r+1) c^{\frac{1}{r+1}}$
$\Rightarrow \frac{y}{r+1} \ge c^{\frac{1}{r+1}}$
$\Rightarrow \frac{k_2 r + a}{r+1} \ge (k_2^k a)^{\frac{1}{r+1}}$ (using $k$ and $r$ mixed)

Thus for every value of $k_2^k a$, (2) is satisfied.
Thus (2) is satisfied for all values of $k_2$ and $a$.
$\therefore P(k+1)$ is true if $P(k)$ is true.

---
(Right side of spread)

# 29 Thursday
Thus $P(n)$ is true for all $n \in N$.
Hence proved.
Thus if an inequality is of the form $P(n) : f(a_1, a_2, \dots, a_n, n) \ge g(a_1, a_2, \dots, a_n, n)$ for all $n \in N$
we follow the following steps to prove by principle of MI :-
1) $P(1)$ is verified to be true.
2) Assume $P(r) : f(a_1, \dots, a_r, r) \ge g(a_1, \dots, a_r, r)$ to be true.
LHS is taken to be $k_1$ and RHS as $k_2$
$\therefore k_1 \ge k_2$ --- (1)
3) To Prove $P(r+1)$ is true, we find LHS and RHS in terms of $k_1, k_2$ and $a = a_{r+1}$
Let LHS $= \phi(k_1, a, r)$
RHS $= \psi(k_2, a, r)$
Now while proving $P(r+1)$, $r$ is constant
$\therefore$ LHS $= \phi(k_1, a)$, RHS $= \psi(k_2, a)$
$\therefore$ T.P. $\phi(k_1, a) \ge \psi(k_2, a)$
4) Now we choose $c$ and $y$ as such that $\phi(k_2, a) = t_1(y)$ and $\psi(k_2, a) = t_2(c)$

# 30 Friday
$1999$ 5) Then we assume $c$ to be constant while $y$ varies. $\therefore a = t_3(k_2)$
6) We find $\frac{dy}{dk_2}$ and $\frac{d^2 y}{dk_2^2}$ and equate $\frac{dy}{dk_2} = 0$ to find $c$ in terms of $k_2$ only.
For extreme value of $y$. Now $\frac{d^2 y}{dk_2} > 0$ implies minimum and otherwise maximum.
Thus $k_2 = t_4(c)$ for extreme value of $y$, and minimum that value of $y = t_5(c)$ which is found.
$y \ge t_5(c)$ depending on whether $y$ is minimum or maximum.
Thus $t_1(y) \ge t_1(t_5(c))$
or $\phi(k_2, a) \ge t_1(t_5(c))$
Then we prove $t_1(t_5(c)) \ge t_2(c) = \psi(k_2, a)$
Then $\psi_2(k_2, a) \le \phi(k_2, a) \le \phi(k_1, a)$ ($\because k_1 \ge k_2$)
For all values of $c$ above is proved. Thus $P(r+1)$ is true for all values of $k_1, k_2$ and $a$.
Thus $P(n)$ is true for all $n \in N$.

---
(Right side of spread)

# 1 Saturday
More Samples :-
2. To prove $P(n) : \sum_{m=1}^n \frac{1}{a_m} \ge \frac{n^2}{\sum_{m=1}^n a_m}$
i.e. $GM \ge HM$ for $n \in N$
Proof: $P(1)$ is true for obvious reasons.
Let $P(r)$ be true. $\sum_{m=1}^r \frac{1}{a_m} \ge \frac{r^2}{\sum_{m=1}^r a_m}$
or, $k_1 \ge k_2 \cdot (LHS = k_1, RHS = k_2)$ --- (1)
To prove, $P(r+1)$ is true.
i.e. $(k_1 + \frac{1}{a}) \ge \frac{(r+1)^2}{\frac{r^2}{k_2} + a}$
where $a = a_{r+1}$
Let $y = k_2 + \frac{1}{a}$ and $c = \frac{r}{k_2} + a \Rightarrow a = c - \frac{r}{k_2}$
$\therefore y = k_2 + \frac{1}{c - \frac{r}{k_2}}$
$\frac{dy}{dk_2} = 0$ gives $c = \frac{r+1}{k_2}$ at $y = k_2^{\frac{r+1}{r}}$ (minimum)
and $\frac{d^2 y}{dk_2^2} > 0$
$\therefore y_{min} = k_2 + \frac{k_2}{r} = k_2 (\frac{r+1}{r})$ (check calculation in source, handwritten text implies substitution)
or $\frac{r+1}{k_2 + \frac{1}{a}} \le (k_2^r a)^{\frac{1}{r+1}} \le \frac{(k_1^r a)^{\frac{1}{r+1}}}{k_2 + \frac{1}{a}}$
$(\because k_1 \ge k_2)$
Hence $P(r+1)$ is true.
$\therefore P(n)$ is true for all value of $n \in N$.

# 3 Monday
$1999$ 3. To prove $\frac{2n}{n-1} (\sum_{i \neq j}^n a_i a_j) \le (\sum_{m=1}^n a_m)^2$
for $n \in N$, $n > 1$
$P(2) : LHS = 4(a_1 a_2)$
$RHS = (a_1+a_2)^2$
obviously $LHS \le RHS$ if $(a_1, a_2) \in R$
Lets assume $P(r)$ is true.
$\therefore \frac{2r}{r-1} (\sum_{i \neq j}^r a_i a_j) \le (\sum_{m=1}^r a_m)^2$
Let $LHS = k_1$, $RHS = k_2$
$\therefore k_1 \le k_2$ --- (1)
To prove $P(r+1)$ is true.
Now LHS of $P(r+1)$
$= \frac{2(r+1)}{r} [\frac{r-1}{2r} k_1 + a (a_1 + a_2 + \dots + a_r)]$
where $a = a_{r+1}$
$= 2 \frac{r+1}{r} [ \frac{r-1}{2r} k_1 + a \sqrt{k_2} ]$
$RHS = (\sqrt{k_2} + a)^2$

To prove, $\frac{2(r+1)}{r} [\frac{r-1}{2r} k_1 + a \sqrt{k_2}] \le (\sqrt{k_2} + a)^2$ (ii)
We shall prove it by two ways, one by the new method and other by orthodox way.

---
(Right side of spread)

# 2 Sunday
New method :-
Let $y = \frac{2(r+1)}{r} [ \frac{r-1}{2r} k_2 + a \sqrt{k_2} ]$
$c = \sqrt{k_2} + a$ and let $c$ is constant while $y$ varies.
$a = c - \sqrt{k_2}$
and $\frac{da}{dk_2} = \frac{-1}{2\sqrt{k_2}}$
$\therefore y = \frac{r^2-1}{r^2} k_2 + \frac{2(r+1)}{r} \sqrt{k_2} (c - \sqrt{k_2})$
$= 2c \frac{r+1}{r} \sqrt{k_2} - k_2 (\frac{r+1}{r} + 1)$
$\therefore \frac{dy}{dk_2} = \frac{c}{r} \frac{r+1}{\sqrt{k_2}} - \frac{2r+1}{r}$
and $\frac{d^2 y}{dk_2^2} = \frac{-c(r+1)}{2 (k_2)^{\frac{3}{2}}} < 0$
$\therefore \frac{dy}{dk_2} = 0$ corresponds to maximum value of $y$.
$\therefore \frac{c}{\sqrt{k_2}} = \frac{2r+1}{r+1}$
or $c = \frac{2r+1}{r+1} \sqrt{k_2}$
or $y = (\frac{r-1}{r}) k_2 + 2x (\sqrt{k_2})^2 \frac{1}{x}$ (error in transcribing $x$ here, likely $a$)
$= (r+1) k_2$ (simplified)
$\therefore y \le \frac{r^2}{r+1} c^2$
or $\frac{r+1}{r^2} y \le c^2$

# 5 Wednesday
$1999$ or $\frac{r+1}{r^2} (\frac{r-1}{r} k_2 + 2a \sqrt{k_2}) \le (\sqrt{k_2} + a)^2$
Now $k_1 \le k_2$
$\therefore \frac{r+1}{r^2} (\frac{r-1}{r} k_1 + 2 a \sqrt{k_2}) \le \frac{r+1}{r^2} y \le (\sqrt{k_2} + a)^2$
$\therefore P(r+1)$ is true.
Hence $P(n)$ is proved for all $n \in N, n > 1$.

Orthodox method :-
Let $\frac{r+1}{r^2} (r-1) k_1 + 2 a r \sqrt{k_2} \le (\sqrt{k_2} + a)^2$
where ($\ge = \ge$ or $\le$)
$\therefore (r+1) ((r-1) k_1 + 2 a r \sqrt{k_2}) \le r^2 k_2 + a^2 r^2 + 2 a r^2 \sqrt{k_2}$
$\Rightarrow (r^2-1) k_1 + 2 a r^2 \sqrt{k_2} + 2 a r \sqrt{k_2} \le r^2 k_2 + a^2 r^2 + 2 a r^2 \sqrt{k_2}$
$\Rightarrow (r^2-1) k_1 \le r^2 k_2 + a^2 r^2 - 2 a r \sqrt{k_2}$
$\Rightarrow (r^2-1) k_1 \le (r^2-1) k_2 + (a r - \sqrt{k_2})^2$
i) $(r^2-1) (k_1 - k_2) \le (a r - k_2)^2$
Now $k_1 - k_2 \le 0$ and $(r^2-1) > 0$
and $(a r - k_2)^2 \ge 0$
$\therefore (r^2-1) (k_1 - k_2) \le (a r - k_2)^2$

---
(Right side of spread)

# 4 Tuesday
$\therefore (\le = \le)$
$\therefore P(r+1)$ is true.
Hence $P(n)$ is true for all $n \in N, n > 1$.

Principle of MI on $P(m, n), m, n \in N$
If a statement depends on two and not one parameter then Principle of MI tells that keeping $m$ constant say $= k$, if
i) $P(k, c)$ is true ($c$, if $P(m, n)$ for $n > c$)
ii) $P(k, r+1)$ is true when $P(k, r)$ is true.
then $P(k, n)$ is true for all $n > c, n \in N$.
Then if iii) $P(d, n)$ is true ($m > d$)
iv) $P(r+1, n)$ is true if $P(r, n)$ is true then
$P(m, n)$ is true for $m > d, n > c, (m, n) \in N$.

Similarly for three parameters, at first two are kept constant and the statement is proved for all values of third. Then the statement is proved for $2^{nd}$ keeping one constant and finally it is proved for all three. For higher no. of parameters, the procedure is same.

Principle of MI on $P(n), n \in Z$
The principle states that if
i) $P(1)$ is true
ii) $P(r)$ is assumed to be true
iii) $P(r+1)$ and $P(r-1)$ both are true on basis of assumption that $P(r)$ is true
then $P(n)$ is true for all $n \in Z$.

# 23 Friday
$1999$
* $P(n)$ must involve functions which are continuous in the given interval, $R$ in this case.

2) Principle of MI on $P(n), n \in R$
It states that if
1) $P(0)$ is true.
2) If $P(x+\Delta x)$ is true when $P(x)$ $\Delta x \to 0$ is true
3) It $P(n-\Delta x)$ is true when $P(x)$ is true.
$\Delta x \to 0$

For this generally It $P(\Delta x)$ is also assumed $\Delta x \to 0$
to be true, justifies lies in that $P(0)$ is true and $P(n)$ involves functions which are continuous at $n=0$.

e.g. Let $P(n) : \frac{d}{dx} (x^n) = n x^{n-1}$ for all $n \in R$.
LHS
1) $P(0) : \frac{d}{dx} (x^0) = \frac{d}{dx} (1) = 0$
RHS $= 0 \cdot x^{0-1} = 0$
$\therefore P(0)$ is true.
2) Let's assume $P(n)$ is true.
$\therefore \frac{d}{dx} (x^n) = n x^{n-1} \dots (i)$

To prove It $P(n+\Delta x)$ is true.
$\Delta x \to 0$
i.e. It $\Delta x \to 0$ $(\frac{d}{dx} (x^{n+\Delta x})) = \text{lt}_{\Delta x \to 0} ((n+\Delta x) x^{n+\Delta x-1})$

Now $\frac{d}{dx} (x^{n+\Delta x}) = \frac{d}{dx} (x^n \cdot x^{\Delta x})$

---
(Right side of spread)

# 24 Saturday
$= x^n \frac{d}{dx} (x^{\Delta x}) + x^{\Delta x} \frac{d}{dx} (x^n)$
As $P(n)$ is assumed to be true and $P(\Delta x)$ is true in the limiting case.
$\therefore \frac{d}{dx} (x^{n+\Delta x}) = \Delta x x^n \cdot x^{\Delta x-1} + x^n \cdot n x^{n-1}$
$= (n+\Delta x) (x^{n+\Delta x-1})$
$= RHS$
$\therefore P(n+\Delta x)$ is also true as $\Delta x \to 0$
Similarly $P(n-\Delta x)$ is true.
Thus by principle of MI, $P(n)$ is true for all $n \in R$.

# Short Note -> Conic Section

1. If a double-napped right circular cone, of semi-vertical angle $\alpha$ is cut by a plane making an angle $\theta$ with the axis of cone then the resulting intersection is called a conic section.

2. Also a conic section is a locus of a point $P$ in a plane such that ratio of its distances from a fixed point (focus) and fixed line (directrix) is always constant (ratio is denoted by $e$, called eccentricity)

# 26 Monday
$1999$
The two definitions seem to be totally different from each other but they're equivalent to each other. To prove it, lets first find the eqn of a double napped right circular cone with axis perpendicular to $xy$ plane. If we prove it for $xy$ plane, it is proved for all planes as all planes can be thought to be $xy$ plane with suitable adjustment of origin.
Let the vertex $O$ of the cone be at $O(\alpha, \beta, \gamma)$
Let $P$ be any point on the plane cone having coordinates $(x, y, z)$. Draw PM $\perp$ to axis of cone.
Then PM is on $(x, y)$ plane.
$M$ coordinates are $(\alpha, \beta, z)$.
$\therefore PM = \sqrt{(x-\alpha)^2 + (y-\beta)^2}$

Now $\frac{PM}{MO} = \tan \alpha$
$MO = z - \gamma$
$\therefore PM^2 = MO^2 \tan^2 \alpha$
$(x-\alpha)^2 + (y-\beta)^2 = (z-\gamma)^2 \tan^2 \alpha$

This is the eqn of right circular cone with axis $\parallel$ to $z$ axis and vertex at $O(\alpha, \beta, \gamma)$

---
(Right side of spread)

# 27 Tuesday
Now let $ax + by + cz + d = 0$ be a plane which cuts the right circular cone making angle $\theta$ with the axis.

Since axis $\parallel z$ axis,
$\therefore$ the plane makes $\angle \theta$ with $z$-axis.
$\therefore \sin \theta = \frac{c}{\sqrt{a^2+b^2+c^2}}$
($\because \sin \theta = \frac{al+bm+cn}{\sqrt{a^2+b^2+c^2}\sqrt{l^2+m^2+n^2}}$ and for $z$-axis $l=m=0, n=1$)

Solving for $c$,
$c = \tan \theta \sqrt{a^2+b^2}$
To find the intersection of cone and the plane, if $P(x, y, z)$ lies on the intersection it satisfies both the eq^n
$(x-\alpha)^2 + (y-\beta)^2 = (z-\gamma)^2 \tan^2 \alpha$ --- (i)
$ax + by + cz + d = 0$ --- (ii)
From (ii), $z = \frac{-d-ax-by}{c} = \frac{-d-ax-by}{\tan \theta \sqrt{a^2+b^2}}$
Putting value of $z$ in (i) and simplifying we get
$(x-\alpha)^2 + (y-\beta)^2 = \frac{(ax+by+d+c\gamma)^2}{\sqrt{a^2+b^2}} \frac{\tan^2 \alpha}{\tan^2 \theta}$ --- (iii)

Now for a conic with focus at $S(\alpha, \beta)$ and directrix at $ax+by+c=0$ and eccentricity $e$, eq^n is $(x-\alpha)^2 + (y-\beta)^2 = e^2 \frac{(ax+by+c)^2}{a^2+b^2}$

# 28 Wednesday
$1999$ it is same as eq^n (iii) with
$e = \frac{\tan \alpha}{\tan \theta}$ and $C = d + \gamma$

Thus both the definitions of conic lead to same equivalent eq^n.
Hence proved.
* Now, we know for $e=0$, conic is circle.
Now $e=0 \Rightarrow \frac{\tan \alpha}{\tan \theta} = 0$ or $\tan \theta = \infty$
$\Rightarrow \theta = \frac{\pi}{2}$

ii) For $e=1, \tan \alpha = \tan \theta$
$\Rightarrow \theta = \alpha$
iii) For $e>1, \tan \alpha > \tan \theta \Rightarrow \theta < \alpha$
iv) For $e<1, \tan \alpha < \tan \theta \Rightarrow \theta > \alpha$

Obviously ii) refers to parabola, iii) to hyperbola and iv) to ellipse
The end.

---
(Right side of spread)

# Chapter 7
# Zeta function
It is function $\zeta(x)$ defined as
$\zeta(x) = 1 + \frac{1}{2^x} + \frac{1}{3^x} + \dots \text{to } \infty$

Obviously for $x > 1$, $\zeta(x)$ is convergent. In this chapter, we'll denote $\zeta(x)$ by $S_x$ for simplicity.
A very important theorem :-
$S_x = \frac{1}{(1-\frac{1}{2^x})(1-\frac{1}{3^x})\dots(1-\frac{1}{p^x})\dots \infty}$
where $p$ is a prime no. and $x > 0$

Proof:
$S_x = 1 + \frac{1}{2^x} + \frac{1}{3^x} + \frac{1}{4^x} + \frac{1}{5^x} + \dots \infty$
$= 1 + \frac{1}{2^x} (1 + \frac{1}{2^x} + \frac{1}{3^x} + \dots) + \frac{1}{3^x} + \frac{1}{5^x} + \frac{1}{7^x} + \dots$
$\therefore S_x (1 - \frac{1}{2^x}) = 1 + \frac{1}{3^x} + \frac{1}{5^x} + \frac{1}{7^x} + \frac{1}{9^x} + \dots$
$= 1 + \frac{1}{3^x} (1 + \frac{1}{3^x} + \frac{1}{5^x} + \frac{1}{7^x} + \dots)$
$+ \frac{1}{5^x} + \frac{1}{7^x} + \frac{1}{11^x} + \frac{1}{13^x} + \dots$
$\therefore S_x (1 - \frac{1}{2^x}) (1 - \frac{1}{3^x}) = 1 + \frac{1}{5^x} + \frac{1}{7^x} + \dots$

# 30 Friday
$1999$ Thus in each case, we see that RHS is deprived of all previous prime nos. and the next prime no. can be taken common. Thus upto infinity RHS always stays the same.
$S_x (1-\frac{1}{2^x}) (1-\frac{1}{3^x}) (1-\frac{1}{5^x}) \dots = 1$
$\Rightarrow S_x = \frac{1}{\prod (1-\frac{1}{p^x})}$
Hence proved.

Aliter: We know for $x > 0$, $|\frac{1}{m^x}| < 1$
$\therefore \frac{1}{1-\frac{1}{m^x}} = 1 + \frac{1}{m^x} + \frac{1}{m^{2x}} + \dots + \infty$
(an infinite G.P with first term 1 and C.R. $\frac{1}{m^x}$)
$\therefore (\frac{1}{1-\frac{1}{2^x}}) (\frac{1}{1-\frac{1}{3^x}}) \dots (\frac{1}{1-\frac{1}{p^x}}) \dots$
$= (1 + \frac{1}{2^x} + \frac{1}{2^{2x}} + \frac{1}{2^{3x}} + \dots) (1 + \frac{1}{3^x} + \frac{1}{3^{2x}} + \dots) \dots$
Obviously in the overall expansion every term is a result of combination of
$\frac{1}{2^{m_1 x}}, \frac{1}{3^{m_2 x}}, \dots \frac{1}{p_n^{m_n x}} \dots$
where $m_i \ge 0$

---
(Right side of spread)

$\therefore$ That term $= \frac{1}{(2^{m_1} 3^{m_2} \dots p_n^{m_n} \dots)^x}$
Obviously, this is the general expression for any no. to the power $x$. i.e. any no. $t$ can be expressed as product of some powers of all the prime nos. if a prime no. $\neq F(t)$, its power is 0.
Thus the overall expansion is sum of $\frac{1}{t^x}$ where $t$ varies from 1 to $\infty$ including all natural nos.
$= 1 + \frac{1}{2^x} + \frac{1}{3^x} + \dots \infty$
$= S_x$
Hence proved.

To prove that if $P = a^2+b^2$
$= c^2+d^2$, $(a, b, c, d) \in Z$
then $P$ can be expressed as product of $m^2+n^2$ and $x^2+y^2$, $m^2+n^2 \neq 1$, $x^2+y^2 \neq 1$
i.e. $a = mx+ny$ -- (i) $(m, n, x, y) \neq 0$
$b = my-nx$ -- (ii)
$c = mx-ny$ -- (iii)
$d = my+nx$ -- (iv) derivable
We consider $P$ to be odd only because even is a
Proof: $a^2+b^2 = c^2+d^2$
$\Rightarrow a^2-c^2 = d^2-b^2$
$\Rightarrow (a+c)(a-c) = (d+b)(d-b)$
Now let $a$ and $c$ be odd and $b$ and $d$ be even.

# 3 Monday
$1999$ Hence $a+c$ and $b+d$ have 2 as a common factor.
Now if $a, b, c, d$ can be expressed as (i), (ii), (iii), (iv) then
$\frac{a+c}{b+d} = \frac{x}{y}$
Obviously $x^2+y^2 \le P$
Also $\frac{a+c}{b+d} = \frac{a+c}{b+d}$
If $x = \frac{a+c}{2}, y = \frac{b+d}{2}$
then $x^2+y^2 = \frac{a^2+b^2+c^2+d^2+2(ac+bd)}{4}$
Now let $\frac{a^2+b^2+c^2+d^2+2(ac+bd)}{4} \ge \frac{a^2+b^2}{1}$
$\Rightarrow (ac+bd) \ge a^2+b^2$ ($\because c^2+d^2 = a^2+b^2$)
Now $ac+bd = (mx+ny)(mx-ny) + (my-nx)(my+nx)$
$= m^2 x^2 - n^2 y^2 + m^2 y^2 - n^2 x^2$
$= (m^2-n^2)(x^2+y^2) \le (m^2+n^2)(x^2+y^2)$
$\Rightarrow m^2-n^2 \le m^2+n^2$ ($\because x^2+y^2 \ge 0$)
$\Rightarrow m^2-n^2 < m^2+n^2$ ($\because n \neq 0$)
$\Rightarrow x^2+y^2 < a^2+b^2$
where $x = \frac{a+c}{2}, y = \frac{b+d}{2}$
which is false.

---
(Right side of spread)

# 4 Tuesday
If $x = \frac{a+c}{k}, y = \frac{b+d}{k}$
where $k = HCF(a+c, b+d)$
Then $x^2+y^2 < a^2+b^2$
also $a+c = 2mx, b+d = 2my$
$HCF(a+c, b+d) = 2m$
Also $x^2+y^2 = F(a^2+b^2)$, hence
$a^2+b^2 = m^2+n^2$. Thus $P$ can be expressed as product of $x^2+y^2$ and $m^2+n^2$.
Hence proved.

Multiple theorem of Prime nos. in terms of exponent
Let $P$ be a prime no. and $a$ be a no. $\in C$
then $P = F(a)$, if and only if $^P E_{|a|} > 0$ and $^P E_{|a|} \in Q$. If $a = \frac{m}{n}$ then $^P E_{|m|} \ge ^P E_{|n|}$
$\therefore P = F(a) \iff ^P E_{|m|} \ge ^P E_{|n|}$ and $(^P E_{|m|}, ^P E_{|n|}) \in Q$

For eg. i) If $a = Pq, q \in Z$
then $^P E_{|a|} = ^P E_a \ge 0$
$\therefore P = F(a)$
ii) If $a = \frac{Pq}{r}, P=F(a)$, if $^P E_{Pq} > ^P E_r$
$\Rightarrow ^P E_{Pq} + 1 > ^P E_r$
$\Rightarrow ^P E_q \ge ^P E_r$
iii) If $a = \frac{q \sqrt{P}}{P \frac{1}{6}}$, $^P E_{q \sqrt{P}} \ge \frac{1}{2}$
and $^P E_{P \frac{1}{6}} = \frac{1}{6}$
$\therefore \frac{1}{2} > \frac{1}{6}, P=F(a)$ etc.

# 5 Wednesday
$1999$
So called vagueness about the multiple theorem can be removed by this concept, namely self contained entity. We define self contained entity as an algebraic function of an integer.
To understand this consider a prime no. say 5. This is a self contained entity or in short $S_1$.
In general if $P$ is a prime no. then $P^x$ where $x \in Q, x \neq 0$ is a self contained entity.
Other than prime nos. only three more self contained entities exist namely $\pi, e$ and $i$ and their exponents. Thus $\pi^x, e^x, i^x$ where $x \in Q$ are self contained entities.

Theorem - All expressions can be expressed as a function of one or more self entities.
Consider an Expression
$E = \sin(2^5 + i \log (\frac{72}{125}))$
Here $e^5 = S_1, i = S_2, 2^3 = S_3, 3^2 = S_4, 5^3 = S_5$
And $E = f(S_1, S_2, S_3, S_4, S_5)$

Thus we can see whatever the expression may be it can always be

---
(Right side of spread)

# 6 Thursday
expressed as function of one or more self-contained entities.

Self contained layers $(S_L)$ - It is a function ($\sin, \cos, \tan, \sec, \text{cosec}, \cot$, their inverses, $\log, e^x, a^x$) of $E$ where $E = \frac{S_1 S_2 S_3 \dots S_m}{S_{m+1} S_{m+2} \dots S_n}$
Thus $E' = \sin(e^{\frac{3}{2}} + \log(90))$
then $SL_1 = \log 90$

Generator of self-contained entity -
If $S = P^x, x \in Q, P \in \text{Prime}$ then $P$ is called the generator of $S$. It is denoted by $G_S$.
Thus if $S_1 = 5^2, S_2 = 2^5$
Then $G_{S_1} = 5, G_{S_2} = 2$
Exponent of $S$ is $x$ which is denoted by $E_S$.
Thus $E_{S_1} = 2, E_{S_2} = 5$
Thus, $S = (G_S)^{E_S}$

Multiple theorem in terms of self contained entities and layers -
If $E = \frac{S_1 S_2 S_3 \dots S_m}{S_1' S_2' \dots S_n'} \frac{SL_1 SL_2 \dots SL_k}{SL_1' \dots}$ and $G_{S_i} \neq G_{S_j}$ if $i \neq j$
then $P = F(E)$ if $G_{S_i} = P$ for a certain value $i$ in $[1, m]$ and $E_{S_i} > 0$

# 7 Friday
$1999$ $F_E = \frac{P_E}{F_E}$ in this case.
Condition If $E_1 = \frac{S_1 S_2 \dots S_m}{S_1' S_2' \dots S_n'}$
and $E_2 = \frac{S_1'' S_2'' \dots S_u''}{S_1''' \dots}$
then $P = F(E_1 \oplus E_2)$ iff
$P = F(E_1^a - E_2^a)$ where $a$ is the smallest integer such that $E_1^a, E_2^a \in Z$.

If $E_1, E_2, \dots, E_n$ are expressions as above be products of finite no. of self contained entities then for $P = F(E_1 + E_2 + \dots + E_n)$
we've $\Delta(E_1+E_2+\dots+E_n) = P$
$\Rightarrow \Delta(E_1+E_2+\dots+E_{n-1}) = \Delta(-E_n)$
$\Rightarrow \Delta((E_1+\dots+E_{n-1})^a) = \Delta((E_n)^a)$
such that $a \in Z, E_n^a \in Z$
we modify LHS and RHS in such a way such that after raising to integral powers and transposing for finite times all the additive terms have become integers. Then after final transposition of all terms to LHS if the resulting expression is a multiple of $P$, $E$ is a multiple of $P$.

Note :- 1) $P^x, x \notin Q$ is not a multiple of $P$.
2) Sum can be written as an algebraic function of $x$, i.e. as a sum of

---
(Right side of spread)

# 8 Saturday
of $E_1, E_2, \dots E_n$ where $E_i$ is product of finite SCs. Thus $\sin x$ and $\cos x$ and also other trigonometric $f^n$ can be tested for multiplicity.
3) The rule $\Delta(E_1) = \Delta(E_2) \Rightarrow \Delta(E_1 E_2)$ applies only when $a$ is prime.

Exponent Rule :- (For all nos.)
Let $a$ and $x$ be two nos. such that
$a = S_1 S_2 \dots S_m$
$x = S_1' S_2' \dots S_n'$
where say, $G_{S_i} = G_{S_i'}$, for $1 \le i \le k$.
$a = P_1^{e_1} P_2^{e_2} \dots P_k^{e_k} \cdot t_1$
$x = P_1^{f_1} P_2^{f_2} \dots P_k^{f_k} \cdot t_2$
where $(t_1 \to t_2) \in P$ and $b_i$ and $e_i$ are of same sign.
It is obviously that coprimity of two nos. means that no generator of $t_1$ is equal to a generator of $t_2$.
Now $^a E_x$ is a no. defined as $^a E_x = e$, such that $e$ is the smallest no. satisfying $\Delta(\frac{x}{a^e}) \neq 0$
i.e. $(a^e \to x) \in P$
Obviously, since $(t_2 \to t_1) \in P, (t_2 \to a) \in P$ and $t_2$ is the largest no. satisfying it,
$\therefore t_2 = \frac{x}{a^e}$
or, $e = \log_a (\frac{x}{t_2})$

# 10 Monday
$1999$ If $a$ is prime, $x = a^{e_1} t_2$ (say)
and $a^e = a^e$
$^a E_x = \log_a \frac{x}{t_2} = \log_a a^{e_1} = e_1$

Since $b_i \in Q, ^a E_x \in Q$ if $a$ is prime. But if $a$ is not prime,
$^a E_x \in R$, if $(a, x) \in R$

Properties of $^a E_x$ (without proof of theorem which are given in previous diary)
1) If $P_1, P_2, P_3 \dots P_n$ are the generators of $a$ which are also the generators of $x$, then
$^a E_x = \frac{1}{\log a} (^P E_x \log P_1 + ^{P_2} E_x \log P_2 + \dots + ^{P_n} E_x \log P_n)$

Proof: We've $a = P_1^{e_1} P_2^{e_2} \dots P_n^{e_n} t_1$
$x = P_1^{f_1} P_2^{f_2} \dots P_n^{f_n} t_2$
and $^a E_x = \log_a (\frac{x}{t_2})$
$= \log_a (P_1^{f_1} P_2^{f_2} \dots P_n^{f_n})$
$= \frac{1}{\log a} (f_1 \log P_1 + f_2 \log P_2 + \dots + f_n \log P_n)$
Now obviously, $^{P_i} E_x = f_i$ (since $P_i$ is prime)
Hence the result.

---
(Right side of spread)

# 11 Tuesday
2) $^a E_{x_1 x_2} = \frac{^a E_{x_1} + ^a E_{x_2}}{u}$
Proof: let $u_1 = P_1^{e_1} P_2^{e_2} \dots P_n^{e_n} t_3$
$\therefore ^a E_{u_1} = \log_a \frac{u_1}{t_3}$
$^a E_{u_1} = \log_a \frac{x_1}{t_2}$

Also $x_1 x_2 = P_1^{f_1+c_1} P_2^{f_2+c_2} \dots P_n^{f_n+c_n} t_2 t_3$
$\therefore ^a E_{x_1 x_2} = \log_a \frac{x_1 x_2}{t_2 t_3}$
$= \log_a \frac{x_1}{t_2} + \log_a \frac{x_2}{t_3}$
$= ^a E_{x_1} + ^a E_{x_2}$

Corollary -> i) $^a E_{\frac{x_1}{x_2}} = ^a E_{x_1} - ^a E_{x_2}$
ii) $^a E_{x^k} = k \ ^a E_x$, iii) $^a E_{x_1} = ^a E_{x_1 t}$ (if $a \to t \in P$)
3) $^a E_{x_1 + x_2} = ^a E_{x_1}$, if $^a E_{x_1} < ^a E_{x_2}$
$\ge ^a E_{x_1}$, if $^a E_{x_1} = ^a E_{x_2}$

Proof: let $^a E_{x_1} = e_1, ^a E_{x_2} = e_2$ where $e_1 < e_2$
Obviously $x_1 = a^{e_1} t_1, (t_1, t_2 \to a) \in P$
$x_2 = a^{e_2} t_2$
$\therefore x_1 + x_2 = a^{e_1} t_1 + a^{e_2} t_2$
$= a^{e_1} (t_1 + a^{e_2-e_1} t_2)$
Now $e_1 < e_2 \Rightarrow e_2 - e_1 > 0$
$\therefore a = F(a^{e_2-e_1} t_2)$, But $(a \to t_1) \in P$
$\therefore (a \to (t_1 + a^{e_2-e_1} t_2)) \in P$
($\because (a \to m) \in P \Rightarrow (a \to m + na) \in P$)

# 12 Wednesday
$1999$
If $e_1 = e_2$ and $e_2 - e_1 = 0$
$\Rightarrow x_1 + x_2 = a^{e_1} (t_1 + t_2)$
We can't say whether $(t_1 + t_2 \to a) \in P$ or not.
$\Rightarrow ^a E_{x_1+x_2} \ge e_1 = ^a E_{x_1}$
Hence proved.

Highest Common Factor ($HCF(a, b)$)
Let $a = P_1^{a_1} P_2^{a_2} \dots P_n^{a_n} t_1$
$b = P_1^{b_1} P_2^{b_2} \dots P_n^{b_n} t_2$
where $(t_1 \to t_2) \in P$
Then if $C_i = Min(a_i, b_i)$, for $1 \le i \le n$
$HCF(a, b) = P_1^{C_1} P_2^{C_2} \dots P_n^{C_n}$

If $S = \sum_{0 \le i < j \le n} \sum (i+j) f(C_i, C_j)$, where $C_i = \ ^n C_i$
and $f$ is a homogenous eq$^n$, i.e.
Interchange of $i$ and $j$ doesn't affect the function.
Then $S = n \sum_{0 \le i < j \le n} \sum f(C_i, C_j)$

Proof :- Obviously $\sum_{0 \le i < j \le n} \sum ()$ implies the summation of all possible combinations of $i$ and $j$ taken two at a time without repetition such that $i \neq j$. This can be easily seen.

---
(Right side of spread)

# 13 Thursday
For $i=0, j=1, 2, \dots n$
$= 1, j=2, 3, \dots n$
...
$= n-1, j=n$
Thus all possible combination is done.
No. of all possible combinations $= \ ^{n+1} C_2$
Now, consider the following two cases -
Case I: when $n$ is odd $\Rightarrow ^{n+1} C_2$ is odd even (crossed out)
No. of all possible combination $= \ ^{n+1} C_2$

There are two cases :-
1) If $i+j=n$, and 2) if $i+j \neq n$
Let no. of $i$ and $j$ satisfying (1) is $C$ and (2) is $\frac{n(n+1)}{2} - C$
$\therefore S = S_1 + S_2$ --- (i)
where $S_1$ corresponds to $\sum (i+j) f(C_i, C_j)$ where $i+j=n$
$\therefore S_1 = n \sum_{i+j=n} f(C_i, C_j)$
$\propto i < j \le n$
$i+j=n$

and,
$S_2 = \sum_{0 \le i < j \le n} \sum (i+j) f(C_i, C_j)$
$i+j \neq n$

Now, consider $i' = n-j, j' = n-i$
obviously $i' < j'$ ($\because j > i$)
Also $i' \neq i, j' \neq j$
$\therefore$ To the combination $i$ and $j$ there

# 14 Friday
$1999$ exists another pair $i', j'$ such that
$i' + j' = j' + i' = n$
Also $(i'+j') f(C_i', C_j')$
$= (2n-i-j) f(C_{n-j}, C_{n-i})$
$= (2n-i-j) f(C_i, C_j)$ ($\because C_{n-r} = C_r$ and $f$ is homogenous)
$\therefore (i+j) f(C_i, C_j) + (i'+j') f(C_i', C_j')$
$= 2n f(C_i, C_j)$ --- (ii)
But $f(C_i, C_j) \neq f(C_i', C_j')$
$= 2 f(C_i, C_j)$ --- (iii)

Since All these pairs of $i, j, i', j'$ constitute $S_2$ and
We have,
$S_2 = \sum \sum (i+j) f(C_i, C_j) + (i'+j') f(C_i', C_j')$
all possibilities
$= n \sum \sum f(C_i, C_j) + f(C_i', C_j')$
all possibilities (From (ii) and (iii))
$= n \sum_{0 \le i < j \le n} \sum f(C_i, C_j)$ (From (i))
$i+j \neq n$

---
(Right side of spread)

# 15 Saturday
$\therefore S_2 = S_1 + S_2$ (error in handwriting: intended $S = S_1 + S_2$)
$= n (\sum_{0 \le i < j \le n} \sum f(C_i, C_j))$
Hence, proved.

Corollary - If $S = \sum_{0 \le i < j \le n} \sum (i+j)^m f(C_i, C_j)$
then $S = n^m \sum_{0 \le i < j \le n} \sum f(C_i, C_j)$

Shorter proof :-
$S = \sum_{0 \le i < j \le k} \sum (i+j) f(C_i, C_j)$ --- (1)
$= \sum_{0 \le i < j \le n} \sum (n+i+n-j) f(C_{n-j}, C_{n-i})$
$= \sum_{0 \le i < j \le n} \sum (2n - (i+j)) f(C_i, C_j)$ --- (2)
($\sum a_i = \sum a_{n-i}$ and if $i < j$, $n-j < n-i$)
($\therefore C_{n-i} = C_i$ and $f(a, b) = f(b, a)$)

Adding (1) and (2), we get
$2S = 2n \sum_{0 \le i < j \le n} \sum f(C_i, C_j)$
$\Rightarrow S = n \sum_{0 \le i < j \le n} \sum f(C_i, C_j)$
Hence the result
The end

# 17 Monday
$1999$ Chapter 1 contd. Let $P$ be a prime no. and $m$ be a no. $< P$. Then in the frequency distribution of multiple R-series, we've to find the no. of frequencies with value $^P Q_{m+1}$.

Case I :- When $m$ is even,
let frequencies be $f_0, f_1, \dots f_{\frac{m}{2}-1}, f_{\frac{m}{2}}, \dots f_{m-1}$
Obviously $f_r = f_{m-1-r}$. Hence $f_0 = f_{m-1}, f_1 = f_{m-2}$
$\dots, f_{\frac{m}{2}-1} = f_{\frac{m}{2}}$
$\therefore f_0 + f_1 + \dots + f_{m-1} = \frac{P-1}{2}$ ($\because \sum f_i = \frac{P-1}{2}$)
$\Rightarrow LHS = \sum f_i / 2$
Now let $x$ denote $y$ denote the no. of frequencies* with value $Q$ and $Q+1$ respectively
where $Q = \ ^P Q_m$.
$\therefore Qx + (Q+1)y = P-1$ --- (i)
Also $x+y = \frac{m}{2}$ --- (ii) (Total no. of frequencies $= \frac{m}{2}$)
Solving, we get
$y = \frac{P - 1 - Qm}{2}$ (error in handwriting: intended $Qx + Qy + y = P-1 \implies Q(m/2) + y = P-1$)
(Wait, $x+y = m$ in full set, but here due to symmetry $m/2$? Let's follow the text)
$x+y = m/2 \cdot 2$ (Total no. of frequencies)
$= m$ (Wait, text says $= m/2$ in (ii))

Solving, we get
$y = \frac{P-1-Qm}{2}$
Now, $P - Qm = \ ^P R_m$
$\therefore y = \frac{\ ^P R_m - 1}{2}$

---
(Right side of spread)

# 18 Tuesday
Case II :- When $m$ is odd,
Here $f_0 = f_{m-1}, f_1 = f_{m-2}, \dots f_{\frac{m-3}{2}} = f_{\frac{m+1}{2}}$
but $f_{\frac{m-1}{2}}$ doesn't have a pair.
Also $f_0 + f_1 + \dots + f_{\frac{m-3}{2}} + f_{\frac{m-1}{2}} + \dots + f_{m-1} = P-1$
$\Rightarrow 2 \sum_{i=0}^{\frac{m-3}{2}} f_i + f_{\frac{m-1}{2}} = P-1$
$\Rightarrow \sum_{i=0}^{\frac{m-3}{2}} f_i = \frac{P-1-f_{\frac{m-1}{2}}}{2}$
$\therefore f_{\frac{m-1}{2}}$ must be even (as LHS, RHS $\in Z$)
Since $f_{\frac{m-1}{2}} = Q$ or $Q+1$, $\therefore f_{\frac{m-1}{2}} = Q$, if $Q$ is even
$= Q+1$, if $Q$ is odd
let from $0$ to $\frac{m-3}{2}$, $x$ and $y$ denote as earlier.
$\therefore Qx + (Q+1)y = \frac{P - 1 - f_{\frac{m-1}{2}}}{2}$
Subcase I :- $Q$ is even,
$Qx + (Q+1)y = \frac{P - 1 - Q}{2}$ --- (i)
Also, $x+y = \frac{m-1}{2}$ --- (ii)
Solving,
$y = \frac{P-1-Qm}{2} = \frac{\ ^P R_m - 1}{2}$
$\therefore z = 2y = \ ^P R_m - 1$

# 19 Wednesday
$1999$ Subcase II :- If $Q$ is odd,
Here, $Qx + (Q+1)y = \frac{P-1-(Q+1)}{2}$ --- (i)
$x+y = \frac{m-1}{2}$ --- (ii)
Solving, $y = \frac{P-Qm-1}{2}$
$= \frac{\ ^P R_m - 1}{2}$
$\therefore z = 2y+1$ ($1$ for $f_{\frac{m-1}{2}} = Q+1$)
$= \ ^P R_m - 1$
Thus we see, for all cases, we've
$z = \ ^P R_m - 1$
$\therefore$ No. of frequencies with value $= Q$
$= m - z$
$= m - \ ^P R_m + 1$
$= \ ^P R_m + 1$ (This seems wrong: $m- (^PR_m - 1) = m - ^PR_m + 1$. Wait, $^P R_m = P - Qm$. Let's stick to transcription).

Aliter :-
$f_0 + \dots + f_{m-1} = P-1$
Let $x$ and $y$ denote the same in $0$ to $m-1$.
$\therefore Qx + (Q+1)y = P-1$ --- (i)
$x+y = m$ --- (ii)
Solving $y = P - 1 - Qm$
$= \ ^P R_m - 1$ (for all $m$)

---
(Right side of spread)

# 20 Thursday
To prove that $f_m = f_{a-1-m}$ for frequency distribution of $\ ^q R_{a_1}$. (Here written as $\bullet a_n Q_q$)
We know $f_m = \ ^q Q_{a+k}$, where $k=0$, if $\ ^{qm} R_a \le a-r$
$k=1$, if $\ ^{qm} R_a > a-r$,
$r = \ ^q R_a$
Now $\ ^{qm} R_a = \ ^{rm} R_a$
$\therefore$ If $k=1$, $\ ^{rm} R_a > a-r = a - \ ^r R_a$ (Note: $^r R_a$ might be error for $r$)
$\Rightarrow r + \ ^{rm} R_a > a$
Now $\Delta(r + \ ^{rm} R_a) = \Delta(r+rm) = \Delta(r(m+1))$
$= \Delta(\ ^{r(m+1)} R_a)$
$\therefore r + \ ^{rm} R_a = a + \ ^{r(m+1)} R_a$
$\Rightarrow \ ^{r(m+1)} R_a = r(a - (a-m-1)) R_a = a - \ ^{r(a-m-1)} R_a$
$\therefore r + \ ^{rm} R_a = 2a - \ ^{r(a-1-m)} R_a$
$\Rightarrow \ ^{r(a-1-m)} R_a = a - r + a - \ ^{rm} R_a$
$= a - r + \ ^{r(a-m)} R_a$
$> a-r$
$\therefore$ If $\ ^{rm} R_a > a-r$, $\ ^{r(a-1-m)} R_a > a-r$
and hence $f_m = Q+1 \iff f_{a-1-m} = Q+1$
where $Q = \ ^q Q_a$
$\therefore$ If $f_m = Q, f_{a-1-m} \neq Q+1 = Q$
$\therefore f_m = f_{a-1-m}$
Hence proved.

# 21 Friday
$1999$ To prove $f_m = Q+k$,
where $k=0$, if $\ ^{qm} R_a \le a-r$
$= 1$, if $\ ^{qm} R_a > a-r$
Proof: In the multiple R-series of $a$ wrt $q$, when $\ ^{a(n+1)} R_q < \ ^{a(n+1)} Q_q$, we've
$\ ^{a(n+1)} Q_q = \ ^{an} Q_q + 1 = m$ (say)
$\therefore (a(n+1) R_q + f_m \cdot a) Q_q = m$ (correction: likely $\theta_q$)
(as no. of $n$ such that $\ ^{an} Q_q = m$ is $f_m$)
Now, $\ ^{a(Q+1)} R_q = \ ^{aQ+a} R_q = \ ^{q-r+a} R_q$
($\because aQ+r = q$)
$= a-r$ ($a<q \Rightarrow a-r < q$)
$\Rightarrow \ ^{a(Q+1)} Q_q = \ ^{aQ} Q_q + 1$ (since $a-r < a$) (text is confusing, transcribing as is)
$\dots$
Also let $n$ be a quotient breaker (Q.B.), i.e.
$\ ^{a(n+1)} R_q < \ ^{an} R_q$,
$\therefore n+f_m$ is also Q.B. where $m = \ ^{an} Q_q$
Let $\ ^{an} R_q = r_1$ and $\ ^{a(n+f_m)} R_q = r_2$
$\therefore$ let $r_2 = \ ^{r_1+m} R_a$
$\because \Delta(r_1+a f_m) = \Delta(\theta_q) = 1$ (This line is crossed out or heavily edited)
$\Rightarrow r_1 + a f_m \ge q \Rightarrow r_1 + a f_m = q + r_2$

---
(Right side of spread)

# 22 Saturday
as $r_1 + a f_m \cdot R_q = \Delta(r_1 + f_m) R_q = r_2$
$\therefore \Delta(r_1+a f_m) = \Delta(q+r_2)$
$\Rightarrow \Delta(r_1-q) = \Delta(r_2) \Rightarrow \Delta(r_2) = \Delta(r_1-r)$
$= \Delta(r_1+a r)$
$\therefore r_2 = \ ^{r_1+q(a-1)} R_a$
Let $q(a-1) = m \cdot \ ^{an_1} R_q \dots$ (text unclear, seems to be relating $r_2$ to $R_a$)
$\dots$
Now, if $f_k = Q+1$, we've
$\ ^{an_k} R_q + Qa < q < \ ^{an_k} R_q + a(Q+1)$
$\Rightarrow \ ^{an_k} R_q < \ ^q R_a = r$
Now $\ ^{an_k} R_q = \ ^{km} R_a$, $m = \ ^r a - r$
$\therefore \Rightarrow r > \ ^{k(a-r)} R_a$
$\Rightarrow r > a - \ ^{kr} R_a$
$\Rightarrow \ ^{kr} R_a > a-r$
Thus $f_m = Q+1$, if $\ ^{rm} R_a > a-r$.
Hence proved.

Note: Obviously $n_1 = f_0+1, n_2 = f_0+f_1+1$
$\dots n_k = f_0+f_1+\dots+f_{k-1}+1$
We've $\ ^{a n_k} R_q = \ ^{k(a-r)} R_a$
$\therefore a (\sum_0^{k-1} f_i + 1) R_q = \ ^k a - \ ^{kr} R_a$

# 24 Monday
$1999$ let $\sum_0^k a_i b_i = S$
as $\ ^a R_q = a - \ ^{ak} R_a$
Also $\ ^{as} Q_q = k$
$\therefore a S = q \cdot \ ^{as} Q_q + \ ^{as} R_q$
$= q k + a - \ ^{qk} R_a$
$= a(q k \cdot Q_a + 1)$
$\Rightarrow S = \ ^{qk} Q_a + 1 / \ ^{qk} Q_a$

We know, $f_t = $ where $t = f_0 + f_1 + \dots + f_m$, $m < a-1$
$= Q+1$, where $f_0$ is frequency dist. of $\ ^r n$ wrt $a$
$\therefore \sum_0^m f_i = \ ^{r_1(m+1)} Q_a$, where $r_1 = \ ^a R_r$
Clearly, Since $m$ varies from $0$ to $a-2$,
$t$ can attain $a-1$ values.
$\therefore f_t$ where $t = \ ^{r_1(m+1)} Q_a, 0 \le m < a-1$
$= Q+1$.
Also $\sum_{i=0}^m f_i - \sum_{i=0}^{m-1} f_i = f_m$
$\Rightarrow \ ^{\ b(m+1)} Q_a - \ ^{bm} Q_a = f_m$

---
(Right side of spread)

# 25 Tuesday
A very important theorem :-
$\sum_{i=0}^k a_i Q_b = k n - \sum_{i=0}^n b_i Q_a$ --- (i)
where $n = \ ^{ak} Q_b \oplus 1, 0 < k < b$

Proof: $n = \ ^{ak} Q_b \oplus 1$
$\Rightarrow \frac{ak - \ ^{ak} R_b}{b} \le n \le \frac{ak - \ ^{ak} R_b}{b} + 1$
$\Rightarrow ak - r \ge bn - 1$ (where $r = \ ^{ak} R_b$)
$\Rightarrow k \ge \frac{bn+r-1}{a}$ ($\because r < b \Rightarrow r-1 < b$)
$\therefore \frac{bn+r-1}{a} < \frac{b(n+1)}{a}$. Also $\frac{bn+r-1}{a} \ge \frac{bn Q_a}{a}$
$\therefore \ ^{bn} Q_a \le k < \ ^{b(n+1)} Q_a$

Let $k = \ ^{bn} Q_a + m$
Now, $\ ^{bn} Q_a = f_0 + f_1 + \dots + f_{n-1}$
$\sum_{i=0}^k \ ^a_i Q_b = \sum_{i=0}^{f_0+f_1+\dots+f_{n-1}+m} \ ^a_i Q_b$
$= \sum_{i=0}^n \ ^{a_i} Q_b = S$ (say)

Thus $S = 0 \cdot f_0 + 1 \cdot f_1 + \dots + (n-1) f_{n-1} + n m$
as $^a i$ occurs $f_a$ times and $\ ^a_i Q_b = k$ occurs $f_k$ times. (Wait, confusing notation $^a_i Q_b$, likely means quotient of $a \cdot i$ by $b$. Written as $^a_i Q_b$ or $a i Q_b$)
Now $f_m = \ ^{b(m+1)} Q_a - \ ^{bm} Q_a$

# 26 Wednesday
$1999$ $\therefore S = 1 (\ ^{2b} Q_a - \ ^b Q_a) +$
$2 (\ ^{3b} Q_a - \ ^{2b} Q_a) +$
$\dots$
$(n-1) (\ ^{nb} Q_a - \ ^{b(n-1)} Q_a) + nm$
$= - (\ ^b Q_a + \ ^{2b} Q_a + \dots + \ ^{b(n-1)} Q_a)$
$+ n (\ ^{nb} Q_a) - n \cdot \ ^{nb} Q_a + nm$ (check algebra)
$= n (\ ^{nb} Q_a + m) - \sum_{i=1}^n \ ^{bi} Q_a$
$= nk - \sum_{i=0}^n \ ^{bi} Q_a$
Hence proved.

$n = \ ^{ak} Q_b \oplus 1$
$\therefore \ ^{ak} Q_b \le n \le \ ^{ak} Q_b + 1$
$\Rightarrow b \cdot \ ^{ak} Q_b < bn \le b \cdot \ ^{ak} Q_b + b$
$\Rightarrow ak - r \le bn \le ak - r + b$ (where $r = \ ^{ak} R_b$)
$\Rightarrow k \le \frac{bn+r}{a}$ and $k \ge \frac{b(n-1)+r}{a}$ (error in handwriting? $bn \le ak - r+b \implies ak \ge bn+r-b \implies k \ge \frac{bn+r-b}{a}$)
$\therefore \frac{b(n-1)+r}{a} \le k \le \frac{bn+r}{a}$
$\Rightarrow \frac{bn - (b-r)}{a} \le k \le \frac{bn+r}{a}$
or $\ ^{bn} Q_a \le k < \ ^{b(n+1)} Q_a$
This is the original condition

---
(Right side of spread)

# 27 Thursday
Corollary - $a \sum_{i=1}^k \ ^{ai} R_b + b \sum_{i=1}^n \ ^{bi} R_a$
$= \frac{(ak \cdot bn)^2 + a k + b^2 n}{2}$ (This equation looks complex, let's trace: $\sum a_i R_b = \sum (a i - b \cdot a_i Q_b)$)
This can be obtained by multiplying both sides by $ab$ and using the relation $a \cdot \ ^b_i R_a = b_i - b \cdot \ ^b_i R_a$.

To find $n$ in term of $k$
let $n = f(k)$
Case I :- let $f(k) = n$ and $f(k+1) = n$
$\sum_{i=1}^k \ ^a_i Q_b + \sum_{i=1}^n \ ^b_i Q_a = kn \dots (i)$
and $\sum_{i=1}^{k+1} \ ^a_i Q_b + \sum_{i=1}^n \ ^b_i Q_a = (k+1)n \dots (ii)$
$\therefore \ ^{a(k+1)} Q_b = n$ (Subtracting (i) from (ii))

Case II :- If $f(k+1) = n+1$.
Since $\ ^{bn} Q_a \le k < \ ^{b(n+1)} Q_a$
and $\ ^{b(n+1)} Q_a \le k+1 < \ ^{b(n+2)} Q_a$
Hence, obviously $k < \ ^{b(n+1)} Q_a \le k+1$
or, $\ ^{b(n+1)} Q_a = k+1$
Now $\sum_1^{k+1} \ ^a_i Q_b + \sum_1^{n+1} \ ^b_i Q_a = (n+1)(k+1) \dots (iii)$
Subtracting (i) from (iii), we've
$a(k+1) Q_b + \ ^{b(n+1)} Q_a = k+1 + n$
or $n + (k+1) = k + 1 + n$ ($\because \ ^{b(n+1)} Q_a = k+1$)

# 28 Friday
$1999$ Thus in both cases, $n = \ ^{a(k+1)} Q_b$.
Mutual remainder series $<(a, b) R_m>$
$<(a, b) R>$ is called the mutual remainder series (M.R) such that $R_1 = b, R_2 = a$ and $R_{m+1} = \ ^{R_m} R_{R_{m-1}}$, if $m \ge 2$
$\therefore R_3 = \ ^b R_a, R_4 = \ ^a R_{(\ ^b R_a)}$ and so on.
Always $a \le b$
In a similar way, Mutual quotient series (M.Q) denoted by $<(a, b) Q>$ is defined as
$Q_1 = b, Q_2 = a$ and $Q_{m+1} = \ ^{R_{m-1}} Q_{R_m}, m \ge 2$
Thus $R_{m-1} = Q_{m+1} R_m + R_{m+1}$
Obviously, M.R. series terminates after $R_m$ becomes $0$ after which it oscillates becoming $0$ and $HCF(a, b)$ again and again. Thus no. of terms in M-R series is $n$ if $R_n = HCF(a, b)$, $n \ge 2$, equality holds if $a = F(b)$.

Now eq$^n$ (i) becomes,
$k n - \sum_{i=1}^n b_i Q_a = \sum_{i=1}^k a_i Q_b$
$= \sum_{i=1}^k \ ^{b_i} R_a Q_b$ (Wait, $\sum a_i Q_b$? Let's look at the summation. $\sum_{i=1}^k \ ^{a_i} Q_b$. The text has $\sum \ ^{R_2 i} Q_{R_1} + \sum \ ^{R_3 i} Q_{R_2}$)
(Text is getting messy here. Let's transcribe the Mutual Remainder series part clearly first)

---
(Right side of spread)

# 29 Saturday
where $k_2 = \ ^{a(k_1+1)} Q_b$
Here $\ ^a_i Q_b = \ ^a_i R_2 + R_3$ (from $a=R_2, b=R_1$)
$= \ ^a \cdot \ ^{b_a} Q_{b_a} + \ ^b R_a = b$ (Too messy. Let's stick to the $S_m$ definition)
Now, $S_m = \sum_{i=1}^{k_m} \ ^{R_m \cdot i} Q_{R_m}$
where $k_m = \ ^{R_m (k_{m-1}+1)} Q_{R_{m-1}}$
$\therefore$ (i) becomes
$S_1 + S_2 = k_1 k_2$
($\because Q_3 R_2 + R_3 \dots Q_3 R_2 = Q_3 i + \ ^{R_3 i} Q_{R_2}$)
$\Rightarrow S_1 + S_2 + Q_3 \frac{k_2 (k_2+1)}{2} = k_1 k_2 \dots (i)$
Similarly, we can write
$S_2 + S_3 + Q_4 \frac{k_3 (k_3+1)}{2} = k_2 k_3 \dots (ii)$
$S_3 + S_4 + Q_5 \frac{k_4 (k_4+1)}{2} = k_3 k_4 \dots (iii)$
$S_{n-2} + S_{n-1} + Q_n \frac{k_{n-1} (k_{n-1}+1)}{2} = k_{n-2} k_{n-1} \dots (k-2)$
where $R_n = 1$
Adding all the eq$^n(S)$, we get
(P.T.O)

# 31 Monday
$\sum_{i=1}^{k_1} \ ^a i Q_b + \sum_{i=1}^{n_1} \ ^b i Q_a = k_1 n_1$
where $k_2 = \ ^{R_m(k_1+1)} Q_{R_{m-1}}$
Here $\ ^a i Q_b = \ ^a i R_2 + R_3$ (from $a=R_2, b=R_1$)
$= \ ^a \cdot \ ^{b_a} Q_{b_a} + \ ^b R_a = b$ (text unclear/crossed out)

Now, $S_m = \sum_{i=1}^{k_m} \ ^{R_m \cdot i} Q_{R_m}$
where $k_m = \ ^{R_m (k_{m-1}+1)} Q_{R_{m-1}}$
$\therefore$ (i) becomes
$S_1 + S_2 = k_1 k_2$
($\because Q_3 R_2 + R_3 \dots Q_3 R_2 = Q_3 i + \ ^{R_3 i} Q_{R_2}$)
$\Rightarrow S_1 + S_2 + Q_3 \frac{k_2 (k_2+1)}{2} = k_1 k_2 \dots (i)$
Similarly, we can write
$S_2 + S_3 + Q_4 \frac{k_3 (k_3+1)}{2} = k_2 k_3 \dots (ii)$
$S_3 + S_4 + Q_5 \frac{k_4 (k_4+1)}{2} = k_3 k_4 \dots (iii)$
$S_{n-2} + S_{n-1} + Q_n \frac{k_{n-1} (k_{n-1}+1)}{2} = k_{n-2} k_{n-1} \dots (k-2)$
where $R_n = 1$
Adding all the eq$^n(S)$, we get

---
(Right side of spread)

# 1 Tuesday
$= (-1)^{\frac{(q-1)(q+1)}{8} + S} \dots \sum \frac{P-1}{2} q_i Q_p$
where $S = \sum_{i=1}^{\frac{P-1}{2}} q_i Q_p$
$q^2-1$ is always even
$\therefore q^{\frac{P-1}{2}} R_p = (-1)^{\sum_{i=1}^{\frac{P-1}{2}} [q_i Q_p]}$
$\therefore \frac{P^2-1}{8} + \sum_{i=1}^{\frac{P-1}{2}} (q^2 R_p)$
Toprove :- $q^{\frac{P-1}{2}} R_p = (-1)^{\frac{P^2-1}{8} + \sum_{i=1}^{\frac{P-1}{2}} [\frac{q i}{P}]}$ for all $0 < q < P$

Proof :- Case I: If $q$ is odd
LHS $= q^{\frac{P-1}{2}} R_p = (-1)^{\sum a_i Q_p}$
(From here on, we'll write $\sum$ as $\sum_1^{\frac{P-1}{2}}$ only)
$= (-1)^{q \sum q_i \theta_p} = (-1)^{q \sum i + \sum q_i R_p}$
$= (-1)^{\frac{P^2-1}{8} + \sum q_i R_p}$ = RHS

Case II: If $q$ is even,
We've $P-q$ is odd.
Also, $\ ^q Q_p R_p = (P-q)^{\frac{P-1}{2}} R_p \cdot (-1)^{\frac{P-1}{2}}$
$= (-1)^{\frac{P^2-1}{8} + \frac{P^2-1}{8} + \sum \pi (P-q) i R_p} (-1)^{\frac{P-1}{2}}$
$= (-1)^{\frac{P-1}{2} + \frac{P^2-1}{8} + \sum \pi q i R_p}$
$= (-1)^{\frac{P(P-1)}{2} + \frac{P^2-1}{8} + P \sum (1) + \sum q_i R_p}$
$= (-1)^{\frac{P^2-1}{8} + \sum q_i R_p}$
$= RHS$
Hence proved for all $q \in [1, P-1]$

# 2 Wednesday
Also, $(-1)^{\frac{P^2-1}{8} + \sum q_i R_p}$
$= (-1)^{\frac{P^2-1}{8} + q \sum i - P \sum q_i Q_p}$
$= (-1)^{\frac{(P^2-1)(q-1) + \sum q_i Q_p}{8}}$
$= (-1)^{(q-1)(\frac{P^2-1}{8}) + (P-1)n + \sum_{i=1}^{n} \frac{P_i Q_q}{2} (q(\frac{P-1}{2}) Q_p)}$ (unclear equation)
where $n^* = q(\frac{P-1}{2}) Q_p$

Any of these expressions can be used to find $q^{\frac{P-1}{2}} R_p$.

* To prove If $2^{\frac{P-1}{2}} R_p = -1$, $^2 N_p = P-1$
Proof: We know, if $m^{\frac{P-1}{2}} R_p = P-1$, then $^m N_p \neq P-1$ only if $^m N_p = 2^a q$, $q$ is odd and $\frac{P-1}{2^a}$ is odd, i.e. $^P E_2 = a$
This is because $^m N_p = F(P-1)$. $\therefore$ If $^m N_p = 2^a q$, $2^a q = F(P-1)$ or $q = F(\frac{P-1}{2^a})$. Now if $q$ is odd, $2^a q \neq F(\frac{P-1}{2})$ i.e. $2^a q \neq F(\frac{P-1}{2})$.
This is possible only if $2^a \neq F(\frac{P-1}{2})$ as $q=F(\frac{P-1}{2})$.
$\frac{P-1}{2^a}$ is odd.
Now, $2^{\frac{P-1}{2}} R_p = (-1)^{\frac{P^2-1}{8}}$.
If LHS $= P-1$, then $\frac{P^2-1}{8} = \frac{(P-1)(P+1)}{8}$ is odd.
let $P \oplus 1 = 4a \therefore a$ is odd.
Case I: If $\oplus = +$, then $4 \neq F(P-1)$

---
(Right side of spread)

# 3 Thursday
$\therefore P-1$ is odd. Thus $^P E_2 = 1$
$\Delta (\frac{P-1}{2} C_n) = \Delta (\frac{(-1)^n}{2^{2n-1}} \ ^{2n-1} C_{n-1}) = \Delta ((-1)^n 2^{2n} C_n)$
Proof: LHS $= \Delta (\frac{(\frac{P-1}{2}) (\frac{P-3}{2}) \dots (\frac{P+1-2n}{2}) (P-2) (P-4) \dots (P-2n)}{\lfloor n (-1)^n 2 \cdot 4 \dots (2n)})$
$= \Delta (\frac{1}{2^n} \frac{(P-1)(P-3) \dots (P+1-2n)(P-2)(P-4) \dots (P-2n)}{(-1)^n 2 \cdot 4 \dots (2n)})$
$= \Delta (\frac{(-1)^n}{2^n} \frac{|P-1}{|P-2n-1 (|n)^2}) = \Delta (\frac{(-1)^n |2n| |2n|}{|P-2n-1 (|n)^2})$
$= \Delta ((-1)^n \frac{|^{P+2n}}{2^{2n}} C_n) = \Delta (\frac{(-1)^n}{2^{2n}} \ ^{2n} C_n)$
Hence proved.

To prove : $<\sum_{i=1}^{\frac{P-1}{2}} a_i R_p + \sum_{i=1}^{\frac{P-1}{2}} b_i R_p> = <\sum_{i=1}^{\frac{P-1}{2}} ab_i R_p + \frac{P^2-1}{8}>$
Proof: Let $\phi (a_i R_p > \frac{P-1}{2}) = t_1, \phi (b_i R_p > \frac{P-1}{2}) = t_2$
where $n \le i \le \frac{P-1}{2}$
and $\phi(x)$ denotes no. of times $x$ occurs.
Now $<\sum a_i R_p> = <t_1 + \frac{P^2-1}{8}>, <\sum b_i R_p> = <t_2 + \frac{P^2-1}{8}>$
Now, $\sum ab_i R_p = \sum a(b_i R_p) R_p$
if $b_i R_p > \frac{P-1}{2}$, we can write
P.T.O.

# 4 Friday
$a(b_i R_p) R_p = P_{b_i R_p} - a(P - b_i R_p) R_p \le \frac{P-1}{2}$
where $\phi(b_i R_p > \frac{P-1}{2}) = t_2$, we can write
$<\sum (ab_i R_p) R_p> = <t_2 + \sum a_i R_p>$
$= <t_2 + t_1 + \frac{P^2-1}{8} + \frac{P^2-1}{8} + \frac{P^2-1}{8}>$ (error in handwriting: terms cancelling)
$= <\sum a_i R_p + \sum b_i R_p + \frac{P^2-1}{8}>$
Hence the result.

Important result :- $A || |A|$ where $A$ is a square matrix given by
$\Delta(<a_n>) = \Delta(<|\Delta(a_n)>|)$
e.g. If $A = \begin{bmatrix} p & q \\ r & s \end{bmatrix}$
then $\Delta(|A|) = \Delta(|\begin{matrix} p & q \\ r & s \end{matrix}|)$
$= \Delta \begin{pmatrix} |\Delta(p) & \Delta(q)| \\ |\Delta(r) & \Delta(s)| \end{pmatrix}$

---
(Right side of spread)

# 5 Saturday
Chapter-8
Mutual Remainder Series ($M \cdot R$)
The definition is already given.
$M \cdot R$ series is a series such that its terms are denoted $R_n$ given by
$R_1 = a, R_2 = b (a > b) (ab > 0)$
and $R_n = R_{n-2} \% R_{n-1}$, for $n > 2$

$M \cdot Q$ (Mutual Quotient) series is a related series defined by $Q_1 = a, Q_2 = b$ and $Q_n = \ ^{R_{n-2}} Q_{R_{n-1}}$ (error in handwriting: $Q_n = R_{n-2} Q_{R_{n-1}}$)
$\therefore R_{n-2} = R_{n-1} Q_n + R_n$
or, $Q_n = \frac{R_{n-2}-R_n}{R_{n-1}}$, or $Q_{n+1} = \frac{R_{n-1}-R_{n+1}}{R_n}$

It can be noted that this series is not indefinite
If $R_n = HCF(a, b)^*$ then no. of terms of M.R. denoted by $\phi(M \cdot R(a, b)) = n$
(As told earlier $\phi(x)$ denotes no. of terms/times $x$ occurs/continues)
It is obvious that $R_n > R_m$, if $n < m$ (correction: $n < m \Rightarrow R_n > R_m$ if indices are reversed, standard is $R_1 > R_2 > \dots$. Text says $R_n > R_m$ if $n < m$).
Also $R_n \neq 0$ for $1 \le n \le \phi(a, b)$
From here on, $\phi(M \cdot R(a, b))$ will be denoted by $\phi(a, b)$.

Properties of $R_n$
1. $R_n > R_m$, if $m > n$
2. $R_n \neq 0$, for $n \in [1, \phi(a, b)]$

# 7 Monday
3. $R_{n-1} = R_n + R_{n+1}$ (Usually)
Since $R_{n+1} = R_{n-1} - R_n$
$\therefore \Delta(R_{n+1}) = \Delta(R_{n-1})$
$B_n = F(R_{n-1} - R_{n+1})$

4. In a small range, $\phi(a, b)$ is maximum if $a=F_k$ and $b=F_{k-1}$... The series is given in this case as $\{F_k, F_{k-1}, F_{k-2}, \dots, 3, 2, 1\}$
It can be seen easily that $M \cdot Q$ series is given by $\{F_k, F_{k-1}, 1, 1, \dots, 1, 1\}$
Since $1 \le \frac{R_{n-2}}{R_{n-1}} < 2$, if $k > 2$

5. If $\frac{c}{a} = \frac{d}{b} \in Z, N$, then $\phi(a, b) = \phi(c, d)$
In this case $R_n(c, d) = \frac{c}{a} R_n(a, b)$
$\therefore R_{\phi(c, d)} = HCF(c, d) = \frac{c}{a} R_{\phi(a, b)} = \frac{c}{a} HCF(a, b)$

6. $HCF(R_m, R_n)$ is constant for $1 \le m, n \le \phi(a, b)$ and $m \neq n$

7. If $b=F(a)$, $\phi(a, b) = 2$

---
(Right side of spread)

# 8 Tuesday
Now for a given $b$, $a$ can attain any values from $b+1$ to $\infty$. But it is interesting to know that $\phi(a, b)$ starts repeating after the fixed interval $b$, i.e. $\phi(b+m, b) = \phi(2b+m, b) = \phi(3b+m, b)$ and so on.
It is because $R_3$ in all the case is same $= \ ^m R_b$
So the series $<\phi(a, b)>$ where $a$ varies from $b+1$ to $2b$ is called denoted as $<\phi(b)>$

Properties of $<\phi(b)>$
1. $\phi(b+1, b) = 3$, if $b > 1$
Proof: $R_1 = b+1, R_2 = b \Rightarrow R_3 = \ ^{b+1} R_b = 1$
$= HCF(b, b+1)$.
$\therefore \phi(b+1, b) = 3$ ($\because R_n = HCF(a, b) \Rightarrow \phi(a, b) = n$)

2. $\phi(2b-1, b) = 4$, if $b > 2$
Proof: $R_1=2b-1, R_2=b \Rightarrow R_3 = \ ^{2b-1} R_b = b-1 \neq 1, \text{if } b > 2$
$\Rightarrow R_4 = \ ^b R_{b-1} = 1 = HCF(2b-1, b)$
$\therefore \phi(2b-1, b) = 4$

3. $\phi(2b, b) = 2$, if $b > 1$
Proof: $R_1 = 2b, R_2 = b \Rightarrow HCF(2b, b) = b \therefore \phi(2b, b) = 2$

4. $\phi(b+m, b) = \phi(b, m) + 1$, if $1 \le m \le b, m \neq b$
Proof: $R_1 = b+m, R_2 = b \Rightarrow R_3 = \ ^{b+m} R_b = m$
$\Rightarrow R_2(b+m, b) = R_1(b, m)$
$\Rightarrow R_3(b+m, b) = R_2(b, m)$ and so on.

# 9 Wednesday
Also $HCF(b+m, b) = HCF(m, b) = HCF(b, m)$
if $R_n(b+m, b) = HCF(b+m, b)$
$R_{n-1}(b, m) = HCF(b, m)$
or $\phi(b, m) = n-1 = \phi(b+m, b) - 1$

Note - 1) By knowing the $<\phi(b)>$ completely we can determine $\phi(a, b)$ for all values of $a > b$, by the formula
$\phi(a, b) = \phi(b+r, b)$
where $r = \ ^a R_b$
Proof: $HCF(a, b) = HCF(b+r, b)$
And $R_3(a, b) = R_3(b+r, b) = r$. Q.E.D.
Here we may note that $\phi(m, b) = \phi(n, b)$ iff $^m R_b = \ ^n R_b$.

2) If we know $<\phi(b)>$ for $1 \le b \le m$ (say) then $<\phi(m+1)>$ can be completely known.
As, $\phi(m+1+r, m+1)$ where $1 \le r \le m+1$
$= \phi(m+1, r) + 1$
For $r=1$ to $m$, $\phi(m+1, r)$ is known as we know $<\phi(r)>$, $\phi(m+1, r) = \phi(r, m+1)$ is also known.
Again for $r=m+1$, $\phi(2(m+1), m+1) = 2$ (known)
$\therefore <\phi(m+1)>$ is completely known.

---
(Right side of spread)

# 10 Thursday
Chapter 5 Contd.
$\therefore \Delta(c) = \Delta(m)$
Now from (2) $P \Delta( (a+b)(k(a+b)+Pb^{p-1}) ) = \Delta(c^p)$
$\Rightarrow \Delta( m^p (k m^p + P b^{p-1}) ) = \Delta(c)$
$\Rightarrow \Delta(m \cdot k m) = \Delta(c) = \Delta(m)$
$\Rightarrow \Delta(k) = \Delta( \frac{1}{m} ) = \Delta( \frac{m^{p-2}}{m^p} )$ (To be contd.)

To prove if $P$ is a prime no. and $P = F(c^2+d^2)$, then $P = F(c^2+d^2)$...
Proof: $P = F(c^2+d^2)$
$= F(c^4-d^4)$
$= F(c-F(P-1) \dots)$

5. If $m = \ ^{an} Q_b$ then $bm Q_a \le n \le \ ^{b(m+1)} Q_a$, where $a < b$
Proof: $m = \ ^{an} Q_b$ or $bm = an - \ ^{an} R_b$
$\therefore bm = an - r$ (say $r = \ ^{an} R_b$)
$\therefore an = bm + r$
$\Rightarrow n = \frac{bm+r}{a} \ge \frac{bm}{a} \ge \ ^{bm} Q_a$
Also $\because r < b, n = \frac{bm+r}{a} < \frac{b(m+1)}{a}$ ( $\because r < b \Rightarrow bm+r < bm+b$ )
As $n \in N$, $n \le \frac{b(m+1)}{a}$ (integer part logic)
$\therefore n \le \ ^{b(m+1)} Q_a$
$\therefore \ ^{bm} Q_a \le n \le \ ^{b(m+1)} Q_a$
Also $\because r < b, u = \frac{bm+r}{a} < \frac{b(m+1)}{a}$
As $u \in N$
$\therefore n \le \ ^{b(m+1)} Q_a$
$\therefore \ ^{bm} Q_a \le n \le \ ^{b(m+1)} Q_a$

# 11 Friday
1999 To prove Relativistic energy of a body of rest mass $m_0$ is given by $E = \sqrt{m_0^2 c^4 + p^2 c^2}$
Proof We've $E = m c^2$
$= \frac{m_0 c^2}{\sqrt{1 - \frac{v^2}{c^2}}} = \frac{m_0 c^3}{\sqrt{c^2 - v^2}}$
RHS $= \sqrt{m_0^2 c^4 + p^2 c^2}$
$= \sqrt{m_0^2 c^4 + (m v)^2 c^2}$
$= \sqrt{m_0^2 c^4 + (\frac{m_0 v}{\sqrt{1-\frac{v^2}{c^2}}})^2 c^2}$
$= \sqrt{m_0^2 c^4 + \frac{m_0^2 v^2 c^2 c^2}{c^2 - v^2}}$
$= m_0 c^2 \sqrt{1 + \frac{v^2}{c^2-v^2}}$
$= \frac{m_0 c^3}{\sqrt{c^2-v^2}}$
$= LHS$
Hence proved.

---
(Right side of spread)

# 12 Saturday
Series - let $a_1, a_2, \dots, a_k$ are arbitrary constants and $f$ be a function from $N \to R$. Also let for $m > k, m \in N$, $a_m$ is defined as $a_m = \sum_{i=1}^k a_i + \sum_{i=k}^{m-1} f(i) a_i$
To find the expression for $a_n$ in terms of $n$ and $f(n)$ only, we assume $b_i = \frac{a_i}{f(i)}$ if $1 \le i \le k$
Since $a_i$ is arbitrary, $b_i$ is also arbitrary and can be replaced by $a_i$ for the time being
Then $a_n = \sum_{i=1}^{n-1} f(i) a_i$
$= f(n) a_{n-1} + \sum_{i=1}^{n-2} f(i) a_i$
$= (f(n)+1) \sum_{i=1}^{n-2} f(i) a_i$ ($\because a_{n-1} = \sum_{i=1}^{n-2} f(i) a_i$)
Similarly, $a_k = (f(n)+1)(f(n-1)+1) \sum_{i=1}^{k} f(i) a_i$
Continuing as above we find
$a_n = [\prod_{i=k+1}^{n-1} (f(i)+1)] (f(1)a_1 + f(2)a_2 + \dots + f(k)a_k)$
Now $f(i)a_i$ can be replaced by original $a_i$ for $1 \le i \le k$.
$\therefore a_n = [\prod_{i=k+1}^{n-1} (f(i)+1)] \sum_{i=1}^k a_i$

# 14 Monday
If $k=1, a_1=1$ then $a_n = \dots$
$a_n = 1 \cdot n-2$
To prove that if $a, b \in Z$ then there exists $x, y \in Z$ such that $ax+by = HCF(a, b)$
Proof: Let $HCF(a, b) = k \Rightarrow HCF(\frac{a}{k}, \frac{b}{k}) = 1$
Let $\frac{a}{k} = p, \frac{b}{k} = q$
Now we know if $m = p^2+q^2$ then there is a integer $y \in Z$ such that $m = F(1+y^2)$
$\therefore$ let $\frac{1+y^2}{p^2+q^2} = x^2+s^2$
then $1 = |pr+qs|, y = |ps-qr|$
or there exists two integers $r, s \in Z$ such that $HCF(p, q) = pr+qs$
i.e. $HCF(a, b) = ar+bs$

Theorem (Not mine but proof is mine)
If $f(n)$ is a function of $n \in N$, such that $f(mn) = f(m)f(n)$, i.e. $f$ is a multiplicative function, then $F(n) = \sum_{d|n} f(d)$ is also multiplicative.

---
(Right side of spread)

# 15 Tuesday
Proof: - Let $m, n$ be two relatively prime nos. Then $f(mn) = f(m)f(n)$
Let $F(n) = \sum_{d|n} f(d)$
$\therefore F(m)F(n) = \sum_{d|m} f(d) \sum_{d|n} f(d)$
$= \sum_{d_1|m} \sum_{d_2|n} f(d_1) f(d_2)$
$= \sum_{d_1|m, d_2|n} f(d_1 d_2)$ ( $\because f(x)f(y) = f(xy)$ )
Now $d_1|m, d_2|n \Rightarrow d_1 d_2 | mn$. Since all possible combinations of $d_1, d_2$ are present in summation, $d_1 d_2$ explores all the factors of $mn$. If $d = d_1 d_2$, then $RHS = \sum_{d|mn} f(d)$
$= F(mn)$
Hence $F(m)F(n) = F(mn)$. Hence $F$ is also multiplicative.

# 16 Wednesday
Consider the eq$^n$ $\sum_{i=1}^m x_i = n (m < n)$
Then if $<m_i>$ are the solution of the eq$^n$ then $\sum_{all solutions} \frac{|n}{\prod |m_i} = m^n \dots (i)$
Proof: - Let $m_1, m_2 \dots m_m$ be a solution set. We observe that $\dots$
of $n-m_m$ as $\sum_{1}^{m-1} m_i = n$
Let $P(m)$ be (i).
We observe that for $m=1, m_1=n \dots$
No. of solution $= 1$. LHS $= \frac{|n}{|n} = 1 = 1^n = RHS$
$\therefore P(1)$ is true.
Let $P(m)$ be true, $m \in N, m \le n$
We're to prove $P(m+1)$ be true.
LHS = $\dots$ We shall denote eq$^n \sum_{i=1}^m x_i = n$ as $E(m, n)$
LHS = $\sum_{all sol of E(m+1, n)} \frac{|n}{|m_{m+1} \prod |m_i}$

---
(Right side of spread)

# 17 Thursday
$= \sum_{i=0}^n \frac{|n}{|i} \sum_{all sol of E(m, n-i)} \frac{1}{\prod |m_j}$
$= \sum_{i=0}^n \frac{|n}{|i |n-i} \sum \frac{|n-i}{\prod |m_j}$
$= \sum_{i=0}^n \ ^n C_i m^{n-i}$ ( $\because P(m)$ is assumed to be true)
$= (m+1)^n$
$= RHS$
Hence $P(m+1)$ is also true. Hence $P(m)$ is true $\forall m \in N$. Q.E.D.

Note: 1) This is also the no. of ways of distributing distinct elements into $m$ groups, a group containing 0 to $n$ elements in it.
2) Also it is the no. of ways of distributing distinct elements into one or more groups (each containing at least one element) in it. (Crossed out)

To prove if $f(a) = f'(a) = f''(a) \dots = f^{(n)}(a) = 0$ where $n \to \infty$, then $f(x) = 0 \forall x \in \text{Domain}(f)$
Proof: Consider the function $g(x) = \log f(x)$
Clearly $g(x)$ is not continuous at $x=a$ and hence not differentiable at $x=a$

# 18 Friday
$1999$ Hence It $Lt_{x \to a} \frac{d}{dx} (\log f(x))$ is undefined
But if $l$ is the above limit, we've
$l = Lt_{x \to a} \frac{f'(x)}{f(x)} = Lt_{x \to a} \frac{f''(x)}{f'(x)} = \dots = Lt_{x \to a} \frac{f^{(n)}(x)}{f^{(n-1)}(x)}$
By L-Hospital's Theorem, Such that
$f(a) = f'(a) = \dots f^{(n-1)}(a) = 0$.
But since $l$ is undefined, there exists a
no. $n \in N$ such that $f^{(n)}(a) \neq 0$. If $n \to \infty$,
we get This contradicts our assumption.

Chapter 5 Contd.
Theorem If $q = \frac{m^{p-1}-1}{P} \pmod P$
where $n = \ ^m N_p$, $q_0 \equiv \frac{m^{a-r}-r}{P} \pmod P$,
$P \le r < P$ (error in handwriting: $0 \le r < P$)
then if $q_k = \frac{m^{a+k n}}{P} - r \pmod P$,
$q_k \equiv (q_0 + r k q) \pmod P$

Proof: $\Delta(q_k) = \Delta(\frac{m^{a+k n}}{P} - r)$
and, $\Delta(q_0) = \Delta(\frac{m^a-r}{P})$
$\therefore \Delta(q_k - q_0) = \Delta(\frac{m^a (m^{k n}-1)}{P})$
$= \Delta(r (\frac{m^{k n}-1}{P}))$

---
(Right side of spread)

# 19 Saturday
Now to prove $\Delta(\frac{m^{k n}-1}{P}) = \Delta(k q)$
let $P(k)$ denote the statement. Obviously
$P(1)$ is true. Let $P(a)$ be true.
i.e. $\Delta(\frac{m^{a n}-1}{P}) = \Delta(a q)$
Now let $\Delta(\frac{m^{(a+1) n}-1}{P}) = \Delta(q_1)$.
$\therefore \Delta(\frac{m^{(a+1) n}-m^{a n}}{P}) = \Delta(q_1 - a q)$
$\Rightarrow \Delta(m^{a n} (\frac{m^n-1}{P})) = \Delta(q_1 - a q)$
$= \Delta(1 \cdot q)$
$\Rightarrow \Delta(q_1) = \Delta((a+1)q)$
$\therefore P(a+1)$ is also true. $\therefore P(k)$ is true $\forall k \in N$.
$\Rightarrow \Delta(q_k - q_0) = \Delta(r k q)$
$\Rightarrow \Delta(q_k) = \Delta(q_0 + r k q)$
Hence proved.

Remark
1) It means that $q_0, q_1, \dots$ constitute an
A.P. with first term $q_0$ and common diff. $r q$.
2) Every no. $b$ can be expressed as
$b = n [\frac{b}{n}] + \ ^b R_n$
let $[\frac{b}{n}] = k, \ ^b R_n = r \Rightarrow b = n k + r$
$\therefore \frac{m^b - r_b}{P} \equiv [\frac{m^r - r_b}{P} + r_b k (\frac{m^n-1}{P})] \pmod P$

# 21 Monday
$1999$ or, $[\frac{m^b}{P}] \equiv ([\frac{m^r}{P}] + R_k [\frac{m^n}{P}]) \pmod P$
Or, $\frac{m^b - m^r}{P} \equiv (R_k k [\frac{m^n}{P}]) \pmod P$
To be contd.

Chapter - 9
Coprime Numbers
From my previous diary, we know that
$\phi(a)^* \approx a \prod_{i=1} (1-\frac{1}{P_i}) + \phi(\sqrt{a})$
Since this is an approximation, we can add a no. $f(a)$ so that
$f(a) + P(a) = a \prod_{i=1} (1-\frac{1}{P_i}) + P(\sqrt{a})$
Thus $f(a)$ denotes the deviation of R.H.S from $P(a)$. Hence $f(a)$ gives the relative deviation of R.H.S from $P(a)$ w.r.t $a$.
$f(a)$ is denoted by $d(a)$ and is given by
$d(a) = \frac{P(\sqrt{a})}{a} \prod_{i=1} (1-\frac{1}{P_i}) - \frac{P(a) - P(\sqrt{a})}{a}$ (Formula unclear in text, transcribing best effort)
Replacing $a$ by $x$, we get $d(x)$ is a function of $x$ from $R^+ \to Q^+$
and is given by

---
(Right side of spread)

# 22 Tuesday
$d(x) = \frac{P(\sqrt{x})}{x} (1-\frac{1}{P_i}) - \frac{\phi(x) - P(\sqrt{x})}{x}$
Properties :-
1) $d(x)$ is continuous in its domain and differentiable if $x \neq P^2$, $P$ is a prime no.
Proof: That $d(x)$ is continuous everywhere in its domain is clear, as $x > 0$.
Differentiability :-
$\frac{d}{dx} (d(x)) = d'(x) = \text{Lt}_{h \to 0} \frac{d(x+h) - d(x)}{h}$
Case I: $x \neq P^2$
Since $x \neq P^2, \sqrt{x} \neq P$
Now, in the vicinity of $x$ and $\sqrt{x}$ on both left and right of them, $P(x)$ and $P(\sqrt{x})$ remains constant and so $\prod (1-\frac{1}{P_i})$ is constant.
$\therefore d(x+h) - d(x) = \frac{P(x)-P(\sqrt{x})}{x} - \frac{P(x+h) - P(\sqrt{x+h})}{x+h}$
$= \frac{P(x)-P(\sqrt{x})}{x(x+h)} \cdot h$
$\therefore \text{Lt}_{h \to 0} \frac{d(x+h)-d(x)}{h} = \frac{P(x) - P(\sqrt{x})}{x^2} \ge 0$
Hence $d(x)$ is monotonically increasing function and is monotonically increasing for $x > 4$ and $x \neq P^2$.

Case II: $x = P^2 \Rightarrow \sqrt{x} = P$
Now in the left of $\sqrt{x}$ there is an interval where $P(\sqrt{x} \pm h) = P(\sqrt{x})$

# 23 Wednesday
$1999$ But in the left of $\sqrt{x}, P(\sqrt{x}-h) = P(\sqrt{x})-1$ as $\sqrt{x}$ is itself prime. We shall find that $d(x)$ is not left differentiable in such case. Hence $d(x)$ is not differentiable at $x=P^2$. *

2) $d(x)$ approaches a constant quantity as $x$ approaches infinity, i.e. $\text{Lt}_{x \to \infty} d(x) = k$
where $k$ is constant.
Proof :-
It $d(x) = \text{Lt}_{x \to \infty} [\frac{P(\sqrt{x})}{x} \prod (1-\frac{1}{P_i}) - \frac{P(x)-P(\sqrt{x})}{x}]$
Now if $\text{Lt}_{x \to \infty} d(x) = k$ (constant)
$\frac{d}{dx} \{ \text{Lt}_{x \to \infty} d(x) \} = 0$
LHS $\Rightarrow \text{Lt}_{x \to \infty} \frac{d}{dx} (d(x))$
$\Rightarrow \text{Lt}_{x \to \infty} \frac{P(x) - P(\sqrt{x})}{x^2}$ ($\because x \to \infty$, we can assume $x \neq P^2$)
$= \text{Lt}_{x \to \infty} \frac{P'(x) - \frac{1}{2\sqrt{x}} P'(\sqrt{x})}{2x}$ (By L-Hosp. Theo)
Now $P'(n) = \text{Lt}_{h \to 0} \frac{P(n+h)-P(n)}{h} = \text{Lt}_{h \to 0} \frac{Lt P(n)-P(n)}{h \to 0} = 0$
$\therefore LHS = 0 - RHS$
Hence proved.

* Similarly discontinuity can be proved at $x=P^2$ as L.H.L $\neq$ R.H.L.

---
(Right side of spread)

# 24 Thursday
* For (5), (6), the thing within bracket will be an expression. Hence they're called Secondary elements. Here prime elements are not included in secondary elements if not mentioned.

Remark :- Similarly we can prove
$\text{Lt}_{x \to \infty} \frac{P(x)-P(\sqrt{x})}{x} = 0$
$\therefore \text{Lt} d(x) = \text{Lt}_{x \to \infty} \frac{P(\sqrt{x})}{x} \prod_{i \ge 1} (1-\frac{1}{P_i})$
or, $\text{Lt}_{x \to \infty} \prod_{i=1}^{P(\sqrt{x})} (1-\frac{1}{P_i}) = k$ (constant)
By the formula of $\zeta(x)$, we can say that
$k = \frac{1}{\zeta(1)}$ or, $k = \frac{1}{S(1)}$
Thus $\text{Lt}_{x \to \infty} d(x) = \frac{1}{\zeta(1)} = \frac{1}{1 + \frac{1}{2} + \frac{1}{3} + \dots \infty}$
$= \frac{1}{\infty} = 0$
To be contd.

Chapter 8 contd.
Self contained entity revisited and redefined :-
Prime elements - Under this category comes only the following nos. and functions
1) $P$, where $P$ is prime no. *
2) $e$, 3) $i$, 4) $\pi$, 5) $\sin()$, 6) $\log()$. They're denoted by $S_n$.
Now an expression $E$ is called an expression of degree 1, iff $E$ can be expressed as a linear combination of $n$ expressions $E_1, E_2 \dots E_n$
Such that $E_i$ is a product of $S_{m_1}, S_{m_2} \dots$ i.e. each for $i=1$ to $n$. It is denoted by $E(1)$.
P.T.O

# 25 Friday
$1999$ i.e. $E_i = \prod_{j=1}^k S_{m_j}$
For eg $E = 2^3 \cdot e^5 \cdot 5^e + 3^2 \sin(e)^5$ is an $E(1)$.
Expression of degree $n$ is denoted by $E(n)$ and is defined as an expression which can be expressed as a linear combination of $m$ exp., $E_1, E_2, \dots, E_m$ out of which there exists atleast one $i$ for which $E_i$ is the product of $\prod S_{m_j} E_j(n-1)$, where $E_1(n-1)$ is an expression of degree $n-1$.
For eg.
$E_2 = (e+2)^5 = e^5 + 5 \cdot e \cdot 2^4 + 5 \cdot e^2 \cdot 2^3 + 5 \cdot e^2 \cdot 2^4 + 5 \cdot e \cdot 2^4 + 2^5$
Here in $5 \cdot e^4 \cdot 2$ and $5 \cdot e^2 \cdot 2^4$, 4 in $E(1)$. Both are $E(2)$.
$(e+2)^5$ is $E(2)$.

Secondary elements - $\sin(), \cos()$ are called secondary element. If $E$ is an expression then $\sin(E)$ or $\log(E)$ is present in an expression either as a linear combination or in product form and if there is no $O$ then degree of $E$ determines the degree of expression

---
(Right side of spread)

# 26 Saturday
* $P$ here is not only a prime no. but also one of the prime elements. For $P=e, i, \pi$ also this is true.

provided no higher degree exp. is present.
for eg. $E = 2^3 + 5^2 \sin(3^4)$
is an $E(2)$ as $3^4$ is $E(2)$
But
$E = (3+e)^6 + 5^2 \sin(3^2) + \log(e^7)$ is $E(2)$
although $3^2$ and $e^7$ are $E(1)$. Because $(3+e)^6$ is $E(2)$.

Note: 1) $\cos x = \sqrt{1-\sin^2 x} = (1-\sin^2 x)^{\frac{1}{2}}$. Since $\dots \cos x$ is same degree as $\sin x$.
2) $E = (\sin x)^n$ or $(\log x)^n$, where $x$ and $n$ are expressions then whichever has higher degree prevails. For eg. if $n = E(m_1), x = E(m_2)$ then if $m_2 > m_1$, $E = E(m_2)$ else $E = E(m_1+1)$.
3) If $E = \prod_{i=1}^n E_i$, then the $E_i$ with maximum degree gives the degree of $E$.
4) If $E = \sum_{i=1}^n E_i$, then also $E_i$ of max. degree gives the degree of $E$.

A sufficient condition for $E$ to be a multiple of $P^*$
Let $E = \sum_{i=1}^n E_i$
Then if for all $i$ from 1 to $n$, $E_i$ can be expressed as

# 28 Monday
$1999$ $E_i = P \prod_{j=1}^k E_j^{E_j'}$
where $E_j \neq P$ for any $j$. *
then $E$ is a multiple of $P$ if $E_i' > 0$ for all $i = 1$ to $n$.
In that case, the exponent of $P$ in $E$ is defined as the minimum of $E_1', E_2', \dots, E_k'$.
Note: 1) This condition is sufficient but not necessary for $E$ to be a multiple of $P$.
2) If $E$ is a multiple of $P$, as usual we write $\Delta(E) = \Delta()$, or $E \equiv 0 \pmod P$.

Theorem :-
$\Delta(m \frac{P^a (P-1)}{P^{a+1}}) = \Delta(m \frac{P^b (P-1)}{P^{b+1}})$

Proof:
let $\frac{m^{P-1}-1}{P} = q$
$\therefore \Delta(m \frac{P^a (P-1)}{P^{a+1}} - 1) = \Delta(\frac{(m^{P-1})^{P^a}-1}{P^{a+1}})$
$= \Delta(\frac{(1+Pq)^{P^a}-1}{P^{a+1}})$
$= \Delta(\frac{P^a P q + \ ^P C_2 (Pq)^2 + \dots}{P^{a+1}})$

* An associated condition is that $E_j'$ shouldn't have $\log P$ as a part of it.

---
(Right side of spread)

# 29 Tuesday
$= \Delta(q + P(\dots))$
$= \Delta(q)$
Similarly, $\Delta(\frac{m^{P^b (P-1)}}{P^{b+1}}) = \Delta(q)$.
Hence the result.

Note: - let $\frac{m^n - r_1}{P} = q_1$
and let $\frac{m^{P^a n} - r_2}{P^{a+1}} = q$
and $r_2 = r_1 + P q_2$
$\therefore \Delta(q) = \Delta(\frac{(r_1 + P q_2)^{P^a} - r_2}{P^{a+1}})$
$= \Delta(\frac{r_1^{P^a} + P^a r_1^{P^a-1} P q_2 - r_2}{P^{a+1}})$
$= \Delta(\frac{r_1 q_1 + (r_2 - P q_2)^{P^a} - r_2}{P^{a+1}})$
$= \Delta(r_1 q_1 + \frac{r_2^{P^a} - r_2 - P^{a+1} q_2 r_2^{P^a-1}}{P^{a+1}})$
$= \Delta(r_1 q_1 + q_2 + r_2 (\frac{r_2^{P^a-1}-1}{P^{a+1}}))$
$= \Delta(q_1 - q_2 + r_1 (\frac{r_2^{P^a-1}-1}{P^{a+1}}))$

# 30 Wednesday
$1999$ To prove if $S_r = P^a C_r P^r$
then if $r > 1, P > 2$,
then $S_{E_P} > a+1$
Proof: Let $S_{E_P} = E$
We've $S_{E_P} = \frac{(P^a C_r) E_P + r}{R+r} \text{ (say)}$
$= R+r$
Now when $r=1, k=a$
$\therefore E = a+1$
If $r > 1$, but $r < P$, $k=a-1$
$\therefore E = k+r > a+1$
When $r=P, k=a-1, E = a-1+P > a+1 (\because P>2)$
In a similar way till $r < P^2, k=a-1$
When $P^2 \le r < P^3, E = a-2+r > a+1$ (and so on)
Thus we see, rate of increase of $r$ is much more than the rate of decrease in $k$.
Also when $r=P^a, k=0 \Rightarrow E = 0 + P^a > a+1 (\because P>2)$
$\therefore$ If $r > 1, P > 2, E > a+1$.
Hence proved.

Now, $\Delta(r_2^{P-1}-1) = \Delta(m^{P^a (P-1)^n}-1)$
$= \Delta(\frac{r_2^{P-1}-1}{P^{a+1}}) \pmod{P^{a-1} \dots + 1} \pmod{P^{a+1}}$
$LHS = \frac{r_2^{P-1}-1}{P^{a+1}}$

---
(Right side of spread)

# 1 July Thursday
$= [q = (q_1 - q_2 + r_1 (\frac{r_2^{P-1}-1}{P^{a+1}}))] (\pmod P)$ --- (1)

Special Case :-
When $n=P-1, r_1 = r_2 = 1, q_2 = 0$
$q \equiv (q_1) \pmod P$, as obtained earlier.
Now, $r_2 = m^{P^a n} - P^{a+1} q$
$\therefore q \equiv [q_1 - q_2 + r_1 (\frac{(m^{P^a n} - P^{a+1} q)^{P-1}-1}{P^{a+1}})] \pmod P$
For simplicity, we won't write $\pmod P$ for sometime.
$\Rightarrow q \equiv q_1 - q_2 + r_1 (\frac{m^{P^a(P-1)n} - (P-1) P^{a+1} q \cdot m^{P^a n (P-2)} - 1}{P^{a+1}})$
$\equiv q_1 - q_2 + r_1 (\frac{m^{P^a(P-1)n}-1}{P^{a+1}}) + r_1 q m^{P^a (P-2) n}$
$\equiv q_1 - q_2 + r_1 Q_{n} + r q \frac{1}{m^n}$ (where $Q_n = \frac{m^{P^a(P-1)n}-1}{P^{a+1}}$)
$\Rightarrow (m^n - r_1) q \equiv m^n (q_1 - q_2 + r_1 Q_n)$
$\Rightarrow q \equiv m^n (q_1 - q_2 + r_1 Q_n)$ (crossed out)
$q \equiv \frac{m^n(q_1-q_2+r_1 Q_n)}{m^n - r_1}$
$\equiv q_1 - q_2 + r_1 Q + r_1 q m^{P^a (P-2)}$ (where $Q = \frac{m^{P^a (P-1)n}-1}{P^{a+1}}$)
$\equiv q_1 - q_2 + r_1 Q + r_1 q \cdot r_1^{(P-2)} (\because m^{P^a n} \equiv m^n \equiv r_1)$
$\Rightarrow q_2 \equiv q_1 + r_1 Q - (2)$
Putting value of $q_2$ in (1),
$q \equiv (r_1 (\frac{r_2^{P-1}-1}{P^{a+1}} - n Q)) \dots (3)$

# 2 Friday
$1999$ Now again let $\frac{m^{P^b n}}{P^{b+1}} - r_3 = q$
And $r_3 = r_1 + P q_3$
Then again $\Delta(q_3) = \Delta(q_1 + r_1 Q)$
$\therefore \Delta(q_3) = \Delta(q_2)$
$\Rightarrow \Delta(r_1 + P q_3) = \Delta(r_1 + P q_2)$
$\Rightarrow \Delta(r_2) = \Delta(r_3)$
$\Rightarrow P^2 = F(r_2 - r_3)$
Then we conclude that if $a, b > 0$
then $(m^{P^a n} R_{P^{a+1}} - m^{P^b n} R_{P^{b+1}})$ is divisible by $P^2$.

Theorem
If $a = P_1^{e_1} P_2^{e_2} \dots P_n^{e_n}$, where $n > 1$
$(e_1, e_2, \dots e_n) > 0$ and $P_1, P_2 \dots P_n$ are distinct prime nos. other than 1, then for every coprime no. $m < a$, $^m N_a \le \frac{\phi(a)}{2}$.

Proof: If the above conditions are satisfied but then $(m^n-1) / a \Rightarrow m^n - 1 | P_1^{e_1}, P_2^{e_2} \dots P_n^{e_n}$
Now $\Rightarrow n | P_1^{e_1-1}(P_1-1), P_2^{e_2-1}(P_2-1), \dots P_n^{e_n-1}(P_n-1)$
$\Rightarrow n | LCM [P_1^{e_1-1}(P_1-1), \dots, P_n^{e_n-1}(P_n-1)]$
$\angle ^m N_a \le LCM [P_i^{e_i-1}(P_i-1), \dots ]$
Note that $2 | m^n-1$ if $(a, m)=1$.

---
(Right side of spread)

# 3 Saturday
Now since 2 is obviously a common factor of all terms in RHS (note that if $P_r$ is 2, $P_r^{e_r-1}$ is even), hence
$RHS \le \frac{P_1^{e_1-1}(P_1-1) P_2^{e_2-1}(P_2-1) \dots P_n^{e_n-1}(P_n-1)}{C_a}$
Since $HCF \ge 2$, we've $LCM = \frac{\dots}{HCF} \le \frac{C_a}{2}$
$\therefore ^m N_a \le \frac{C_a}{2}$
Hence proved.

Note: 1) The theorem that if $q = \frac{m^n-1}{P}, q_0 = \frac{m^a-r}{P}$ and $q_k = \frac{m^{a+k n}-r}{P}$, then $q_k = q_0 + r k q$ is true even when $P$ is composite and $m$ is relatively prime to $P$. Here $n = \ ^m N_P$. Thus the theorem is general in nature.
2) Also $^a C_{a^n} = \frac{a^{n-1} C_a}{a^n}$
We've $\frac{m^{a^n C_a}-1}{a^n} = \frac{m^{C_a}-1}{a} (\pmod a) \forall m \in N$
Proof: let $\frac{m^{a^{n+1} C_a}-1}{a^n} = q_1$ and $\frac{m^{C_a}-1}{a} = q_0$
$\therefore q_1 = \frac{(1+a q_0)^{a^{n+1}}-1}{a^u}$
$\therefore q_1 (\pmod a) = \frac{a^n q_0}{a^n} = q_0$
$\therefore \frac{m^{a^{n+1} C_a}-1}{a^n} \equiv \frac{m^{C_a}-1}{a} (\pmod a)$
Q.E.D.

# 5 Monday
$1999$ Theorem: If $^m N_p = n$, then $^m N_{p^a} = p^{a-1} n$, if $p^2 \neq F(m^n-1)$.
Proof: We shall prove this by induction.
Let $P(a)$ denote the statement $^m N_{p^a} = p^{a-1} n, a \in N$
$P(1)$ is obviously true $\because \ ^m N_p = n$
Lets assume $P(b)$ is true, $b \in N$.
$\therefore \ ^m N_{p^b} = p^{b-1} n = c$ (say)
Also let $p^b = Q$.
and $\frac{m^c-1}{Q} = q$
Then $\frac{m^{k c}-1}{Q} = k q \pmod P$
Now for $m^{k c}-1$ to be divisible $Q p^k = P Q$,
$m^{kc}-1$ must be divisible by $P$, i.e. $k q / P$.
$\therefore$ Either $q / P$, or $k / P$.
$q / P \Rightarrow P^2 = F(m^n-1)$ and $k / P$ is satisfied when $k=P$
$\therefore \ ^m N_{P Q} = P c = p^b \cdot n$.
Hence proved.

---
(Right side of spread)

# 6 Tuesday
Chapter 10
Differentiation as a modulus of prime nos.
This is a very interesting concept.
At first we'll define 'modulus infinity'. That's here Since $\infty$ is the biggest no. possible hence we can assume $n = n \pmod \infty$. (Remember if $n < P, n = n \pmod P$)
Thus all operations in general mathematics are done w.r.t modulus $\infty$. Now if we introduce another no. say $P$ inplace of $\infty$, the operations and hence their definitions will charge considerably. In this chapter, we shall learn about some operations with modulo $P$, where $P$ is a prime no. Let us first recall the basic properties of modulo $P$.
1) $0 \pmod \infty$ is equivalent to $n P \pmod P$ where $n \in Z$ (Here we discuss only about integral multiples)
2) $(x+n P) \pmod P \equiv x \pmod P$
This No. system is periodic with period $P$.
3) Number system (modulo $P$) has $P$ nos, i.e., $0, 1, 2, \dots, P-1$.
4) $\frac{m}{P} \pmod P$ is undefined if $P \neq F(m)$.
(This is equivalent to $\frac{m}{0} \pmod \infty$)
5) $\Delta(\frac{n P}{P})$ is $\Delta(\frac{0}{0})$ form or indeterminate form. In this case the limit is found.

# 19 Wednesday
# Limit
$\Delta(\text{lt}_{x \to a} f(x))$ is defined as the value say $l$ such that when $x \to a$, $(f(x)-l)$ is div. tending to a multiple of $P$.
Note: If $\Delta(f(x))$ is periodic with period $d$
then $\Delta(\text{lt}_{x \to a} f(x)) = \Delta(\text{lt}_{x \to a} f(x+nd))$
where $n \in Z$.

# Derivative
We know in (modulo $\infty$), $\frac{d}{dx} f(x)$ is defined as $\text{lt}_{\Delta x \to 0} \frac{f(x+\Delta x)-f(x)}{\Delta x}$
Now since ($\pmod \infty$) = $nP \pmod P$ above
Also if $f(x+\Delta x) \neq f(x) \pmod P$, the limit will be undefined (modulo $P$).
Hence $f(x+kd) = f(x) \pmod P$, we can transform the above limit in the following form
$l = \text{lt}_{\substack{h_1 \to m_1 \\ h_2 \to m_2}} (\frac{f(x+h_1)-f(x)}{h_2})$, $m_1, m_2 \in Z$
$l (\pmod P)$ is thus called the derivative of $f(x) \pmod P$. Denoted by $\frac{d^P}{dx} (f(x))$
Remark :- We can observe that $m_1$ and $m_2$ can assume any value.

---
(Right side of spread)

# 20 Thursday
Since both $m_1, m_2$ attain $P$ values, no. of results is $P^2$.
** Not yet verified.

Hence $\frac{d^P}{dx} f(x)$ can have infinite values ($\pmod P$). *
Remark :- ($\pmod \infty$) $\frac{d}{dx} f(x)$ have only one value
This is because here $h_2$ always tends to 0.
So if $h_1 \neq 0$, $l$ will be undefined. Thus in all $h_1 = h_2 = h \to 0$ and we get only one result.

# L-Hospital's Theorem (Limit of indeterminate form)
As in ($\pmod \infty$), $\Delta \text{lt}_{x \to a} (\frac{f(x)}{g(x)})$ can be obtained by L-Hospital's theorem if $f(a) = g(a) = 0$ or $\infty$.
This states that
$\Delta \text{lt}_{x \to a} (\frac{f(x)}{g(x)}) = \text{lt}_{x \to a} (\frac{\frac{d}{dx}(f(x))}{\frac{d}{dx}(g(x))})$
It should be noted that though $\frac{d^P}{dx} f(x)$ has infinite values, many values, only one value will satisfy the above theorem. That particular values of $\frac{d^P}{dx} f(x)$ and $\frac{d^P}{dx} g(x)$ are called
When $m_1=m_2=1$, $\frac{d^P}{dx} f(x)$ is called the leading derivative of $f(x) \pmod P$. When $m_1=m_2$, and are arbitrary, $\frac{d^l}{dx} f(x)$ is called the general derivative of $f(x) \pmod P$.

# 21 Friday
# Some leading derivatives of some functions :-
1) $f(x) = m^x, m \in N$. Here $d=P-1 (a^N)$
$\frac{d^P}{dx} f(x) = \text{lt}_{\substack{h \to P-1 \\ h_2 \to P}} \frac{m^{x+h} - m^x}{h_2}$
$= \frac{m^{x+P-1}-m^x}{P} = m^x (\frac{m^{P-1}-1}{P})$
This quotient $\frac{m^{P-1}-1}{P}$ will be denoted by $q_0$.
henceforth.

2) $x^n f(x) - x^n$. $d=P$
$\therefore \frac{d^P}{dx} f(x) = \text{lt}_{h \to P} \frac{(x+h)^n - x^n}{h}$
$= \Delta(\frac{(x+P)^n - x^n}{P})$
$= \Delta(\frac{n x^{n-1} P + P^2 (\dots)}{P})$
$= \Delta(n x^{n-1})$
To be contd.

# Useful Theorem (Not discovered by me)
# Chinese Remainder Theorem -
If $(m_1, m_2, \dots m_r) \in Z^+$
and pairwise coprime
and $(a_1, a_2, \dots a_r) \in Z$
Then $x \equiv a_i (\pmod{m_i}), i=1, 2, \dots r$
have common solution given by
$x = [\sum_{j=1}^r (\frac{m}{m_j}) (\frac{m}{m_j})^{-1}_{m_j} a_j] (\pmod m)$
Here $m = m_1 m_2 \dots m_r$
and $(n)^{-1}_a$ denotes a no. $n'$ such that $n n' \equiv 1 (\pmod a)$
(cont.)

---
(Right side of spread)

# 22 Saturday
Chapter 1 Contd.
When $q$ is odd, we know
$q^{\frac{P-1}{2}} R_p = (-1)^{t+S}$
where $t = \frac{(q-1)(2P+q-1)}{8}$ and
$S = \sum_{i=1}^{\frac{q-1}{2}} r_i R_q, r = \ ^P R_q$
This is a list of $<t>$ when $^q R_8$ is known
$^q R_8 \quad <t>$
$1 \quad 0$
$3 \quad \frac{P+1}{2}$
$5 \quad 1$
$7 \quad \frac{P-1}{2}$

Thus only when $^q R_8 = 3 \text{ or } 7$, $<t>$ depends on $P$. Thus when $^q R_8 = 1 \text{ or } 5, q^{\frac{P-1}{2}} R_p$ depends only on $^P R_q=r$ and not on $P$.

# 24 Monday
# Chapter - 11
# Partition function
In the previous diary only, this chapter is included. Here is a Systematic approach from the beginning.
Partition function of a natural no. $n$ denoted by $P(n)$ is defined as the no. of ways by which $n$ can be divided into parts, no. of parts being $\ge 1$ and $\le n$.
For eg.
$1=1 \Rightarrow P(1)=1$
$2=1+1, \Rightarrow P(2)=2$
$=2$
$5=1+1+1+1+1 = 1+1+1+2$
$= 1+2+2$
$= 1+1+3$
$= 3+2$
$= 1+4$
$= 5$
$\therefore P(5)=7$ and so on.
Remark: Although for above examples $P(n)=n$, for $n \ge 5, P(n) \neq n$.
All the expressions of partition of $n$ constitute a set $E(n)$. Thus for $n=3$,
$E(3) = \{ (1+1+1), (1+2), (3) \}$
Elements of set $E(n)$ are denoted by $E_1, E_2, \dots, E_{P(n)}$. Thus $n(E(n)) = P(n)$.

---
(Right side of spread)

# 25 Tuesday
# Partition of F(n).
Division of $E(n)$ into subsets $e_1, e_2, \dots$ etc. such that $e_1, e_2 \dots$ are pairwise disjoint and $e_1 \cup e_2 \cup \dots = E(n)$ is called Partition of $E(n)$.
Note: Since cardinal no. of set $A$ is denoted as $n(A)$, $n$ will be replaced here by $\phi$ to distinct it from $n \in N$.

Partition on the basis of some rule
1) Let $E(n)$ will be divided into $n$ parts such that $e_1$ contains expressions involving 1 only, $e_2$ contains exp. involving 1 and 2 only, $e_i$ involves contains exp involving $1, 2, \dots, i$ only.
Then $\phi(e_i)$ is denoted by $^n f_i$.
Obviously, $P(n) = \sum_{i=1}^n \ ^n f_i$

2) Let $E(n)$ will be divided into $n$ parts such that $f_i$ contains expressions having $i$ elements.
Then $\phi(f_i)$ is denoted $^n g_i$.
Here also, $P(n) = \sum_{i=1}^n \ ^n g_i$

# 26 Wednesday
Theorem 1 :- $^n f_i = \sum_{j=1}^i \ ^{n-i} f_j$
Proof : Let $e_i$ is the required subset of $E(n)$ such that $\phi(e_i) = \ ^n f_i$.
Now if from each element of $e_i$, $i$ (as if there's no $i$, it would be element of $e_k, k<i$). If one $i$ is removed, the expression will be a part of $E(n-i)$ with every expression having $1, 2, \dots, i$ as its constituents. Since no $k > i$ is involved, the new set is a union of $e_1' \cup e_2' \cup \dots e_i'$ where $e_j' \subset E(n-i)$
Then, $\phi(e_i) = \ ^n f_i = \ ^{n-i} f_1 + \ ^{n-i} f_2 + \dots \ ^{n-i} f_i$
$\Rightarrow \ ^n f_i = \sum_{j=1}^i \ ^{n-i} f_j$
Hence proved.

Theorem 2 :- $^n g_i = \ ^n f_i \forall i \in [1, n]$
Proof : Let $f_i$ be the required subset such that $\phi(f_i) = \ ^n g_i$
Now, in each element of $f_i$, there are $i$ constituents. If 1 is subtracted from each constituent then no. of terms in each element will decrease by no. of 1 present.

---
(Right side of spread)

# 27 Thursday
Also sum the resulting element is a part Thus of $E(n-i)$.
Since no. of terms vary from 1 to $i$ in the resulting expressions
$\phi(f_i) = \sum_{j=1}^i \ ^{n-i} g_j$
$^n g_i = \sum_{j=1}^i \ ^{n-i} g_j$
Now $^n g_1 = \ ^n f_1 = 1 \rightarrow$ (Corresponding expressions are $n=n$ and $1+1+1+\dots+1$)
and $^n g_n = \ ^n f_n = 1$.
$g_{n+k} = f_{n+k} = 0$.
By induction it can be proved that $^n g_i = \ ^n f_i \forall i \in [1, n]$
At first for $n=2$, it is true.
Then for $n=3$, RHS are same for both.
Then for $n=m$, it is true.
Finally, for $m+1$, for all $i=1$ to $m$, RHS are same ($\because n-i \le m$)
Hence for $m+1$, it is true.
Thus It is true $\forall n \in N, i \in [1, n]$
Hence proved.

Theorem 3 :- If $i \ge [\frac{n}{2}]^*$, then $^n f_i = P(n-i)$
Proof: If $i \ge [\frac{n}{2}]$
$\Rightarrow n-i \le i$
Now, $^n f_i = \ ^{n-i} f_1 + \ ^{n-i} f_2 + \dots + \ ^{n-i} f_i$
Since $n-i \le i$ and $f_b = 0$, when $b > a$
$\therefore \ ^n f_i = \ ^{n-i} f_1 + \ ^{n-i} f_2 + \dots + \ ^{n-i} f_{n-i}$
$= P(n-i)$
Hence proved.

# 28 Friday
Also $\ ^{n-1} f_{i-1} = \sum_{j=1}^{i-1} \ ^{n-i} f_j$
$\therefore \ ^n f_i - \ ^{n-1} f_{i-1} = \ ^{n-i} f_i$
or, $^n f_i = \ ^{n-1} f_{i-1} + \ ^{n-i} f_i$
Now, $^n f_0 = 0$ as there's no element which have zero nos. in the expression.
Hence we can write
$\sum_{i=1}^n \ ^n f_i = \sum_{i=1}^n \ ^{n-1} f_{i-1} + \sum_{i=1}^n \ ^{n-i} f_i$
or, $P(n) = P(n-1) + \sum_{i=1}^n \ ^{n-i} f_i$

Another definition of Partition function $P(n)$.
Partition function $P(n)$ of a natural no. $n$ is defined as the no. of whole no. solution of the equation : $\sum_{i=1}^n i x_i = n$, where $x_1, x_2, \dots x_n$ are the variables. Such that $\forall i \in (1, n) x_i \ge 0$.
This definition is derived from the fact that when $n$ is partitioned, all nos. from 1 to $n$ are present in the expression, say $x_i$ times, where $n \ge x_i \ge 0$. Thus, all solutions of $x_i, 1 \le i \le n$ gives the partition function $P(n)$.
Note: Similarly, $^n f_i$ is the no. of solutions of eq^n $\sum_{j=1}^i j x_j = n$

---
(Right side of spread)

# 29 Saturday
Now no. of solutions of $\sum_{i=1}^n i x_i = n$
= Coefficient of $x^n$ in $\prod_{i=1}^n (1+x^i+x^{2i}+\dots+x^{ni})$
= Coefficient of $x^n$ in $\prod_{i=1}^n (\frac{(x^i)^{n+1}-1}{x^i-1})$
Theorem 4 : Coefficient of $x^m, m \le n$ in the expansion of $M(x, n) = \prod_{i=1}^n (\frac{x^{i(n+1)}-1}{x^i-1})$ is $P(m)$
and coefficient of $x^m, m > n$, in $M(x, n)$ is $\ ^m f_n$.

Proof: Coefficient of $x^m$ in expansion of $M(x, n)$ is equal to the no. of solution of eq^n
$\sum_{i=1}^n i x_i = m$, if $m \le n$
and $\sum_{i=1}^n i x_i = m$, if $m > n$
$\therefore$ If $m \le n$, so coefficient of $x^m = P(m)$
If $m > n$, Coefficient of $x^m = \ ^m f_n$

Note : When $n \to \infty, m \le n \forall m \in N$
$\therefore \text{lt}_{n \to \infty} M(x, n) = \text{lt}_{n \to \infty} \sum_{i=1}^n P(i) x^i$

# 31 Monday
$1999$ Now, $\text{lt}_{n \to \infty} M(x, n) = \text{lt}_{n \to \infty} \frac{1}{(1-x)(1-x^2)\dots(1-x^n)}$
if $|x| < 1$
$(M(x, n) = (1+x+x^2+\dots)(1+x^2+x^4+\dots) \dots = \frac{1}{(1-x)(1-x^2)}\dots \frac{1}{(1-x^n)}$ if $|x| < 1$)
$\therefore$ Coefficient of $x^m$ in $\text{lt}_{n \to \infty} \frac{1}{(1-x)(1-x^2)\dots(1-x^n)}$
$= P(m)$

Related concept
To find $\frac{1}{f(x)} = \sum_{n=0}^{\infty} a_m x^m$
Let $\sum_{m=0}^{\infty} a_m x^m = \sum_{k=0}^{\infty} T_k x^k$
On simplification, we can write
$1 = \sum T_k' x^k$, where
$T_k' = a_0 T_k + a_1 T_{k-1} + \dots + a_k T_{n-k}$ (error in handwriting: indices? $T_k' = \sum_{j=0}^k a_j T_{k-j}$)
Since $T_0' = 1, T_k' = 0, \forall k > 0$
$\therefore$ We can write
$T_k = -(\frac{a_1 T_{k-1} + a_2 T_{k-2} + \dots + a_k T_{k-k}}{a_0})$ (index error in source, should be $T_0$)

---
(Right side of spread)

# 1 August Tuesday
let $-\frac{a_k}{a_0} = a_k'$
$\therefore T_m = \sum_{r=1}^m a_r' T_{m-r}$
Identifying this with series given in previous diary, we can write, if
$T_1 = T_2 = \dots T_{n-1} = 0, T_n = 1$
and $T_m = \sum_{r=1}^n a_r' T_{m-r}, \forall m > n$
General formula : $T_m = \sum_{r=1}^n b_r k_r^m$
Where $k_1, k_2, \dots k_n$ are the solutions of eq^n
$a_n' x^n + a_{n-1}' x^{n-1} + \dots + a_1' x^{n-1} - x^n = 0$ (error in handwriting)
or, $a_0 x^n + a_1 x^{n-1} + \dots + a_n = 0 \dots (1)$
Now, $f(x) = a_0 + a_1 x + \dots + a_n x^n$
if $y = \frac{1}{x}$, we can write
$f(y) = f(\frac{1}{x}) = \frac{1}{x^n} (a_0 x^n + a_1 x^{n-1} + \dots + a_n)$
Hence,
If $k_1, k_2, \dots, k_n$ are solutions of (1), then
$\frac{1}{k_1}, \frac{1}{k_2}, \dots, \frac{1}{k_n}$ are solutions of $f(x) = 0$
Thus reciprocals of solutions of $f(x) = 0$ gives $k_1, k_2, \dots, k_n$.

# 2 Wednesday
$1999$ Values of $b_1, b_2, \dots b_n$ are obtained by solving the eq^n
$\sum b_r k_r^n = 0 \dots (i)$
$\sum b_r k_r^2 = 0 \dots (ii)$
...
$\sum b_r k_r^{n-1} = 0 \dots (n-1)$
$\sum b_r k_r^n = 1 \dots (n)$
or,
$\begin{bmatrix} k_1 & k_2 & k_3 & \dots & k_n \\ k_1^2 & k_2^2 & k_3^2 & \dots & k_n^2 \\ \vdots & \vdots & \vdots & \ddots & \vdots \\ k_1^n & k_2^n & k_3^n & \dots & k_n^n \end{bmatrix} \begin{bmatrix} b_1 \\ b_2 \\ \vdots \\ b_n \end{bmatrix} = \begin{bmatrix} 0 \\ 0 \\ \vdots \\ 1 \end{bmatrix}$

Now in our present context, let $f(x) = (1-x)(1-x^2)\dots(1-x^n)$
$= \sum_{m=0}^{n(n+1)/2} a_m x^m$
let $n' = \frac{n(n+1)}{2}$.
And, $\frac{1}{f(x)} = \sum_{m=0}^\infty T_{m \text{ or } n} x^m$
where $T_1 = T_2 = \dots T_{n'-1} = 0, T_{n'} = 1$
Then as proved above
$T_m = \sum_{r=1}^{n'} b_r k_r^m$, if $m > n'$
where $\frac{1}{k_r}$ is a root of $f(x)=0$

---
(Right side of spread)

# 3 Thursday
Now roots of $f(x)=0$ are consist of roots of $1-x=0, 1-x^2=0, \dots, 1-x^n=0$
$\therefore k_1=1, k_2=-1, k_3=1, \dots$ and so on.
Together they can be combined to give $n$ distinct roots, i.e.
In general, $k = \cos \frac{2\pi a}{b} + i \sin \frac{2\pi a}{b}$
where $1 \le b \le n, ka \le b$, i.e. $1 \le a \le b \le n$
$b_1, b_2, \dots b_n$ are given as earlier. $KB = M$
Then we can see that, if $m \le n$ then
$P(m)$ is given by $\sum_{r=1}^{n'} b_r k_r^{m+n'}$, $n' = \frac{n(n+1)}{2}$
Note: All these formulas fail when $K$ is a singular matrix. Thus these formulas are not real. (As when $k_{r_1} = k_{r_2} = 1, K$ is singular)
To be contd.

# To prove: straight conductors
If two rods of same length $l$ are kept parallel to each other carrying currents $I_1$ and $I_2$ in same direction, then force experienced by one conductor due to magnetic field produced by other conductor is given by
$F = \frac{\mu_0 2 I_1 I_2}{4\pi x} (\sqrt{x^2+l^2}-x)$
where $x$ is the distance between them.

# 4 Friday
1999 Proof:
[Diagram of two parallel conductors of length l separated by distance x. Field calculation setup shown with angles and distances.]
Let P be a point on CD such that $PD=x$.
let $d\vec{B}$ be the magnetic field produced at P due to AB.
Obviously
$B = \frac{\mu_0 I}{4\pi x} (\sin \theta + \sin \theta')$
$= \frac{\mu_0 I_1}{4\pi x} (\frac{x}{\sqrt{x^2+x^2}} + \frac{l-x}{\sqrt{x^2+(l-x)^2}})$
Now $dF$ is the force on a small length $dx$ of CD of which P is the midpoint then
$d\vec{F} = I_2 \vec{dx} \times \vec{B}$
Since $\vec{dx}$ and $\vec{B}$ are $\perp$ to each other
$dF = I_2 dx \cdot B$
$= \frac{\mu_0 I_1 I_2}{4\pi x} (\frac{x}{\sqrt{x^2+x^2}} + \frac{l-x}{\sqrt{x^2+(l-x)^2}}) dx$
Total Force on CD can be found by integrating $dF$ over 0 to l.

---
(Right side of spread)

# 5 Saturday
$\therefore F = \int dF = \frac{\mu_0 I_1 I_2}{4\pi x} \int_0^l (\frac{x}{\sqrt{x^2+u^2}} + \frac{l-u}{\sqrt{x^2+(l-u)^2}}) du$
$= k [ \int \frac{x}{\sqrt{x^2+u^2}} + \frac{l-u}{\sqrt{x^2+(l-u)^2}} ] du$
where $k = \frac{\mu_0 I_1 I_2}{4\pi x}$
$\therefore F = \frac{\mu_0 2 I_1 I_2}{4\pi x} (\sqrt{x^2+l^2} - x)$.
Hence proved.
Also, $F$ = force per unit length of conductor
$= \frac{\mu_0 2 I_1 I_2}{4\pi l x} (\sqrt{x^2+l^2} - x)$
If the conductors are of infinite length.
$RHS = \frac{\mu_0 2 I_1 I_2}{4\pi x} \text{lt}_{l \to \infty} (\frac{\sqrt{x^2+l^2}-x}{l})$
$= \frac{\mu_0 2 I_1 I_2}{4\pi x}$
Chapter-4 contd.
Let E be an expression of the form
$P_1^{e_1} P_2^{e_2} \dots P_n^{e_n}$ all the
where $P_1, \dots P_n$ are prime nos. $< P$ another prime no. and $e_1, \dots e_n \in Z$, each
then in $E \pmod P$, $e_1 \dots e_n$ can take $(2n_1-1)(2n_2-1)\dots(2n_k-1)$ values where $n_m = \ ^P N_P$ (handwriting unclear, possibly $n_m$ related to period)

# 26 Monday
$1999$ It is because, for e.g. if $h_{m_1}=3$,
$e_m$ can take values $0, -1, -2, 1, 0, 1, 2, \dots$ i.e.
$5, 2, 3$ values. All other values give repeated
values of $E(\pmod P)$.
Thus total possible combinations of $E$
$= n(E) = (2h_1) \cdot (2h_2) \dots (2h_k)$
$= \prod_{m=1}^k \prod_{m=1}^n (2n_{mn}-1)$
where $n = P_n(P)$ (i.e. no. of prime nos. before $P$)

From all these values, no. of values where
$E < 1, n'(E) = \frac{n(E)}{2} = \frac{1}{2} \prod_{m=1}^n (2h_m-1)$
This is because $E$ is of the form $\frac{p}{q}$ where
$(P, q) \in N$ and $n(E)$ is the all possible
values of $p$ and $q$ so that $E(\pmod P)$ is unique
But if $\frac{p_1}{q_1}$ is one possibility, $\frac{q_1}{p_1}$ is also a
possibility and since $p_1 \neq q_1 (\pmod P), \frac{p}{q_1} \neq \frac{q_1}{p_1} (\pmod P)$ (except if $\frac{p_1}{q_1} = 1$)
Thus, total $Ah$, $p_1 > q_1, q_1 < p_1$ or $\frac{q_1}{p_1} < 1$

---
(Right side of spread)

# 27 Tuesday
Now The previous example was for $1999$
a first degree expression, i.e. where the
exponents of each integer is integer itself. But
when at least one exponent is itself a first
degree expression then the exp. is called second
degree. Thus if $E^2$ is a second degree
exp. it is of the form
$E^2 = P_1^{E_1'} P_2^{E_2'} \dots P_n^{E_n'}$
* If $q(a) = \frac{a^{P-1}-1}{P} (\pmod P)$
then $q(ab) = q(a)+q(b)$
Proof :- $q(ab) = \frac{(ab)^{P-1}-1}{P}$
Now $q(a) = \frac{a^{P-1}-1}{P}$ and $q(b) = \frac{b^{P-1}-1}{P}$
$\therefore q(a)q(b) \cdot P = \frac{(a^{P-1}-1)(b^{P-1}-1)}{P}$
$= \frac{(ab)^{P-1}-1}{P} - \frac{a^{P-1}-1}{P} - \frac{b^{P-1}-1}{P}$
$\equiv q(ab) - q(a) - q(b)$
But $LHS \approx 0$
$\therefore q(ab) = q(a)+q(b)$
Hence proved.

# 28 Wednesday
$1999$ Analogy of $m^{p-1}-1/p$ and $\log_e m$.
* If $q(m) = \frac{m^{p-1}-1}{P}$, then there's following
similarities between $q(m)$ and $\log_e m$.
1) $q(mn) = q(m) + q(n)$
2) $\frac{d}{dn} (m^n) = m^n \log_e m$, and $[\frac{d}{dn} (m^n) \pmod P] = m^n q(m)$

A very important theorem :-
If $2^{2^n}+1 = P_1^{e_1} P_2^{e_2} \dots P_n^{e_n}$ such that $P_1, P_2, \dots, P_n$ are distinct prime nos. then
$2^{n+1} = F(P_i-1), i=1, 2, \dots n$
Proof :- let's assume that the smallest power
of $2$ that divides one of $P_i-1$'s be
$m_1$, i.e.
$2^{m_1} = F(P_i-1), \forall i=1, 2, \dots n$.
and let $m_1 \le m_2 \le m_3 \le \dots \le m_n$ be the other
exponents which divides other $P_i$'s.
i.e., say,
$P_1 = 2^{m_1} a_1 + 1$
$P_2 = 2^{m_2} a_2 + 1$
$\dots$
$P_n = 2^{m_n} a_n + 1$
where $a_1, a_2 \dots a_n$ are odd.

---
(Right side of spread)

# 29 Thursday
We have to prove that $m_1 \ge n+1$.
let's denote $P_i' = \frac{2^{2^i}+1}{P_i} - \frac{M}{P_i}$ for $1999$
simplicity.
Then we've, $P_i = F(\frac{2^{2^n}+1}{2^{m_1}-1}) - (i)$
and $P_i = F(2^{P_i-1}-1) - (ii)$
$\therefore P_i = F(2^{P_i}(2^{m-P_i}-1))$
$= F(2^{P_i}(P_i'-1))$
$= F(2^{P_i-1}-1) - (iii)$
From (ii) and (iii), we've
$P_i = F(2^{HCF(P_i-1, P_i'-1)} - 1)$
Now $HCF(P_i-1, P_i'-1) = 2^{m_1}, \forall i=1, 2, \dots n$
$\dots P_i = P(2^{2^{m_1}}-1)$ (crossed out)
Also From (i) and (ii), we've
$P_i = F(2^{HCF(M-1, P_i-1)} - 1)$
$\therefore P_i = F(2^{HCF(P_i-1, P_i-1, M-1)} - 1)$
But $HCF(P_i-1, P_i'-1, M-1) = 2^{m_1}$
$\forall i=1, 2, \dots n$

# 30 Friday
$1999 \therefore P_i = F(2^{2^{m_1}}-1), \forall i=1, 2, \dots n$
$\therefore P_1 P_2 \dots P_n = F(2^{2^{m_1}}-1)$ ($\because P_i$'s are distinct)
i.e. $2^{2^n}+1 = F(2^{2^{m_1}}-1)$
But this is possible only when $M_1 \ge n+1$
Hence proved.
Note : Here we've used the fact that
$HCF(P_i-1, P_i'-1) = 2^{m_1} a$
where $a$ is odd. Proof of this is given below.
First if $i=1$, $P_1' = (1+2^{m_2} a_2) (1+2^{m_3} a_3) \dots (1+2^{m_n} a_n)$
$= 1+2^{m_2} a_2 + 2^{m_3} K$
where $K$ is odd
$= 1+2^{m_2} a'$ where $a'$ is odd.
$\because HCF(P_i-1, P_i'-1)$
$= HCF(2^{m_1} a_i, 2^{m_2} a') = 2^{m_1} a$
where $a$ is odd.
Hence proved.

If $i \neq 1$,
$P_i' = (1+2^{m_1} a_1) \dots$
$= 1+2^{m_1} a_1 + 2^{m_1} K'$, where $m > m_1$ and $K$ is odd
$= 1+2^{m_1} a'$, where $a'$ is odd
$\therefore HCF(P_i-1, P_i'-1)$
$= HCF(2^{m_i} a_i, 2^{m_1} a') = 2^{m_1} a$
where $a$ is odd.
Hence proved.

---
(Right side of spread)

# 31 Saturday
Aliter Proof of the Theorem :-
Let $2^{2^n}+1 = P_1^{e_1} P_2^{e_2} \dots P_m^{e_m}$
Then $P_1^{e_1} = F(2^{2^n}+1)$
let $^2 N_{P_1^{e_1}} = 2 m_i$, i.e. $P_1^{e_1} = F(2^{2 m_i}-1)$
$^* \ ^2 N_{P_1^{e_1}} = F(2^{2^n} \cdot 2)$, i.e. $^2 N_{P_1^{e_1}} = F(2^{n+1})$ (of the form $2^k$)
Now $P_1^{e_1} = F(2^{2^n \cdot 2} - 1)$
$= F(2^{2^n \cdot 2} - 1)$
$P_1^{e_1} = F(2^{2^n}(2^{2^n}-1)+1)$ (if $m_i < n$) (crossed out)
We can see that if $n_i = m_i$, $P_1^{e_1} = F(2)$ N.A.
But $2^{2 m_i} = P_1^{e_1} q + 1$
$\therefore P_1^{e_1} = F((P_1^{e_1} q+1)^{2^{k-m_i}-1}+1)$
$= F(2) \dots N.A.$
$\therefore m_i \nless n_i$ and $m_i \neq n_i$
$\therefore m_i > n_i$ for which
$P_1^{e_1} = F(2^{2^n}(2^{m_i-n}-1)+1)$
which is possible true ($\because P_1^{e_1} = F(2^{2^n}+1)$)
$\therefore m_i \ge n+1 \forall i=1, 2, \dots m$
Also $P_i^{e_1} = F(2^{P_i^{e_1-1}(P_i-1)}-1)$

# 2 Monday
$1999 \therefore HCF(P_i^{e_1-1}(P_i-1), 2^{m_i}) = 2^{m_i}$
$\therefore 2^{m_i} = F(P_i-1)$ ($\because P_i^{e_1-1}$ is odd)
or $2^{n+1} = F(P_i-1) \forall i=1, 2, \dots m$
Hence proved.
Note: In fact $^2 N_{P_i^{e_i}} = 2^{n+1} \forall i=1, 2, \dots m \dots *$

Alternative statement of Four Color Theorem
If there are four closed but figures
of any shape such that each one of them
touches the other have more than one conse-
cutive points common with the other three,
then there cannot exist a fifth closed
figure which have more than one consecutive
points with common to all the other four.
For e.g. if $1, 2, 3, 4$ are the closed figures.

[Diagram of overlapping shapes 1, 2, 3, 4]

We see $AB$ and $FD$ is common to 1 and 4,
$BC$ common to 2 and 4
$DE$ common to 1 and 3
$CE$ common to 2 and 3
$CD$ common to 3 and 4
and, $BE$ common to 1 and 2.

---
(Right side of spread)

# 3 Tuesday
The theorem states that there $1999$
cannot exist any other closed figure
s.t. 5 has some points common to all of $1, 2, 3, 4$.

Thus if adjacency is the criterion which is
defined by as if 1 and 2 are two shapes
are called adjacent if they share more than
one consecutive points between them.
$\Rightarrow$ Thus if $1, 2, 3, 4$ are four shapes mutually
adjacent to each other there can't exist a shape
5 which is adjacent to all of $1, 2, 3$ and $4$.
This is four colour theorem.

# Chapter 9 Contd.
In Property 1, there will be a change.
This is as follows :-
If $x \neq P$ and $x \neq P^2$, then $d(x)$ is
continuous and differentiable.
For $x \neq P$, it is already proved. lets prove
non differentiability at $x=P$ (Prime no.)
Here Lt $P(x) = \text{Lt}_{x \to P^-} P(x) - 1$
$\therefore \text{Lt}_{h \to 0^-} \frac{d(x+h)-d(x)}{h} \neq \text{Lt}_{h \to 0^+} \frac{d(x+h)-d(x)}{h}$
Hence the result.

# 4 Wednesday
$1999$ Now lets calculate in $d(x)$
the change in $d(x)$ in the infintes-
imally small interval in the vicinity
of $P$ and $P^2$.
Here Lt $d(x) = \text{Lt}_{x \to P^-} \frac{P(\sqrt{x})}{x} \prod (1-\frac{1}{P_i}) - \frac{P(x)-P(\sqrt{x})}{x}$
Let $P(P) = a, P(\sqrt{P}) = b$
$\prod_{i=1}^{P(\sqrt{P})} (1-\frac{1}{P_i}) = m$
$\therefore$ Above Limit = $\text{Lt}_{x \to P^-} m - \frac{a-1-b}{P}$
Since Lt $P(x) = a-1$ but Lt $(P(\sqrt{x})) = b$
Also $d(P) = m - \frac{a-b}{P}$
$\therefore d(P) - \text{Lt}_{x \to P^-} d(x) = -\frac{1}{P}$
Thus $d(x)$ takes an abrupt fall when $x \to P^-$,

---
(Right side of spread)

# 5 Thursday
Similarly Lt $d(x) = m - \frac{a-b}{P^2}$ (error in handwriting: should be $x \to P^2$)
and $d(P^2) = m(1-\frac{1}{P}) - \frac{a-(b+1)}{P^2}$
$= m - \frac{a-b}{P^2} - \frac{m}{P} + \frac{1}{P^2}$
$\therefore d(P^2) - \text{Lt}_{x \to P^2^-} d(x) = \frac{1}{P^2} (1-mP)$
Now, $m = (1-\frac{1}{P_1}) \dots (1-\frac{1}{P_y})$
such that $P_y < P$
Hence $m > (1-\frac{1}{2})(1-\frac{1}{3}) \dots (1-\frac{1}{P})$
or $m > \frac{1}{P}$
$\therefore mP > 1$
or $1-mP < 0$
$\therefore$ Here also $d(P^2) - \text{Lt}_{x \to P^2^-} d(x) < 0$
Thus $d(x)$ takes a fall when $x \to P^2$.
In the $\to$ We have seen earlier that
$d(x)$ is an increasing function in the
regions of differentiability. Since they
decreases when a prime no. is
encountered, they don't go out of
bound and as obtained earlier,
Lt $d(x) = 0$
$x \to \infty$
To be contd.

# 6 Friday
# Chapter 12 Series revisited
If $T_n = \sum_{i=1}^r a_i T_{n-i}$
Then $T_n = \sum_{i=1}^r b_i k_i^n$
Such that $a_m = (-1)^{m+1} \sum k_{m_1} k_{m_2} \dots k_{m_m}$
$m = 1, 2, \dots r$
And,
[Matrix Equation for coefficients b_i]
$\dots$ or $KB = T$
provided $K$ is not a singular
matrix. $(k_i \neq 1 \forall i$ and $k_i \neq k_j, \text{if } i \neq j)$
In general, $k_1, k_2, \dots k_r$ are the
solutions of the equation
$a_r + a_{r-1} x + a_{r-2} x^2 + \dots - a_1 x^{r-1} - x^r = 0$
So, $k_1, \dots, k_r$ may be imaginary
for e.g. if $F_n = -F_{n-1} - F_{n-2}$ ($F_1=F_2=1$)
Then, $k_1 = \omega, k_2 = \omega^2, b_1=b_2=-1$
$\therefore F_n = -(\omega^n + \omega^{2n})$

---
(Right side of spread)

# 7 Saturday
Properties
1. Lt $\frac{T_n}{T_{n-1}} = k_m$, where $1 \le m \le r$
$n \to \infty$ Since $m$ has no preference
If the series is as
$T_n = \sum_{m=1}^r a_m T_{n-m} + f(n)$
then $T_n = \sum_{m=1}^r b_m k_m^n + R_n$
where $R_n = f(n) T_1 + f(n-1) T_2 + \dots f(1) T_n$
$= \sum_{m=1}^n f(n+1-m) T_m$
$= \sum_{m=1}^n f(n+1-m) \sum_{a=1}^r b_a k_a^m$

Special cases -
1. If $f(n) = a = \text{constant}$
then $R_n = \sum_{m=1}^n (a \sum_{p=1}^r b_p k_p^m)$
$= a \sum_{m=1}^n \sum_{p=1}^r b_p k_p^m$

# 9 Monday
$1999 \therefore T_n - T_{n-1} = \sum b_m k_m^n - \sum b_m k_m^{n-1}$
$+ a [\sum_{m=1}^n \sum b_p k_p^m - \sum_{m=1}^{n-1} \sum b_p k_p^m]$
$= \sum b_m k_m^{n-1} (k_m-1) + a \sum_{p=1}^r b_p k_p^n$
$= \sum b_m k_m^{n-1} [k_m(1+a)-1]$
If $<T_n>$ is an A.P., RHS must be constant $\neq 0$
$\therefore k_m=1$ or $0$ (all $k$'s should be 0)
$\therefore T_n - T_{n-1} = \sum b_m k_m a$
$= d (\text{constant}) (\because k_m^{n-1}=k_m \text{ if } k_m=1, 0)$
Thus, $T_n = T_0 + nd$
$= \sum b_m + n a \sum b_m k_m$
$= C + nd$
where $C = T_0$

---
(Right side of spread)

# 10 Tuesday
# Part 2 Continuous Series
If instead of $T_n = \sum_{i=1}^r a_i(T_{n-i})$, $n > r$
We have,
$T(n) = \int_0^r f(x) T(n-x) dx, n > r$
$= \phi(n), 0 \le n \le r$
where $\phi(n)$ is a function of $n$,
then $T(n)$ is a continuous function iff
i) $\phi$ is continuous in $[0, r]$ and
ii) Lt $T(n) = \phi(r) = \text{Lt}_{n \to r^-} \phi(n)$
$n \to r^+$
Otherwise, $T(n)$ is continuous everywhere except at $n=r$. (if (2) is not valid)
Note: 1) Here $n, r \in R$ whereas in earlier cases $n, r \in N$ in case of discrete series.
2) We have Lt $T(n) = \phi(r) = T(r) = \int_0^r f(x) T(r-x) dx$
$n \to r^+$
$\therefore \phi(r) = \int_0^r f(x) \phi(r-x) dx$
in case of continuous function $T(n)$.

# 11 Wednesday
$1999$ In general,
$T(r+dr) = \int_0^{dr} f(x) T(r+dr-x) dx$
$+ \int_{dr}^r f(x) T(r+dr-x) dx$
$= \int_0^{dr} f(dr-x) T(r+x) dx + \int_{dr}^r f(x) T(r+dr-x) dx$ (variable change)
Special case :- $f(n)=1$
$\therefore T(r+dr) = \int_0^{dr} T(r+x) dx + \int_{dr}^r T(x) dx$
$= \int_0^{dr} T(r+x) dx + \int_{0}^{r} \phi(x) dx$ (if $dr \to 0$) (Correction: limit integration)
$= r dr + \int_0^r T(x) dx + \int_0^r \phi(x) dx$ (error in handwriting: seems to be deriving diff eq)
Taking $n = r+dr$, we have
$T(n) = \int_n^r T(x) dx + \int_0^r \phi(x) dx$ (Correction: likely $T'(n)$ related)
if $n \le 2r \Rightarrow n-r \le r$
$\Rightarrow n \le 2r$

---
(Right side of spread)

# 12 Thursday
In general, if $dr < r$, then
$T(n+dr) = \int_0^{dr} T(n+x) dx + \int_{dr}^r T(n-r+x) dx$
$= \int_n^{n+dr} T(x) dx + \int_{dr}^r T(n-r+x) dx$
s.t if $mr < n \le (m+1)r$
then $mr < n-r+x \le (m+1)r$
Note: We can write $\int_0^r f(x) T(n-x) dx$
or $T(n) = \int_{n-r}^n f(n-x) T(x) dx$
This form is useful in finding the soln of $T(n)$.
Related Topic :- Continuous equation
We know a polynomial eq$^n$ is of the form
$a_0 x^n + a_1 x^{n-1} + \dots + a_n = 0$
In continuous form, we can write

# 13 Friday
$1999$
$\int_0^a \phi(x) x^r dx = 0$
where $a(x)$ is a continuous $f^n$ in $[0, n]$
$* \ n^n - \ ^n C_1 (n-1)^n + \ ^n C_2 (n-2)^n - \dots + (-1)^{n-1} \ ^n C_{n-1} 1^n = n!$

An important note :-
Theorem
$D^n f(x) = \text{Lt}_{dn \to 0} \frac{\sum_{r=0}^n (-1)^{n-r} \ ^n C_r f(x + (n-r) dn)}{(dn)^n}$
where $n \in N$.
Proof: We' know $D' f(x) = \text{Lt}_{dn \to 0} \frac{f(x+dn) - f(x)}{dn}$
So $P(1)$ holds.
Let $P(m)$ holds, $m \in N$.
i.e. $D^m f(x) = \text{Lt}_{dn \to 0} \frac{\sum_{r=0}^m (-1)^{m-r} \ ^m C_r f(x+(m-r) dn)}{(dn)^m}$

---
(Right side of spread)

# 14 Saturday
$\therefore D^{m+1} f(x)$
$= \text{Lt}_{dn \to 0} \frac{D^m f(x+dn) - D^m f(x)}{dn}$
$= \text{Lt}_{dn \to 0} \frac{\sum_0^m (-1)^{m-r} \ ^m C_r f(x+(m-r) dn + dn) - \sum (-1)^r \ ^m C_r f(x+(m-r) dn)}{(dn)^{m+1}}$
After simplification, we'll obtain
$= \text{Lt}_{dn \to 0} \frac{\sum_{n=0}^{m+1} (-1)^{m+1-r} \ ^{m+1} C_r f(x+(m+1-r) dn)}{(dn)^{m+1}}$
(By applying $\ ^m C_r + \ ^m C_{r-1} = \ ^{m+1} C_r$)
Hence $P(m+1)$ holds if $P(m)$ holds.
Hence by MI, $P(n)$ is true $\forall n \in N$.
Hence proved.

# 16 Monday
$1999$ In view of the above theorem,
we can similarly define
$D^n(x) : \text{Lt}_{dn \to 0} \frac{[\sum_{r=0}^\infty (-1)^r \frac{m(m-1)\dots(m-r+1)}{r!} f(x+(m-r) dn)]}{(dn)^m}$
where $m \in R$.
Chapter - 13
Summation
$S_m = 1^m + 2^m + \dots + n^m$
Some results :-
1) $S_m = 1 - (n+1)^m + \sum_{r=0}^{m-1} \left[ \ ^{m+1} C_r S_r \right]$ (crossed out)
$S_m = \frac{(n+1)^{m+1}-1 - \sum_{r=0}^{m-1} \ ^{m+1} C_r S_r}{m+1}$
Proof: Look at the identity
$(n+1)^{m+1} - n^{m+1} = \sum_{r=0}^m \ ^{m+1} C_r n^r$
$\Rightarrow (n+1)^{m+1} - (n-1+1)^{m+1}$ (error in handwriting? Looks like deriving telescoping sum)
Similarly, $(n-1)^{m+1} - (n-2)^{m+1} = \sum_{r=0}^m \ ^{m+1} C_r (n-1)^r$ (error in handwriting: indices)
...
$2^{m+1} - 1 = \sum_{r=0}^m \ ^{m+1} C_r 1^r$

---
(Right side of spread)

# 17 Tuesday
Adding;
$(n+1)^{m+1} - 1 = \sum_{r=0}^m \ ^{m+1} C_r S_r$
Similarly, $(n+1)^{m+1} - 1 = \sum_{r=0}^{m-1} \ ^{m+1} C_r S_r + \ ^{m+1} C_m S_m + S_{m+1}$ (error in transcription: last term is $S_{m+1}$? No, $S_m$)
$= S_m (m+1) + \sum_{r=0}^{m-1} \ ^{m+1} C_r S_r$
$\therefore S_m = \frac{(n+1)^{m+1} - 1 - \sum_{r=0}^{m-1} \ ^{m+1} C_r S_r}{m+1}$
2) Similarly by using the identity
$n^{m+1} - (n-1)^{m+1} = \sum_{r=0}^m (-1)^{m+1-r} \ ^{m+1} C_r n^r$
we can get
$S_m = \frac{n^{m+1} + \sum_{r=0}^{m-1} (-1)^{m-r} \ ^{m+1} C_r S_r}{(m+1)}$
$- \dots (-1)^{m+1} (n)$ (error in handwriting: extra terms)

# 18 Wednesday
$1999$ 1) $S_m = \frac{n(n+1)^{m+1} - 1 - \sum_{r=0}^{m-1} \ ^{m+1} C_r S_r}{m+1}$
2) $S_m = \frac{n^{m+1} + \sum_{r=0}^{m-1} (-1)^{m+1-r} \ ^{m+1} C_r S_r}{m+1}$
Properties
1) If $S_m = a_0 n^{m+1} + a_1 n^m + \dots + a_m n$
then $a_0 + a_1 + \dots + a_m = S_m |_{n=1} = 1$
Proof: Since $S_m = 1$ if $n=1$
Hence the result.
2) $m+1 = \sum_{r=0}^m \left[ n^{m+1} + \sum_{r=0}^{m-1} (-1)^{m+1-r} \ ^{m+1} C_r S_r \right]$ (This line seems confused/crossed out)
$= \left[ (n+1)^{m+1} - 1 - \sum_{r=0}^{m-1} \ ^{m+1} C_r S_r \right]$
Since $S_m$ is a whole no. the result follows from (1) and (2).
3) $n(n+1) = F(S_m), m \neq 0$
(Algebraically)
i.e. $S_m = n(n+1) \phi(n)$ where $\phi(n)$ is a polynomial of $n$.

---
(Right side of spread)

# 19 Thursday
Proof: We know result is valid for $m=1, 2$.
let result $R(m)$ be valid for
$m=1, 2, \dots (r-1)$
Then $S_r = \frac{(n+1)^{r+1} - 1 - n - \sum_{k=1}^{r-1} \ ^{r+1} C_k S_k}{r+1} (\because S_0 = n)$
Since $R(m)$ is valid for $S_k, k=1, 2, \dots r-1$
we have
$S_r = \frac{(n+1)^{r+1} - (n+1) - n(n+1) \psi(n)}{r+1}$
$= \frac{(n+1) [(n+1)^r - 1] - n(n+1) \psi(n)}{r+1}$
$= \frac{n(n+1) \{(n+1)^{r-1} + \dots + 1\} - n(n+1) \psi(n)}{r+1}$
$= n(n+1) f(n)$
$= n(n+1) f(n)$ (since $n(n+1) | n(n+1)^r - n(n+1)$)
Hence proved.
by the principle of MI.

# 20 Friday
$1999$ 4) If $n(n+1)(2n+1) = F(S_m)$
if $m$ is even $> 0$
Proof: Let the result be denoted by $R(m)$.
$R(2)$ is true.
let $R(2), R(4), \dots R(2r)$ be true.
Now adding (1) and (2) we obtain
$S_m = (n+1)^{m+1} + n^{m+1} - \frac{1}{2} (\sum_{r=0}^{m-2} \ ^{m+1} C_r S_r) - 1$ (error in handwriting: coefficient of sum and range)
$m+1$
if $m$ is even.
Now, $S_2(r+1) = (n+1)^{2r+3} + n^{2r+3} - (2n+1) - 2 \sum_{k=2}^{2r} \ ^{2r+3} C_k S_k$
$2r+3$
$S_{2(r+1)} = (n+1)^{2r+3} + n^{2r+3} - (2n+1) - 2 \sum_{k=2}^{2r+3} C_k S_k$
Since $2r+3$ is odd, $k$ ranges from $2, 4, \dots 2r$.
$\therefore S_{2(r+1)} = \frac{n^{2r+3} + (n+1)^{2r+3} - (2n+1)}{2r+3}$
$- \frac{2(2n+1) \phi(n)}{2r+3}$
$\dots$
$= (2n+1) \psi(n) - (2n+1) \phi(n)$
$= (2n+1) f(n)$
($\because n^{2r+3} + (n+1)^{2r+3} \vdots n + n + 1 = 2n+1$)
Also $S_n = n(n+1) \phi(n) \forall m > 0$
Hence by principle of MI,
$R(m)$ is valid $\forall m \in 2N$.
5) $n^2(n+1)^2 = F(S_m)$, if $m$ is odd $> 1$
We can prove this by considering $S_m$ obtained by subtracting (1) from (2)
$S_m$ in terms of a polynomial
If $S_m = a_0 n^{m+1} + a_1 n^m + \dots + a_m n$
then we need to find $a_0, a_1, \dots a_m$
to know the complete polynomial.
Properties :- $a_3 = a_5 = a_7 = \dots = 0$
Proof: Before we prove this let's denote coefficient of $n^k$ in the expansion of $S_r$ by $C(r, k)$.
$\therefore$ From (2), we have
$C(m, r) = \frac{1}{m+1} \sum_{k=r-1}^{m-1} (-1)^{m+1-k} \ ^{m+1} C_k C(k, r)$
$(\because C(k, r) = 0 \text{ if } k < r)$
and $C(m, m+1) = \frac{1}{m+1} = a_0$

# 23 Monday
$1999$ $\therefore a_1 = C(m, m)$
$= \frac{1}{m+1} \ ^{m+1} C_{m-1} C(m, m)$ (transcription uncertain, formula seems recursive)
Now, $C(m-1, m) = \frac{1}{m}$
$\therefore a_1 = \frac{1}{m+1} \frac{(m+1)m}{2} \cdot \frac{1}{m} = \frac{1}{2}$
$= \frac{1}{2} \forall m$.
Now, coming back to the proof,
We know $n+1 = F(S_m) \forall m \ge 1$
$\therefore$ By factor theorem we have
$a_0 (-1)^{m+1} + a_0 (-1)^m + \dots + a_m (-1) = 0$
or $a_0 - a_1 + a_2 - a_3 + \dots = 0 \dots (i)$
Also, $a_0 + a_1 + a_2 + \dots + a_m = S_m |_{n=1} = 1$
Subtracting (i) from (ii), we get
$a_1 + a_3 + a_5 + \dots = \frac{1}{2}$
or, $\frac{1}{2} + a_3 + a_5 + a_7 + \dots = \frac{1}{2}$
$(\because a_1 = \frac{1}{2})$
$\therefore a_3 + a_5 + \dots = 0 \forall m \ge 1$
When $m=3, a_3=0$
$m=5, a_3 + a_5 = 0 \Rightarrow a_5 = 0 (\because a_3 = 0)$
And so on.
This assumption that if $a_3=0$ for $m=3$
$a_3=0 \forall m$, is due to the fact that
$a_3 = C(m, m-2) = \frac{1}{m+1} \sum (-1)^{m+1-k} \ ^{m+1} C_k C(k, m-2)$
So $C(m, m-2)$ depends on $C(k, m-2)$
$k < m$
If all the $C(k, m-2), k < m = 0$
then by MI principle $C(m, m-2) = 0$
Same is valid for $a_5, a_7$ etc.
Hence proved.
From (i) and (ii), we get
$a_0 + a_2 + \dots = \frac{1}{2}$
We have $a_0 = \frac{1}{m+1}$
$\therefore a_2 + a_4 + \dots = \frac{1}{2} - \frac{1}{m+1} = \frac{m-1}{2(m+1)}$

# 25 Wednesday
$1999$ Now let's put $C(m, r) = b_{m-r} \frac{|m}{|r}$
Then from (3) we have
$b_{m+1-r} \frac{|m}{|r} = \frac{1}{m+1} \sum_{k=r-1}^{m-1} (-1)^{m+1-k} \frac{|m+1}{|k |m+1-k} b_{k-r} \frac{|k}{|r}$
$= \frac{|m}{|r} \sum_{k=r-1}^{m-1} (-1)^{m+1-k} \frac{b_{k-r}}{|m+1-k}$
$\therefore b_{m+1-r} = \sum_{k=r-1}^{m-1} \frac{b_{k-r}}{|m+1-k} (-1)^{m+1-k}$ --- (4)
Now, $C(m, r) = a_{m+1-r}$
$\therefore b_{m+1-r} = a_{m+1-r} \frac{|m}{|m}$ (something wrong with indices, $a_k$ coeff of $n^{m+1-k}$?)
$\therefore b_3 = b_5 = \dots = 0$
and $b_1 = \frac{1}{2}$. Also $b_0 = 1$
In (4) putting $k = m+1-t$ and $r = m+1-a$
We ultimately get
$b_a = \sum_{t=2}^{a+1} (-1)^t \frac{b_{a+1-t}}{|t} \dots (5)$
Thus value of $b_a$ is independent of $m$. Hence
$b_0, b_1, \dots$ are constants.

---
(Right side of spread)

# 26 Thursday
Thus we have
$S_m = |m \sum_{r=0}^m \frac{b_r}{|m+1-r} n^{m+1-r}$ --- (8)
where $<b_r>$ is given by relation (5)
and $b_0=1$.
From (5) we also get $\sum_{t=1}^{a+1} (-1)^t \frac{b_{a+1-t}}{|t} = 0$
Putting $k = a+1-t$, we get
$\sum_{k=0}^a (-1)^{a+1-k} \frac{b_k}{|a+1-k} = \sum_{k=0}^a \frac{(-1)^k b_k}{|a+1-k} = 0 \forall a \ge 1$
Also from (8), putting $n=1$, we have
$\sum_{k=0}^a \frac{b_k}{|a+1-k} = \frac{1}{|a} \dots (9)$
Adding (7) and (9), we have
for $a \ge 1$, $\sum_{k=0}^{[a/2]} \frac{b_{2k}}{|a+1-2k} = \frac{1}{2|a} \dots (10)$
Since $b_1, b_3, b_5 \dots$ are known,
(10) is more important result than (7) and (9).

# 27 Friday
$1999$ Theo, $b_{2k} = \frac{1}{2|2k} - \sum_{r=0}^{k-1} \frac{b_{2r}}{|2(k-r)+1}$
for $k \ge 1$
Harmonic Series
When $m < 0$, $S_m = \frac{1}{1^{-m}} + \frac{1}{2^{-m}} + \dots + \frac{1}{n^{-m}}$
We cannot find a general expression for $S_m$ in terms of $n$ in this case. We denote $S_m$ by $H_{-m}$.
Thus, $H_m = \frac{1}{1^m} + \frac{1}{2^m} + \dots + \frac{1}{n^m}, m \ge 0$
Obviously $H_m (n)$ is
We denote $\text{lt} H_m(n)$ by $N_m$
Properties :-
1) If $P$ is a prime no., then $P = F(N_{P-1})$ (meaning numerator of $N_{P-1}$)
if $n = P-1$
Proof: Let We know that
$\frac{1}{r} \equiv r^{P-2} (\pmod P)$

---
(Right side of spread)

# 28 Saturday
$\therefore H_m \equiv 1^{m(P-2)} + 2^{m(P-2)} + \dots + n^{m(P-2)} (\pmod P)$
(for all $m$)
$\equiv S_{m(P-2)} (\pmod P)$
Now $n+1 = F(S_m) \forall m \ge 1$
$\therefore$ If $n=P-1, P = F(S_{m(P-2)})$
$\therefore H_m \equiv 0 (\pmod P) \Rightarrow P = F(N_m)$
ii) If $m$ is odd, $(n+1)^2 = F(S_m)$
$\therefore P^2 = F(N_m)$ if $m$ is odd and $n=P-1$
iii) $P = F(N_{2m})$ if $n = \frac{P-1}{2}$
We know $2n+1 = F(S_{2m}), m \ge 1$
$\therefore$ if $n = \frac{P-1}{2}, P = F(S_{2m(P-2)})$
$= F(N_{2m})$
iv) Since $\frac{1}{r} \equiv r^{P^n(P-1)-1} (\pmod {P^n})$
$\therefore H_m \equiv S_{m[P^n(P-1)-1]} (\pmod {P^n})$
$P^n(P-1)-1$ is always odd
if $P$ is prime.

# 30 Monday
$1999$ If $S_p = \sum_{n=1}^\infty \frac{1}{n^p}, p > 1$
Then,
$S_p = 1 + \frac{1}{(p-1)2^{p-1}} + \frac{1}{(p-1)} \sum_{r=0}^\infty \frac{(-1)^r}{2^{p+r}} C_{r+2} (S_{p+r+1}-1)$
Proof We have $\frac{1}{n(n+1)^p} = S_p - 1 \dots (i)$
Now, LHS
$= \sum_{n=1}^\infty \frac{1}{n^p} (1+\frac{1}{n})^{-p}$
$= \frac{1}{2^p} + \sum_{n=2}^\infty \frac{1}{n^p} (1 - \frac{p}{n} + \frac{p(p+1)}{2 n^2} - \dots)$
$= \frac{1}{2^p} + \sum_{n=2}^\infty \frac{1}{n^p} \sum_{r=0}^\infty (-1)^r \ ^{p+r-1} C_r \frac{1}{n^r}$ (using binomial exp)
$= \frac{1}{2^p} + \sum_{r=0}^\infty (-1)^r \ ^{p+r-1} C_r (S_{p+r} - 1) \dots (ii)$
From (i) and (ii), we get
$S_{p+1} = \frac{1}{2^p} + \sum_{r=1}^\infty (-1)^r \ ^{p+r-1} C_r (S_{p+r} - 1)$
or, $1 = \sum_{r=0}^\infty \ ^{p+r-1} C_r (S_{p+r} - 1)$
or, $(S_{p+1}-1) + 1 = \sum_{r=1}^\infty \ ^{p+r-1} C_r (S_{p+r}-1)$
$S_{p+1} - 1 = \frac{1}{p} + \frac{1}{p} \sum_{r=2}^\infty \ ^{p+r-1} C_r (S_{p+r}-1)$
Or
$S_p = 1 - \frac{1}{(p-1)} [ 1 - \sum_{r=0}^\infty \ ^{p+r} C_{r+2} (S_{p+r+1}-1) ]$ (using index shift) (This part is heavily edited in source)
Adding (i) and (ii) and putting $p=2$, we get
$S_2 = \frac{\pi^2}{6} = \frac{3}{4} + \sum_{r=1} (S_{2r+1}-1)$

---
(Right side of spread)

# 31 Tuesday
$S_{p+1} = 1 + \frac{1}{p 2^p} + \frac{1}{p} \sum_{r=2}^\infty (-1)^r \ ^{p+r-1} C_r (S_{p+r}-1)$
Replacing $p$ by $p-1$ and $r$ by $r+2$,
we get the desired result.
Hence proved.
Similarly, since $S_p = \sum_{n=2}^\infty \frac{1}{(n-1)^p}$
$= \sum_{n=2}^\infty \frac{1}{n^p} (1-\frac{1}{n})^{-p}$
$= \sum_{n=2}^\infty \frac{1}{n^p} \sum_{r=0}^\infty \ ^{p+r-1} C_r (\frac{1}{n^r})$ (using binomial exp for $(1-x)^{-p}$)
$= \sum_{r=0}^\infty \ ^{p+r-1} C_r (S_{p+r}-1)$
or, $1 = \sum_{r=1}^\infty \ ^{p+r-1} C_r (S_{p+r}-1)$
or, $p(S_{p+1}-1) + 1 = \sum_{r=2}^\infty \ ^{p+r-1} C_r (S_{p+r}-1)$
$S_{p+1} = 1 - \frac{1}{p} + \frac{1}{p} \sum_{r=2}^\infty \ ^{p+r-1} C_r (S_{p+r}-1)$
Or
$S_p = 1 - \frac{1}{(p-1)} [ 1 - \sum_{r=0}^\infty \ ^{p+r} C_{r+2} (S_{p+r+1}-1) ]$ (ii)
Adding (i) and (ii) and putting $p=2$, we get
$S_2 = \frac{\pi^2}{6} = \frac{3}{4} + \sum_{r=1}^\infty (S_{2r+1}-1)$

# 1 September Wednesday
1999 From the entry at (30th Dec)
We can see that
$\frac{\pi}{2(2p+1)} = \sum_{r=1}^p [(-1)^{r+1} \frac{\pi^{2(p-r)}}{2p+1} (1-\frac{1}{2^{2r-1}}) S_{2r}]$ (error in handwriting: indices and terms)
$\dots$
(12)
We can easily prove by induction that
$S_{2p}$ is of the form $\frac{\pi^{2p}}{a_p}, p \ge 1$
Then (12) becomes
$[\frac{1}{2(2p+1)} = \sum_{r=1}^p [(-1)^{r+1} \frac{1}{a_{p-r}} (1-\frac{1}{2^{2r-1}}) (\frac{1}{a_r})]]$
$\dots$ (13)

By using this formula, we can determine
$a_p$ when $a_{p-1}, a_{p-2}, \dots, a_1$ are known.
for e.g. $\rightarrow a_1=6, a_2=90, a_3=945$ etc.
Also, from (4) on that page,
$\frac{11^{2n}}{m^{2n+1}} = \sum_{r=0}^{\frac{m-1}{2}} (-1)^r n^{m} P_r \sum_{n=0}^\infty \frac{(-1)^n}{(2n+1)^{2m+1}}$ (formula unclear, heavily edited)
$\dots$ (14)

---
(Right side of spread)

# 2 Thursday
From (14) we can find $\sum_{n=0}^\infty \frac{(-1)^n}{(2n+1)^p}$ 1999
e.g.,
Putting $m=1$, we get $\sum \frac{(-1)^n}{2n+1} = 1 - \frac{1}{3} + \frac{1}{5} - \frac{1}{7} + \dots$
$= \frac{\pi}{4}$
let $\frac{1}{a_n (1-\frac{1}{2^{2n-1}})} = b_n$
Then from (13), we have
$\sum_{r=1}^p (-1)^{r+1} \frac{b_r}{|2(p-r)+1} = \frac{1}{2|2p+1}$ --- (15)
$\left[ \because \sum_{n=1}^\infty \frac{1}{n^{2p}} = \frac{\pi^{2p}}{b_p (2^{2p}-1)} \right]$
where $b_p$ is given by (15)
$* \ \sum_{n=1}^\infty (S_{2n-1}) = \sum_{n=1}^\infty (\frac{1}{2^{2n}} + \frac{1}{3^{2n}} + \dots)$
$= \sum_{m=2}^\infty \frac{1}{m^{2n}} (\frac{1}{1-\frac{1}{m^2}})$
$= \sum_{m=2}^\infty \frac{1}{m^2-1} = \frac{1}{2} \sum_{n=1}^\infty (\frac{1}{n-1} - \frac{1}{n+1})$
$= \frac{1}{2} (\frac{1}{1} + \frac{1}{2}) = \frac{3}{4}$

# 3 September Friday
1999
Similarly, $\sum_{n=2}^\infty (S_n-1) = 1$
Proof
$\sum_{n=2}^\infty (S_n-1) = \sum_{n=2}^\infty (\frac{1}{2^n} + \frac{1}{3^n} + \dots)$
$= \sum_{m=2}^\infty \frac{1}{m^2 (1-\frac{1}{m})} = \sum_{m=2}^\infty \frac{1}{m(m-1)}$
$= \sum_{m=2}^\infty (\frac{1}{m-1} - \frac{1}{m}) = 1$
* Similarly, $\sum_{n=2}^\infty (S_{2n-1}-1) = \sum_{n=2}^\infty (S_{2n-1}) - \sum_{n=2}^\infty (1)$ (error: should be $S_{2n}$)
$= 1 - \frac{3}{4} = \frac{1}{4}$
$\therefore 1 - \frac{3}{4} = \frac{1}{4}$

An important formula
1) Since $\text{Cos} nx = \text{Re} \{ (\text{Cos} x + i \text{Sin} x)^n \}$
We've,
$\text{Cos} nx = \sum_{r=0}^{m} (-1)^r \text{Cos}^{n-2r} x (\ ^n C_{2r+1} + \ ^n C_{2r})$ (formula unclear)
where $m = \frac{n}{2}$, if $n$ is even
$= \frac{n-1}{2}$, if $n$ is odd

---
(Right side of spread)

# 4 Saturday
Chapter 2 (contd.)
We already know that if $^m N_p = n$
then
$(\frac{m^{2+n}}{2m}) \equiv (\text{Cos} \frac{2\pi k}{n}) \pmod P \dots (i)$
for $(\forall k \text{ coprime to } n, \text{ for } k=1, \dots n)$ (text cut off)
Now putting $x = \frac{2\pi}{n}$ in (1), we've
$\text{Cos} 2\pi = 1 = \sum_{r=0} (\text{Cos} \frac{2\pi}{n})^{n-2r} (\ ^n C_{2(r+1)} + \ ^n C_{2r}) (-1)^r$
and by (i),
$\sum_{r=0}^l (-1)^r (\frac{m^{2+n}}{2m})^{n-2r} (\ ^n C_{2(r+1)} + \ ^n C_{2r}) \equiv 1 \pmod P$
where $l = \frac{n}{2}$, if $n$ is even
or $= \frac{n-1}{2}$, if $n$ is odd.
To be contd.

Theorem Def^n :- Define a function
$D(m, n)$ such that
$D(m, n) = \sum_{d|n} D(m-1, d)$
and $D(0, n) = 1 \forall n \in N$

# 6 September Monday
1999 Theorem :- $(S_p)^m = \sum_{n=1}^\infty \frac{D(m-1, n)}{n^p}$
$\rightarrow$ no. of factors of n.
Proof: We will prove this by induction.
Case for $m=1$ is clear.
Let for some $m \in N$, the theorem
is true.
Then $(S_p)^m = \sum_1^\infty \frac{D(m-1, n)}{n^p}$
$\therefore (S_p)^{m+1} = S_p^m \cdot S_p$
$= \sum \frac{D(m-1, n)}{n^p} \cdot \sum \frac{1}{n^p}$
$= \sum_{n_1=1}^\infty \sum_{n_2=1}^\infty \frac{D(m-1, n_1)}{(n_1 n_2)^p}$
let $n = n_1 n_2$ then no. of
possible values for $n_1 = d(n)$
Also $n_1 | n$.

---
(Right side of spread)

# 7 Tuesday
$\therefore RHS = \sum_{n=1}^\infty \frac{1}{n^p} \sum_{n_1|n} D(m-1, n_1)$
$= \sum_1^\infty \frac{D(m, n)}{n^p}$ (By def^n of $D(m, n)$)
Hence result is true for $m+1$.
Hence proved by MI.

Result (1) - $D(m, n) = \sum_{d|n} D(m-r, d) D(r-1, \frac{n}{d})$
where $1 \le r \le m$
Proof: We've
$S_p^m = S_p^{m-r} \cdot S_p^r$
$\sum \frac{D(m-1, n)}{n^p} = \sum \frac{D(m-r-1, n)}{n^p} \sum \frac{D(r-1, n)}{n^p}$
$= \sum \frac{1}{n^p} \sum_{d|n} D(m-r-1, d) D(r-1, \frac{n}{d})$
$\therefore D(m-1, n) = \sum_{d|n} D(m-r-1, d) D(r-1, \frac{n}{d})$
(Equating coefficients on $\frac{1}{n^p}$)
Finally replacing $m$ by $m+1$ we
get the result.
(2) $D(m, n)$ is multiplicative
for $\forall m \in N$

# 8 September Wednesday
1999 i.e. $D(m, n_1) \cdot D(m, n_2) = D(m, n_1 n_2)$
provided $gcd(n_1, n_2) = 1$
Since $D(1, n)$ is known to be multiplicative
and $D(m, n) = \sum_{d|n} D(m-1, d)$ then
result follows from induction.
Result (3): If $n = p^q$, p is prime.
Then $D(m, n) = \ ^{q+m} C_m$
Proof: Result is clear for $m=1$;
let for $m \in N$ this is true.
$\therefore D(m+1, n) = \sum_{d|n} D(m, d)$
Now, if $d|n$ then $d = p^k, k=0, 1, \dots q$
$\therefore D(m+1, n) = \sum_{R=0}^q \ ^{k+m} C_m$
$= \sum \ ^{k+m} C_m = \ ^{q+m+1} C_{m+1} = \ ^{q+m+1} C_q$ *
(identity: $\sum_{i=r}^n \ ^i C_r = \ ^{n+1} C_{r+1}$)
Hence the result.

---
(Right side of spread)

# 9 Thursday
Theorem :- If $n = p_1^{q_1} \dots p_r^{q_r}$ 1999
then $D(m, n) = \prod_{k=1}^r \ ^{q_k+m} C_m$
The proof follows from directly from
results (2) and (3).
* Proof: By induction
let $\sum_{k=0}^{q_1} \ ^{k+m} C_m = \ ^{q_1+m} C_{m+1}$
$\therefore \sum_{k=0}^{q+1} \ ^{k+m} C_m = \ ^{q_1+m} C_{m+1} + \ ^{q+1+m} C_m$
$= \ ^{q+1+m} C_{m+1}$. Hence proved
To be contd.

# 10 September Friday
1999 Theorem: Proposition (Unsolved)
Take a no. a. Then follow the
following algorithm.
Step 1. If a is even, then $a = \frac{a}{2^n}$
Such that a is odd now.
Step 2: If a is odd, $a = 3a+1$.
Step 3: If a is 1, terminate
else, go back to Step 1.
The proposition states that no. of
steps required to reach terminate
the algorithm is finite for any given
no. a., i.e. we will always reach
1 by following the algorithm.
The proof is yet not done. But
I've proceeded (I think) in doing
the proof E. Here is my
progress.

---
(Right side of spread)

# 11 Saturday
We can assume that a is odd
since even 'a' is even reduces
to the former only after step 1.
Thus, after 1st step, Instead of
denoting a replacing a by $3a+1$
we assume, the following sequence
$T_0 = a$
$T_1 = \frac{3a+1}{2^{m_1}}$
$T_2 = \frac{3T_1+1}{2^{m_2}}$ and $T_n = \frac{3T_{n-1}+1}{2^{m_n}}$
where $T_i$ is odd integer
$\forall i=1, 2, \dots n$
Thus, the proposition now states
that
$T_n=1$ for a finite n & for
any given $T_0=a$
We also define a sequence $M_1, M_2, \dots M_n$
such that
$M_1 = m_1, M_2 = m_1+m_2$,
$\dots M_n = m_1+m_2+\dots+m_n$
Then, we'll find that
$T_n = \frac{3^n a + 3^{n-1} + 3^{n-2} 2^{M_1} + \dots + 2^{M_{n-1}}}{2^{M_n}}$

# 13 September Monday
1999
$T_n = \frac{3^n a + 3^{n-1} + 2^{m_1} \cdot 3^{n-2} + \dots + 2^{M_{n-1}}}{2^{M_n}}$
We can prove it using Mathematical
Induction.
Let $m = \text{Max}(m_1, m_2, \dots, m_n)$
$\therefore T_n < \frac{3^n a + 3^{n-1} + 2^m \cdot 3^{n-2} + \dots + 2^{m(n-1)}}{2^{M_n}}$
$T_n < \frac{3^n a + 2^{mn} \frac{3^n}{2^m-3}}{2^{M_n}}$ if $m > 1$
and $T_n = \frac{3^n a + 3^n-2^n}{2^n}$, if $m=1$
In the last case we see that
$T_n$ is not an integer if $2^n \nmid F(a)$
which must be true for
sufficiently large $n$.
Thus $m > 1$.

---
(Right side of spread)

# 14 Tuesday
$\therefore T_n < \frac{3^n a (2^m-3) + 2^{mn} - 3^n}{2^{M_n} (2^m-3)}$
$< \frac{3^n [a(2^m-3)-1] + 2^{mn}}{2^{M_n}}$
Now, Lt $[RHS] = \text{Lt}_{n \to \infty} \frac{2^{(mn-M_n)}}{[1+(\frac{3}{2^m})^n K]}$
where $K = a(2^m-3)-1$
$= \text{constant}$
$\because = \text{Lt}_{n \to \infty} 2^{(mn-M_n)} \cdot 1$
Now, as $n \to \infty, M_n \to mn$
$\therefore Lt_{n \to \infty} [RHS] = 1$
Since $T_n$ is a positive integer,
it should also approach 1 as $n \to \infty$
To be contd.

# 15 September Wednesday
1999 Chapter - 10 Contd.
Thus for a prime, no. we can
only define a set of derivatives and
denote each element by a specific symbol
This is defined as follows.
Let $f$ be a periodic function
modulo P, such that
The $f(x+d) \equiv f(x) (\pmod P)$
and $f(x+d') \not\equiv f(x) (\pmod P)$
$\forall d' < d$ for all $x$.
Then we define
$f_1(a, b) = \text{Lt}_{\substack{dx_1 \to a \\ dx_2 \to b}} \frac{f(x+ad)-f(x)}{bP}$ $(\pmod P)$
Such that $0 \le a < P-1$
and $0 \le b \le P-1$
Also $f_1(0, 0) \equiv f'(x) (\pmod P)$
Thus there are in total $(P)(P-1)$ H
derivatives modulo P.
Set of all these derivatives is
denoted as $F_1(f) (\pmod P)$
Thus
$n(F_1(\pmod P)) \le P(P-1)$
$\le P^2 P^*$ (text unclear, likely $P^2-P$)
if $f(x)$ is a periodic function modulo P.

---
(Right side of spread)

# 16 Thursday
If $f$ is a non-periodic $f^n$ it has 1999
only a single derivative which is
equal to $f_1(0, 0)$ or $f'(x)$.
If $f(x+d) = f(x) (\pmod P)$
but $f(x+d) \neq f(x)$
then $n(F_1(\pmod P)) \le P(P-1)$
But if $f(x+d) = f(x) \forall x$
Then $n(F_1(\pmod P)) = 1$
and $f_1(x) = f_1(0, 0)$
Examples :-
1) $m^x$ Since $m^x \equiv m^x (\pmod P)$
$\therefore d = P-1$, where $n = \ ^m N_P$
Thus
$F_1(m^x \pmod P) = \{ m^x \log m \} \cup \{ m^x \frac{a}{b} q; 0 < a < P \dots \}$
where $q \equiv \frac{m^P-1}{P} (\pmod P)$
This is also written as
$m^x [ \{ \log m \} \cup \{ \frac{a}{b} q; \substack{0 < a < P-1 \\ 0 < b \le P-1} \} ]$

# 17 September Friday
1999 Principle value of $F_1(\pmod P)$ -
$f_1(0, 0)$ is called the principal value
of $F_1$.
2nd Principal of $F_1(\pmod P)$ -
$f_1(1, 1)$ is called the 2nd Principal or
Simple P-value of $F_1(\pmod P)$ in case
$f$ is periodic modulo P.
Thus in the above example,
Principal value = $m^x \log m$
2nd Principal / P-value = $m^x q$
Modification in the concept of Ch-4.
The modulo operator is valid only
when the operand is a rational no.
or a proper surd with integral rational
powers. In the relation, these are
defined as follows :-
If a is an integer, and
$p$ and $q$ are two relatively prime
integers such that $q \not\equiv 0 (\pmod P)$

---
(Right side of spread)

# 18 Saturday
Such a polynomial always exist for a simple
according to the theorem in (Dec 21).
then $\frac{p}{q} \equiv a (\pmod P)$
$\Rightarrow p \equiv aq (\pmod P)$
2) If $p, q$ are two integers, then
$\sqrt[q]{p} \equiv a (\pmod P)$
$\Rightarrow p \equiv a^q (\pmod P)$
3) If $b, a_1, a_2 \dots a_n, p_1, p_2 \dots p_n$ are
integers such that
$p = \sqrt[p_1]{a_1} + \sqrt[p_2]{a_2} + \dots \sqrt[p_n]{a_n} + b$
then $p \equiv a (\pmod P)$
$\Rightarrow f(a) \equiv 0 (\pmod P)$
where $f(x)$ is a polynomial in SEP. SUN. 19
$x$ with integral coefficients and
$f(p) = 0$ *
Note :- Here, if $p \equiv a (\pmod P)$
and $p \equiv b (\pmod P)$
$a \not\equiv b (\pmod P)$
Since $\sqrt[q]{a}$ has $q$ roots.

# 19 Wednesday
1999 $f_1(1,1) \neq 0 \pmod P$
Then $F_1 = \{ n; 1 \le n \le P-1 \} \pmod P$
as $<n f_1(1,1)>$ is a residual system.

An important note :-
An ordered set - If $a_1, a_2, \dots, a_n$ is
a set of elements such that the order
is important then the set is represented
as follows :-
$A = \{ a_1, \{a_1, a_2\}, \{a_1, a_2, a_3\}, \dots, \{a_1, a_2, \dots, a_n\} \}$
or quite clearly, $A$ is unique for
a particular order of $<a_n>$.

Ch-12 contd ->
If $T_n = \sum_{m=1}^n a_m T_{n-m} + C$, $C$ is a
real constant
We find the closed form as follows :-
let $T_n = \sum a_m T_{n-m} + C$
and $T_{n-1} = \sum a_m T_{n-m-1} + C$
$\therefore T_n - T_{n-1} = \sum_{m=1}^n a_m (T_{n-m} - T_{n-m-1})$
let $S_n = T_n - T_{n-1}$

---
(Right side of spread)

# 20 Thursday
Then $S_n = \sum_{m=1}^n a_m S_{n-m}$
where $S_n$ can be determined as usually.
Thus $T_n = \sum_{m=1}^n S_m + T_0$
$= \sum_{m=1}^n \sum b_k k^m + T_0$
$= \sum b_k \frac{k(k^n-1)}{k-1} + T_0$
$= \sum C_k k^n + C$
where $C = T_0 - \sum \frac{b_k k}{k-1}$
Note: here $C$ is not arbitrary.
If $k_1 = 1$, then $S_n = n b_1 + \sum_{k=2}^n b_k k^n$
$\therefore T_n = b_1 \frac{n(n+1)}{2} + \sum_{k=2}^n C_k k^n + C$
$= A n^2 + B n + \sum_{k=2}^n C_k k^n + C$
In general, if $k_1=k_2=\dots=k_r=1$
Then $T_n$ is a polynomial of degree $r+1$
plus $\sum C_k k^n + C$.
e.g. $T_n = 2 T_{n-1} - T_{n-2} + C$
Here $a_1=2, a_2=-1$
$\therefore x^2-2x+1=0 \Rightarrow (x-1)^2=0$
$\Rightarrow k_1=k_2=1$.
$\therefore T_n = A n^2 + B n + C'$

# 21 Friday
1999 $\because S_n = \sum a_m S_{n-m}$
Closed form of $S_n$ is, as we know
$S_n = \sum b_m k_m^n$
$\therefore T_n = T_{n-1} + \sum b_m k_m^n$
Similarly, $T_{n-1} = T_{n-2} + \sum b_m k_m^{n-1}$
Adding,
$T_n = T_0 + \sum b_m k_m$
$\dots$
$T_n = T_0 + \sum b_m k_m (k_m^{n-1})$ (error in handwriting: sum of GP)
$\dots$
$= T_0 + \sum b_m k_m \frac{(k_m^n-1)}{k_m-1}$
$T_n = T_0 + \sum \frac{b_m k_m}{k_m-1} (k_m^n-1)$
$= \frac{C}{1-\sum a_i} + \sum \frac{b_m k_m}{k_m-1} (k_m^n)$
Putting, $C_m = \frac{b_m k_m}{k_m-1}$, we get
$T_n = \sum_{m=1}^r C_m k_m^n + \frac{C}{1-\sum a_i}$
where $K_i$ are roots of eq$^n$
$x^n - a_1 x^{n-1} - \dots - a_r = 0$

---
(Right side of spread)

# 22 Saturday
Since this is an identity, the
following terms must vanish
1) $a_n + a_{n-1} k_m + \dots + a_1 k_m^{n-1} - k_m^n$
for $m=1, 2, \dots, r$
2) $(1-\sum a_i) (T_0 - \sum \frac{b_m k_m}{k_m-1}) - C$
From 1), $k_m$ = root of eq$^n$
$x^n - a_1 x^{n-1} - a_2 x^{n-2} - \dots - a_r = 0$
for $m=1, 2, \dots r$
From 2), $T_0 = \sum \frac{b_m k_m}{k_m-1} + \frac{C}{1-\sum a_i}$
$\therefore$ from (i),
$T_n = T_0 + \sum \frac{b_m k_m}{k_m-1} (k_m^n-1)$
$= \frac{C}{1-\sum a_i} + \sum \frac{b_m k_m}{k_m-1} (k_m^n)$
Putting, $C_m = \frac{b_m k_m}{k_m-1}$, we get
$T_n = \sum_{m=1}^r C_m k_m^n + \frac{C}{1-\sum a_i}$
where $K_i$ are roots of eq$^n$
$x^n - a_1 x^{n-1} - \dots - a_r = 0$

# 23 Sunday
1999
Also, $\phi(u)$ is a polynomial in $u$
Such that
$\phi_u = \sum C_m \phi_{u-m} + f(u)$
As such, $\phi_u$ is $T_u$ is composed of two
parts -
1) $\sum C_m K_m^n$ is called the exponential
part $E(n)$, which satisfies
$E(n) = \sum a_m E(n-m)$
and 2) $\phi(n)$ is called the polynomial part
which itself satisfies the general
relation: $\phi(u) = \sum a_m \phi(u-m) + f(n)$

Another method of finding the closed form
of $T_n$ is by successive differentiation on both
sides.
Foreg. If $T_u = \sum a_m T_{u-m} + C$
$\Rightarrow \frac{d T_u}{du} = \sum a_m \frac{d T_{u-m}}{du}$
Let $\frac{d T_u}{du} = \sum C_m k_m^n$
or $\int_{T_0}^T d T_u = \int_0^n \sum C_m k_m^n du$
or, $T_u - T_0 = \sum \frac{C_m}{\log k_m} (k_m^n - 1)$
or, $T_u = T_0 + \sum C_m' (k_m^n - 1)$
Rest of procedure is
similar

---
(Right side of spread)

# 24 Monday
where $d = \frac{C}{1-\sum a_i}$, provided $K$ is not a
singular matrix.
$* \text{Similarly, if } T_n = \sum a_m T_{n-m} + C n + C_2$
then we'll write $S_n = T_n - T_{n-1}$
So that
$S_n = \sum a_m S_{n-m} + C$
and we get
$T_n = \sum_{m=1}^n S_m + T_0$
$= \sum C_m k_m^n + \frac{C n}{1-\sum a_m} + C'$
$\dots$
$\left[ \text{The closed form in this case is } \right.$
$T_n = \sum C_m k_m^n + \frac{C_1 n + C_2 - C_1 \sum m a_m}{(1-\sum a_m)^2}$ (error in handwriting: denominator squared?)
$\dots$
$T_n = \sum C_m k_m^n + \frac{C n}{1-\sum a_m} + C'$
And solve for $T_0$ accordingly.
$\left[ \text{The closed form in this case is} \right.$
$T_n = \sum C_m K_m^n + \frac{C n + C_2 - C \frac{\sum m a_m}{1-\sum a_m}}{1-\sum a_m}$ (formula heavily edited)
$T_u = \sum C_m K_m^n + \frac{C n + C_2}{1-\sum a_m} - \frac{C \sum m a_m}{(1-\sum a_m)^2}$

# 26 Wednesday
1999 Sometimes, the form in which
$T_n$ is related to $T_0$ only is
important, so the method of calculus
readily finds the sol$^n$ even if $f(n)$ is not a
polynomial.
for e.g; Let $T_u = \sum a_m T_{u-m} + a^n$
So, $\frac{d T_u}{du} = \sum a_m \frac{d T_{u-m}}{d(u-m)} + a^n \log a$
or, we've
$S_u = T_u \log a - \frac{d T_u}{du}$
$= \sum a_m S_{u-m}$
$\therefore \frac{d T_u}{du} - T_u \log a = \sum C_m' K_m^u$
This is a linear differential eq$^n$ with
the I.F = $e^{-\int \log a du} = a^{-u}$
$\therefore \frac{d}{du} (a^{-u} T_u) = \sum C_m' K_m^u a^{-u}$ (error in handwriting: $K_m^u \cdot a^{-u} = (K_m/a)^u$)
or, $d(a^{-u} T_u) = \sum C_m' (K_m/a)^u du$
Integrating LHS from
when $u=0, a^{-u} T_u = T_0$
$\therefore \text{Integrating both sides from } u=0 \text{ to } u$
$a^{-u} T_u - T_0 = \sum C_m (\frac{K_m^u}{a^u} - 1)$
where $C_m = \frac{C_m'}{\log(K_m/a)}$

---
(Right side of spread)

# 27 Thursday
$\therefore T_u = a^u (T_0 + \sum C_m (K_m/a^u - 1))$
Closed form in this case, is
$T_n = \sum C_m K_m^n + \frac{1}{1-\sum \frac{a_m}{a^m}} b_n$ (Wait, formula is $a^n / (1 - \sum a_m a^{-m})$?)
and $K_i$ is the sol$^n$ of eq$^n$
$x^n - b_1 x^{n-1} - b_2 x^{n-2} \dots - b_r = 0$
where $b_m = \frac{a_m}{a^m}$
$\therefore T_n = a^n (\sum C_m K_m'^n + \frac{1}{1-\sum b_m})$
$= a^n (\sum C_m k_m'^n + d)$
where $d = \frac{1}{1-\sum \frac{a_m}{a^m}}$, and,
$\begin{bmatrix} K_1 & K_2 & \dots & K_r \\ \dots & \dots & \dots & \dots \\ K_1^r & K_2^r & \dots & K_r^r \end{bmatrix} \begin{bmatrix} C_1 \\ \dots \\ C_r \end{bmatrix} = \begin{bmatrix} T_1 - a d \\ T_2 - a^2 d \\ \dots \\ T_r - a^r d \end{bmatrix}$
provided $K$ is not a singular
matrix.
To be contd.

# 28 Friday
1999 $Ch-14$ Contd
We can derive an expression of $T_n$ in the
following too :-
Here $T_1 = a$, and
$T_n = \frac{3 T_{n-1}+1}{2}$ if $T_{n-1}$ is odd ($=1 \pmod 2$)
$= \frac{T_{n-1}}{2}$, if $T_{n-1}$ is even ($=0 \pmod 2$)
$= f_{n-1} (\frac{3 T_{n-1}+1}{2}) + (1-f_{n-1}) (\frac{T_{n-1}}{2})$
where $f_{n-1} = T_{n-1} \pmod 2$
$= T_{n-1} (\frac{f_{n-1} + 1/2}{}) + \frac{f_{n-1}}{2}$ (error in handwriting)
By induction we can prove that
$T_n = T_1 (\frac{f_1+1/2}{}) (\frac{f_2+1/2}{}) \dots (\frac{f_{n-1}+1/2}{}) +$ (error in handwriting)
$\frac{f_{n-1}}{2} + \frac{f_{n-2}}{2} (f_{n-1}+\frac{1}{2}) + \dots + \frac{f_1}{2} (f_2+\frac{1}{2}) \dots (f_{n-1}+\frac{1}{2})$
Now, since $f_1=f_2=\dots f_m=1$ or $0$
$\therefore \prod_{i=1}^k (f_i+\frac{1}{2}) = \frac{3^{m_k}}{2^{n-k}}$, where $m_k \le n-1$
$m_k$ is the no. of odd terms.

---
(Right side of spread)

# 29 Saturday
$\therefore T_n = T_1 \cdot \frac{3^m}{2^{n-1}} + f_1 \frac{3^{m_1}}{2^{n-1}} + f_2 \frac{3^{m_2}}{2^{n-2}} \dots$ (indices unclear)
$\dots + f_{n-1} \frac{3^{m_{n-1}}}{2}$
Such that, $m > m_1 > \dots > m_{n-1} = 0$
$= \frac{a \cdot 3^m + f_1 3^{m_1} + f_2 \cdot 2 \cdot 3^{m_2} + \dots + f_{n-1} 2^{n-2} 3^{m_{n-1}}}{2^{n-1}}$
To be contd.

Chapter-13 Contd.
Sum of series :- (Non known series)
We know, $e = \sum_{n=0}^\infty \frac{1}{n!}$
Also, $\frac{1}{n!} = 0$ if $n < 0$
Using these two results, we can deduce
a recursive relation for the series
$S(m) = \sum_{n=0}^\infty \frac{(n+H)^m}{n!}, m \ge 0$
Obviously, $S(m)$ depends only on $m$.
Now, $S(m) = \sum_{k=0}^m \ ^m C_k \sum_{n=0}^\infty \frac{n^k}{n!}$
$= \sum_{k=0}^m \ ^m C_k \sum_{n=0}^\infty \frac{(n-1)^{k-1}}{(n-1)!}$ (substituting $n \to n-1$, term $n=0$ is 0)

# 31 Monday
1999 Now $\sum_{n=0}^\infty \frac{(n-1+1)^{k-1}}{(n-1)!} = S(k-1)$
$\therefore S(m) = \sum_{k=0}^m \ ^m C_k S(k-1), m > 0$
This is the required relation.
Another relation can be found out
Here $S(0) = \sum_{n=0}^\infty \frac{1}{n!} = e$
and $S(1) = \sum_{n=0}^\infty \frac{1}{(n-1)!} = e$ (error: index shift $n \to n+1$)
From above, we also get
$\sum \frac{(H+n)^m}{n!} = \sum \frac{n^m e^{n}}{n!} \dots m \ge 0$ (error in handwriting: $S(m) = \sum \frac{(n+H)^m}{n!} = \dots$)
From now on we'll not give the limits for
summation. Unless otherwise
stated, it is from 0 to infinity
2) If $S = \sum_{n=0}^\infty \frac{f(n)}{n!}$
Where $f(n)$ is a function of $n$ which can be
expanded into Taylor series upto
infinity in the domain $[0, \infty)$.

---
(Right side of spread)

# 1 November Tuesday
let $f(n) = a_0 + a_1 n + a_2 n^2 + \dots + a_m n^m + \dots$
$\therefore S = \sum_{m=0}^\infty a_m \sum_{n=0}^\infty \frac{n^m}{n!}$
$= a_0 \sum \frac{1}{n!} + a_1 \sum \frac{1}{(n-1)!} + \sum_{m=2}^\infty a_m \sum_{n=0}^\infty \frac{n^m}{n!}$
$= (a_0+a_1) e + \sum_{m=2}^\infty a_m S(m-1)$
$= (a_0+a_1) e + \sum_{m=2}^\infty a_m S(m+1)$ (index confusion)
$= (a_0+a_1) e + S'$
where $S' = \sum a_{m+2} S(m+1)$
$\therefore S$ is finite according as $S'$ is finite
3) $S = \sum_{n=1}^\infty \frac{1}{n^2+an+b}$, we can write
let $n^2+an+b = (n+p)(n+q)$
$\therefore S = \frac{1}{q-p} \sum (\frac{1}{n+p} - \frac{1}{n+q})$
Case I: If $p$ and $q$ differ by an integer $>0$
i.e, $q-p > 0$ and $q-p \in Z$
Then, $S = \frac{1}{q-p} (\sum \frac{1}{n+p} - \sum \frac{1}{n+q})$
$= \frac{1}{q-p} (\frac{1}{p+1} + \frac{1}{p+2} + \dots + \frac{1}{q})$

# 2 Wednesday
1999 Case II : If $p=q \in W$
$\therefore S = \sum \frac{1}{(n+p)^2}$
$= \sum \frac{1}{n^2} - (1 + \frac{1}{2^2} + \dots + \frac{1}{p^2})$
$= \frac{\pi^2}{6} - \sum_{m=1}^p \frac{1}{m^2}$
Case III :- If $p=q \in R \setminus R^+$ (error in handwriting: notation?)
Let $[p] = r \in W$, where $r \le p < r+1$
$\therefore S = \sum \frac{1}{(n+p)^2}$
$= \sum_{n=1}^r \frac{1}{(n+p)^2} + \sum_{n=r+1}^\infty \frac{1}{(n+p)^2}$
$= x + \sum_{n=1}^\infty \frac{1}{(n+p)^2} S_1 (x \text{ is a finite quantity})$
where $x = \frac{1}{(p+1)^2} + \dots + \frac{1}{(p+r)^2}$
and $S_1 = \sum_{n=r+1}^\infty \frac{1}{(n+p)^2}$
Now, $\frac{1}{(n+p)^2} = \frac{1}{n^2} (1+\frac{p}{n})^{-2}$

---
(Right side of spread)

# 3 Thursday
$= \sum_{m=0}^\infty (-1)^m (m+1) \frac{p^m}{n^{m+2}}$
$\therefore S_1 = \sum_{m=0}^\infty (-1)^m p^m [S(m+2) - (1 + \frac{1}{2^{m+2}} + \dots)]$ (error in handwriting: $S(m+2)$ is Riemann Zeta?)
where $S(m+2) = \sum_{n=r+1}^\infty \frac{1}{n^{m+2}}$
$= \zeta(m+2) - \dots$ (finite quantity)
Case IV If $p \neq q, p, q \in R^+, q > p$
We can write $\frac{1}{(n+p)(n+q)} = \frac{1}{(n+p)^2 (1+\frac{q-p}{n+p})}$
$= \frac{1}{(n+q)^2} (1 + \frac{q-p}{n+q} + \frac{(q-p)^2}{(n+q)^2} + \dots)$
if $(n+q) > q-p$
or $n > -p$ (which is true)

# 4 Friday
1999 $\therefore S = \sum \frac{1}{(n+q)^2} (1 + \frac{q-p}{n+q} + \frac{(q-p)^2}{(n+q)^2} + \dots)$
$= \sum_{m=0}^\infty (q-p)^m (\sum_{n=1}^\infty \frac{1}{(n+q)^{m+2}})$
To be contd.

Chapter - 11 Contd.
Last part in the previous section need
to be modified like this :-
If $m \le n$
$P(m)$ is given by $P(m) = T(m+\frac{n(n+1)}{2})$
$T(m) = - \sum_{r=1}^l (b_{q_{r+1} + \dots} ) T_{m-r}$
where, $q_r = \sum_{j=1}^l p_j, q_1=0$
$p_1, p_2 \dots p_k$ are the distinct
solutions of the eq$^n$
$(1-x)(1-x^2)\dots(1-x^n) = 0$
Such that $(1-x)(1-x^2)\dots(1-x^n) = (x-k_1)^{\phi_1} (x-k_2)^{\phi_2} \dots (x-k_k)^{\phi_k}$
Also, $T_1 = T_2 = \dots = T_{n(n+1)/2 - 1} = 0, T_{n(n+1)/2} = 1$
To be contd.

---
(Right side of spread)

# 5 Saturday
An useful result
1) $\sum_{r=0}^m (-1)^r \ ^m C_r (m-r)^m = m! \forall m \ge 1$
Differentiating (1) by term w.r.t $r$, another
result follows :-
2) $\sum_{r=0}^m (-1)^r \ ^m C_r (m-r)^{m-1} = 0$
In fact on continuous differentiation, we get
the following general result.
3) $S(m, n) = \sum_{r=0}^m (-1)^r \ ^m C_r (m-r)^n$ is
given by
$S(m, n) = 0, \text{if } 0 \le n < m$
$= m!, \text{if } n=m$
Proof: (Not so elegant)
1st part of
lets We'll prove (3). We undoubtedly have the
result
$S(m, n) = \sum_{r=0}^m (-1)^r \ ^m C_r (m-r)^n$
$= \sum_{r=0}^m (-1)^r \ ^m C_r r^n$ ($\because$ if $\sum$ holds
and $n < m$) (symmetry of binomial coeff)


Now for $n=0$, obviously
$\sum_{r=0}^m (-1)^r {}^mC_r = (1-1)^m = 0$ ... (i)

Integrating (i) w.r.t $r$, we get
$\sum_{r=0}^m (-1)^r {}^mC_r \cdot r = C \quad \forall m$

Again integrating term for $m=2$,
${}^2C_0 \cdot 0 - {}^2C_1 \cdot 1 + {}^2C_2 \cdot 2 = C$ or $C=0$.

Again integrate ... for $n=1$, result holds too.
Let for $n = p < m-1$, the result holds,
$\therefore \sum_{r=0}^m (-1)^r {}^mC_r r^p = 0$ ... (ii)

Integrating (ii) writ $r$, we get
$\frac{1}{p} \sum_{r=0}^m (-1)^r {}^mC_r r^{p+1} = C$
Since $p+1 < m$, let $m=3, p+1=2$
$\therefore C = {}^3C_0 \cdot 0 - \frac{{}^3C_1 \cdot 1^2}{1} + \frac{{}^3C_2 \cdot 2^2 - {}^3C_3 \cdot 3^2}{...} $
$= 0$
Hence (3) holds for $n = p+1 < m$.
Hence (3) holds for all $n < m$.
The end.

---
(Right side of spread)

Diff Eq. Ch-11 Contd.

The E operator :-
E operator when operated on a function $f(x)$ gives $f(x+1)$
$\therefore E f(x) = f(x+1)$ ; $E^n f(x) = f(x+n)$
$\because$ For a recurrence relation
$y_{n+2} = a y_{n+1} + b y_n$
We may write $(E^2 - aE - b)y_n = 0$
If $f$ is a function of two or more variables $x,y,z,t...$ then
$E_x f(x,y,...) = f(x+1, y, ...)$
$E_y f(x,y,...) = f(x, y+1, ...)$ and so on.
$E_x, E_y, ...$ are called partial E operators.
In case of partition functions, we have two recurrence relations for $n_{f_i}$.

$n_{f_i} = \sum_{j=1}^i {}^{n-i}f_j$
$n_{f_i} = {}^{n-1}f_{i-1} + {}^{n-1}f_i$
If we write ${}^n f_i = F(n,i)$, then in terms of E operator, we can write
1. $E_n^i E_i^{i-1} F(n-i, 1) = (\sum_{j=1}^i E_i^{j-1}) F(n-i, 1)$
2. $(E_n^i E_i) F(n-i, i-1) = (E_n^{i-1} + E_i) F(n-i, i-1)$

From (2), we get
$F_i = \frac{E_n^{i-1}}{E_n^{i-1} - 1}$
Putting value of $E_i$ in (1) and simplifying we obtain
3. $E_n^{i^2 - i + 1} - \sum_{j=1}^i E_n^{(i-1)(j-1)} (E_n^{i-1})^{i-j} = 0$

This $\dots$ or $\phi(E_n) = 0$
where $\phi(x)$ is the polynomial
$x^{i^2-i+1} - \sum_{j=1}^i x^{(i-1)(j-1)} (x^{i-1})^{(i-j)}$

---
(Right side of spread)

Solutions of this polynomial are functions of $i$. Let them be $f_1(i), f_2(i), \dots f_m(i)$
When $E_n = f_1(i) \implies E_n F(n,i) = f_1(i) F(n,i)$
or $F(n,i) = C_1 f_1(i)^{n-i}$
Now ...
If there are more than $p$ equal solutions $f_q(i)$ then
$F(n,i) = (C_1 + n C_2 + \dots n^{p-1} C_p) f_q(i)^{n-i}$
The general sol^n is a sum of all the solutions of $F(n,i)$.
For eg., if $i=2$, $\phi(x) = x^3 - x^2 - x + 1$
$\therefore (E_n - 1)^2 (E_n + 1) = 0$
$\therefore F(n,2) = (C_1 + nC_2) 1^{n-2} + C_3 (-1)^{n-2}$
$= C_1 + nC_2 + (-1)^n C_3$
Now, $F(2,2)=1, F(3,2)=1, F(4,2)=2$
$1 = C_1 + 2C_2 + C_3$ ... (1)
$1 = C_1 + 3C_2 - C_3$ ... (2)
$2 = C_1 + 4C_2 + C_3$ ... (3)

Solving (1), (2), (3), we get $C_1 = -1/4, C_2 = 1/2$.
$\therefore {}^n f_2 = \frac{1}{4} ((-1)^n - 1) + \frac{n}{2}$

$\phi(x)$ can be further simplified to
$(x^i - 1) \frac{(x^{i(i-1)}(x-1) - (x^{i-1})^{i-1})}{(x^i - x^{i-1})} = 0$

To be contd.

Chapter 9 Contd.
Result :- $|1 - P(n) + f(x)| < 2^{P(\sqrt{x}) - 1}$
Proof: From now on, we'll international Standard representation for $P(x)$ which is $\pi(x)$
Let $\pi(\sqrt{x}) = m$
$\therefore \pi(x) = x - \sum [\frac{x}{P_i}] + \sum [\frac{x}{P_i P_j}] - \dots$
Now $y - 1 < [y] \le y$
or $[y] \le y, -[y] \le 1 - y, -[y] \ge -y, [y] > y-1$

---
(Right side of spread)

$\therefore \pi(x) \le x + ({}^mC_1 - \sum \frac{x}{P_i}) + \sum \frac{x}{P_i P_j} + ({}^mC_3 - \sum \frac{x}{P_i P_j P_k}) + \dots$
$= {}^mC_1 + {}^mC_3 + \dots + x(1 - \frac{1}{P_1}) \dots (1 - \frac{1}{P_m})$
$= 2^{m-1} + x \prod_{i=1}^m (1 - \frac{1}{P_i})$

or $x \prod (1 - \frac{1}{P_i}) + m - 1 \le f(x) < 2^{m-1} + x \prod (1 - \frac{1}{P_i})$

or $f(x) \dots > m - 1 - 2^{m-1}$
Also, $\pi(x) > (x \cdot {}^mC_0) - \sum \frac{x}{P_i} + (\sum \frac{x}{P_i P_j} - {}^mC_2) + \dots$
$= x \prod_{i=1}^m (1 - \frac{1}{P_i}) - 2^{m-1}$

or $m-1 + 2^{m-1} > f(x)$
$\therefore m-1 - 2^{m-1} < f(x) < m-1 + 2^{m-1}$
$\implies |f(x) + 1 - m| < 2^{m-1} = 2^{\pi(\sqrt{x}) - 1}$

Chapter-14 Contd.
(4) $S = \sum_{n=1}^\infty \frac{1}{(n+p)^m}, p \in R^+$
$= \alpha + S_1$
where $\alpha = \sum_{n=1}^{[k]} \frac{1}{(n+p)^m}$
$S_1 = \sum_{n=[k]+1}^\infty \frac{1}{(n+p)^m}$
$= \sum \frac{1}{n^m} (1 + \frac{p}{n})^{-m}$
$= \sum \frac{1}{n^m} \sum_{r=0}^\infty (-1)^r {}^{m+r-1}C_r \frac{p^r}{n^r}$
$= \sum_{r=0}^\infty (-1)^r {}^{m+r-1}C_r p^r [ S(m+r) - T(m+r) ]$

where $S(m+r) = \sum_{n=1}^\infty \frac{1}{n^{m+r}}$
$T(m+r) = \sum_{n=1}^{[k]} \frac{1}{n^{m+r}}$
We should remember that
$\sum_{r=0}^\infty (-1)^r {}^{m+r-1}C_r p^r S(m+r)$
is diverging.

---
(Right side of spread)

Chapter-15
Boolean Functions
Def: Any function involving one or more than one variable which can be answered in either 'true' or 'false'.
Let $f(x,y)$ be a func^n in two variables which is a Boolean fn.
Then, we write $f(x,y) = 1$ if f is true
$0$ if f is false.
Thus, if $\phi$ is a f^n such that
$\phi = \phi_1$ if f holds
$\phi_2$, if f is false.
Can be written as $\phi = f \phi_1 + \bar{f} \phi_2$
where $\bar{f} = 0$, if $f=1$, and vice versa.

Eg. of Boolean func^n.
If $f : \{0,1\}$ defined by
I $f(x,y) = 1$, if $x==y$
$0$ if $x!=y$
II $f(x,y) = 1$, if $x > y$
$0$ if $x \le y$
III $f(x,y) = 1$, if $x < y$
$0$ if $x \ge y$

$F_1(x), F_2(x), F_3(x)$ are called the fundamental func^ns defined by
$F_1(x) = 1$, if $x==0$
$0$, if $x!=0$
$F_2(x) = 1$, if $x > 0$
$0$, if $x \le 0$
$F_3(x) = 1$, if $x < 0$
$0$, if $x \ge 0$

All other boolean f^ns can be written in terms of these 3 func^ns.
Actually, any one of this 3 itself can be written in terms of the other two.
$F_1(x) = \overline{F_2(x)} \cdot \overline{F_3(x)}$
$F_2(x) = \overline{F_1(x)} \cdot \overline{F_3(x)}$
$F_3(x) = \overline{F_1(x)} \cdot \overline{F_2(x)}$
as can be verified easily.
So any 2 of these func^ns constitute a complete set.
If there is no ambiguity, $F_1(x)$ can also be written as $F_1$ and so on.

---
(Right side of spread)

Properties :-
If $f_1, f_2, f_3$ are boolean f^ns then
i) If $f_3$ defined as
$f_3 = 1$, if either $f_1$ or $f_2$ holds
$0$ otherwise
Can be written as $f_3 = f_1 + f_2 - f_1 f_2$
$= 1 - (1-f_1)(1-f_2)$
$= \overline{\bar{f_1} \bar{f_2}} (\because f_1 + f_2)$
ii) If $f_4$ defined as
$f_4 = 1$, if both $f_1$ and $f_2$ holds
$0$ otherwise
Can be written as $f_4 = f_1 f_2$

Then $f_3 + f_4 = f_1 + f_2$
Note: $f_3$ is also denoted as $f_1$ or $f_2$ ($f_1 || f_2$)
$f_4$ " " " $f_1$ and $f_2$ ($f_1 \& f_2$)

Then, $(f_1 || f_2) + (f_1 \& f_2) = f_1 + f_2$
iii) $f^2 = f$
iv) $\overline{f_1 || f_2} = \bar{f_1} \bar{f_2} = \bar{f_1} \& \bar{f_2}$
$\overline{f_1 f_2} = \bar{f_1} || \bar{f_2}$
De Morgan's law.

1. $f(x,y) = 1$, iff $x==y$
$\implies f(x,y) = F_1(x-y)$
2. $f(x,y) = 1$, iff $x > y \implies f(x,y) = F_2(x-y)$
3. $f(x,y) = 1$, iff $x < y \implies f(x,y) = F_3(x-y)$
4. $f(x) = 1$, iff $x \notin Z$
$\implies f(x) = \sum_{n=0}^\infty F_2(|x|-n) F_3(|x|-n-1)$
Then $\overline{f(x)} = 1$, iff $x \in Z$
6. $f(x) = |x| = x$ if $x \ge 0$, $-x$ if $x < 0$
$\implies f(x) = -x F_3(x) + x \overline{F_3(x)}$
$= x \overline{F_3} - x F_3 = x(\overline{F_3} - F_3)$
Also, $|x| = x$ if $x \ge 0$, $-x$ if $x \le 0$.
So $f(x) = |x| = x F_2(x) - x F_3(x)$
$f(x) = x(F_2 - F_3)$

---
(Right side of spread)

5. $f(x) = [x] = x$ iff $x \in Z$, $n$ where $n \le x < n+1$ and $n \in Z$.
$\therefore f(x) = x \overline{f_z(x)} + \sum_{n=-\infty}^\infty n F_2(x-n) F_3(x-n-1)$
where $f_z(x) = 1$, iff $x \in Z$, $0$ otherwise
$= x \sum_{n=0}^\infty F_2(|x|-n) F_3(|x|-n-1) + \sum_{n=-\infty}^\infty n F_2(x-n) F_3(x-n-1)$
$= x \sum_{n=-\infty}^\infty F_2(x-n) F_3(x-n-1) + \sum_{n=-\infty}^\infty n F_2(x-n) F_3(x-n-1)$

Any of these forms is valid.
Another useful and less ambiguous form is
$f(x) = x \overline{F_Z(x)} + \sum_{n=0}^\infty [n F_2(x) \overline{F_1(x)} + (n+1) F_3(x)] F_2(|x|-n) F_3(|x|-n-1)$

Now that $|x|$ and $[x]$ are defined in terms of $F_1, F_2, F_3$ we can directly use them.
7. $f(x,y) = x \% y$
$= x - [\frac{x}{y}] y$

$f(x,y) = (F_2(y-1) f(y, x\%y) + F_1(y-1)) \overline{f_z(x)}$

9. $f(x) = 1$, iff $x \in Q$, $0$, otherwise.
$f(x) = f_z(x) + \sum_{n=2}^\infty f_z(xn) F_1(HCF(n, xn)-1)$
To be contd.

7. $f(x) = 1$, iff $x$ is prime, etc. $0$ otherwise.
$f(x) = \overline{f_z(\sqrt{x})} [\sum_{n=2}^{[\sqrt{x}]} f_z(\frac{x}{n})]$

8. $f(x) = 0$ iff $x \in Q$, $1$ otherwise.
$f(x) = F_2(\overline{f_z(x)} + \sum_{n=2}^\infty f_p(n) \overline{f_z(n)})$
where $f_p(x) = 1$, iff $x \in P$, $0$, otherwise.

8. $f(x,y) = HCF(x,y)$
$f(x,y) = f(y, x\%y)$ if $y!=1$
$= 1$ if $y=1$

---
(Right side of spread)
Diff Eq. Ch-16 Contd.

10. $f(x) = 1$, iff $x \in Q$ ...
$f(x) = f_z(x) + \sum_{n=2}^\infty f_z(xn) F_1(HCF(n,xn)-1)$
To be contd.

Ch-12 Contd.
eg. 2. $T_n = \sum a_m T_{n-m} + C \sin n$
Here $S_n = \sum a_m S_{n-m}$
where $S_n = \frac{d^2 T_n}{dn^2} + T_n$
$\therefore \frac{d^2 T_n}{dn^2} + T_n = \sum C_m K_m^n$
$T_n = (A \cos n + B \sin n) + \frac{1}{D^2+1} \sum C_m K_m^n$

$T_n = A \cos n + B \sin n + \sum \frac{C_m K_m^n}{1+(\log K_m)^2}$

When $n=0, T_0 = A + \sum \frac{C_m}{1+(\log K_m)^2}$
When $n=1, T_1 = A \cos 1 + B \sin 1 + \frac{\sum C_m K_m}{1+(\log K_m)^2}$

Chapter-16
A specific problem
Suppose there are $n$ physically indistinguishable balls (or any other objects), out of which $m_1$ balls each have weight $W$, and $m_2$ balls have weight $W_2$, such that $W_1 > W_2$. $n = m_1 + m_2$. You are given a physical balance and nothing else. How many minimum no. of weighing is needed to separate the balls in different weight groups, assuming worst case scenario?

We will denote $t(n, m_1)$ as the no. of weighing required.
I. It is clear that $t(n, m_1) = t(n, m_2)$
II. Also, $t(n, 1) = [\log_2 n]$, as can be proved by induction.
Proof: For $n=1$, this is trivial.
Let the result be true for $n=m$.
Then, for $n=2m$, equal
we will divide the balls into two parts of $m$ each.
Then we will put the two parts in two sides of the balance. The part which weighs more has the ball with weight $W_1$. This contributes to 1 weighing.

---
(Right side of spread)

Then we will find the defective ball (defective in the sense that only it has weight different from the rest) in $t(m, 1)$ steps.
Now, $t(m, 1) = [\log_2 m]$
$\therefore t(2m, 1) = 1 + [\log_2 m]$
$= \log_2 2 + [\log_2 m]$
$= [\log_2 2 + \log_2 m]$
$= [\log_2 2m]$
Hence it is also true for $n=2m$.

Now, for $n=2m+1$,
we will take out one ball and continue the first step for remaining $2m$ balls. If on the first weighing, both sides of the balance are balanced, the taken out ball is the defective one.
Otherwise, no. of weighing required is again $[\log_2 2m]$
Now for $m \ge 1$, $[\log_2 2m+1] = [\log_2 2m]$
Hence, the result is true for $n=2m+1$ also.
Since it is true for 1, it is also true for 2, 3 and hence for 4, 5, 6, 7 and so on.
Hence result is true for all $n \in N$.
III. $t(n, 0) = t(n, n) = 0$, as is obvious.

Chapter 15 contd.
$F_2(x)$ and $F_3(x)$ can be written in terms of $|x|$ as follows :-
$|x| = x(F_2 - F_3)$ ... (i)
Also, $F_2 + F_3 = 1$ ... (ii)
From (i), $F_2 - F_3 = \frac{|x|}{x}$
$= \lim_{y \to x^+} \frac{|y|}{y} = \lim_{y \to x^+} \frac{y}{|y|}$ ... (iii)
The R.H.L is chosen as a convention.
$\therefore$ Adding (ii) Subtracting (iii) from (ii),
$2F_3 = 1 - \lim_{y \to x^+} \frac{y}{|y|}$
$\implies F_3 = \frac{1}{2} - \lim_{y \to x^+} \frac{|y|-y}{2|y|}$ ... (iv)
Similarly, we can obtain
$F_2 = \lim_{y \to x^+} \frac{|y|+y}{2|y|}$ ... (v)

---
(Right side of spread)

This results can further be extended to the complex domain, such that
$F_2(z) = \lim_{y \to z} \frac{|y|+\bar{y}}{2|y|}$, $F_3(z) = \lim_{y \to z} \frac{|y|-\bar{y}}{2|y|}$
Let $z = r e^{i\theta}$
If $r \neq 0$,
$F_2(z) = \left| \frac{|z|+\bar{z}}{2|z|} \right| = \left| \frac{r + r e^{-i\theta}}{2r} \right| = \left| \frac{1 + e^{-i\theta}}{2} \right|$
$F_2(z) = |\cos \frac{\theta}{2}|$ ... (vi)
And, $F_3(z) = \left| \frac{|z|-\bar{z}}{2|z|} \right| = |\sin \frac{\theta}{2}|$ ... (vii)

Thus, we can see that for complex numbers, these functions give values in the range $[0, 1]$. Thus all the complex numbers along with their $F_2(z)$ and $F_3(z)$ constitute two fuzzy sets.
$F_1(z) = (1 - F_2(z)) (1 - F_3(z))$
$= (1 - |\cos \frac{\theta}{2}|)(1 - |\sin \frac{\theta}{2}|)$

But $F_1(z) = 1$, if $z=0$
$0$, if $z!=0$
Thus, $F_1(z) \neq F_2(z) \cdot F_3(z)$ is not valid.
But the other true Cyclic expressions are valid.
$F_2(z) = F_1(z) \cdot F_3(z)$
$F_3(z) = F_1(z) \cdot F_2(z)$

Note that $F_1(z)$ in this form can never reach 1. It is because $z = 0 + i0$ has an indeterminate value of $\theta$. Thus $F_1, F_2, F_3$ are undefined in their way at $z=0$.
Then, complete definitions of $F_1, F_2, F_3$ are
$F_2(z) = 0$, if $z=0$
$|\cos \frac{\theta}{2}|$, if $z \neq 0$
$F_3(z) = 0$, if $z=0$
$|\sin \frac{\theta}{2}|$, if $z \neq 0$
and $F_1(z) = F_2(z) - F_3(z)$, where $\theta$ is the argument of $z$.

The things in the square bracket needs to be changed a little to support analytical capabilities. Instead of taking $F_2(z)$ and $F_3(z)$ to be a real no. in $[0, 1]$,
$F_2(z) = \frac{1 + e^{-j\theta}}{2} = \cos \frac{\theta}{2} e^{-\frac{j\theta}{2}}$, if $z != 0$
$F_3(z) = \frac{1 - e^{-j\theta}}{2} = \sin \frac{\theta}{2} e^{\frac{j(\pi-\theta)}{2}}$, if $z != 0$
and $F_2(z) = F_3(z) = 0$, if $z=0$

Theorem (h-function)
If $m_1, m_2 < P$ and ${}^{m_1}N_P = n_1$, ${}^{m_2}N_P = n_2$, then ${}^{(m_1 m_2)}N_P = l$, where $l = LCM(n_1, n_2)$
Proof :- Let $HCF(n_1, n_2) = g$
Then, $n_1 = g k_1$
$n_2 = g k_2$, and $l = g k_1 k_2$
$\therefore (m_1 m_2)^l = m_1^l m_2^l$
$= (m_1^{g k_1})^{k_2} \cdot (m_2^{g k_2})^{k_1}$
$= (m_1^{n_1})^{k_2} \cdot (m_2^{n_2})^{k_1} \equiv 1 \pmod P$
$\therefore {}^{m_1 m_2}N_P = F(l)$, by definition.
Let ${}^{m_1 m_2}N_P = n = \frac{l}{t}$, where $t \in N$.
We need to prove $t=1$, so that $n=l$.
Now, since $t = F(l) - F(g k_1 k_2)$, there are 3 possibilities.
1. $t = F(g)$
2. $t = F(k_1)$
3. $t = F(k_2)$.

---
(Right side of spread)

First, lets consider (2) $\implies t \circ F(k_1)$
$\implies k_1 = t q_1 \implies q_1 = k_1/t$
$\therefore (m_1 m_2)^n = m_1^n m_2^n$
$= (m_1^{\frac{l}{t}}) (m_2^{\frac{l}{t}})$
$= (m_1^{\frac{g k_1 k_2}{t}}) (m_2^{\frac{g k_1 k_2}{t}})$
$= (m_1^{n_1 q_1 k_2}) \cdot (m_2^{g k_2})^{q_1}$
$\equiv m_1^n \pmod P$
Now, since $n = (g k_1) (\frac{k_2}{t})$
where $g k_1 = n_1 = {}^{m_1}N_P$ and $\frac{k_2}{t} \notin N$ (if $t \neq 1$)
$\therefore m_1^n \neq 1 \pmod P$ (By lemma 1)
$\therefore$ Case 2 proved.
Similarly, Case 3 can be proved.
That leaves us with Case 1. $t = F(g)$
Let $g = tq$
$\therefore (m_1 m_2)^n = (m_1^{\frac{g k_1 k_2}{t}}) (m_2^{\frac{g k_1 k_2}{t}})$
where $m_1^{q k_1 k_2} \neq 1 \pmod P$
$m_2^{q k_1 k_2} \neq 1 \pmod P$

Lemma 1
Side theoren :- If ${}^m N_P = n$, and $m^{n_2} \equiv 1 \pmod P$, then $n = F(n_2)$.
Proof :- ${}^m N_P = n \implies m^n \equiv 1 \pmod P$
Also, $m^{n_2} \equiv 1 \pmod P$
Let $n_2 = nq + r$, where $r < n$
$\therefore m^{n_2} \equiv (m^{nq}) \cdot m^r \equiv (m^n)^q \cdot m^r$
$\equiv m^r \pmod P$
$\because r < n$
and $n = {}^m N_P$, by def^n, $r=0$.
$\therefore n_2 = nq \implies n = F(n_2)$

From Ch 1, we had,
$q^{\frac{P-1}{2}} R_p = (-1)^M$, where
$M = \frac{(q-1)(P^2-1)}{8} + \binom{P-1}{2} n + \sum_{i=1}^n {}^P q Q_q$
where, $n = {}^q Q_2$ ... (i)

---
(Right side of spread)

Since, for $q=2$, we already have
$<M> = <\frac{P^2-1}{8} + \frac{P-1}{2} + {}^P Q_2>$
$= <\frac{P^2-1}{8} + 2 (\frac{P-1}{2})> = <\frac{P^2-1}{8}>$
We can restrict ourselves for $q=$ odd prime and find a simpler formula;
If $q$ is odd prime, $n = \frac{q-1}{2}$. Then, eq(i), becomes,
$<M> = (\frac{q-1}{8}) (P^2-1 + 2(P-1)) + S_1$
where $S_1 = \sum_{i=1}^{\frac{q-1}{2}} {}^P Q_q$
$\therefore <M> = (\frac{q-1}{8}) (P+3)(P-1) + S_1$
$S_1$ can be simplified as follows :-
Let ${}^P Q_q = Q$ and ${}^P R_q = R$
$\therefore P = Qq + R$
$\implies nP = nQq + nR$
$\therefore \binom{nP}{q}_Q = nQ + \binom{nR}{q}_Q$

$\implies \sum_{i=1}^{\frac{q-1}{2}} {}^P Q_q = Q \sum_{i=1}^{\frac{q-1}{2}} i + \sum_{i=1}^{\frac{q-1}{2}} {}^P R_q$
$\implies S_1 = \frac{Q(q-1)(q+1)}{8} + S$
where, $S = \sum_{i=1}^{\frac{q-1}{2}} {}^i R_q$, $R = {}^P R_q$
Then,
$<M> = \frac{(q-1)(P-1)(P+3)}{8} + \frac{(q-1)Q(q+1)}{8} + S$
$M = \frac{(q-1)}{8} ((P-1)(P+3) + Q(q+1)) + S$ ... (ii)

Example :- $q=5$; From (ii),
$M = \frac{(P-1)(P+3)}{2} + 3Q + S$
or, $<M> = <\frac{(P-1)(P+1)}{2} + Q + S>$
$= <Q + S>$
Let ${}^P R_q = 1 \implies P = 10t + 1, t \in N$
$\therefore Q = 2t, R=1, S=0$
$\therefore <M> = <2t + 0>$
$= <0>$

---
(Right side of spread)

If ${}^P R_Q = 4, P = 10t - 1$
$\therefore Q = 2t - 1, R = 4$
$\implies S = {}^4 Q_5 + {}^8 Q_5$
$= 1$
$\therefore Q + S = 2t \implies <M> = 0$ again.
For ${}^P R_5 = 2, P = 5t + 2$
$\therefore Q = t, R = 2 \implies S = {}^2 Q_5 + {}^4 Q_5$
$= 0$
$\therefore Q + S = t, <M> = <t>$
But since $P$ is odd, $t$ is odd. So $M=1$
For ${}^P R_5 = 3, Q=t, S = {}^3 Q_5 + {}^6 Q_5$
$= 1$
$\therefore Q + S = t + 1$, But $t$ is even, so $M=1$.
Hence, only when ${}^P R_5 = 1$ or $4$, and ${}^P Q_5$ is even,
$5^{\frac{P-1}{2}} R_P = 1$,
i.e. $P = 10t \pm 1$

If $q = 4K+1$
$<M> = < \frac{K}{2} [(P-1)(P+3)] + K Q (2K+1) + S >$
$= < K Q + S >$

If $q = 4K-1$,
$<M> = < \frac{(2K-1)}{4} [(P-1)(P+3)] + K Q + S >$
$= < (\frac{P-1}{2}) (\frac{P-1}{2} + 2) + K Q + S >$
$= < \frac{P-1}{2} + K Q + S >$

Thus, $q^{\frac{P-1}{2}} = (-1)^M$, where
$M = K Q + S$, if ${}^q R_4 = 1$
and $K = {}^q Q_4, Q = {}^P Q_q$
and, $S = \sum_{i=1}^n {}^i R_q$, $n = \frac{q-1}{2} = 2K$.
$R = {}^P R_q$

---
(Right side of spread)

and, $M = \frac{P-1}{2} + K Q + S$
if ${}^q R_4 = 3$,
and $K = \frac{q+1}{4}$, rest being same

Special Case 1 :-
If ${}^q R_4 = 1$, ${}^P R_q = 1$.
From (iii), $<M> = K Q + S$;
$S = \sum_{i=1}^{q/2} {}^i Q_q = 0$, since $i < q$
and $Q = \frac{P-1}{q} =$ even ;
$\therefore <M> = 0$.
Hence, if $q = 4K+1$, then $q^{\frac{P-1}{2}} R_P = 1$
if ${}^P R_q = 1$

Spl Case 2 :-
If ${}^q R_4 = 1, {}^P R_q = q-1$
$S = \sum_{i=1}^n {}^i R_q$

Now, $R = q-1 \implies Q_1 = 1 - 1$
$2R = 2q-2 \implies Q_2 = 2 - 1$
...
$(\frac{q-1}{2}) R = (\frac{q-1}{2}) q - (\frac{q-1}{2})$
$\implies Q_{\frac{q-1}{2}} = \frac{q-1}{2} - 1$
$\therefore <S> = (\frac{q-1}{2}) (\frac{q+1}{4}) - (\frac{q-1}{2})$
$\because q = 4K+1, \frac{q-1}{2} = 2K$
$\therefore <S> = < \frac{q+1}{2} > = < 2K+1 >$
$= <1>$
$\therefore <M> = <KQ + 1>$
Also, ${}^q Q_4 = K$, ${}^P Q_q = \frac{P+1}{q} - 1$
$= odd$.
$\therefore <M> = <K \cdot odd + 1>$
$= <K+1>$
$<M> = < \frac{q+3}{4} >$

---
(Right side of spread)

Now, We know,
$q^{\frac{P-1}{2}} R_P = (-1)^{\frac{P^2-1}{8} (q-1) + \sum_{i=1}^{\frac{P-1}{2}} {}^P Q_q}$ ... (i)
$= (-1)^{\frac{(q-1)}{8} \frac{(P^2-1)}{8} + \frac{(P-1)(q-1)}{4}}$
$+ \sum_{i=1}^{\frac{q-1}{2}} {}^i Q_q$ ... (ii)

Hence, $P^{\frac{q-1}{2}} R_q = (-1)^{\frac{(P-1)(q^2-1)}{8} + \sum_{i=1}^{\frac{q-1}{2}} {}^P Q_q}$ ... (iii)
[Exchanging P and q]
$\therefore (q^{\frac{P-1}{2}} R_P) (P^{\frac{q-1}{2}} R_Q) = (-1)^{\frac{(q-1)(P-1)(P+1)}{8} + \frac{(q-1)(P-1)}{8}}$
$+ (\frac{P-1}{2}) (\frac{q-1}{2})$
$= (-1)^{\frac{(q-1)(P-1)}{8} (P+q+2) + (\frac{P-1}{2}) (\frac{q-1}{2})}$
Let $q = 2 K_1 + 1, P = 2 K_2 + 1$
$\therefore < \frac{(q-1)(P-1)}{8} (P+q+2) > < \frac{K_1 K_2 (2 K_1 + 2 K_2 + 2)}{2} >$
$= < K_1 K_2 (K_1 + K_2 + 1) >$
Now, $\forall K_1, K_2 \quad < K_1 K_2 (K_1 + K_2) >$ is even $\approx <0>$
$(q^{\frac{P-1}{2}} R_P) (P^{\frac{q-1}{2}} R_Q) = (-1)^{(\frac{P-1}{2}) (\frac{q-1}{2})}$