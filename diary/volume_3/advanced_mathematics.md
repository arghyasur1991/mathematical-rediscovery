# Volume 3: Advanced Mathematics (2007-2009)

The third and most advanced notebook (ages 16-18), written in a printed day planner for 1999. Transcribed from the
handwritten pages and compared page by page with the photographs. Context and a guide to the contents:
[README](README.md).

**How to read this transcript**

- A line such as [`page12.jpg`, left-hand page] names the photograph and the page that the text below it is on
  ([photographs of the notebook](https://drive.google.com/drive/folders/1Z8rhnwLfi8tm8KeSm30lc1a8hjV6ERF5?usp=sharing)).
- ~~Struck-out text~~ is struck out in the notebook.
- Remarks in [square brackets] describe the page: a drawn box, an insertion, a figure, a word written over another.
- A line that begins **[Note]** is an editorial note, usually on a slip or a gap in the notebook's own text. The
  notebook's text is left as written.
- The results of this volume are checked one by one in the [Lean formalization](/lean/README.md).

---

[`page1.jpg`, right-hand page; the left-hand page is a printed calendar. "Chapter 1" is written at the top right of the page, and a star at the top left]

# Chapter 1

# ★ Derivation of $q^{\frac{P-1}{2}} R_P$
where $q$ is odd prime

We know, (from prev. diary) that
$q^{qn} R_P = \frac{t \lfloor qn}{\lfloor n} \; \lfloor (\frac{a_1 P - 1}{q} - n) \; \lfloor (\frac{a_2 P - 2}{q} - n) \dots \lfloor (\frac{a_{q-1} P - (q-1)}{q} - n)$ ... (i)

where, $t = (-1)^{\frac{8PS + (q-1)(3q-1)}{8q}}$
$= (-1)^{PS + \frac{(q-1)(3q-1)}{8}} = (-1)^{S + \frac{(q-1)(3q-1)}{8}}$ ($\because q$ is odd)

Since we've to find $q^{\frac{P-1}{2}} R_P$
we need to choose $n$ such that $qn$ is as close as to $\frac{P-1}{2}, n \in N$

1) If $^P R_q = r$ is odd, then $n = \frac{P-r}{2q} \in N$
and $qn = \frac{P-r}{2}$

2) If $^P R_q = r_1$ is even we've, ~~$n = P+$~~ [struck out on the page] $q-r_1 = r$ odd
and $n = \frac{P+r}{2q} \in N$
$\implies qn = \frac{P+r}{2}$

Thus we've two cases as above and we need to simplify R.H.S of (i) in each case.

[`page2.jpg`, left-hand page]

# Case I
when $2q = F(P-r)$ [some letters are struck out before $2q$]
where $r$ is odd.

Here $n = \frac{P-r}{2q}$

R.H.S
$= \frac{t \lfloor \frac{P-r}{2}}{\lfloor \frac{P-r}{2q}} \prod_{m=1}^{q-1} \lfloor (\frac{a_m P - m}{q} - \frac{P-r}{2q})$
$= t_1 \prod \lfloor \frac{P(2a_m - 1) + r - 2m}{2q} = t_1 \prod \lfloor T_m$ (say) ["(say)" is also written under the first $t_1$]

By Simplifying R.H.S we mean that all factorials should be transformed in $[\cdot]_P$ to $(-1)^k$ form since $q^{\frac{P-1}{2}} R_P = \oplus 1$

> **[Note]** The sign $\oplus$, a plus sign in a circle, is the notebook's sign for ±: here $q^{\frac{P-1}{2}} R_P = \pm 1$. It is used again in Chapter 2.

To do this, obviously we need to find complement factorials $\lfloor T_m$ and $\lfloor T_n$ so that $T_m + T_n = P-1$ or close to $P-1$ by a constant amount
~~But for that to happen,~~ [struck out on the page] $T_m + T_n$
$= \frac{P(2a_m - 1 + 2a_n - 1) + 2r - 2(m+n)}{2q}$
$= \frac{P(a_m + a_n - 1) + r - m - n}{q}$
So that $T_m + T_n$ is as close to $P-1$, we need that $a_m + a_n - 1 = q$

---
[`page2.jpg`, right-hand page]; at the top of the page a signature, "Arghya Sur"

Now if $q = F(a_m P - m)$
$= F(a_n P - n)$
$\implies q = F((a_m + a_n) P - m - n)$
If $q = a_m + a_n - 1 \implies a_m + a_n = q+1$

$\therefore q = F(P - m - n)$
$= F(r - m - n)$ ($\because ^P R_q = r$)
$\because r, m, n < q$, there're only 2 possibilities either, $m+n = r$
when $m < r$
or, $m+n = r+q$, when $m > r$

Thus when $m < r$, $n < r$ we've the following complementary pairs: ["$n < r$" is written under the line, with a caret after "$m < r$"]
| m | n | ($\because m+n=r$) |
| :--- | :--- | :--- |
| 1 | r-1 | |
| 2 | r-2 | |
| ... | ... | |
| $\frac{r-1}{2}$ | $\frac{r+1}{2}$ | ($\because r$ is odd) |

and $T_m + T_n$
$= \frac{P q + 0}{q} = P$ ($\because a_m + a_n - 1 = q, m+n=r$)

$\therefore \lfloor T_m \lfloor T_n = \lfloor T_m \lfloor (P - T_m)$
$= \lfloor T_m \lfloor (P - 1 - T_m) \; (P-T_m)$
$= (-1)^{T_m - 1} (-T_m)$

[`page3.jpg`, left-hand page]

When $m, n > r$, we've the following pairs
| m | n | ($\because m+n = q+r$) |
| :--- | :--- | :--- |
| r+1 | q-1 | |
| r+2 | q-2 | |
| ... | ... | |
| $\frac{q+r}{2} - 1$ | $\frac{q+r}{2} + 1$ | |

Here $T_m + T_n = \frac{Pq - q}{q} = P - 1$ ($\because a_m + a_n - 1 = q, m+n = q+r$)
$\therefore \lfloor T_m \lfloor T_n = (-1)^{T_m - 1}$

When we assemble all the pairs we find $\lfloor T_r$ and $\lfloor T_{\frac{q+r}{2}}$ sitting isolated.

Now $q = F(a_{\frac{q+r}{2}} P - \frac{q+r}{2})$
$= F(2a P - r)$ where $a = a_{\frac{q+r}{2}}$ [an expression is struck out before the "="]
$= F((2a-1)P + P - r)$
$= F(2a - 1)$ ($\because q = F(P-r)$)
$\because a < q$, obviously $q = 2a - 1$
or, $a = \frac{q+1}{2}$

$\therefore T_{\frac{q+r}{2}} = \frac{Pq + r - q - r}{2q}$
$= \frac{P-1}{2}$

Again, $a_r = 1 \therefore q = F(1 \cdot P - r)$
$\therefore T_r = \frac{P-r}{2q}$

---
[`page3.jpg`, right-hand page]

$\therefore$ R.H.S
$= \frac{t \lfloor \frac{P-r}{2} \; \lfloor \frac{P-1}{2} \; \lfloor \frac{P-r}{2q}}{\lfloor \frac{P-r}{2q}} (-T_1)(-T_2) \dots (-T_{\frac{r-1}{2}}) \cdot (-1)^k$ [an expression is struck out after the fraction]
where $k = \sum_{m=1}^{\frac{r-1}{2}} (T_m - 1) + \sum_{m=r+1}^{\frac{q+r}{2}-1} (T_m - 1)$

Inside $[\cdot]_P$ $T_m$ becomes $\frac{r-2m}{2q}$
$\therefore$ let $t(-1)^k = t_1$. Then $[R.H.S]_P$
$=$ [one line is struck out on the page here]
$= \frac{(\frac{r-2}{2q}) (\frac{r-4}{2q}) \dots (\frac{1}{2q}) (-1)^{\frac{r-1}{2}}}{(\frac{P-1}{2}) (\frac{P-3}{2}) \dots (\frac{P-r+2}{2})} \cdot t_1$

$= \frac{1}{q^{\frac{r-1}{2}}} \cdot \frac{(\frac{P-1}{2}) (\frac{P-3}{2}) \dots (\frac{P-r+2}{2})}{(\frac{P-1}{2}) (\frac{P-3}{2}) \dots (\frac{P-r+2}{2})} \cdot t_1$

$= \frac{t_1}{q^{\frac{r-1}{2}}}$
$\therefore [q^{\frac{P-r}{2} + \frac{r-1}{2}}]_P = t_1$
$\implies q^{\frac{P-1}{2}} R_P = t_1$

> **[Note]** Wrong when P leaves the remainder 1 on division by 4. $\lfloor \frac{P-r}{2} \cdot \lfloor \frac{P-1}{2}$ is $(\lfloor \frac{P-1}{2})^2$ divided by $(\frac{P-1}{2}) \dots (\frac{P-r+2}{2})$, and $(\lfloor \frac{P-1}{2})^2$ leaves the remainder of $(-1)^{\frac{P+1}{2}}$ (Volume 1, page 44), not 1. So $q^{\frac{P-1}{2}} R_P = t_1 \cdot (-1)^{\frac{P+1}{2}}$. Example: q = 3, P = 13: r = 1, n = 2, $a_1 = 1$, $a_2 = 2$, no pairs (k = 0), $t = -1$, so $t_1 = -1$; but $3^6 = 729 = 13 \cdot 56 + 1$.

To simplify $t_1$ :-
$t_1 = t(-1)^k$

[`page4.jpg`, left-hand page]; its top corner is under a pen in the photograph, so the heading that follows cannot be checked

# Calculation of k
$k = \sum_{m=1}^{\frac{r-1}{2}} T_m + \sum_{m=r+1}^{\frac{q+r}{2}-1} T_m - n$
where $n = \frac{r-1}{2} + \frac{q-r}{2} - 1$
$= \frac{q-3}{2}$

$\implies k = \frac{q-3}{2} + \frac{P(2 \sum_{m=1}^{\frac{r-1}{2}} a_m + 2 \sum_{m=r+1}^{\frac{q+r}{2}-1} a_m - n) + r (\frac{q-3}{2}) - 2(\sum m)}{2q}$ ["$- n$" is inserted above the line with a caret]
[one line is struck out on the page here]
$= \frac{q-3}{2} + \frac{2 P K_1}{2} - \frac{q-3}{2} (\frac{P-r}{2}) - \sum m$
$= K_1 + (\frac{q-3}{2}) (\frac{P-r}{2} - 1) - \sum m$

where, $\sum m = \sum_{m=1}^{\frac{r-1}{2}} m + \sum_{m=r+1}^{\frac{q+r}{2}-1} m$
$= \frac{(r-1)(r+1)}{8} + \frac{(q+3r)(q-r-2)}{8}$

and $K_1 = \sum_{m=1}^{\frac{r-1}{2}} a_m + \sum_{m=r+1}^{\frac{q+r}{2}-1} a_m$

Now, $t = (-1)^{S + \frac{(q-1)(3q-1)}{8}}$

---
[`page4.jpg`, right-hand page]

$\therefore t_1 = t(-1)^k$
$= (-1)^{S + \frac{(q-1)(3q-1)}{8} + (\frac{q-3}{2})(\frac{P-r-2}{2}) - \Sigma m + K_1}$
$= (-1)^{S + K_1 + p}$ [a small $p$: a new letter, defined in the struck-out lines that follow]

[Seven lines, crossed out on the page with two long strokes. They are the working for the letter $p$.]
~~where $p = \frac{(q-1)(3q-1) - (r-1)(r+1) - (q-r-2)(q+3r)}{8} + (\frac{q-3}{2})(\frac{P-r-2}{2})$~~
~~$= \frac{q^2 - q + 1 + r^2 - qr + 3r}{4} + \frac{(q-3)(P-r-2)}{4}$~~
~~$= \frac{q^2 - q + 1 + r^2 - qr + 3r - (Pq - 3P - qr + 3r - 2q + 6)}{4}$~~
~~$= \frac{q(q+1) + r^2 + 5 - Pq - 3P}{4}$~~
~~$= \frac{q(q+1) + r^2 - 1 + 6 - P(q+3)}{4}$~~
~~$= \frac{(q+1)(q-P) + r^2 - 1 - 2P + 6}{4}$~~
~~$= q1$~~
[the last line is left unfinished]

Simplifying more and removing confined even and odd quantities, we can find the following:-
$q^{\frac{P-1}{2}} R_P = (-1)^{S + K_1 - 1 + (\frac{q-1}{2}) (\frac{P-1}{2})}$

> **[Note]** No working is given for this step (the attempt above is struck out), and the result does not follow from the $t_1$ of the page before: that gives the exponent $S + K_1 + (\frac{q+1}{2})(\frac{P-1}{2})$, which differs from this one by $\frac{P+1}{2}$. The formula stated here is the true one; the step hides the slip noted at "$q^{\frac{P-1}{2}} R_P = t_1$".

[`page5.jpg`, left-hand page]

# Case II
When $2q = F(P+r)$, where, $r$ is odd

Here $T_m$
$= \frac{a_m P - m}{q} - \frac{P+r}{2q}$
$= \frac{P(2a_m - 1) - r - 2m}{2q}$

Again finding complementary pairs, we can find,
when $m < q-r$
$T_m + T_n = P-1$
and when $m > q-r$
$T_m + T_n = P-2$

For the 2nd case
$\lfloor T_m \lfloor T_n = \lfloor T_m \lfloor (P-2-T_m)$
$= \frac{\lfloor T_m \lfloor (P-1-T_m)}{P-1-T_m}$
$= \frac{\lfloor T_m \lfloor (P-1-T_m)}{T_n} = \frac{(-1)^{T_m-1}}{T_n}$

> **[Note]** Since $T_m + T_n = P-2$, $P-1-T_m$ is $T_n + 1$, not $T_n$.

Again, $qn = \frac{P+r}{2}$
And,
$T_{\frac{q-r}{2}} = \frac{P-1}{2}, T_{q-r} = \frac{P+r}{2q} - 1$
$\therefore [R.H.S]_P = \frac{t \lfloor \frac{P+r}{2} \; \lfloor \frac{P-1}{2} \cdot (-1)^k}{\frac{P+r}{2q} \prod T_m}$

where $m$ varies from $q-r+1$ to $q - \frac{r+1}{2}$

---
[`page5.jpg`, right-hand page]

If we simplify aside $[\cdot]_P$ we can see that all the terms except $t \cdot (-1)^k \cdot q^{\frac{r+1}{2}}$ [a denominator is struck out] gets cancelled
L.H.S $= q^{\frac{P+r}{2}}$
$\therefore q^{\frac{P-1}{2}} R_P = t \cdot (-1)^k$

> **[Note]** Wrong by a sign, as in Case I. Example: q = 3, P = 5: $^PR_q = 2$, r = 1, n = 1, $a_1 = 2$, $a_2 = 1$, no pairs, $t = (-1)^{2+2} = 1$; but $3^2 = 9 = 5 + 4$. With k counted as in Case I the right value is $t \cdot (-1)^k \cdot (-1)^{\frac{P+1}{2} + \frac{r-1}{2}}$.

Again simplifying as in case I for R.H.S we shall again end up finding that
$q^{\frac{P-1}{2}} R_P = (-1)^{S + K_1 - 1 + (\frac{q-1}{2})(\frac{P-1}{2})}$

Here $S = \sum_{m=1}^{\frac{q-1}{2}} a_m$
and $K_1 = \sum_{m=1}^{\frac{q-r}{2}-1} a_m + \sum_{m=q-r+1}^{q-\frac{r+1}{2}} a_m$ [a sum is struck out before these two]

Since in this case $^P R_q = q-r$ replacing $q-r$ with $r$ where $^P R_q = r$ we get
$K_1 = \sum_{m=1}^{\frac{r}{2}-1} a_m + \sum_{m=r+1}^{\frac{q+r-1}{2}} a_m$

We can prove that $(-1)^{K_1}$ is constant for a given $q$ -

Proof: Case I: when $r$ is odd :-
$K_1 = \sum_{m=1}^{\frac{r-1}{2}} a_m + \sum_{m=r+1}^{\frac{q+r}{2}-1} a_m$

[`page6.jpg`, left-hand page]

when $m < r$ [written above the line]
Now, $a_m + a_{r-m}$
$= q+1$
($\because q = F(a_m P - m)$
$= F(a_{r-m} P - r + m)$
$\implies q = F(P(a_m + a_{r-m}) - r)$
$= F(r(a_m + a_{r-m} - 1))$
$= F(a_m + a_{r-m} - 1)$
$\therefore a_m + a_{r-m} = q+1$ ($\because a_t < q$))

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

> **[Note]** The list is shifted by one. The numbers $a_m$ under consideration are among 2, …, q − 1 without $\frac{q+1}{2}$ (1 is $a_r$, and q is not an $a_m$ at all), so the pairs are {2, q−1}, {3, q−2}, …, {$\frac{q-1}{2}$, $\frac{q+3}{2}$}. And on the next page $1 + 2 + \dots + \frac{q-3}{2}$ is $\frac{(q-3)(q-1)}{8}$, not $\frac{q^2-9}{8}$ (q = 5: 1 against 2). The value $\frac{q^2-9}{8} = \frac{(q-1)(q+1)}{8} - 1 = 2 + 3 + \dots + \frac{q-1}{2}$ is the right one: the two slips cancel.

Thus $(-1)^{K_1} = (-1)^{\sum_{m=1}^{\frac{q-3}{2}} b_m}$ is constant for a given $q$. [first written "Thus $K_1 = \sum b_m$ is constant"; then "constant" was struck out, the two bases $(-1)$ were added under the line, and "constant for a given $q$." was written below]

---
[`page6.jpg`, right-hand page]

It is equal to $(-1)^{1 + 2 + \dots + \frac{q-3}{2}}$
$= (-1)^{\frac{q^2-9}{8}}$
$= (-1)^{\frac{(q-1)(q+1)}{8} - 1}$

It can be similarly proved for Case II where $r$ is even.
Thus, we have for both cases the following formula -
If $q$ is odd prime,
$q^{\frac{P-1}{2}} R_P = (-1)^{\frac{(q-1)(P-1)}{4} + \frac{(q-1)(q+1)}{8} + S}$
where $S = \sum_{m=1}^{\frac{q-1}{2}} a_m$, $a_m < q$
where $q = F(a_m P - m)$

or, $q^{\frac{P-1}{2}} R_P = (-1)^{\frac{(q-1)(2P+q-1)}{8} + S}$ ... (1) [the formula is in a drawn box]

This formula is true also when $q$ is odd but composite.
If $P_1$ and $P_2$ are two prime nos. such that $^{P_1}R_q = ^{P_2}R_q$, then we have $S_1 = S_2 = S$

$\therefore$ If $q^{\frac{P_1-1}{2}} R_{P_1} = r_1$ and $q^{\frac{P_2-1}{2}} R_{P_2} = r_2$ then
$\frac{r_1}{r_2} = (-1)^{\frac{(q-1)}{8} (2P_1 + q - 1 - 2P_2 - (q-1))}$
$= (-1)^{\frac{(q-1)(P_1 - P_2)}{4}}$
If $r_2$ is known, $r_1$ can be found out.

[`page7.jpg`, left-hand page]

# To find S:-

We have, $S = a_1 + a_2 + \dots + a_{\frac{q-1}{2}}$
If we find $S$ for $a_1$ ~~being even,~~ [struck out on the page]
we can find $S$ for $a_{q-1}$
since $S_{a_{q-1}} = q(\frac{q-1}{2}) - S_{a_1}$

As a power of $(-1)$, however, R.H.S can be written as $\frac{q-1}{2} - S_{a_1}$

Now let $a_1$ is even.
We can see that $a_r = ^{r a_1}R_q$, $r < q$
Let $q_r = ^{r a_1}Q_q$
$\therefore$ if $r < q$, $q_r < a_1$
Let $f_0, f_1, \dots, f_{a_1-1}$ be the frequency distribution of $q_r$, where $1 \le r \le q-1$ and $0 \le q_r \le a_1 - 1$
i.e. $q_r = 0$ occurs $f_0$ times
$= 1$ occurs $f_1$ times
...
$= a_1 - 1$ occurs $f_{a_1-1}$ times

[Four lines at the foot of the left-hand page, and the note in its top margin to which their star leads.]
Now, we know, In $q_r = 0$ part, ~~the~~
$a_r =$* ~~$a_1, 2a_1, \dots a_1 n$~~ [struck out; the star leads to the top margin, where is written: "* $a_1, 2a_1, 3a_1, \dots na_1$ (even)"], where $n = {}^qQ_{a_1}$.
then, $a_{n+1} = a_1(n+1) - q$
which is odd.
Since in this $q_r = 1$ part, $a_r$ differs [the sentence runs on at the head of the right-hand page]

---
[`page7.jpg`, right-hand page]

consecutively by $a_1$ (even), hence when $q_r=1$, $a_r$ is odd. Similarly when $q_r=3$, $a_r$ is odd and so on.
$\therefore$ When $q_r$ is odd, $a_r$ is odd and when $q_r$ is even, $a_r$ is even.
$\therefore$ as a power of $(-1)$, $q_r$ equals $a_r$.
Hence, $(-1)^S = (-1)^{q_1 + q_2 + \dots + q_{\frac{q-1}{2}}} = (-1)^{S_1}$

Now, $q_{\frac{q-1}{2}} = ^{\frac{a_1(q-1)}{2}}Q_q$
$= ^{(\frac{a_1}{2}q - \frac{a_1}{2})}Q_q$
$= \frac{a_1}{2} - 1$ $(\because q(\frac{a_1}{2}-1) < \frac{a_1(q-1)}{2} < q(\frac{a_1}{2}))$

and $q_{\frac{q+1}{2}} = ^{\frac{a_1(q+1)}{2}}Q_q$
$= \frac{a_1}{2}$

$\therefore q_r = \frac{a_1}{2}-1$ ends at $\frac{q-1}{2}$ when $a_1$ is even.

$\therefore S_1 = q_1 + \dots + q_{\frac{q-1}{2}} = 0f_0 + 1f_1 + \dots + (\frac{a_1}{2}-1)f_{\frac{a_1}{2}-1}$
($\because q_r = m$ occurs $f_m$ times)

Now, $f_n = {}^qQ_{a_1} + k_n$, where
$k_n = 0$, if $^{qn} R_{a_1} \le ^{q(a_1-1)} R_{a_1}$
and, $k_n = 1$, if $^{qn} R_{a_1} > ^{q(a_1-1)} R_{a_1}$ [in the first bracket an $a_1$ is written over an $n$, and an arrow leads from it to a circled "$a_1$" under the lines]

[`page8.jpg`, left-hand page]

$\therefore S_1 = 1(Q + k_1) + 2(Q + k_2) + \dots + (\frac{a_1}{2}-1)(Q + k_{\frac{a_1}{2}-1})$
where $Q = {}^qQ_{a_1}$

$\Rightarrow S_1 = \frac{Q a_1 (a_1-2)}{8} + k_1 + 2k_2 + \dots + (\frac{a_1}{2}-1)(k_{\frac{a_1}{2}-1})$

As a power of $(-1)$, $2k_2, 4k_4$ etc. can be removed and only those value of $k$ for which $k_n = 1$ are left ~~then~~ [struck out on the page] let no. of such $n$ be $K$.

[in a drawn box:]
$\therefore S_1 = \frac{Q a_1 (a_1-2)}{8} + K$
where $K$ is the no. of odd $n$'s such that $^{qn} R_{a_1} > ^{q(a_1-1)} R_{a_1}$, ["odd" is inserted under the line with a caret; arrows lead from the two $a_1$'s to an "$a_1$" written below]
where $n \le \frac{a_1}{2}-1$

When $S_1$ is known for $a_1$ (even), it's known for $q-a_1$ (odd) by the formula, $S_{q-a_1} = \frac{q-1}{2} - S_{a_1}$

In relational $f^n$ notation, $K$ can be written as
$K = \sum f_n g_n$, where
$f_n = (^{q(2n+1)} R_{a_1} > ^{q(a_1-1)} R_{a_1})_f$, and
$g_n = (n \le \frac{a_1}{4}-1)_f$ ($\because 2n+1 < \frac{a_1}{2}-1$)
To be contd.

---
[`page8.jpg`, right-hand page]; a star at the top of the page

An important theorem :-

(1) If $y = f(x)$, then if $y_n = f^{(n)}(x)$,
$y - xy_1 + \frac{x^2}{\lfloor 2} y_2 - \frac{x^3}{\lfloor 3} y_3 + \dots$ to $\infty = C$
, if $\text{lt}_{n \to \infty} (\int \frac{y_{n+1} x^n}{\lfloor n} dx) = 0$

Proof: let $I = \int x g(x) dx$
Taking $g(x)$ as the 1st $f^n$ and $x$ as the 2nd $f^n$, we've
$I = \frac{x^2}{2} g(x) - \int \frac{x^2}{2} g'(x) dx + C_1$ (arb. constant)
$= \frac{x^2}{\lfloor 2} g(x) - \frac{x^3}{\lfloor 3} g'(x) + \int \frac{x^3}{\lfloor 3} g''(x) dx + C_1$
$= \dots$
$= \frac{x^2}{2} g(x) - \frac{x^3}{\lfloor 3} g'(x) + \frac{x^4}{\lfloor 4} g''(x) \dots + (-1)^n \frac{x^n}{\lfloor n} g^{(n-2)}(x)$
$+ (-1)^{n+1} \int \frac{x^n}{\lfloor n} g^{(n-1)}(x) dx + C_1$ ... (i)

Again taking $x$ as the 1st $f^n$ and $g(x)$ as the 2nd $f^n$, we've,
$I = x \int g(x) dx - \int (\int g(x) dx) dx + C_2$ ... (ii)
Let $y = \int (\int g(x) dx) dx$.

---
[`page9.jpg`, left-hand page]

$\therefore y_1 = \int g(x) dx$
$y_2 = g(x)$
$y_3 = g'(x)$
$y_n = g^{(n-2)}(x)$.

$\therefore$ (i) becomes,
$I = \frac{x^2}{\lfloor 2} y_2 - \frac{x^3}{\lfloor 3} y_3 + \dots \frac{x^4}{\lfloor 4} y_4 \dots + (-1)^n \frac{x^n}{\lfloor n} y_n$
$+ (-1)^{n+1} \int \frac{x^n}{\lfloor n} y_{n+1} dx$

If $\text{lt}_{n \to \infty} (\int \frac{x^n}{\lfloor n} y_{n+1} dx) = 0$,
$I = \frac{x^2}{\lfloor 2} y_2 - \frac{x^3}{\lfloor 3} y_3 + \dots \text{to } \infty + C_1 \dots (iii)$

and from (ii),
$I = xy_1 - y + C_2 \dots (iv)$

Subtracting (iv) from (iii) and making $C_1 - C_2 = C$ we have,
$y - xy_1 + \frac{x^2}{\lfloor 2} y_2 - \frac{x^3}{\lfloor 3} y_3 + \dots = C (\text{a constant})$ --- (1)
if $y = f(x)$ and $\text{lt}_{n \to \infty} (\int \frac{x^n}{\lfloor n} y_{n+1} dx) = 0$
Hence proved.


[`page9.jpg`, right-hand page]

Remark :-
Putting $x=0$, in (1), we've
$[y]_0 - 0 (\dots) = C$
or $C = f(0)$
If $f(0)$ doesn't exist, eq$^n$ (1) is not consistent.

(2) If $g(x) = f^{-1}(x)$, then graph of $g(x)$ is the mirror image of $f(x)$ about the line $y=x$.

Proof: Let $P(x_1, y_1)$ is a point on $f(x)$.
$\therefore y_1 = f(x_1)$
$\Rightarrow x_1 = g(y_1)$
$\therefore Q(y_1, x_1)$ is a point on $g(x)$.

Also slope of $PQ = \frac{y_1 - x_1}{x_1 - y_1} = -1$
$\therefore PQ \perp l$, where $l \Rightarrow y=x$
and midpoint of $PQ = R(\frac{x_1+y_1}{2}, \frac{x_1+y_1}{2})$
lies on $y=x$.
$\therefore Q$ is the mirror image of $P$ along line $y=x$. Since for every point $P$ on $f(x)$ there is one and only image of it on $g(x)$, $g(x)$ is the mirror image of $f(x)$ about line $y=x$.
Hence proved.

[`page10.jpg`, left-hand page]

(3) If $u$ and $v$ are $f^n$'s of $x$, [in the top margin, to be read here by a caret: and $u_n = \frac{d^n u}{dx^n}$, $\frac{d^n (v^n)}{dx^n} = v$] then
if $\text{lt}_{n \to \infty} (\int u_{n+1} v^n dx) = 0$
We've, $\int u v_1 dx = uv - u_1 v^1 + u_2 v^2 - u_3 v^3 + \dots + C$
If $\text{lt}_{n \to \infty} (\int u_{n+1} v^n dx) \neq 0$, we've
$\int u v_1 dx + (-1)^n \int u_{n+1} v^n dx = \int (u v_1 + (-1)^n u_{n+1} v^n) dx$
$= uv - u_1 v^1 + u_2 v^2 \dots + (-1)^n u_n v^n + C$ --- (2)

Proof is directly obtained by applying integration by parts repeatedly, treating $u$ as the 1st $f^n$ and $v_1$ as the 2nd $f^n$.
If $u = y_1$, and $v = x$, we get (1)
Thus (1) is a special case of (2).

$\longleftrightarrow$

---
[`page10.jpg`, right-hand page]; a star at the top of the page

# Power of (-1).
We already know that $(-1)^a$ [$a \in Z$, written at the right, with a caret here] gives only two results viz., $-1$ and $1$ depending on whether $a$ is odd or even. Let $E$ be an expression and $k = (-1)^E$. When we modify $E$ so as to simplify it up, we can denote $E$ by $\langle E \rangle$.
Thus $\langle E \rangle$ is a modifiable entity so that $(-1)^{\langle E \rangle}$ remains same.

Properties of $\langle E \rangle$ :- ($E \in Z$)
These properties enable us to simplify $E$.
i) $\langle E \rangle = \langle E \pm 2n \rangle$, where $n \in Z$

ii) $\langle E \rangle = \langle (2n+1) E \rangle$, where $n \in Z$
$= \langle (\frac{E}{2n+1}) \rangle$, if $2n+1 = F(E)$

iii) $\langle E_1 \pm E_2 \pm \dots \pm E_n \rangle = \langle \langle \pm E_1 \rangle \pm \langle \pm E_2 \rangle \pm \dots \langle \pm E_n \rangle \rangle$

iv) $\langle E_1 + E_2 \rangle = \langle E_1 - E_2 \rangle = \langle \langle E_1 \rangle - \langle E_2 \rangle \rangle$
$(\because \langle E_1 + E_2 \rangle = \langle E_1 + E_2 - 2E_2 \rangle = \langle E_1 - E_2 \rangle)$

v) $\langle \frac{E_1}{E_2} \rangle \neq \frac{\langle E_1 \rangle}{\langle E_2 \rangle}$, if $E_2 = F(E_1)$

vi) $\langle E_1 E_2 \rangle = \langle \langle E_1 \rangle \langle E_2 \rangle \rangle$

vii) $\langle E_1 \rangle = \langle - E_1 \rangle$

viii) $\langle \frac{E_1 E_2}{E_3} \rangle = \langle \langle \frac{E_1}{E_3} \rangle \langle E_2 \rangle \rangle$
if $E_3 = F(E_1)$

[`page11.jpg`, left-hand page]

ix) If $\langle E_1 \rangle = \langle E_2 \rangle$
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
[`page11.jpg`, right-hand page]

let $n_1$ and $n_2$ be two exp. $(n_1, n_2) \in Z$.
Then
$(-1)^{n_1 + n_2} = \cos (n_1 + n_2) \pi$
$\Rightarrow (-1)^{n_1} \cdot (-1)^{n_2} = \cos n_1 \pi \cos n_2 \pi$
$\therefore$ For finite no. of expressions, $E_1, E_2, \dots E_n$ we've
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

[`page12.jpg`, left-hand page. "Chapter 2" is written at the top left, then a star and the title]

# Chapter 2 - ★ Modifiable Entity

# In Remainder Brackets!

[The sign for a modifiable entity is a triangle with the modulus written inside it. It is printed here as $\triangle_a$ (a triangle holding $a$), $\triangle_2$, $\triangle_{2\pi}$ and so on. A small $s$ after the triangle marks the shortest positive value: $\triangle_{a,s}$.]

Let $E$ be an expression and we've to simplify or modify $E$ in such a way that its remainder on division by $a$ remains constant. Then the modifiable entity corresponding to $E$ can be denoted by
${}_a\Psi(E)$ or ${}_aM(E)$ or $\triangle_a(E)$, $E \in Q$ [a letter is struck out before the $Q$]
Thus, according to definition,
$\triangle_a(E) = \triangle_a(E_1) \iff a = F(E - E_1) \iff {}^{E}R_a = {}^{E_1}R_a$

It is easy to see $\langle E \rangle$ is nothing but $\triangle_2(E)$

Properties of $\triangle_a(E)$
1. $\triangle_a(E) = \triangle_a(E \pm an)$, $n \in Z$
2. $\triangle_a(E) = \triangle_a( (an+1)E )$, $n \in Z$
3. $\triangle_a(E_1 \pm E_2 \pm \dots \pm E_n) = \triangle_a(\triangle_a(E_1) \pm \triangle_a(E_2) \pm \dots \triangle_a(E_n))$
*4. $\triangle_a(\frac{E_1 E_2 \dots E_n}{E_{n+1} E_{n+2} \dots E_{n+m}}) = \triangle_a(\frac{\triangle_a(E_1) \triangle_a(E_2) \dots \triangle_a(E_n)}{\triangle_a(E_{n+1}) \dots \triangle_a(E_{n+m})})$
where $(\triangle_{a,s}(E_{n+1}), \triangle_{a,s}(E_{n+2}), \dots \triangle_{a,s}(E_{n+m})) \neq 0$

> **[Note]** Property 4 with a denominator is false under this condition: with $a = 4$, $\frac{2}{2}$ and $\frac{6}{2}$ (2 and 6 leave the same remainder, the quotients 1 and 3 do not). The notebook corrects itself two pages on ("But this is only true if …").

---
[`page12.jpg`, right-hand page]

5. $\triangle_a(f(E)) = \triangle_a(f(\triangle_a(E)))$
if $f(E)$ is an algebraic polynomial of $E$.

Remarks:-
1) In this regard, $\triangle_{a,s}(E)$ denotes the shortest positive value of $\triangle_a(E)$ and is thus equal to ${}^{E}R_a$.

2) By prop. (4) and (1), we can calculate $\triangle_a(\frac{E_1}{E_2})$ even when $E_2 \neq F(E_1)$
as $\triangle_a(\frac{E_1}{E_2}) = \triangle_a(\frac{\oplus an + E_1}{E_2})$ if $HCF(E_1, E_2) = HCF(a, E_2)$

> **[Note]** Under this condition an n with $E_2 = F(E_1 + an)$ exists, but the value depends on n: $a = 4$, $E_1 = E_2 = 2$: n = 0 gives 1, n = 1 gives 3. The right condition, $HCF(a, E_2) = 1$, is reached two pages on.

We choose $n$ such that now $E_2 = F(E_1 + an)$
When $a \neq F(E_2)$, R.H.S
$= \triangle_a(\frac{\triangle_{a,s}(E_1 \oplus an)}{\triangle_{a,s}(E_2)})$
$= \triangle_a(\frac{{}^{E_1}R_a \oplus an}{{}^{E_2}R_a})$
Such that ${}^{E_2}R_a = F({}^{E_1}R_a \oplus an)$

3) By applying $\triangle_a()$ function both sides we can remove all the presence of multiples of $a$ and simplify; It is because $\triangle_a(an) = \triangle_a(an - an) = 0$ (By (1))

4) $\triangle_a(E)$ doesn't imply $E \in Z$ but that $E \in Q$ if $a \in Z$ and $E \in R$, if $a \in (R - Z)$ [the last bracket is partly written over]
But $\triangle_{a,s}(E) \in Z^+$
If in an eq$^n$ we've, $\triangle_a(E_1) = \triangle_a(\frac{E_2}{E_3})$, [in the margin beside this line: $E_3 \neq F(E_2)$, $(E_1, E_2, E_3) \in Z$]
then we can write
$\triangle_a(E_1 E_3) = \triangle_a(E_2)$ and simplify.
~~But we must take care that $(a \to E_3) \in P$.~~ [struck out on the page]

[`page13.jpg`, left-hand page]

5) We cannot associate ~~with~~ [struck out on the page] a real no. with a modifiable entity, i.e. if $b \in R$, then
$b^{\triangle_a(E)}$, $\log_b \triangle_a(E)$,
$\sin(b + \triangle_a(E))$ etc. has no meaning.

But expressions involving real no. and modifiable entities make sense when their value remains constant when the entity is modified. for e.g. $(-1)^{\triangle_2(E)}$ is meaningful.
since whatever happens to the mod. entity, the value of expression remains same.
Similarly, if $a = ^b N_P$, $(b, P) \in Z$
(i.e. $P = F(b^a - 1)$) or $(^{b^a} R_P = 1)$
then $(b^{\triangle_a(E)})R_P$ is meaningful since whatever be the value of $\triangle_a(E)$, the value of expression remains constant
Again, $\sin(b + \triangle_{2\pi}(E))$ is meaningful.
In general, if $y = f(E)$ is a periodic function of period $T$ then
$f(\triangle_T(E))$ is meaningful.

Note that $\triangle_{a,s}(E)$ is not modifiable but a fixed value. Therefore it can be treated as a general no.

---
[`page13.jpg`, right-hand page]

If $f(E)$ is not periodic it can be said to be subjected to $f(\triangle_0(E))$
Thus if $E$ is not modifiable, it is equal to $\triangle_0(E)$.

[The rest of this page is crossed out: the first line struck through, the others under a large X of two strokes. The argument is written again on the next page.]
~~Now lets comeback to Remark (4) once more we see that~~
~~if $\triangle_a(E_1) = \triangle_a(\frac{E_2}{E_3}) \Rightarrow \triangle_a(E_1 E_3) = \triangle_a(E_2)$~~
~~Is this always true. No.~~
~~It is true only when~~
~~For sake of simplicity, we take only $E_1$ and $E_2$~~
~~$\triangle_a(\frac{E_1}{E_2}) = \triangle_a(\frac{\triangle_a(E_1)}{\triangle_a(E_2)})$~~
~~Is this always true. No. $HCF(a, E_2) = HCF(E_1, E_2)$~~
~~It is true only when $(a \to E_2) \in P$~~
~~To prove this, lets take $E_2$ such that $HCF(a, E_2) = b$, $b \neq 1$ and $HCF(E_1, E_2) = c$~~
~~then By prop. 4, we've (i.e. we should've)~~
~~$\triangle_a(\frac{E_1}{E_2}) = \triangle_a(\frac{E_1}{E_2 + a})$~~
~~$= \triangle_a(\frac{E_1}{b(\frac{E_2}{b} + \frac{a}{b})})$~~
~~$= \frac{1}{b} \triangle_a(\frac{E_1}{\frac{E_2}{b} + \frac{a}{b}})$~~
[In the first struck line "Remark" is itself struck out and "Property" written above it. In the seventh, "$HCF(a, E_2) = HCF(E_1, E_2)$" stands at the right and is partly written over. In the eleventh the "$+ a$" is blotted.]

[`page14.jpg`, left-hand page]

For sake of simplicity, we consider only $E_1$ and $E_2$
then $\triangle_a(\frac{E_1}{E_2}) = \triangle_a(\frac{\triangle_a(E_1)}{\triangle_a(E_2)})$
should be the case by prop. 4
But this is only true if ~~$(a \to E_2) \in P$~~ [blotted out, and replaced, in a drawn bracket on the next line, by:] $(a, E_1, E_2)$ are mutually coprime
This can be proved easily.
let $HCF(a, E_2) \neq 1$
By property (4), we should've
$\triangle_a(\frac{E_1}{E_2}) = \triangle_a(\frac{E_1+a}{E_2})$
$\therefore$ ~~But~~ [struck out on the page] by definition,
$a = F(\frac{E_1+a}{E_2} - \frac{E_1}{E_2})$
$= F(\frac{a}{E_2})$
This is true only if $HCF(E_2, a) = 1$
Hence it is proved.
In another way, ~~let~~ [struck out on the page]
$\triangle_a(\frac{E_1}{E_2}) = \triangle_a(\frac{E_1}{E_2+a})$
$\therefore a = F(\frac{E_1}{E_2+a} - \frac{E_1}{E_2})$
$= F(\frac{-aE_1}{E_2(E_2+a)})$
$\therefore (E_2 \to a)$ must $\in P$

---
[`page14.jpg`, right-hand page]

If $f(E)$ is a periodic function of period $T$
then $f(\triangle_T(E))$ doesn't implement property (4). In this case only prop. 1, 2 and 3 are followed.

> **[Note]** Property 2 fails as well: $(Tn+1)E - E = T \cdot nE$ is a whole multiple of T only when $nE$ is a whole number (T = 1, n = 1, $E = \frac{1}{2}$).

Factors :- If $a = F(b)$ then it implies the following :- [the first word is hard to read]
i) If $b$ is an ~~whole no.~~ [struck out on the page] integer and $a \in Z$ then $\frac{b}{a} \in Z$
ii) If $a \in Z$ but $b \in Q$, then let $b = \frac{p}{q}$, $q \neq 0$
then $a = F(p)$ and if $HCF(a, q) = b$ [a letter is blotted out after "and" and something before "$= b$"; the reading "$= b$" is uncertain]
then $b = F(\frac{p}{a})$
iii) If $a = \frac{p}{q}$, $q \neq 0$ then $p = F(bq)$
iv) If $a \in (R-Q)$, then $b \in (R-Q)$ and
$HCF(\frac{a}{b}, a) = 1$ ~~and $\frac{b}{a} \in Q$~~ [struck out on the page]

All these properties are not true for most periodic functions. Only prop (i) is true for all functions.

Note:- When a function doesn't give a single value but a set of values then too $\triangle()$ $f^n$ can be used when the domain of $f^n$ differs from each other by a constant quantity.
for e.g. $\triangle_2(0)$ returns the set of all even nos.

[`page15.jpg`, left-hand page]

In demorgan's theorem,

> **[Note]** De Moivre's theorem is meant.

$\cos(\frac{\triangle_{2\pi}\theta}{n}) + i \sin(\frac{\triangle_{2\pi}\theta}{n})$ returns the $n$th roots of $\cos \theta + i \sin \theta$. etc.
How can we know whether $f(\triangle(E))$ implements prop. (4) or not :- [what this triangle holds cannot be read]
Lets ~~not~~ [struck out on the page] understand why prop (4) works for certain functions. This is because the all prop. of factors applies to them. i.e.
$\frac{a}{q}$, $q \in Z$ is considered to be a multiple of $a$. when only integral multiples of $a$ are considered, prop. (4) is not implemented. ["when" is inserted above the line]

Note:- In general multiples are of three types -
1) Integral multiples - If $b$ is an IM of $a$ then $(a, b) \in Z$ and $(\frac{b}{a} \in Z)$

2) Rational multiples - If $b$ is R.M. of $a$, pair $a$ and $b$ satisfies properties (ii) and (iii) of factor theorem.

3) Algebraic multiples - If $x$ and $y$ is a variable expressions and $y$ is AM of $x$ then $y = \frac{x}{k}$ where $x$ is not any type of multiple of $k$. ["and $y$" is inserted above the line]
Infact $(k \to x)$ must $\in P$

---
[`page15.jpg`, right-hand page]

In regard to A.M. it is worth mentioning that until and unless a value for $x$ is specified, it cannot be a multiple of constant real no. i.e. $6$ is a factor of $x$ has no meaning except if this is a condition and not a statement.
eg of (1) 18 is an IM of 3, 2, 6, etc.
(2) (a) $\frac{3}{4}$ is a RM of 3
(b) 3 is a RM of $\frac{3}{4}$
Note that $\frac{3}{(\frac{3}{4})} = 4 \in Z$ but 3 is not IM of $\frac{3}{4}$ because according to prop. of I.M both $(a, b) \in Z$

(3) (a) $x^2(x+1)(x+2)$ is an AM of $x, x(x+1), x^2(x+2)$ etc.
(b) $x(x+1)$ is an AM of $\frac{x}{8}$
In (b), $x(x+1) = \frac{x}{8} \cdot 8(x+1)$
$= \frac{(\frac{x}{8})}{\frac{1}{8(x+1)}}$
and $\frac{1}{8(x+1)}$ is not a factor of $\frac{x}{8}$
But $x(x+1)$ is $\neq$ AM of $8x$ because $\frac{8}{x+1}$ has a factor $8$ in common to $8x$

[`page16.jpg`, left-hand page]

Thus if $b$ is not any type of multiple of $a$ we say that $b \neq M(a)$.
If $b$ and $a$ doesn't have any CF between them, we say $(a \rightarrow b) \in P$.
or $HCF(a, b) = 1$.
If we talk of integral factors (reverse of IM), we say $HCIF(a, b) = 1$.
Similarly in case of AF and RF (Note that if $b = M(a) \iff a = F(b)$) then we say $HCAF(a, b) = 1$ or $HCRF(a, b) = 1$ respectively.

General theorem of multiplicity
[$b = M(a)$ if $b = \frac{a}{k}$ such that $HCF(a, k) = 1$]. Obviously if $k$ and $a$ have a common factor $>1$ then both num. and deno. is divided by that CF and $b$ is no longer $M(a)$. But the weakness of this theorem is that it implements the theorem itself to define it. Since rules of HCF is described by the theorem of multiplicity only, hence the definition itself implements the theorem in an indirect way. [the statement is in a drawn square bracket; an "If" before the bracket and a word before "if" are struck out]
These theorems are known as recursive theorems.

---
[`page16.jpg`, right-hand page]

* Thus recursive theorems are those theorems whose definition implements the theorem itself. *
[in the top margin, the note to which the stars lead:] * Symbolically, since statement P can be obtained from P only, we say that $P = f(P)$

Other examples of Recursive (R-) theorems/statements
i) Consider the statement P:-
A no. is odd only if all its integral factors are odd.
Thus we see that the condition of a no. to be odd lies with the fact whether all its factors are odd itself. Thus it is a recursive statement.
ii) Similarly, a statement Q: 'a no. is even if at least one of its IFs is even' is a R-statement.

Conversion of a R-statement to a non R-statement -
As you can see, R-statement are not much useful as the conclusion of the statement leads to the statement itself and it is cycled round and round. Thus no definite result or explanation can be obtained if the statement is recursive. Thus it is needed to convert a R-statement to a non R-statement. But it is not always simple. Let us start with the above two examples only.

[`page17.jpg`, left-hand page]

["Not necessary" is written, underlined, at the top of this page, with an arrow down into it. A wavy line is drawn round the working that follows: it runs over the first two lines of this page and under the first two lines of the right-hand page, and a second line encloses the passage "Now let $P_1$ … $= \frac{P-1}{P_1}$" there. The remark is explained by the sentence after it: "The above results are very easily obtained otherwise."]

No. of $m < P$ such that
$^m N_P \neq F(\frac{P-1}{2})$

If $P-1 = 2^n a$, where $a$ is odd then
obviously if $^m N_P = F(P-1)$ and [struck-out words]
$2^n = F(^m N_P)$ then ~~also~~ [struck out on the page] $N = ^m N_P \neq F(\frac{P-1}{2})$ as
$2^n \neq F(\frac{P-1}{2})$. Now we know that no. of $m < P$ for $^m N_P = n$ is $C_n$.

> **[Note]** This count is true, and it is not proved in any of the three volumes: it contains the existence of a number with n-function $P - 1$ (the same gap as in Volume 1, §2.6 and §5.3).

$\therefore$ Required no. = $\sum C_i$ where $2^n = F(i)$ and $i = F(P-1)$

Now let $i = 2^n b$ where $b$ is odd. ["let" is inserted under the line]
then $C_i = C_{2^n b}$
Since $2^n$ and $b$ are coprime to each other, therefore $C_{2^n b} = C_{2^n} \cdot C_b$
$= 2^{n-1} C_b$
$\therefore \sum C_i = 2^{n-1} \sum C_b$ where $b = F(a)$
Since $b = F(i)$ and $b$ is odd [the letter in $F(\;)$ is written over another]
Now we know, If $a$ is any no. and $F_i$ are the factors of $a$ then $\sum C_{F_i} = a$.
$\therefore \sum C_b = a$.
$\therefore$ Reqd. no. of $m < P$ such that $^m N_P \neq F(\frac{P-1}{2})$ is $2^{n-1} a$. Therefore if $^m N_P = F(\frac{P-1}{2})$, no. of $m$ is $P-1 - 2^{n-1} a$
$= 2^{n-1} a$
Thus both are equal in no.

---
[`page17.jpg`, right-hand page]

In other words, no. of $m < P$ such that $^{m} N_P = F(\frac{P-1}{2})$ is equal to $\frac{P-1}{2}$.

Now let $P_1$ is another prime no. $< P$ such that $P_1 = F(P-1)$ let $P-1 = P_1^n a$ where $n > 0$ and $P_1 \neq F(a)$
Then no. of
$m < P$ such that $N = ^m N_P = F(\frac{P-1}{P_1})$ [the sign is "=": a stroke through it is blotted out]
which we denote by $K$ can be obtained in a similar way.
$\therefore K = P-1 - C_{P_1^n} \sum C_{F_i}$ where $F_i = F(a)$
$= P-1 - a P_1^{n-1} (P_1 - 1)$
$= P_1^n a - a P_1^{n-1} (P_1 - 1)$
$= P_1^{n-1} (a)$
$= \frac{P-1}{P_1}$

The above ~~two~~ [struck out on the page] results are very easily obtained otherwise. If $k$ is any no. less than $P$ such that $k = F(P-1)$ then
$N = \text{no. of } m < P \text{ such that } ^m N_P = F(k)$
$= k$
Since in the R-series of $m$ there are $k$ nos. whose N-function is a factor of $k$.

> **[Note]** This needs an m whose R-series holds every number below P (a number with n-function $P - 1$): the same gap.

Factor theorem on Complex no. system.
If $(x, y) \in C$ then
$x = F(y) \Rightarrow |x| = F(|y|)$ [one arrow: the left head of a double arrow is blotted out]

[`page18.jpg`, left-hand page]

Now let ~~$y$~~ [struck out on the page] $x \in R$.
$\therefore x = |x|$.
$\therefore$ if $y \in C$, and $x = F(y)$
then $x = F(|y|)$
or $x = F(y - |y|)$
~~$\therefore \triangle_x(y) = \triangle_x(|y|)$~~ [struck out on the page]
Similarly, $x = F(y A + B |y|)$
where $HCF(x, \frac{1}{A}) = 1$
and $HCF(x, \frac{1}{B}) = 1$

Using prop. of Modifiable entity we can denote the following :- ["identity" was written first and corrected to "entity", here and in the three places on the next page]

(1) $\triangle_P m^{\frac{N}{n}}$, where $N = {}^m N_P$ and $n = F(N)$
$= \triangle_P (m^N)^{\frac{1}{n}}$
$= \triangle_P (\triangle_P (m^N))^{\frac{1}{n}}$ (By prop. (5))
$= \triangle_P (\triangle_P (1))^{\frac{1}{n}}$
$= \triangle_P (\triangle_P (\cos \triangle_{2\pi}(0) + i \sin \triangle_{2\pi}(0)))^{\frac{1}{n}}$
$= \triangle_P (\cos \frac{\triangle_{2\pi}(0)}{n} + i \sin \frac{\triangle_{2\pi}(0)}{n})$
$= \triangle_P (x)$ where $x \in Z$ and $x = (m^{\frac{N}{n}}) R_P$
$\therefore P = F(x - \cos \frac{\triangle_{2\pi}(0)}{n} + i \sin \frac{\triangle_{2\pi}(0)}{n})$

> **[Note]** A slip of the pen: the sign before $i \sin$ should be $-$, the quantity being $x - (\cos + i \sin)$. It does no harm, because the next line takes the squared modulus.

$= F((x - \cos \frac{\triangle_{2\pi}(0)}{n})^2 + \sin^2 \frac{\triangle_{2\pi}(0)}{n})$

> **[Note]** Property (5) was stated for an algebraic polynomial of $E$. Here it is applied to an $n$-th root, and the triangle is taken of irrational and complex numbers, for which no meaning has been given yet (one comes three photographs on: the "integer equivalent"). The result reached at the head of the next page is true in that sense: the residue $\frac{x^2+1}{2x}$ satisfies the equation $T_n(c) = 1$ that $\cos \frac{2\pi k}{n}$ satisfies, $T_n$ being the Chebyshev polynomial.

---
[`page18.jpg`, right-hand page]

From now on, we shall denote $\triangle_a(0)$ by $\triangle_a$ only.
$\therefore P = F(x^2 - 2x \cos \frac{\triangle_{2\pi}}{n} + 1) \Rightarrow \triangle_P (\cos \frac{\triangle_{2\pi}}{n})$ [a word is struck out before the arrow]
$= \triangle_P (\frac{x^2+1}{2x})$

(2) $\triangle_P m^{\frac{1}{n}}$ where $n \in Z$
$= \triangle_P (\triangle_P (m))^{\frac{1}{n}}$ (By prop. (5))
$= \triangle_P (m + Pq)^{\frac{1}{n}}$ Such that $(m+Pq)^{\frac{1}{n}} \in Z$
$\therefore P = F(m^{\frac{1}{n}})$
implies $P = F((m+Pq)^{\frac{1}{n}})$
when R.H.S $\in Z$

Instance of mod. entity.
Since $\triangle_a (E)$ is a modifiable entity it returns not a single value but a set of infinite values. One such value under consideration is called the instance of mod-entity. Obviously $\triangle_{a,s} (E)$ is an instance
Instances of $\triangle_a (E)$ are denoted by
$I_n (E)_a$ or simply $I_n (E)$ when only one mod. entity is present. $n$ is the ~~$n^{th}$~~ [struck out on the page] instance no. If only one instance is considered, the suffix $n$ can be discarded.

Factor theorem and mod-entity.
We already know, that if $a = F(b)$
it implies, $\triangle_{a,s} (b) = 0$

[`page19.jpg`, left-hand page]

or, $\triangle_a (b) = \triangle_a (0) = \triangle_a$
$\therefore \triangle_a$ represents the set of multiples of $a$.
Now we shall prove that if $c = F(a)$
then $\triangle_a (c) = \triangle_a$, if $c \neq 1$
Let $\frac{a}{c} = d$ then $d = F(a)$
Now $\triangle_a (a) = \triangle_a (cd)$
$= \triangle_a (\triangle_a (c) \triangle_a (d)) = \triangle_a (0)$
$\therefore$ either of $\triangle_a (c)$ or $\triangle_a (d) = \triangle_a (0)$
But $\because$ there's no preference we can say both $\triangle_a (c)$ and $\triangle_a (d) = \triangle_a$. If $c=1$, however this is not true.

> **[Note]** False as stated: $a = 4$, $c = 2$ (4 is not a factor of 2). The step "either of $\triangle_a(c)$ or $\triangle_a(d) = \triangle_a(0)$" holds only when $a$ is prime: $\triangle_4(2 \cdot 2) = \triangle_4(0)$ and $\triangle_4(2) \neq \triangle_4(0)$. The notebook meets the consequence on the next photograph ("So, $\triangle_a(b) = 0$ doesn't imply that $a = F(b)$") and then keeps to prime moduli.

[The passage that follows, to the foot of the page, is in a drawn box.]
Now we shall prove the general factor theorem which states that if $a = F(b)$
then $b = \frac{a}{q}$ where $HCF(a, q) = 1$
Let $a = F(b)$. $\therefore \triangle_a (b) = \triangle_a (0)$
if $b = \frac{a}{q}$, then $\triangle_a (\frac{a}{q}) = \triangle_a$ *
L.H.S $= \triangle_a (\frac{\triangle_a (a)}{\triangle_a (q)})$
$= \triangle_a (\frac{\triangle_a (0)}{\triangle_a (q)})$
Now L.H.S will be $\triangle_a (0)$ if $\triangle_a (q) \neq 0$.
But if $HCF(a, q) \neq 1$ then $\triangle_a (q) = 0$
$\therefore$ L.H.S $\neq \triangle_a (0) \neq$ R.H.S
Hence $HCF(a, q)$ must be 1 if $a = F(b)$

> **[Note]** The statement is true; this proof of it is not valid. It splits the triangle of a quotient (property 4, which the notebook itself found to hold only when $HCF(a, q) = 1$) and it uses the starred lemma, which is false (see the note under it on the next photograph). The valid argument is the earlier one, in the passage on property (4), which ends "This is true only if $HCF(E_2, a) = 1$. Hence it is proved."

---
[`page19.jpg`, right-hand page]

If $y \in C$ and $x \in R$ then to find $\triangle_x ({}^{y}R_x)$
Let $y = a + ib$, $(a, b) \in R$
Let ${}^{y}R_x = r$
and ${}^{|y|}R_x = r_1$
$\therefore x = F(a - r + ib)$ ... (i)
and $x = F(\sqrt{a^2+b^2} - r_1)$
$= F(a^2 + b^2 - r_1^2)$ ($\because$ if $\sqrt{a^2+b^2} = C$, $c^2 - r_1^2 = (c-r_1)(c+r_1)$) ... (ii)
From (i) $x = F((a-r)^2 + b^2)$ ($\because x = F(y) \iff x = F(|y|)$) ... (iii)
$\therefore$ Subtracting (iii) from (ii), we get
$x = F(2ar - r^2 - r_1^2)$
or $\triangle_x (2ar - r^2 - r_1^2) = \triangle_x (0)$
$\therefore \triangle_x (r) = \triangle_x (\frac{2a \pm \sqrt{4a^2 - 4r_1^2}}{2})$
$= \triangle_x (a \pm \sqrt{a^2 - r_1^2})$
If $|r_1| \le a$, $r \in R$.

If $r_1 > a$ however this formula don't work. It implies that $r \in C$ which in turn contradicts eqn (iii). To find a general solution for $r$ therefore we need to treat it as complex.

> **[Note]** The relation $r^2 - 2ar + r_1^2 \equiv 0$ is a congruence modulo $x$, not an equation among real numbers: a negative number under the root does not make $r$ complex (two photographs on, the notebook itself gives $\sqrt{-1}$ the whole values $\pm m$). Also, equation (i) alone gives $x = F(b)$ and $\triangle_x(r) = \triangle_x(a)$ at once.

Let $r = c + id$, $(c, d) \in R$
Then $x = F(a - r + ib)$
$= F((a-c)^2 + (b-d)^2)$
After required simplification we get
P.T.O $\to$

[`page20.jpg`, left-hand page]

$\triangle_x c = \triangle_x (a \pm \sqrt{a^2 - r_1^2 + d(2b-d)})$
Obviously for different values of $d$ we get two different values for $c$. But since $(c, d) \in R$, ["two" is inserted above the line]
$a^2 - r_1^2 + 2bd - d^2 \ge 0$
or $b - \sqrt{a^2 + b^2 - r_1^2} \le d \le b + \sqrt{a^2 + b^2 - r_1^2}$
or, $d \in [b - \sqrt{m^2 - r_1^2}, b + \sqrt{m^2 - r_1^2}]$, $m = |y|$
If $b - \sqrt{m^2 - r_1^2} < 0$
$d = 0$ also falls in the range.
Hence $\triangle_x (c) = \triangle_x (r) = \triangle_x (a \pm \sqrt{a^2 - r_1^2})$
as obtained earlier.
Are the conditions different? No.
$\because b - \sqrt{m^2 - r_1^2} < 0$
$\Rightarrow b < \sqrt{m^2 - r_1^2}$
$\Rightarrow b^2 < a^2 + b^2 - r_1^2$
$\Rightarrow a^2 > r_1^2$
$\Rightarrow |r_1| < a$
which was the earlier condition.

> **[Note]** Squaring needs $b \ge 0$ and the last step needs $a \ge 0$; neither is stated ($a = 0$, $b = -1$, $r_1 = 0$: the first inequality holds and the last does not).

[The seven lines that follow are held in a drawn bracket; the star answers the star in the box of the page before.]
* General factor theorem states that if $HCF(a, b) > 1$ then
$\triangle_a (b) = \triangle_a (0)$
Proof: let $HCF(a, b) = c > 1$
$\therefore b = cq$ (say) and $c = F(a)$
$\therefore \triangle_a (b)$
$= \triangle_a (\triangle_a (c) \triangle_a (q))$
$= \triangle_a (0)$ ($\because \triangle_a (F_a) = \triangle_a (0)$)

> **[Note]** False as stated: $a = 4$, $b = 2$. It rests on the lemma of the page before (a factor $c \neq 1$ of $a$ has $\triangle_a(c) = \triangle_a$), which is false. What is true: $b$ is then a zero divisor, that is, $b$ times some entity other than $\triangle_a(0)$ is $\triangle_a(0)$.

---
[`page20.jpg`, right-hand page]

So, $\triangle_a (b) = 0$ doesn't imply that $a = F(b)$

> **[Note]** By the definition of the triangle, $\triangle_a(b) = \triangle_a(0)$ is the statement $a = F(b - 0)$, so this sentence cannot stand. It follows from the starred theorem of the page before, and so shows that that theorem is false.

But since Prime nos. have only two factors 1 and no. itself and irrational factors only (for e.g. $\sqrt{P}$ is a factor of $P$) Hence
$\triangle_P (b) = 0 \iff P = F(b)$
if $\sqrt[n]{P} \neq F(b)$, $n > 1$
(For others, if $a = P_1 \cdot P_2 \dots P_n$ [exponents were written on the factors and struck out]
$P_1 \neq P_2 \neq \dots \neq P_n$
then $a = F(b)$ if $\triangle_{P_i} (b) = 0$ for all $1 \le i \le n$)
if $P_1^e = F(a)$, $e > 1$
then we cant confirm whether $a = F(b)$ by this method.
In this article however we'll deal with the base of mod. entity being prime nos. only.

Now $x = F(y) \Rightarrow |x| = F(|y|)$
But the converse is not true
For eg. Let $|y| = \sqrt{a^2 + b^2}$
$\therefore y = a + ib$ or $a - ib$ (any one)
$\therefore x = F(a \oplus ib)$
If $b \neq 0$, and $x = F(a + ib)$
$\Rightarrow x \neq F(a - ib)$

> **[Note]** False in general: $x = 1 + i$ is a factor of $1 + i$ and of $1 - i$, and so is any real $x$. The conclusion drawn (the converse is not true) is right. What holds: for an odd prime $P$, with $i$ replaced by $m$ where $P = F(m^2 + 1)$, $P$ is a factor of both $a + mb$ and $a - mb$ only if it is a factor of $a$ and of $b$.

So, if $y = a - ib$, $x \neq F(y)$
even if $|x| = F(|y|)$

[`page21.jpg`, left-hand page]

Example :- let $P=13, a=2, b=3$
$\therefore P = F(a^2 + b^2)$
$\Rightarrow 13 = F(13)$
$\therefore P = F(a \oplus ib)$
$\triangle_P (a \oplus ib) = \triangle_P$
L.H.S $\Rightarrow \triangle_{13} (2 \oplus 3 \sqrt{-1})$
$= \triangle_{13} (2 \oplus 3 \sqrt{12})$
$= \triangle_{13} (2 \oplus 3a)$
where $a \in Z$ and $a = 5$ or 8.
$\because \triangle_{13} \sqrt{12} = \triangle_{13} (\pm 5)$ ~~$= \triangle_{13} (8)$~~ [struck out on the page]
[one line is struck out on the page here; it cannot be read]

If $a=8$, then $\oplus = +$
If $a=5$, then $\oplus = -$

Theorem — If $P = F(y)$
$= F(z)$
and $|y| = F(|z|)$
then $y = F(z)$ [this theorem is written in a drawn balloon; two expressions in it are scribbled out]

> **[Note]** False: $P = 5$, $y = -4 + 7i$, $z = 8 + i$ (both are multiples of 5 when $i$ is replaced by 2; $|y|^2 = |z|^2 = 65$; $\frac{z}{y} = -\frac{5 + 12i}{13}$). A second attempt, with "in same phase" added, is struck out two photographs on; the same numbers refute it.

Here $\triangle_P (i) = \triangle_P (\sqrt{P-1})$
Now let $m \in Z$ and $m^2+1 = M(P)$
Also $(P-m)^2 + 1 = M(P)$
$\therefore \triangle_P (\sqrt{P-1}) = \triangle_P (\pm m) = \triangle_P (i)$
$\therefore$ If $P = F(a^2 + b^2)$
$= F((a+ib)(a-ib))$
$= F((a+mb)(a-mb))$

---
[`page21.jpg`, right-hand page]

Similarly, $\triangle_P (\sqrt{x}) = \triangle_P (\pm y)$
If $P = F(y^2 - x)$
$\therefore \triangle_P (a + \sqrt{x}) = \triangle_P (0)$
$\Rightarrow \triangle_P (a \oplus y) = \triangle_P$
Also, in another way $P = F(a + \sqrt{x})$
$= F(a^2 - x)$
$= F(a^2 - y^2)$
$= F((a+y)(a-y))$
$= F(a \oplus y)$

In general if we've to find $\triangle_{P,s} (\sqrt[n]{a})$ then we've to find it for all possible values of $\sqrt[n]{a}$. Since $\sqrt[n]{a}$ has $n$ values (real or complex), hence $\triangle_{P,s} (\sqrt[n]{a})$ has $n$ values.

> **[Note]** Not in general: $\triangle_3(\sqrt{2})$ has no value and $\triangle_5(\sqrt[3]{1})$ has one. There are at most $n$.

When $I(E) \in Z$ then that $I(E)$ is called the integer equivalent of $E$. But this integer equivalent may not be unique if Surds are present in the expression. If the degrees of all the surds are $n_1, n_2, \dots n_m$ then no. of I.E (integer equivalent)s is $L.C.M(n_1, n_2, \dots n_m)$ if all the surds can seperately be converted to integer. In this respect, if an Expression $E$ can give integer equivalent, $E$ is called Perfect expression.

> **[Note]** The count is not right: $\sqrt{2} + \sqrt{11}$ with respect to 7 has the four integer equivalents 5, 1, 6, 2, and the L.C.M. of the degrees is 2. The number is at most the product of the degrees.

So if all the surds are seperately perfect exp., the whole expression is perfect.

[`page22.jpg`, left-hand page]

To find $\sqrt[n]{a}$
let $b = \sqrt[n]{a}$
And let $k$ be a known value of $\sqrt[n]{a}$. Then
$k = \sqrt[n]{a} = b$ [a word is struck out before this line; the line itself stands]
$\Rightarrow b^n = k^n = a$
$\Rightarrow (\frac{b}{k})^n = 1$
$\Rightarrow \frac{b}{k} = \sqrt[n]{1}$
$\Rightarrow \frac{b}{k} = \cos \frac{\triangle_{2\pi}}{n} + i \sin \frac{\triangle_{2\pi}}{n}$
$\Rightarrow b = k (\cos \frac{\triangle_{2\pi}}{n} + i \sin \frac{\triangle_{2\pi}}{n})$

[The ten lines that follow are in a drawn box.]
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
[`page22.jpg`, right-hand page]

In summation notation, if $n \in W$
$\cos n\theta = \sum_{r=0} (-1)^r \cdot ^n C_{2r} (\cos^{n-2r} \theta) (\sin^{2r} \theta)$ --- (i)
and
$\sin n\theta = \sum_{r=0} (-1)^r \cdot ^n C_{2r+1} (\cos^{n-2r-1} \theta) (\sin^{2r+1} \theta)$ --- (ii)

Now let $m \in Z$ and $\triangle_P (m^k) = \triangle_P (n)$, where $n \in Z$
or $\triangle_P (\sqrt[k]{n}) = \triangle_P (mt)$
where $t = \sqrt[k]{1}$
$= \cos \frac{\triangle_{2\pi}}{k} + i \sin \frac{\triangle_{2\pi}}{k}$
$\therefore \sqrt[k]{1} = t_1, t_2, \dots t_k$ (say)
then, suppose,
$\triangle_P (a + b \cdot \sqrt[k]{n}) = \triangle_P (0)$
Here $\triangle_P (\sqrt[k]{n}) = \triangle_P (m t_r)$ where $r$ is a particular no. in $[1, k]$, $r \in N$
Thus, $\triangle_P (a + b m t_r)$ where $r$ is particular for values of $a$ and $b$.
Now let $E_1 = a + b \cdot \sqrt[k]{n}$
and $E_2 = c + d \cdot \sqrt[k]{n}$
If $\triangle_P (E_1) = \triangle_P$
$\Rightarrow \triangle_P (a + b m t_{r_1}) = \triangle_P$
and if $\triangle_P (E_2) = \triangle_P$
$\Rightarrow \triangle_P (c + d m t_{r_2}) = \triangle_P$
Then if $r_1 = r_2$, we say $E_1$ and $E_2$

[`page23.jpg`, left-hand page]

are multiples in the same phase.
If $r_1 \neq r_2$, we say $E_1$ and $E_2$ are multiples in different phase. Thus if both $E_1$ and $E_2$ contains equal surds, the particular value of surds determines the equality of phase.
Similar in the case of complex nos.
$\sqrt{-1}$ has two value $i$ and $-i$.
if $P = F(m^2+1)$, $m$ and $-m$
So if $\triangle_P (a+mb) = \triangle_P$
and $\triangle_P (c+md) = \triangle_P$
we say $E_1 = a+ib$ and $E_2 = c+id$ are in same phase.
Now $\triangle_P (c+md) = \triangle_P (c - (P-m)d) = \triangle_P$
$\therefore E_1 = a+ib$ and $E_3 = c-id$ are in different phase.

[The theorem that follows and the beginning of its proof are struck out on the page: a stroke through the heading and vertical strokes through the rest, from here to the head of the right-hand page.]
~~Theorem — If $E_1 = a+ib$ and $E_2 = c+id$~~
~~Such that $\triangle_P (E_1) = \triangle_P (E_2) = \triangle_P$~~
~~then $\triangle_{c+id} (a+ib) = \triangle_{c+id}$ iff~~
~~$c^2 + d^2 = F(a^2+b^2)$ and $E_1$ and $E_2$ are in same phase.~~
~~Proof: If $E_1$ and $E_2$ are in same phase.~~
~~$\Rightarrow$ there exists $m$ such that~~
~~$P = F(a+mb)$~~
~~$= F(c+md)$ where $P = F(m^2+1)$~~
~~Now, $\frac{a+ib}{c+id}$~~
~~$= \frac{(a+ib)(c-id)}{c^2+d^2}$~~

---
[`page23.jpg`, right-hand page]

~~$= \frac{ac+bd + i(bc-ad)}{c^2+d^2}$~~
~~If $a, b, c, d \in Z$ then $c+id = F(a+ib)$~~
~~if $|\frac{a+ib}{c+id}|^2 \in Z$~~
~~$\because (\frac{ac+bd}{c^2+d^2})^2$~~
[End of the struck-out passage; its last line is left unfinished.]

Theorem: If $E_1 = a+ib$ and $E_2 = c+id$
and if $E_1$ and $E_2$ are multiples of $P$ in same phase then ["multiples of $P$" is inserted above the line]
$P = F((a-c)^2 + (b-d)^2)$
If $E_1$ and $E_2$ are multiples in diff phase
then $P = F((a-c)^2 + (b+d)^2)$
or $P = F((a+c)^2 + (b-d)^2)$

Proof: $\triangle_P (a+ib) = \triangle_P (c+id) = \triangle_P$
$\Rightarrow \triangle_P ((a-c) + i(b-d)) = \triangle_P$ (if $E_1$ and $E_2$ are in same phase)
$\Rightarrow \triangle_P ((a-c) + i(b+d)) = \triangle_P$ (if Phases are diff)
This is because if $E_1$ and $E_2$ are in diff. phase, $E_1$ and $\overline{E_2}$ are in same phase.
Also $E_1$ and $-\overline{E_2}$ are in same phase.
$\therefore \triangle_P ((a+c) + i(b-d)) = \triangle_P$
Hence the results
$(\because \triangle_P (y) = \triangle_P \Rightarrow \triangle_P (|y|^2) = \triangle_P)$

[`page24.jpg`, left-hand page]

Thus $\triangle_P (E_1) = \triangle_P (E_2)$ doesn't necessarily imply that $\triangle_P (E_1 - E_2) = \triangle_P$ if they contains surds. Only if $E_1$ and $E_2$ are in same phase it is true. $E_1$ and $E_2$ may not be a multiple as such. ["and $E_2$" is inserted above the line]
If $E_1 = a + b \cdot \sqrt[k]{n}$
and $E_2 = c + d \cdot \sqrt[k]{n}$
then $\triangle_P (E_1) = \triangle_P (a + b \cdot \sqrt[k]{n}) = \triangle_P (a + b m t_{r_1})$
and $\triangle_P (E_2) = \triangle_P (c + d m t_{r_2})$
if $\triangle_P (E_1) = \triangle_P (E_2)$
~~then~~ [struck out on the page] $\triangle_P (E_1 - E_2) = \triangle_P$
iff $r_1 = r_2$

> **[Note]** The "only if" half needs a condition. Let the two values of the surd be different. Then $E_1 - E_2$, taken with the value that $E_1$ has, is a multiple of $P$ exactly when $P = F(d)$ (with the value that $E_2$ has: exactly when $P = F(b)$). So "iff" is right whenever $P$ is a factor of neither $b$ nor $d$.

If $r_1 \neq r_2$,
we've $\triangle_P (a - c + m(b t_{r_1} - d t_{r_2}))$
$= \triangle_P$

Thus if $E_1 = a + b \cdot \sqrt[k]{n}$
and $E_2 = c + d \cdot \sqrt[k]{n}$
and $\triangle_P (E_1) = \triangle_P (E_2)$
$\Rightarrow \triangle_P (a + b m t_1) = \triangle_P (c + d m t_2)$
Such that $\triangle_P (t_1^k) = \triangle_P (t_2^k) = \triangle_P (1)$
If $t_1 = t_2$, $E_1$ and $E_2$ are in same phase
$\neq t_2$, " " " " diff. "

If an expression $E$ has an integer equivalent with respect to $P$, then $E$ is called a pseudo integral expression w.r.t $P$ or simply P.I.E w.r.t $P$.

---
[`page24.jpg`, right-hand page]

Theorem 1 :- If $E$ is a rational expression of form $\frac{a}{b}$; $a, b \in Z$ such that $\triangle_P (\frac{a}{b}) \neq \triangle_P (\infty)$ (i.e. $\triangle_P (b) \neq \triangle_P$)
then $E$ is a PIE. w.r.t $P$
Proof: Let $E = \frac{a}{b}$ where $a, b \in Z$ and $\triangle_P (b) = \triangle_P$

> **[Note]** A slip of the pen: $\triangle_P (b) \neq \triangle_P$ is meant, as in the statement above and in "if $P \neq F(b)$" three lines on.

then $\triangle_P (\frac{a}{b}) = \triangle_P (\frac{a+Pn}{b})$
Now, we know there exists $n \in N$ in $[0, b)$ such that
$b = F(a+Pn)$ if $P \neq F(b)$
$\therefore \frac{a+Pn}{b} \in Z$ for some $n \in N$ in $[0, b)$
Thus $\frac{a+Pn}{b}$ is I.E of $E$ and hence $E$ is PIE.
Proved.

Theorem 2 :- If $E$ is a linear combination of $n$ perfect surds and rest are rational then $E$ is PIE iff all the individual surds are PIE.
Let $E = Q + R$
where $R$ is the irrational part and $Q$ is the rational part.
Now $\triangle_P (E) = \triangle_P (Q+R)$


[`page25.jpg`, left-hand page]

$= \triangle_P(\triangle_P(Q) + \triangle_P(R))$
Now $Q$ is PIE as proved in theorem 1. [a triangle before $Q$ is struck out]
So $E$ is PIE iff $R$ is PIE.
Now, let $R = a_1 s_1 + a_2 s_2 + \dots + a_n s_n$
where $s_r$ is a perfect surd and $a_r \in Q$
$\therefore \triangle_P(R) = \triangle_P(\sum_{r=1}^n a_r s_r)$
$= \triangle_P(\sum_{r=1}^n (\triangle_P(a_r) \triangle_P(s_r)))$

Now $a_r$ is a PIE. for all $r \in [1, n]$ [a triangle before $a_r$ is blotted out]
If $s_r$ is a PIE, for all $r \in [1, n]$
we've $\sum a_r s_r$ is a PIE
$\therefore R$ is a PIE.
Otherwise $R$ is not PIE. Hence proved.

> **[Note]** Only the "if" half of Theorem 2 has been shown. The "only if" half is asserted here without an argument, and it fails when the surds are not independent: $\sqrt{8} - 2\sqrt{2} = 0$ is a P.I.E. for every $P$, while $\sqrt{2}$ has no integer equivalent for $P = 3$.

Thus if $E_1$ and $E_2$ be two PIEs, then we've
1) $E_1 \pm E_2$ is a PIE
2) $E_1 E_2$ is a PIE
3) $\frac{E_1}{E_2}$ is a PIE, if $\triangle_P(E_2) \neq \triangle_P$

The reasons are obvious.
To be contd.

---
[`page25.jpg`, right-hand page. "Chapter 3" is written at the top right of the page; the sentence under it here stands at the head of the page, to the left, and a brace joins it to the chapter heading]

# Chapter 3
This is under research and not confirmed yet (13.05.2008)

# An hypothesis on matrix and determinants

In this concept, I've treated matrix as an ordered collection (array of $m$ rows and $n$ columns) of $mn$ elements where elements may be scalars (real nos. or complex nos) or matrices themselves. Thus in my concept, these are all matrices --
$\begin{bmatrix} 1 & 2 & 3 \\ 7 & 9 & 6 \end{bmatrix}$, $\begin{bmatrix} [1 & 2] & \begin{bmatrix} 3 & 4 & 5 \\ 6 & 8 & 1 \end{bmatrix} \\ 5 & 4 \cos \theta \end{bmatrix}$, $\begin{bmatrix} \begin{bmatrix} 1 & 3 \\ 4 & 7 \end{bmatrix} & \begin{bmatrix} 7 & 9 \\ 2 & 1 \end{bmatrix} \\ \begin{bmatrix} 1 & 3 & 5 \\ 4 & 6 & 9 \end{bmatrix} & \begin{bmatrix} 1 \\ 2 \end{bmatrix} \end{bmatrix}$

No. of rows/columns can't be
i) negative   (iii) 0
ii) fractional, but only natural nos.

A matrix if contains only scalars, can also be written in a way such that it contains matrices for eg.
If $A = \begin{bmatrix} 1 & 5 & 6 \\ 4 & 3 & 1 \end{bmatrix}$, $A$ can be written as
$B = \begin{bmatrix} \begin{bmatrix} 1 & 5 \end{bmatrix} & 6 \\ \begin{bmatrix} 4 & 3 \end{bmatrix} & 1 \end{bmatrix}$
Both $B$ and $A$ are same though no. of elements in $A$ and $B$ are diff.
Also $B$ is a square matrix but $A$ is not.

---
[`page26.jpg`, left-hand page]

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

~~We see that $AB$ (by scalar mult.)~~ [struck out on the page]
This theorem is verified for order 2 and 3

---
[`page26.jpg`, right-hand page]

# Proof of Theorem 1 for all $n$

Property 1
If $C$ is the previous matrix and $D$ is another matrix of order $n^2$ formed by multiplying each element of $A$ with $B$ then $|C| = |D| = (|AB|)^n$

Proof: If any two rows or columns are interchanged, the determinant reverses in sign. Now we can see that in $C$, $a_i$ comes as a coefficient after a constant interval ($n$) in both rows and column. So to bring them together we've to perform equal no. of operations (interchanging rows/columns) in both rows and columns. ~~Thus total no. of~~ [struck out on the page] Also with those operations, $b_i$ becomes ($n$) interval apart and finally we get the matrix $D$. If the ~~total~~ [struck out on the page] no. of operations in rows and columns each is $q$, then total no. of operations to get $D$ from $C$ is $2q$.
$\therefore |D| = (-1)^{2q} |C|$
$= |C|$

Note :-
If we take $a_i, b_i$ as one unit then the ~~order~~ [struck out on the page] degree of $|C| = 2n^2$. Since each element is of ~~order 2~~ [struck out on the page] degree 2 and $C$ is of order $n^2$.
Also ~~$AB$ is order 2 and~~ [struck out on the page] $|A|^n |B|^n$ is of ~~order~~ [struck out on the page] degree $= 2n^2$
Thus degree satisfies for the theorem.
~~Property 2~~ [struck out on the page]
P.T.O

[`page27.jpg`, left-hand page]

[At the head of this page a working is struck out; it is not transcribed.]
If we ~~put~~ [struck out on the page] divide $C$ in $n^2$ equal parts and each part is treated as a $n \times n$ square matrix we get
$C = [ b_{ij} A ]_{n \times n}$

$\therefore |C| = | b_{ij} A |_{n \times n}$
$= |A^n |B||$ ($\because A^n |B|$ is matrix we got to take $| \cdot |$)
$= |A|^n |B|^n$

So, ~~if we~~ [struck out on the page] whether we treat $C$ as a matrix of matrices or as a matrix of nos., $|C|$ remains same in this case.

We can easily see that ~~while~~ [struck out on the page] doing $n$ row/column operations on $n$ consecutive rows/columns ~~which~~ [struck out on the page] containing a full set of $A$ elements is same as doing a single row/column operation on a row/column of matrices ($b_{ij} A$)

---
[`page27.jpg`, right-hand page]

* For $R_i$ the oper. will be $R_i \to R_i - \frac{B_{i1}}{B_{11}} R_1$ [written at the head of the page: the footnote to the star below]

Thus $|C| = \begin{vmatrix} b_1 A & b_2 A & \dots & b_n A \\ b_{n+1} A & \dots & \dots & \dots \\ \dots & \dots & \dots & \dots \\ b_{n^2-n+1} A & \dots & \dots & b_{n^2} A \end{vmatrix}$ [$C_1, C_2, \dots C_n$ are written above the determinant as the names of its columns, and $R_1, R_2, \dots R_n$ beside it as the names of its rows]

Keeping $R_1$ constant we can induce all $C_1$ elements except $C_{11}$ to zero by suitable row operations*. When we've got $(n-1)$ zeroes we can have all $R_1$ elements except $B_{11}$ to be zero by suitable column operation.
For $j^{th}$ col., oper. would be
$C_j \to C_j - \frac{B_{1i}}{B_{11}} C_1$

> **[Note]** A slip of the pen: $\frac{B_{1j}}{B_{11}}$ is meant ($i$ for $j$).

Similarly keeping $R_2$ and $C_2$ constant now we get $(n-1)$ zeros in $R_2$ and $C_2$ and so on. ["and $C_2$" is inserted with a caret in both places]
Thus finally, we get a determinant with only the diag. elements present along with a ~~new~~ [struck out on the page] coefficient which we shouldn't worry about at present. Thus

$|C| = k \begin{vmatrix} A & O & O & \dots & O \\ O & A & O & \dots & O \\ O & O & A & \dots & O \\ \dots & \dots & \dots & \dots & \dots \\ O & O & O & \dots & O & A \end{vmatrix}$

[`page28.jpg`, left-hand page]

If at present $A$ is replaced by the original matrix and $O$ by a null matrix of order $n$ then from $R_1$ to $R_n$ we can take $|A|$ common leaving behind $1$ in the diagonal. Similarly $|A|$ can be taken common from other set of rows.
Thus
$|C| = k |A|^n \begin{vmatrix} 1 & 0 & 0 & \dots & 0 \\ 0 & 1 & 0 & \dots & 0 \\ \dots & \dots & \dots & \dots & \dots \\ 0 & 0 & 0 & \dots & 0 & 1 \end{vmatrix}$
$= k |A|^n$
Thus $|A|^n$ is a factor of $|C|$.

Now, $|C| = |D|$ where $D$ is $(a_{ij} B)_{n \times n}$
We can similarly prove that $|B|^n$ is a factor of $|D|$, i.e $F(|C|)$

~~But~~ [struck out on the page] Since $|A|^n$ and $|B|^n$ are independent of each other we get
$|C| = k |A|^n |B|^n$
But ~~order of~~ [struck out on the page] degree of $|C| = 2n^2$
and that of $|A|^n |B|^n = 2n^2$
$\therefore k = 1$.

> **[Note]** Equal degrees show that $k$ is a number, not that the number is 1 (taking $A$ and $B$ to be unit matrices would settle it). The sentence "Since $|A|^n$ and $|B|^n$ are independent of each other we get" needs an argument too. The theorem is true.

$\therefore |C| = |A|^n |B|^n$
Hence proved.

---
[`page28.jpg`, right-hand page]

Theorem 2 :- If $A$ and $B$ are square matrices of orders $m$ and $n$ respectively and $C$ is a matrix of order $mn$ obtained by multiplying each element of $A$ with $B$ then
$|C| = |A|^n |B|^m$

Proof is exactly similar as in case of Theorem 1. First we prove that $|C| = |D|$ where $D$ is the other way round matrix and then we prove that $|C| = M(|A|^n) = M(|B|^m)$
$= M(|A|^n |B|^m)$
$= |A|^n |B|^m$ ($\because$ degrees are same no other factor possible)
Hence proved.

If we think $C$ as a $n \times n$ matrix each element of which is a $m \times m$ matrix of form $B_{ij} A$,
then $|C| = |A^n |B||$
$= |A|^n |B|^m$
Thus in this case, $|C|$ is same whether we think of it as a matrix of matrices or a matrix of nos.

---
[`page29.jpg`, left-hand page]

Thus determinant of a matrix $A$ of matrices is obtainable only in the following conditions ["$A$" is inserted above "matrix"]
i) If all the element matrices are of the same order and square.
ii) If all element matrices can be expressed as a scalar multiple of a particular matrix $B$. Then if the coefficients of $B$ in each element matrix constitute the matrix $C$ then
$|A| = |B|^m |C|^n$
where $B$ is of order $n$ and order of $A$ and $C = m$.

> **[Note]** The two conditions are sufficient, not necessary as "only" says: the usual rule also gives the right determinant when the element matrices commute with one another, for example $\begin{bmatrix} 1 & N \\ N & 1 \end{bmatrix}$ with $N = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$ and 1 the unit matrix. For element matrices that do not commute the usual rule fails.

The determinant can be found by usual rule as we've proved it doesn't matter.
Since $B$ is multiplied with each element of $C$ to get $A$, we can logically relate this to the fact that a scalar can be multiplied to each element of a matrix.
Thus $A = BC$ (logically relating scalar product (not matrix product))

We must remember that matrix product is not same as scalar product. ~~While~~ [struck out on the page]
Differences :-
1) While matrix multiplication (MM) may or may not be conformable, scalar multiplication (SM) is always

---
[`page29.jpg`, right-hand page]

valid for any two matrices of any order.
2) MM yields a matrix of scalars.
SM yields a matrix of matrices.

Equalities :-
1) Both MM and SM are not commutative
2) Both SM of $A$ and $B$ denoted by $A \times B$ and MM denoted by $AB$ observe the following property — ["Both" is inserted above the line]
$|A \times B| = |B \times A|$ (if $A$ and $B$ are sq. matrices)
$|AB| = |BA| = |A||B|$ (if $A$ and $B$ are sq. mat of order $n$)

Theorem 3 :-
If $C = A+B$ where $A, B, C$ are sq. matrices of order $n$, then say
$C = \begin{bmatrix} c_1 & c_2 & \dots & c_n \\ c_{n+1} & \dots & \dots & \dots \\ \dots & \dots & \dots & c_{n^2} \end{bmatrix}$, $A = \begin{bmatrix} a_1 & a_2 & \dots & a_n \\ a_{n+1} & \dots & \dots & \dots \\ \dots & \dots & \dots & a_{n^2} \end{bmatrix}$
and,
$B = \begin{bmatrix} b_1 & b_2 & \dots & b_n \\ b_{n+1} & \dots & \dots & \dots \\ \dots & \dots & \dots & b_{n^2} \end{bmatrix}$

---
[`page30.jpg`, left-hand page]

then
$|C| - |A|$
$= \begin{vmatrix} b_1 & b_2 & b_3 & \dots & b_n \\ c_{n+1} & c_{n+2} & \dots & \dots & \dots \\ c_{2n+1} & \dots & \dots & \dots & \dots \\ \dots & \dots & \dots & \dots & \dots \\ \dots & \dots & \dots & \dots & c_{n^2} \end{vmatrix} +$
$\begin{vmatrix} a_1 & a_2 & a_3 & \dots & a_n \\ b_{n+1} & b_{n+2} & b_{n+3} & \dots & \dots \\ c_{2n+1} & c_{2n+2} & c_{2n+3} & \dots & \dots \\ \dots & \dots & \dots & \dots & \dots \\ \dots & \dots & \dots & \dots & c_{n^2} \end{vmatrix} +$
$\begin{vmatrix} a_1 & a_2 & a_3 & \dots & a_n \\ a_{n+1} & a_{n+2} & \dots & \dots & \dots \\ b_{2n+1} & b_{2n+2} & \dots & \dots & \dots \\ c_{3n+1} & \dots & \dots & \dots & \dots \\ \dots & \dots & \dots & \dots & \dots \\ \dots & \dots & \dots & \dots & c_{n^2} \end{vmatrix} + \dots\dots$
$\begin{vmatrix} a_1 & a_2 & \dots & \dots & a_n \\ a_{n+1} & \dots & \dots & \dots & \dots \\ a_{n+2} & \dots & \dots & \dots & \dots \\ \dots & \dots & \dots & \dots & a_{n^2-n} \\ b_{n^2-n+1} & \dots & \dots & \dots & b_{n^2} \end{vmatrix}$ ...... (i)

> **[Note]** A slip of the pen: the third row of this last determinant should begin $a_{2n+1}$.

[In the left margin, running down beside the determinants:] Proof not required. Verification for $n=2$ and $3$ is given. For all orders the method remains Same.

---
[`page30.jpg`, right-hand page]

For $n=2$, we've
$|C| = \begin{vmatrix} c_1 & c_2 \\ c_3 & c_4 \end{vmatrix}$
$= \begin{vmatrix} a_1+b_1 & a_2+b_2 \\ a_3+b_3 & a_4+b_4 \end{vmatrix}$
$= \begin{vmatrix} a_1 & a_2 \\ a_3+b_3 & a_4+b_4 \end{vmatrix} + \begin{vmatrix} b_1 & b_2 \\ a_3+b_3 & a_4+b_4 \end{vmatrix}$
$= \begin{vmatrix} a_1 & a_2 \\ a_3 & a_4 \end{vmatrix} + \begin{vmatrix} a_1 & a_2 \\ b_3 & b_4 \end{vmatrix} + \begin{vmatrix} b_1 & b_2 \\ a_3+b_3 & a_4+b_4 \end{vmatrix}$
or $|C| - |A| = \begin{vmatrix} b_1 & b_2 \\ c_3 & c_4 \end{vmatrix} + \begin{vmatrix} a_1 & a_2 \\ b_3 & b_4 \end{vmatrix}$
Hence for $n=2$, (i) is true.

For $n=3$, $|C| = \begin{vmatrix} c_1 & c_2 & c_3 \\ c_4 & c_5 & c_6 \\ c_7 & c_8 & c_9 \end{vmatrix} = \begin{vmatrix} a_1+b_1 & a_2+b_2 & a_3+b_3 \\ a_4+b_4 & a_5+b_5 & a_6+b_6 \\ a_7+b_7 & a_8+b_8 & a_9+b_9 \end{vmatrix}$
$= \begin{vmatrix} a_1 & a_2 & a_3 \\ a_4+b_4 & a_5+b_5 & a_6+b_6 \\ a_7+b_7 & a_8+b_8 & a_9+b_9 \end{vmatrix} + \begin{vmatrix} b_1 & b_2 & b_3 \\ c_4 & c_5 & c_6 \\ c_7 & c_8 & c_9 \end{vmatrix}$
$= \begin{vmatrix} a_1 & a_2 & a_3 \\ a_4 & a_5 & a_6 \\ a_7+b_7 & a_8+b_8 & a_9+b_9 \end{vmatrix} + \begin{vmatrix} a_1 & a_2 & a_3 \\ b_4 & b_5 & b_6 \\ c_7 & c_8 & c_9 \end{vmatrix} + \begin{vmatrix} b_1 & b_2 & b_3 \\ c_4 & c_5 & c_6 \\ c_7 & c_8 & c_9 \end{vmatrix}$
$= |A| + \begin{vmatrix} a_1 & a_2 & a_3 \\ a_4 & a_5 & a_6 \\ b_7 & b_8 & b_9 \end{vmatrix} + \begin{vmatrix} a_1 & a_2 & a_3 \\ b_4 & b_5 & b_6 \\ c_7 & c_8 & c_9 \end{vmatrix} + \begin{vmatrix} b_1 & b_2 & b_3 \\ c_4 & c_5 & c_6 \\ c_7 & c_8 & c_9 \end{vmatrix}$

---
[`page31.jpg`, left-hand page]

Thus (i) is true for $n=3$.
Similarly it can be shown that (i) is true for all $n \in N$.

Theorem 4: If $A$ is a $(m \times n)$ matrix $AA^T$ is conformable So does $A^T A$ and both $AA^T$ and $A^T A$ are square matrices of order $m$ and $n$ respectively. (Proof is obvious) [after the heading a first beginning is scribbled out; of it only $([A]_{ij})_{m \times n}$ can be read]
Thus determinant of $AA^T$ and $A^T A$ is obtainable. We know $|AB| = |A||B|$ when both $A$ and $B$ are square matrices of same order. The eq$^n$ $|A A^T| = |A| |A^T|$ also holds under certain conditions even if $A$ is not a square matrix.
To be contd.

---
[`page31.jpg`, right-hand page. "Chapter-4" is written at the top; to its right, the footnote "* blank space as [ ]"; under it "Puzzles", underlined]

# Chapter 4: Puzzles
* blank space as $[ ]$ [the footnote to the star at $[x]$* below]
# 1: Fifteen's Puzzle
It is a $4 \times 4$ grid with squares ~~nos.~~ [struck out on the page] 1 to 15 placed on it along with an empty place. ["squares" is inserted above the line]
| | A | B | C | D |
|---|---|---|---|---|
| 1 | 1 | 2 | 3 | 4 |
| 2 | 5 | 6 | 7 | 8 |
| 3 | 9 | 10 | 11 | 12 |
| 4 | 13 | 15 | 14 | |
Fig 1.

As a startup, the position of no. 15 and no. 14 is interchanged. The solver is asked to make it straight. As is obvious, the sqs. can be slided into the vacant position to start.
In this chapter we'll denote sq. no. $x$ as $[x]$* and the positions by $A_1, A_2, B_3$ etc. (see Fig 1)
This puzzle has 4 rows $(R_1, R_2, R_3, R_4)$ and 4 columns $(C_A, C_B, C_C, C_D)$ or simply $(A, B, C, D)$.

Rectangle of importance (subgrid)
Suppose we're considering only a definite portion of the grid ~~form~~ [struck out on the page] which is in the form of a sub-grid. Say for eg. The subgrid may be the rectangle consisting $B_2, B_3, C_3, D_3, D_2, C_2$ ~~as squares~~ [struck out on the page]. Since this subgrid has 3 columns and 2 rows its order is $2 \times 3$.

---
[`page32.jpg`, left-hand page]

Moreover to denote a subgrid it is enough to write the position of any two non-adjacent corners. For eg. in the above eg., the subgrid can be denoted as $S(B_2, D_3)$ or $S(D_2, B_3)$.
A subgrid may also consist of only one row or one column. In that case only the endpoints of the subgrid may be mentioned. For eg. $S(B_2, B_4)$ represents a vertical subgrid consisting of $B_2, B_3, B_4$.

Subgrid of ~~motion~~ [struck out on the page] progression -
To each $[x]$ of the grid there's a unique rectangle (subgrid) on each move which is called the rect. of prog. $S_x$ for that ~~move~~ [struck out on the page; the reading of the struck word is doubtful] $[x]$ in that move. In that rectangle, $[x]$ can move either clockwise or anticlockwise.
$S_x$ is defined as the ~~smallest~~ [struck out on the page] subgrid consisting of $[x]$ at one corner and $[ ]$ at the opposite corner. The other elements of $S_x$ are of no importance. For eg. $S_1$ may look like
| | B | C | D |
|---|---|---|---|
| 2 | 4 | 15 | 1 |
| 3 | | 3 | 2 |

The elements in $B_2, C_2, C_3$ and $D_2$ are

---
[`page32.jpg`, right-hand page]

* Distance bet. two points $P$ and $Q$ is defined as the no. of places moved by $[x]$ to reach $Q$ from $P$. [written at the head of the page: the footnote to the star at the heading below]

of no importance. But since $D_2$ is $[1]$, so $B_3$ (opposite corner) must be $[ ]$ if $S(D_2, B_3)$ is a subgrid of progression for $[1]$.

> **[Note]** In the list of the four elements of no importance (the last line of the page before) $D_2$ is a slip for $D_3$: $D_2$ holds $[1]$, as this sentence says.

$S_x$ ~~this~~ [struck out on the page] is the smallest subgrid in which $[x]$ can move without disturbing the position of ~~other~~ [struck out on the page] elements outside the subgrid.

Distance between two positions*
let $(i, j)$ be a position in the grid. This implies the position of $i^{th}$ row and $j^{th}$ column. (Remember $A$ is $1^{st}$, $B$ is $2^{nd}$ col. and so on).
Then the shortest distance between $(i_1, j_1)$ and $(i_2, j_2)$ indicates the shortest route by which $[x]$ located at $(i_1, j_1)$ can reach $(i_2, j_2)$ provided it is free to do so. Let this distance be denoted by $k_m$. Let us find the expression for $k_m$.
Now from $(i_1, j_1)$ to reach the $(i_2, j_1)$, $[x]$ has to move $|i_1 - i_2|$ places. Then from $(i_2, j_1)$ to reach $(i_2, j_2)$ it has to move $|j_1 - j_2|$ places. Hence total no. of places to move from $(i_1, j_1)$ to $(i_2, j_2)$
$= k_m = |i_1 - i_2| + |j_1 - j_2|$
This is the shortest distance.

[`page33.jpg`, left-hand page]

But it may not be possible to reach $Q(i_2, j_2)$ from $P(i_1, j_1)$ in the shortest route. It may take $[x]$ to move through a larger route to reach $Q$ from $P$.
Here's a very useful theorem regarding this :-
Theorem 1 :- If $k$ is the distance of any route from $P$ to $Q$ and $k_m$ is the distance of shortest route from $P$ to $Q$, then $k - k_m$ is an even no.

Proof: Suppose $[x]$ is at $P$. Now it wants to come back at $P$. It cannot do so in only one move. Because in the first move, it can advance in any direction and in the $2^{nd}$ move it will come back at $P$ from the new position. Thus to reach back $P$ in whatsoever way we want, a step for advance must be complimented by another step ($2^{nd}$) in the reverse direction. Thus total no. of steps to comeback at $P$ from $P$ must be a multiple of 2, i.e an even no. It is the same when we reach $Q$ from $P$. Suppose we've reached $Q$ in the shortest route possible taking $k_m$ steps. Now remove the $k_m^{th}$ step. Then $[x]$ is one step behind $Q$. ~~From here~~ [struck out on the page] let this position be $R$. Then from we can

---
[`page33.jpg`, right-hand page]

again reach $R$ in an even no. of steps, say $2m$. Now if we add the $k_m^{th}$ step between any of the extra $2m$ steps we'll reach $Q$ instead of $R$ such that no. of steps is $k_m + 2m$. Similarly if we at first remove $k_m^{th}, (k_m-1)^{th} \dots (k_m-n)^{th}$ steps and add them in the extra $2m$ steps we'll again reach $Q$ in $k_m + 2m$ steps. If we consider $k$ is the total no. of steps, we've $k = k_m + 2m$
or $k - k_m = 2m$ = an even no.
Hence Proved.

> **[Note]** The proof shows that a route which comes back to its starting point has an even number of steps, and that the shortest route with a closed route of $2m$ steps put into it has $k_m + 2m$ steps. It does not show that every route from $P$ to $Q$ is got in that way. The theorem is true: each step changes $i + j$ by one, so every route from $P$ to $Q$ has the parity of the shortest.

Symbols that'll be used for different steps
| Symbol | Step |
| :--- | :--- |
| i) $\uparrow$ | up one position |
| ii) $\downarrow$ | down one position |
| iii) $\rightarrow$ | right one position ~~(clockwise)~~ [hatched out on the page] |
| iv) $\leftarrow$ | left one position ~~(anticlockwise)~~ [hatched out on the page] |

1) Clockwise and anticlockwise movement
(i) If $\rightarrow$ is followed by $\downarrow$ and preceeded by $\uparrow$, the movement is clockwise.
(ii) If $\leftarrow$ is followed by $\uparrow$ and preceeded by $\downarrow$, the movement is clockwise.
(iii) $\downarrow \rightarrow \uparrow$ is anticlockwise
(The symbols in order denote the route)

(iv) $\uparrow \leftarrow \downarrow$ is anticlockwise.

[`page34.jpg`, left-hand page]

Now let's suppose that $[x]$ is at $P(i_1, j_1)$ and we've to move it to $Q(i_2, j_2)$
We can only do it when we've the blank space to move to. let the blank space be at $R(i_3, j_3)$. Then the smallest subgrid containing $P, Q$ and $R$ is ~~called~~ [struck out on the page] the one in which we can make movements without disturbing elements outside the subgrid.
For eg. (i) let $P(1, 3)$, $Q(2, 2)$ and $R(3, 1)$. Then the subgrid $S$ will look like
| | 1 | 2 | 3 |
|---|---|---|---|
| 1 | 8 | 2 | 5 |
| 2 | 1 | | 3 |
| 3 | 13 | 7 | 14 |

> **[Note]** In this figure the empty square is at $(2, 2)$, which is $Q$'s place; $R(3, 1)$, named as the place of the blank, holds 13. In figure (ii) the empty square is at $R(1, 3)$, as the text says.

ii) if $P(1, 2)$, $Q(2, 3)$, $R(1, 3)$ then
$S =$
| | 2 | 3 |
|---|---|---|
| 1 | 5 | |
| 2 | 2 | 13 |

We can easily see that in such subgrids (We'll denote it by $S(P, Q, R)$ where $R$ is the blank space position) atleast one of $P, Q$ or $R$ has to occupy a corner position. It is because there are 2 extreme rows and 2 extreme columns. If there is none of $P, Q$ and $R$ in any of the extreme row/column, it can be removed as $S$ is smallest. Thus $P, Q$ and $R$ together occupy all 4 extreme rows & columns. But since they are three in no. atleast one of them is present in both extreme row & column i.e. at a corner position.

> **[Note]** A small gap: a square that lies in two of the four extreme lines may lie in the two extreme rows (when the subgrid has one row only), which is not yet a row and a column. A corner is occupied in that case too.

To be contd. [written at the head of the page. The same words, in a bracket after "But since they", are struck out, and the sentence is finished in the bottom margin]

---
[`page34.jpg`, right-hand page. "Chapter − 5" is written at the top of the page]

# Chapter 5
# Fermat's last Theorem (My proceedings)

Let $a, b, c$ be three natural nos. (integers) and $P$ be a prime no. $> 2$ satisfying $a^P + b^P = c^P$. We've to prove such triplets of $a, b, c$ do not exist. ["(integers)" is written above the line, with a caret after "natural nos."]
Here $a^P + b^P = c^P$
$\Rightarrow \triangle_P(a^P + b^P) = \triangle_P(c^P)$
$\Rightarrow \triangle_P(a+b) = \triangle_P(c)$ ... (0) ($\because \triangle_P(a^P) = \triangle_P(a)$)
or, $P = F(a+b-c)$
or, $a+b = c+Pq$ --- (1), $q \in Z$

Also, $a^P + b^P = (a+b)(a^{P-1} - a^{P-2}b + \dots + b^{P-1})$
We know if $(a^{P-1} - a^{P-2}b + \dots + b^{P-1})$ is divided by $a+b$, remainder $= P b^{P-1} = P a^{P-1}$

$\therefore c^P = (a+b) (k(a+b) + P b^{P-1})$ --- (2), $k \in Z$

Now $(a+b), \rightarrow b^{P-1} \in P$, since if it had a common factor, that means both $a$ and $b$ have a common factor in themselves and so does $c$ and we'll get a new set of triplets upon division by that factor. Thus, we must assume that $a, b$ and $c$ are relatively prime.
Thus $d = k(a+b) + P(b^{P-1})$ is coprime to $(a+b)$ if not $P = F(a+b)$ [the sign after $d$ is a short stroke, read here as "="]

[`page35.jpg`, left-hand page]

Thus for $\triangle_P(a+b) = \triangle_P$
or, $\triangle_P(c) = \triangle_P$ ($\because \triangle_P(a+b) = \triangle_P(c)$)
or, $P = F(c)$ ... (3)

Again, $c^P - a^P = b^P$
or, $(c-a) (k_1(c-a) + P a^{P-1}) = b^P$ ... (4)
Also $\triangle_P(c-a) = \triangle_P(b)$
if again $\triangle_P(c-a) = \triangle_P$
$\Rightarrow \triangle_P(b) = \triangle_P$
or both $c$ and $b$ and hence $a$ has common factor as $P$ which contradicts our assumption. Also $c^P - a^P = b^P$ takes the original form if $a$ is replaced by $-d$.

> **[Note]** A slip of the pen for $-a$: $c^P - a^P = b^P$ is $c^P + (-a)^P = b^P$.

Thus $P = F(a+b)$ results in contradiction.

> **[Note]** This does not follow. The contradiction reached needs both $P = F(a+b)$ and $P = F(c-a)$; the symmetry $(a, b, c) \to (c, -a, b)$ turns one of these conditions into the other and does not make both hold. $P = F(a+b)$ alone (which is $P = F(c)$) is not excluded by anything on the page: with $a = 1$, $b = 2$, $c = 3$, $P = 3$ every divisibility and coprimality used here holds. What is shown is that $P = F(a+b)$ and $P = F(c-a)$ cannot both hold. The case set aside is the second case of Fermat's Last Theorem for $c$.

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
[`page35.jpg`, right-hand page]

But $P = F(a+b-c)$
$= F(m^P - m \cdot \frac{c}{m})$
$= F(m(m^{P-1} - \frac{c}{m}))$
$= F(\frac{c}{m} - 1)$ ($\because P \neq F(m) \text{ and } P=F(m^{P-1}-1)$)
$= F(c-m)$
To be contd.

By applying Biot Savart's law, prove that magnetic field due to a current carrying straight conductor of finite length is given by
$B = \frac{\mu_0}{4\pi} \cdot \frac{I}{a} (\sin \phi_1 + \sin \phi_2)$
where $\phi_1$ and $\phi_2$ are the angles which the lines joining the observation point with the two ends of the conductor make with the normal to the conductor from the observation point.

[Figure: the conductor $AB$ drawn upright, $A$ at the top and $B$ at the bottom; $O$ on it, with a right-angle mark; $P$ to the right of $O$, with $a$ written along $OP$; $\phi_1$ the angle at $P$ between $PO$ and $PA$, $\phi_2$ the angle between $PO$ and $PB$.]

[`page36.jpg`, left-hand page]

Proof :— Acc. to Biot Savart's law, ["Proof :—" stands at the head of the page]
$dB = \frac{k I dl \sin \theta}{r^2}$ --- (1)
where $I$ is the current flowing through conductor,
$k = \frac{\mu_0}{4\pi}$
$dl$ is an elementary portion in the conductor,
$\theta$ is the angle made by the line joining $P$ and $dl$ with AB.
and $r$ is the length of PC
where $C$ is the midpoint of $dl$.

[Figure: the conductor $AB$ upright, $A$ at the top and $B$ at the bottom; on it, from the top, $R$, $C$, a point $S$ and $O$, with $dl$ written beside $C$; lines from $A$, $R$, $C$, $O$ and $B$ to $P$ at the right; $\theta$ the angle at $C$ between the conductor and $CP$; $d\theta$ the angle at $P$ between $PR$ and $PC$; $\theta - \frac{\pi}{2}$ the angle at $P$ between $PC$ and $PO$; $r$ along $CP$ and $a$ along $OP$.]

$\angle OPC = \theta - \frac{\pi}{2}$
($\because \angle OPC + \frac{\pi}{2} + (\pi - \theta) = \pi$)

---
[`page36.jpg`, right-hand page]

Consider the elementary ~~portion~~ [struck out on the page] $\triangle^{le}\,PCR$. [the triangle $PCR$]
[Figure: the triangle $C$, $R$, $P$, with $M$ beyond $R$ on $PR$ produced and a right-angle mark at $M$; $du$ beside $CM$ and $dl$ beside $CR$; $\theta$ the angle at $C$, $d\theta$ the angle at $P$; $r$ along $CP$.]
Let $RC = dl$
and $CM = du$ where $CM \perp PR$ (produced)
$\therefore \frac{du}{r} = \sin d\theta \approx d\theta$ ... (2)

Also $\angle CRM = \theta + d\theta$
$\therefore \frac{du}{dl} = \sin(\theta + d\theta) = \sin \theta + \cos \theta d\theta$ ... (3)
or $du = dl \sin \theta + \cos \theta d\theta dl$
$d\theta dl$ can be neglected.
$\therefore du = dl \sin \theta$ ... (4)
or $r d\theta = dl \sin \theta$ ... (5)

$\therefore dB = \frac{k I r d\theta}{r^2} = \frac{k I d\theta}{r}$ from (1)

Also $\frac{a}{r} = \cos(\theta - \frac{\pi}{2}) = \sin \theta$
$\therefore dB = \frac{k I}{a} \sin \theta d\theta$

Now total magnetic field due to AB can be found by integrating $dB$ and $d\theta$ in proper limits.

[`page37.jpg`, left-hand page]

$\theta$ at $B$ is $\frac{\pi}{2} - \phi_2$ and at $A$ is $\frac{\pi}{2} + \phi_1$
$\therefore B = \int dB = \int_{\frac{\pi}{2}-\phi_2}^{\frac{\pi}{2}+\phi_1} \frac{kI}{a} \sin \theta d\theta$
$= \frac{kI}{a} [-\cos \theta]_{\frac{\pi}{2}-\phi_2}^{\frac{\pi}{2}+\phi_1}$
$= \frac{kI}{a} (\sin \phi_1 + \sin \phi_2)$

[The three lines that follow are crossed out on the page with slanting strokes.]
~~Similarly magnetic field due to OB can be obtained as $\frac{kI}{a} \sin \phi_2$~~
~~$\therefore$ Total magnetic field due to AB is $\frac{kI}{a} (\sin \phi_1 + \sin \phi_2)$~~
~~$= \frac{\mu_0}{4\pi} \frac{I}{a} (\sin \phi_1 + \sin \phi_2)$~~
Hence proved.

If $AB$ is infinitely long, $\phi_1 = \phi_2 = \frac{\pi}{2}$
$\therefore B = \frac{\mu_0}{4\pi} \cdot \frac{I \cdot 2 (\sin \frac{\pi}{2})}{a}$
$= \frac{\mu_0}{4\pi} \cdot \frac{2I}{a}$

---
[`page37.jpg`, right-hand page]

# Chapter 4 Contd.
Let $S(P, Q, R)$ be a such a subgrid.
Let $P(i_1, j_1), Q(i_2, j_2), R(i_3, j_3)$. Then if $S$ is an $(m \times n)$ subgrid, then $m$ and $n$ are given by,
$m = \max (|i_1 - i_2|, |i_1 - i_3|, |i_2 - i_3|)$
$n = \max (|j_1 - j_2|, |j_2 - j_3|, |j_1 - j_3|)$

Obviously the no. of rows/columns must be equal to the biggest difference.

> **[Note]** Off by one: rows $i_{min}$ to $i_{max}$ are $i_{max} - i_{min} + 1$ rows, so $m$ and $n$ are the biggest differences plus one. The notebook's own example ($P(1, 3)$, $Q(2, 2)$, $R(3, 1)$, three photographs back) is drawn $3 \times 3$, and the biggest difference there is 2.

To be contd.

# Chapter 1 Contd.
Let $q$ be any no. Let $P_1$ and $P_2$ be two prime nos. such that $P_1 + P_2 = 2q$ (Acc. to Goldbach's conjecture, such pair exists for every no. $q$) Then, lets find $\frac{r_1}{r_2}$ where
$r_1 = q^{\frac{P_1-1}{2}} R_{P_1}$
$r_2 = q^{\frac{P_2-1}{2}} R_{P_2}$

~~Now since $P_2 = 2q - P_1$, $\therefore {}^{P_1}R_q =$~~ [struck out on the page]
Case I: If $q$ is odd,
Since $P_2 = 2q - P_1 \Rightarrow {}^{P_2}R_q = q - {}^{P_1}R_q$
If $q^{\frac{P_1-1}{2}} R_{P_1} = r_1 = (-1)^{\frac{(q-1)(2P_1+q-1)}{8} + S_1}$
and $r_2 = (-1)^{\frac{(q-1)(2P_2+q-1)}{8} + S_2}$

Then $<S_2> = <\frac{q-1}{2} + S_1>$

[`page38.jpg`, left-hand page]

$\therefore \frac{r_2}{r_1} = (-1)^{\frac{(q-1)(P_2-P_1)}{4} + \frac{q-1}{2}}$ ($\because <S_2 - S_1> = <\frac{q-1}{2}>$)
$= (-1)^{\frac{(q-1)(P_2-P_1+2)}{4}}$
Now, $P_2 = 2q - P_1$.
$\therefore \frac{r_2}{r_1} = (-1)^{\frac{(q-1)(q-P_1+1)}{2}}$
Since $q$ is odd, $q - P_1 + 1$ is odd as $P_1$ is odd prime no.
$\therefore \frac{r_2}{r_1} = (-1)^{\frac{q-1}{2}}$ ... (i)
Case II: If $q$ is even
Let $q = 2^n m$ where $m$ is odd
Since $P_2 = 2^{n+1} m - P_1$
$\Rightarrow {}^{P_2}R_m = m - {}^{P_1}R_m$.
$\therefore S_2 = \frac{m-1}{2} + S_1$
~~$\therefore$ Similar as above~~ [struck out on the page]
Now $r_1 = 2^{\frac{n(P_1-1)}{2}} R_{P_1} \cdot m^{\frac{P_1-1}{2}} R_{P_1}$
$= (-1)^{\frac{n(P_1^2-1)}{8}} \cdot m^{\frac{P_1-1}{2}} R_{P_1}$
Also, $r_2 = (-1)^{\frac{n(P_2^2-1)}{8}} \cdot m^{\frac{P_2-1}{2}} R_{P_2}$
Now as above, $\frac{m^{\frac{P_1-1}{2}} R_{P_1}}{m^{\frac{P_2-1}{2}} R_{P_2}} = (-1)^{\frac{m-1}{2}(q-P_1+1)}$
$\because q$ is even, $q - P_1 + 1$ is even. Also $\frac{m-1}{2}$ is natural no. $\therefore$, R.H.S $= 1$

---
[`page38.jpg`, right-hand page]

$\therefore \frac{r_2}{r_1} = (-1)^{\frac{n(P_1^2 - P_2^2)}{8}}$
$= (-1)^{\frac{n(P_1+P_2)(P_1-P_2)}{8}}$
$= (-1)^{\frac{n \cdot 2^{n+1} m (2^{n+1}m - 2P_2)}{8}}$ ($\because P_1 = 2q - P_2$)
$= (-1)^{n \cdot 2^{n-1} \cdot m (2^n m - P_2)}$

Now $m$ is odd and $2^n m - P_2$ is odd.
$\therefore \frac{r_2}{r_1} = (-1)^{n \cdot 2^{n-1}} = (-1)^{\frac{n \cdot q}{2m}} = (-1)^{\frac{nq}{2}}$
If $n=1$, $\frac{r_2}{r_1} = -1$, If $n > 1$, $\frac{r_2}{r_1} = 1$
Thus $\frac{r_2}{r_1} = (-1)^{\frac{q}{2}}$ ... (ii)

Generalization -
1) If $q$ is any no. such that $P_1 - P_2 = mq$ then to find $\frac{r_2}{r_1}$ [a 2 before $mq$ is struck out]

Case I :- If $q$ is odd, $m$ is even
We've $\frac{r_2}{r_1} = (-1)^{\frac{(q-1)(P_1-P_2)}{4}} = (-1)^{\frac{m(q-1)}{4}}$

Case II :- If $q$ is even, say $q = 2^n a$
$\therefore r_1 = (-1)^{\frac{n(P_1^2-1)}{8} + \frac{(a-1)(a+2P_1-1)}{8} + S}$
$r_2 = (-1)^{\frac{n(P_2^2-1)}{8} + \frac{(a-1)(2P_2+a-1)}{8} + S}$

[`page39.jpg`, left-hand page]

$\therefore \frac{r_2}{r_1} = (-1)^{\frac{n(P_1+P_2)(P_1-P_2)}{8} + \frac{(a-1)(P_1-P_2)}{4}}$
$= (-1)^{\frac{nmq(mq+2P_2)}{8} + \frac{mq(a-1)}{4}}$
$= (-1)^{\frac{mq(nmq+2nP_2+2(a-1))}{8}}$
$= (-1)^{\frac{m \cdot 2^{n-1} (a n m \cdot 2^{n-1} + nP_2 - a + 1)}{2}}$

> **[Note]** This last line is not exactly what the line before gives (an outer factor $a$ is dropped, and $-a+1$ stands for $a-1$). Neither changes whether the exponent is even or odd.

Alternate proofs :-
1. To prove, that if $q_r = {}^{ra_1}Q_q$
and $a_r = {}^{ra_1}R_q$
then $<\sum_1^{\frac{q-1}{2}} (q_r)> = <\sum_1^{\frac{q-1}{2}} (a_r)> + <(\frac{q^2-1}{8})a_1>$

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
[`page39.jpg`, right-hand page]

If $a_1$ is even, $a_1(\frac{q^2-1}{8})$ is even.
$\therefore <S_1> = <S_2>$
This was exactly as obtained earlier.
2. ${}^{S_2}R_q = \frac{1}{r} (\frac{q^2-1}{8})$, i.e. $\triangle_q(S_2) = \triangle_q(\frac{1}{r} (\frac{q^2-1}{8}))$
$= \triangle_q(\frac{-1}{8r})$
where $q = F(a_m r - m)$

Proof :-
$S_2 = a_1 + a_2 + \dots + a_{\frac{q-1}{2}}$
$\therefore \triangle_q(S_2) = \triangle_q(\frac{1}{r} (a_1 r + a_2 r + \dots + a_{\frac{q-1}{2}} r))$
$= \triangle_q(\frac{1}{r} (1 + 2 + \dots + \frac{q-1}{2}))$
($\because \triangle_q(a_m r) = \triangle_q(m)$)
$= \triangle_q(\frac{1}{r} (\frac{q^2-1}{8}))$
$= \triangle_q(\frac{-1}{8r})$

Alter :- We've $q S_1 + S_2 = a_1 (\frac{q^2-1}{8})$
$\therefore \triangle_q(q S_1 + S_2) = \triangle_q(a_1 (\frac{q^2-1}{8}))$
or, $\triangle_q(S_2) = \triangle_q(\frac{1}{r} (\frac{q^2-1}{8}))$ ($\because \triangle_q(a_1) = \triangle_q(\frac{1}{r})$)
$= \triangle_q(\frac{-1}{8r})$

[`page40.jpg`, left-hand page]

Note :— ${}^{qm}R_{a_1} > {}^{q(a_1-1)}R_{a_1}$ [an expression is struck out before this one]
has the similar meaning as
${}^{qm}R_{a_1} + {}^{q}R_{a_1} = a_1 + {}^{q(m+1)}R_{a_1}$
Proof: ${}^{q(a_1-1)}R_{a_1} = {}^{-q}R_{a_1} = a_1 - {}^{q}R_{a_1}$
$\therefore {}^{qm}R_{a_1} > a_1 - {}^{q}R_{a_1}$
$\Rightarrow {}^{qm}R_{a_1} + {}^{q}R_{a_1} > a_1$
Now $\triangle_{a_1}({}^{qm}R_{a_1} + {}^{q}R_{a_1}) = \triangle_{a_1}({}^{q(m+1)}R_{a_1})$
$\Rightarrow a_1 = F({}^{qm}R_{a_1} + {}^{q}R_{a_1} - {}^{q(m+1)}R_{a_1})$
Since $a_1 < {}^{qm}R_{a_1} + {}^{q}R_{a_1} < 2a_1$
$\therefore {}^{qm}R_{a_1} + {}^{q}R_{a_1} - {}^{q(m+1)}R_{a_1} = a_1$
or, ${}^{qm}R_{a_1} + {}^{q}R_{a_1} = a_1 + {}^{q(m+1)}R_{a_1}$ ... (1)
Also, ${}^{qm}R_{a_1} - {}^{q(m+1)}R_{a_1} = a_1 - {}^{q}R_{a_1} > 0$
$\therefore {}^{qm}R_{a_1} > {}^{q(m+1)}R_{a_1}$ ... (2)
Now let ${}^{q}R_{a_1} = r$.
${}^{rm}R_{a_1} = {}^{r(m+1)}R_{a_1} + a_1 - r$
[one line is struck out on the page here]
$\Rightarrow {}^{rm}R_{a_1} + r > {}^{r(m+1)}R_{a_1}$
$\Rightarrow {}^{rm}R_{a_1} - rm > {}^{r(m+1)}R_{a_1} - r(m+1)$
$\Rightarrow -a_1 \cdot {}^{rm}Q_{a_1} > -a_1 \cdot {}^{r(m+1)}Q_{a_1}$ [two words are struck out before the arrow]
$\Rightarrow {}^{r(m+1)}Q_{a_1} > {}^{rm}Q_{a_1}$
$= {}^{rm}Q_{a_1} + 1$

---
[`page40.jpg`, right-hand page]

$\therefore$ When $f_m = {}^{q}Q_{a_1} + 1$
when ${}^{r(m+1)}Q_{a_1} = {}^{rm}Q_{a_1} + 1$
Lets denote ${}^{rn}Q_{a_1}$ by $t_n$.
Then if $g_0, g_1, \dots, g_{r-1}$ be the frequency distribution of $t_n$, i.e. $t_n = i$ occurs $g_i$ times
then, for $n = g_0 + 1$, $t_n = 1 = t_{n-1} + 1$
for $n = g_0 + g_1 + 1, t_n = 2 = t_{n-1} + 1$
... for $n = g_0 + g_1 + \dots + g_m + 1$, $t_n = m+1 = t_{n-1} + 1$
$\therefore$ for $m = a_1-1$, however, the formulae fails.

> **[Note]** The frequencies are $g_0, \dots, g_{r-1}$, so the last value of $m$ is $r - 1$, not $a_1 - 1$. Of no consequence.

Thus $f_t$ where $t = g_0 + g_1 + \dots + g_m, m \neq a_1-1$
$= {}^{q}Q_{a_1} + 1 = Q+1$

Again in our present context,
$S_1 = \frac{Q a_1 (a_1-2)}{8} + K$
where $K = \sum t$, such that $f_t = Q+1$ and $t$ is odd [a symbol is blotted out after $t$, and another before $f_t$]
If $t = \sum_0^i g_i$, $f_t = Q+1$ (as obtained earlier)
Since, $q$ is odd and $a_1$ is even
$r$ is odd.
Since $t \le \frac{a_1}{2} - 1$, we've
$i < \frac{r-1}{2}$ ($\because g_0 + g_1 + \dots + g_{\frac{r-3}{2}} + \frac{1}{2} g_{\frac{r-1}{2}} = \frac{a_1}{2}$ if $r$ is odd)

> **[Note]** Wrong by a half. $t_n = {}^{rn}Q_{a_1}$ takes the values $0, \dots, r-1$ for $n = 1, \dots, a_1 - 1$, that is for $a_1 - 1$ values of $n$, so $2(g_0 + \dots + g_{\frac{r-3}{2}}) + g_{\frac{r-1}{2}} = a_1 - 1$. The middle frequency is therefore odd, and on the next photograph $\frac{1}{2}(a_1 - g_{\frac{r-1}{2}})$ should be $\frac{1}{2}(a_1 - 1 - g_{\frac{r-1}{2}})$. Example: $q = 7$, $a_1 = 4$, $r = 3$: $t_1 = 0$, $t_2 = 1$, $t_3 = 2$, $g_0 = g_1 = g_2 = 1$, $m = 1$; the page's formula gives $\frac{3}{2}$. With this change equations (3) and (4) are right.

[`page41.jpg`, left-hand page]

$\therefore g_0 + g_1 + \dots + g_{\frac{r-3}{2}} \le \frac{a_1}{2} - 1$
$= \frac{1}{2} (a_1 - g_{\frac{r-1}{2}})$
$\therefore i=0$ to $\frac{r-3}{2}$
$\therefore K = \sum_{i=0}^{\frac{r-3}{2}} (\sum_0^i g_i)$ ... (3)
$\therefore S_1 = \frac{Q a_1 (a_1-2)}{8} + \sum_{i=0}^{\frac{r-3}{2}} (\sum_0^i g_i)$
~~Now $\frac{Q a_1 (a_1-2)}{8}$ is even as $\frac{a_1}{2} \in N$~~ [struck out on the page]
~~and $a_1-2$ is even~~ [struck out on the page]
$\therefore S_1 = \sum_{i=0}^{\frac{r-3}{2}} (\sum_{m=0}^i g_m) + \frac{Q a_1(a_1-2)}{8}$

where $g_i$ is the frequency of ${}^{rn}Q_{a_1}$ to be equal to $i$.
$K = \sum_{i=0}^{\frac{r-3}{2}} (\sum_{m=0}^i g_m) = (\frac{r-1}{2}) g_0 + (\frac{r-3}{2}) g_1 + \dots + g_{\frac{r-3}{2}}$
$= \sum_{m=0}^{\frac{r-3}{2}} g_m (\frac{r-1}{2} - m)$
$= \frac{r-1}{2} (\sum_{m=0}^{\frac{r-3}{2}} g_m) - \sum_{m=0}^{\frac{r-3}{2}} (m g_m)$
$= (\frac{r-1}{4})(a_1 - g_{\frac{r-1}{2}})$ [the 4 is written over a 2; the second term is taken up on the next page]

---
[`page41.jpg`, right-hand page]

Now $\sum_{m=0}^{\frac{r-3}{2}} (m g_m) = \sum_{n=1}^{t} q_n$
where $q_n = {}^{rn}Q_{a_1}$
and ${}^{r(t+1)}Q_{a_1} > \frac{r-3}{2} = {}^{rt}Q_{a_1}$
Obviously $t = g_0 + g_1 + \dots + g_{\frac{r-3}{2}}$
$= \frac{1}{2} (a_1 - g_{\frac{r-1}{2}})$
$\therefore K = (\frac{r-1}{4}) (a_1 - g_{\frac{r-1}{2}}) - \sum_{n=1}^{\frac{1}{2} (a_1 - g_{\frac{r-1}{2}})} ({}^{rn}Q_{a_1})$

Now since $g_{\frac{r-1}{2}}$ is even, we've $g_{\frac{r-1}{2}} = {}^{a_1}Q_r$ if R.H.S is even
$= {}^{a_1}Q_r + 1$, if R.H.S is even,

> **[Note]** "even" stands twice on the page; the second is a slip for "odd". By the note on the photograph before, the middle frequency is in fact the odd one of ${}^{a_1}Q_r$ and ${}^{a_1}Q_r + 1$.

We denote $\frac{1}{2}(a_1 - g_{\frac{r-1}{2}}) = m$ (a known quantity)
$\therefore K = m(\frac{r-1}{2}) - \sum_{n=1}^m ({}^{rn}Q_{a_1})$ ... (4)
where $r = {}^{q}R_{a_1}$

A very important theorem :-
If $\triangle_q (r_m) = \triangle_q (\frac{m}{a_1})$
~~And~~ [struck out on the page] then $<\sum_{m=1}^{\frac{q-1}{2}} r_m> = <\sum_{m=1}^{\frac{q-1}{2}} a_m>$

[`page42.jpg`, left-hand page]

[In the top margin of the left-hand page. It is the footnote to the star near the foot of this page.]

* $<a_m> = <q - b_m>$, if $a_m > \frac{q-1}{2}$
$= <q + b_m>$
Now, Total no. of such $a_m$ is $t$.

i.e. if $S_1 = r_1 + r_2 + \dots + r_{\frac{q-1}{2}}$
and $S_2 = a_1 + a_2 + \dots + a_{\frac{q-1}{2}}$
then $<S_1> = <S_2>$
Proof: We've $r_n = {}^{nr_1}R_q$ and $a_n = {}^{na_1}R_q$
$\therefore q = F(n a_1 - a_n)$
$= F(n r_1 a_1 - a_n r_1)$
$= F(a_n r_1 - n)$ ($\because {}^{a_1 r_1}R_q = 1$)
$\therefore r_{(a_n)} = n$
Thus if $r_m = k$, then $a_k = m$
Now let $a_1, a_2, \dots a_{\frac{q-1}{2}}$. Among them say $t$ ~~nos.~~ [struck out on the page] $(a_m)'s$ are $> \frac{q-1}{2}$. Then $q-a_m \le \frac{q-1}{2}$
$\therefore$ let's denote $b_m$ by a no. such that
$b_m = a_m$ if $a_m \le \frac{q-1}{2}$
$= q - a_m$, if $a_m > \frac{q-1}{2}$
Thus $<S_2> = <q t + (b_1 + b_2 + \dots + b_{\frac{q-1}{2}})>$ *
Now obviously $b_1, b_2, \dots, b_{\frac{q-1}{2}}$ consists
Since $b_m \le \frac{q-1}{2}$ always.

---
[`page42.jpg`, right-hand page]

all the nos. from $1$ to $\frac{q-1}{2}$.
$\therefore b_1 + b_2 + \dots + b_{\frac{q-1}{2}} = 1 + 2 + \dots + \frac{q-1}{2} = \frac{q^2-1}{8}$
$\therefore <S_2> = <\frac{q^2-1}{8} + q t> \dots (1)$
~~Now $r_{b_1}, r_{b_2}, \dots$~~ [struck out on the page] Now, $b_m = a_m$, if $a_m \le \frac{q-1}{2}$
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

[`page43.jpg`, left-hand page]

Hence from now on, we can write
$q^{\frac{P-1}{2}} R_p = (-1)^{\frac{(q-1)(2P+q-1)}{8} + S} = (-1)^M$ (say)
where $S = r_1 + r_2 + \dots + r_{\frac{q-1}{2}}$
where $r_1 = \ ^P R_q$
Also all the properties that were obtained for $a$, will be applicable for $r_1$ also.
~~Now $<S> = <{}^{r}Q_q + {}^{2r}Q_q + \dots + {}^{r(\frac{q-1}{2})}Q_q>$~~ [struck out on the page]
~~as in the case of $a_1$~~ [struck out on the page; some struck words before these cannot be read]
Now $S = {}^{r}R_q + {}^{2r}R_q + \dots + {}^{r(\frac{q-1}{2})}R_q$
$= \ ^P R_q + ^{2P} R_q + \dots + ^{P(\frac{q-1}{2})} R_q$
Now let $S_1 = \ ^P Q_q + ^{2P} Q_q + \dots + ^{P(\frac{q-1}{2})} Q_q$
$\therefore q S_1 + S = \sum_{m=1}^{\frac{q-1}{2}} (q \ ^{Pm} Q_q + \ ^{Pm} R_q)$
$= \sum_{m=1}^{\frac{q-1}{2}} P m = P(1 + 2 + \dots + \frac{q-1}{2})$
$= P(\frac{q^2-1}{8})$
$\therefore <q S_1 + S> = <P(\frac{q^2-1}{8})>$
or, $<S_1> = <S + \frac{q^2-1}{8}> \dots (1)$

---
[`page43.jpg`, right-hand page]

Now $<S> = <q t + \frac{q^2-1}{8}> \dots (2)$
$\therefore <S_1> = <q t> = <t>$
$\therefore$ If $t$ is the no. of $m \le \frac{q-1}{2}$ such that $r_m{}^{*} > \frac{q-1}{2}$ then
$<t> = <\ ^P Q_q + ^{2P} Q_q + \dots + ^{(\frac{q-1}{2}) P} Q_q>$

* We earlier used $t$ for $a_m > \frac{q-1}{2}$. But if we consider $r_m$ as $a_m$ and use $t$ as such we'll get the same expression for $S$ in terms of $t$
If we put $S_1 + \frac{q^2-1}{8}$ in place of $S$ in expression for $M$, we've
$<M> = <\frac{(q-1)(2P+q-1)}{8} + \frac{q^2-1}{8} + S_1>$
$= <\frac{(q-1)(P+q)}{4} + S_1>$
$\therefore q^{\frac{P-1}{2}} R_p = (-1)^{\frac{(q-1)(P+q)}{4} + S_1} \dots (4)$
where $S_1 = \ ^P Q_q + ^{2P} Q_q + \dots + ^{P(\frac{q-1}{2})} Q_q$

To be contd.

[`page44.jpg`, left-hand page. "Chapter-6" is written at the top of the page]

# Chapter 6
# Principle of Mathematical Induction in proving theorems (An useful technique) in Proving inequalities

[The whole passage is crossed out on the page with three long slanting strokes.]

~~Let $P(n) : f(n) \ge g(n)$~~
~~That implies Minimum value of $f(n)$ keeping $g(n)$ constant is $g(n)$. Now if $f(n)$ varies keeping $g(n)$ constant, let $c = g(n)$.~~
~~Now $g(n)$ is constant but $g(n-1)$ is not.~~
~~Let $g(n-1) = k$ and $g(n) = \phi(g(n-1))$~~
~~$= \phi(k)$~~
~~But $g(n)$ must be a function of third variable $a$ where $a$ is the arbitrary inclusion in $g(n)$ and is independent of $k$~~
~~$\therefore g(n) = \phi(k, a) = c$~~
~~Similarly $f(n) = \psi(k_1, a)$ where $k_1 = f(n-1)$~~
~~Now $f(n)$ minimum gives $g(n) = c$~~
[In the second of these lines "that means" before "let", and "$g(n)$ and $f(n)$ must be a function of another variable" after "$c = g(n)$.", had been struck out before the whole passage was; a word before "arbitrary" also.]
1. [an item begun under the crossed-out passage, and left]

---
[`page44.jpg`, right-hand page]

1. To prove $P(n) : \frac{\sum_{m=1}^n a_m}{n} \ge (\prod_{m=1}^n a_m)^{\frac{1}{n}}$
where $a_m > 0$ i.e. $AM \ge GM$
$P(1)$ is obviously true (self explanatory)
Let $P(r)$ be true. $\therefore \frac{\sum_{m=1}^r a_m}{r} \ge (\prod_{m=1}^r a_m)^{\frac{1}{r}}$ --- (1)
Let LHS be $k_1$, RHS be $k_2$ $\therefore k_1 \ge k_2$
Now $P(r+1)$ in terms of $k_1, k_2$ and $a = a_{r+1}$ is
$\frac{k_1 r + a}{r+1} \ge (k_2^r a)^{\frac{1}{r+1}}$ --- (2)
This is to be proved for all values of $k_2$ and $a$.
In such problems, where we've two arbitrary variables ($k_2$ and $a$) related to each other in an inequality we adopt the following technique.
Here $k_1 \ge k_2 \therefore$ If we can prove
$\frac{k_2 r + a}{r+1} \ge (k_2^r a)^{\frac{1}{r+1}}$, (2) is proved
For this let $c = k_2^r a$ and $y = k_2 r + a$
We chose $c$ and $y$ as such that R.H.S $= f(c)$ and LHS $= g(y)$
Now we assume that $c$ remains same

[`page45.jpg`, left-hand page]

(i.e. it retains same value) as $y$ varies.
$\therefore c = k_2^r a \Rightarrow a = \frac{c}{k_2^r}$
$\therefore y = k_2 r + \frac{c}{k_2^r}$
Now $\frac{dy}{dk_2} = r - \frac{r c}{k_2^{r+1}} = r (1 - \frac{c}{k_2^{r+1}})$
and $\frac{d^2 y}{dk_2^2} = r(r+1) \frac{c}{k_2^{r+2}} > 0$
as $(r, c, k_2) > 0$
$\therefore$ If $\frac{dy}{dk_2} = 0$, $c = k_2^{r+1}$
i.e. $y$ is minimum at $c = k_2^{r+1}$ and minimum value of $y$ is $k_2 r + \frac{k_2^{r+1}}{k_2^r}$
$= k_2 (r+1) = c^{\frac{1}{r+1}} (r+1)$
$\therefore y \ge (r+1) c^{\frac{1}{r+1}}$
$\Rightarrow \frac{y}{r+1} \ge c^{\frac{1}{r+1}}$
$\Rightarrow \frac{k_2 r + a}{r+1} \ge (k_2^r a)^{\frac{1}{r+1}}$

Thus for every value of $k_2^r a$, (2) is satisfied.
Thus (2) is satisfied for all values of $k_2$ and $a$.
$\therefore P(k+1)$ is true if $P(k)$ is true.

---
[`page45.jpg`, right-hand page]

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

[`page46.jpg`, left-hand page]

5) Then we assume $c$ to be constant while $y$ varies. $\therefore a = t_3(k_2)$
6) We find $\frac{dy}{dk_2}$ and $\frac{d^2 y}{dk_2^2}$ and equate $\frac{dy}{dk_2} = 0$ to find $c$ in terms of $k_2$ only.
for extreme value of $y$. Now $\frac{d^2 y}{dk_2} > 0$ implies $y$ is minimum and otherwise maximum.
Thus $k_2 = t_4(c)$ for ~~minimum~~ [struck out on the page] extreme value of $y$, and ~~minimum~~ [struck out on the page] that value of $y = t_5(c)$ which is found.
$\therefore y \gtrless t_5(c)$ depending on whether $y$ is minimum or maximum.
Thus $t_1(y) \ge t_1(t_5(c))$
or $\phi(k_2, a) \ge t_1(t_5(c))$
Then we prove $t_1(t_5(c)) \ge t_2(c) = \psi(k_2, a)$
Then $\psi_2(k_2, a) \le \phi(k_2, a) \le \phi(k_1, a)$ ($\because k_1 \ge k_2$)
For all values of $c$ above is proved. Thus $P(r+1)$ is true for all values of $k_1, k_2$ and $a$.
Thus $P(n)$ is true for all $n \in N$.

---
[`page46.jpg`, right-hand page]

More Samples :-
2. To prove $P(n) : (\prod_{m=1}^n a_m)^{\frac{1}{n}} \ge \frac{n}{\sum_{m=1}^n \frac{1}{a_m}}$
i.e. $GM \ge HM$ for $n \in N$
Proof: $P(1)$ is true for obvious reasons.
Let $P(r)$ be true. $\therefore (\prod_{m=1}^r a_m)^{\frac{1}{r}} \ge \frac{r}{\sum_{m=1}^r \frac{1}{a_m}}$
or, $k_1 \ge k_2 \cdot (LHS = k_1, RHS = k_2)$ --- (1)
To prove, $P(r+1)$ is true.
i.e. $(k_1^r a)^{\frac{1}{r+1}} \ge \frac{r+1}{\frac{r}{k_2} + \frac{1}{a}}$
where $a = a_{r+1}$
Let $y = k_2^r a$ and $c = \frac{r}{k_2} + \frac{1}{a} \Rightarrow a = \frac{1}{c - \frac{r}{k_2}}$
$\therefore y = \frac{k_2^r}{c - \frac{r}{k_2}}$ [a derivative begun beside this line is scribbled out]
$\frac{dy}{dk_2} = 0$ gives $c = \frac{r+1}{k_2}$ at $y = k_2^{r+1}$ (minimum)
and $\frac{d^2 y}{dk_2^2} > 0$ $\therefore y^{\frac{1}{r+1}} \ge \frac{r+1}{c}$

> **[Note]** The second derivative is not computed, and a positive second derivative at the stationary point gives a least value only near that point. The conclusion is true. (The same gap as in Volume 2, where this proof is first written.)

or $\frac{r+1}{\frac{r}{k_2} + \frac{1}{a}} \le (k_2^r a)^{\frac{1}{r+1}} \le (k_1^r a)^{\frac{1}{r+1}}$
$(\because k_1 \ge k_2)$
Hence $P(r+1)$ is true.
$\therefore P(n)$ is true for all value of $n \in N$

[`page47.jpg`, left-hand page]

3. To prove $\frac{2n}{n-1} (\sum_{i \neq j}^n a_i a_j) \le (\sum_{m=1}^n a_m)^2$
for $n \in N$, $n > 1$
$P(2) : LHS = 4(a_1 a_2)$
$RHS = (a_1+a_2)^2$
obviously $LHS \le RHS$ if $(a_1, a_2) \in R$
Lets assume $P(r)$ is true.
$\therefore \frac{2r}{r-1} (\sum_{i \neq j}^r a_i a_j) \le (\sum_{m=1}^r a_m)^2$
Let $LHS = k_1$, $RHS = k_2$
$\therefore k_1 \le k_2$ --- (i)
To prove $P(r+1)$ is true.
Now LHS of $P(r+1)$
$= \frac{2(r+1)}{r} [\frac{r-1}{2r} k_1 + a (a_1 + a_2 + \dots + a_r)]$
where $a = a_{r+1}$
$= 2 \frac{r+1}{r} [ \frac{r-1}{2r} k_1 + a \sqrt{k_2} ]$
$RHS = (\sqrt{k_2} + a)^2$

To prove, $\frac{2(r+1)}{r} [\frac{r-1}{2r} k_1 + a \sqrt{k_2}] \le (\sqrt{k_2} + a)^2$ (ii)
We shall prove it by two ways, one by the new method and other by orthodox way.

---
[`page47.jpg`, right-hand page]

New method :-
Let $y = (r-1) k_2 + 2 a \sqrt{k_2}\, r$ [an expression is struck out before this one]
$c = \sqrt{k_2} + a$ and let $c$ is constant while $y$ varies.
$\therefore a = c - \sqrt{k_2}$
and $\frac{da}{dk_2} = \frac{-1}{2\sqrt{k_2}}$
[two lines are struck out on the page here]
$\therefore y = (r-1) k_2 + 2 r \sqrt{k_2} (c - \sqrt{k_2})$
$= 2 c r \sqrt{k_2} - k_2 (r+1)$
$\therefore \frac{dy}{dk_2} = \frac{c r}{\sqrt{k_2}} - r - 1$
and $\frac{d^2 y}{dk_2^2} = \frac{-c r}{2 (k_2)^{\frac{3}{2}}} < 0$
$\therefore \frac{dy}{dk_2} = 0$ corresponds to maximum value of $y$.
$\therefore \frac{c r}{\sqrt{k_2}} = r+1$ or $c = \frac{r+1}{r} \sqrt{k_2}$
or $y_{max} = (r-1) k_2 + 2 r (\sqrt{k_2})^2 \cdot \frac{1}{r}$
$= (r+1) k_2 = (r+1) (\frac{r c}{r+1})^2$
$\therefore y \le \frac{r^2 c^2}{r+1}$
or $\frac{r+1}{r^2} y \le c^2$

[`page48.jpg`, left-hand page]

or $\frac{r+1}{r^2} ((r-1) k_2 + 2 a r \sqrt{k_2}) \le (\sqrt{k_2} + a)^2$
Now $k_1 \le k_2$
$\therefore \frac{r+1}{r^2} ((r-1) k_1 + 2 a r \sqrt{k_2}) \le \frac{r+1}{r^2} y \le (\sqrt{k_2} + a)^2$
$\therefore P(r+1)$ is true.
Hence $P(n)$ is proved for all $n \in N, n > 1$.

Orthodox method :-
Let $\frac{r+1}{r^2} ((r-1) k_1 + 2 a r \sqrt{k_2}) \gtrless (\sqrt{k_2} + a)^2$
where ($\gtrless$ $=$ $\ge$ or $\le$)
$\therefore (r+1) ((r-1) k_1 + 2 a r \sqrt{k_2}) \gtrless r^2 k_2 + a^2 r^2 + 2 a r^2 \sqrt{k_2}$
$\Rightarrow (r^2-1) k_1 + 2 a r^2 \sqrt{k_2} + 2 a r \sqrt{k_2} \gtrless r^2 k_2 + a^2 r^2 + 2 a r^2 \sqrt{k_2}$
$\Rightarrow (r^2-1) k_1 \gtrless r^2 k_2 + a^2 r^2 - 2 a r \sqrt{k_2}$
$\Rightarrow (r^2-1) k_1 \gtrless (r^2-1) k_2 + (a r - \sqrt{k_2})^2$
$\Rightarrow (r^2-1) (k_1 - k_2) \gtrless (a r - k_2)^2$

> **[Note]** $(ar - k_2)^2$, here and in the two lines that follow, is a slip for $(ar - \sqrt{k_2})^2$, which the line before has. The argument is not affected: a square is not negative.

Now $k_1 - k_2 \le 0$ and $(r^2-1) > 0$
and $(a r - k_2)^2 \ge 0$
$\therefore (r^2-1) (k_1 - k_2) \le (a r - k_2)^2$

---
[`page48.jpg`, right-hand page]

$\therefore$ ($\gtrless$ $=$ $\le$).
$\therefore P(r+1)$ is true.
Hence $P(n)$ is true for all $n \in N, n > 1$.

Principle of MI on $P(m, n), m, n \in N$
If a statement depends on two and not one parameter then Principle of MI tells that keeping $m$ constant say $= k$, if
i) $P(k, c)$ is true ($c$, if $P(m, n)$ for $n \ge c$)
ii) $P(k, r+1)$ is true when $P(k, r)$ is true.
then $P(k, n)$ is true for all $n > c, n \in N$.
Then if iii) $P(d, n)$ is true ($m \ge d$)
iv) $P(r+1, n)$ is true if $P(r, n)$ is true then
$P(m, n)$ is true for $m > d, n > c, (m, n) \in N$.

Similarly for three parameters, at first two are kept constant and the statement is proved for all values of third. Then the statement is proved for $2^{nd}$ keeping one constant and finally it is proved for all three. For higher no. of parameters, the procedure is same.

Principle of MI on $P(n), n \in Z$
The principle states that if
i) $P(1)$ is true
ii) $P(r)$ is assumed to be true
iii) $P(r+1)$ and $P(r-1)$ both are true on basis of assumption that $P(r)$ is true
then $P(n)$ is true for all $n \in Z$.

[`page49.jpg`, left-hand page]

* $P(n)$ must involve functions which are continuous in the given interval, $R$ in this case. [written in the top margin: the footnote to the star in the heading]

Principle of MI on $P(n)$*, $n \in R$ ["$n \in R$" is inserted with a caret]
It states that if
1) $P(0)$ is true,
2) $\text{lt}_{\Delta r \to 0} P(r+\Delta r)$ is true when $P(r)$ is true [a word is struck out after "2)"; the letter $r$ is written over $n$, here and in 3)]
3) $\text{lt}_{\Delta r \to 0} P(r-\Delta r)$ is true when $P(n)$ is true. [the last letter is left as $n$]

For this generally $\text{lt}_{\Delta r \to 0} P(\Delta r)$ is also assumed to be true, justifies lies in that $P(0)$ is true and $P(n)$ involves functions which are continuous at $n=0$.

> **[Note]** This is not a valid principle: $P(x) : x < 1$ satisfies 1), 2) and 3), involves only continuous functions, and fails at $x = 1$. In the example that follows, "$P(\Delta r)$ is true in the limiting case" assumes the power rule for $x^{\Delta r}$ with small $\Delta r$, which is part of what is to be proved. The principle that the example really uses is this: if $P$ holds for all sufficiently small numbers, and $P(x)$ and $P(\delta)$ together give $P(x + \delta)$, then $P$ holds for all real numbers.

e.g. Let $P(n) : \frac{d}{dx} (x^n) = n x^{n-1}$ for all $n \in R$.
i) $P(0)$ : LHS $\frac{d}{dx} (x^0) = \frac{d}{dx} (1) = 0$
RHS $= 0 \cdot x^{0-1} = 0$
$\therefore P(0)$ is true.
ii) Let's assume $P(r)$ is true.
$\therefore \frac{d}{dx} (x^r) = r x^{r-1} \dots (i)$

To prove $\text{lt}_{\Delta r \to 0} P(r+\Delta r)$ is true.
i.e. $\text{lt}_{\Delta r \to 0} (\frac{d}{dx} (x^{r+\Delta r})) = \text{lt}_{\Delta r \to 0} ((r+\Delta r) x^{r+\Delta r-1})$

Now $\frac{d}{dx} (x^{r+\Delta r}) = \frac{d}{dx} (x^r \cdot x^{\Delta r})$

---
[`page49.jpg`, right-hand page]

$= x^r \frac{d}{dx} (x^{\Delta r}) + x^{\Delta r} \frac{d}{dx} (x^r)$
$P(r)$ is assumed to be true and $P(\Delta r)$ is true in the limiting case. [a word is struck out before $P(r)$]
$\therefore \frac{d}{dx} (x^{r+\Delta r}) = \Delta r\, x^r \cdot x^{\Delta r-1} + r \cdot x^{\Delta r} \cdot x^{r-1}$
$= (r+\Delta r) (x^{r+\Delta r-1})$
$= RHS$
$\therefore P(r+\Delta r)$ is also true as $\Delta r \to 0$
Similarly $P(r-\Delta r)$ is true.
Thus, by principle of MI, $P(n)$ is true for all $n \in R$.

# Short Note -> Conic Section

1. If a double-napped right circular cone, of semi-vertical angle $\alpha$ is cut by a plane making an angle $\theta$ with the axis of cone then the resulting intersection is called a conic section.

2. Also a conic section is a locus of a point $P$ in a plane such that ratio of its distances from a fixed point (focus) and fixed line (directrix) is always constant (ratio is denoted by $e$, called eccentricity)

[`page50.jpg`, left-hand page]

The two definitions seem to be totally different from each other but they're equivalent to each other. To prove it, lets first find the eqn of a double napped right circular cone with axis perpendicular to $xy$ plane. If we prove it for $xy$ plane, it is proved for all planes as all planes can be thought to be $xy$ plane with suitable adjustment of origin.
Let the vertex $O$ of the cone be at $O(\alpha, \beta, \gamma)$

> **[Note]** The letter $\alpha$ is used on these pages both for the semi-vertical angle of the cone and for the first coordinate of its vertex (and of the focus $S(\alpha, \beta)$).

[Figure: a double-napped cone with its axis upright; $O$ the vertex; $M$ the centre of the upper circle and $P$ a point on its rim, with $MP$ drawn; $\alpha$ the angle at $O$ between the axis and $OP$; $L$ under the centre of the lower circle; a level line through $O$.]
Let $P$ be any point on the ~~plane~~ [struck out on the page] cone having coordinates $(x, y, z)$. Draw PM $\perp$ to axis of cone.
[one line is struck out on the page here; it begins "Then $PM = \sqrt{\ }$"]
$M$ coordinates are $(\alpha, \beta, z)$.
$\therefore PM = \sqrt{(x-\alpha)^2 + (y-\beta)^2}$

Now $\frac{PM}{MO} = \tan \alpha$
$MO = z - \gamma$
$\therefore PM^2 = MO^2 \tan^2 \alpha$
$(x-\alpha)^2 + (y-\beta)^2 = (z-\gamma)^2 \tan^2 \alpha$

This is the eqn of right circular cone with axis $\parallel$ to $z$ axis and vertex at $O(\alpha, \beta, \gamma)$

---
[`page50.jpg`, right-hand page]

Now let $ax + by + cz + d = 0$ be a plane which cuts the right circular cone making angle $\theta$ with the axis.
[Figure: the double cone cut by a slanting plane, which is drawn as a parallelogram and labelled "$ax+by+cz+d=0$"; $\theta$ the angle between the plane and the axis, $\alpha$ the semi-vertical angle.]

Since axis $\parallel z$ axis,
$\therefore$ the plane makes $\angle \theta$ with $z$-axis.
$\therefore \sin \theta = \frac{c}{\sqrt{a^2+b^2+c^2}}$
($\because \sin \theta = \frac{al+bm+cn}{\sqrt{a^2+b^2+c^2}\sqrt{l^2+m^2+n^2}}$ and for $z$-axis $l=m=0, n=1$)

Solving for $c$,
$c = \tan \theta \sqrt{a^2+b^2}$
To find the intersection of cone and the plane, ~~we've~~ [struck out on the page] if $P(x, y, z)$ lies on the intersection it satisfies both the eq^n
$(x-\alpha)^2 + (y-\beta)^2 = (z-\gamma)^2 \tan^2 \alpha$ --- (i)
$ax + by + cz + d = 0$ --- (ii)
From (ii), $z = \frac{-d-ax-by}{c} = \frac{-d-ax-by}{\tan \theta \sqrt{a^2+b^2}}$
Putting value of $z$ in (i) and simplifying we get
$(x-\alpha)^2 + (y-\beta)^2 = (\frac{ax+by+d+c\gamma}{\sqrt{a^2+b^2}})^2 \frac{\tan^2 \alpha}{\tan^2 \theta}$ --- (iii)

Now for a conic with focus at $S(\alpha, \beta)$ and directrix at $ax+by+c=0$ and eccentricity $e$, eq^n is $(x-\alpha)^2 + (y-\beta)^2 = e^2 \frac{(ax+by+c)^2}{a^2+b^2}$

[`page51.jpg`, left-hand page]

it is same as eq^n (iii) with
$e = \frac{\tan \alpha}{\tan \theta}$ and $c = d + \gamma$

> **[Note]** The constant of the directrix that equation (iii) gives is $d + c\gamma$, with the $c$ of the plane, not $d + \gamma$; and the letter $c$ now stands for two things.

Thus both the definitions of conic lead to ~~same value~~ [struck out on the page] equivalent eq$^n$s.

> **[Note]** Equation (iii) relates the $x$ and $y$ of the points of the section, so it is the equation of the projection of the section on the $xy$ plane, not of the section in its own plane. The projection is a conic with focus $(\alpha, \beta)$ and eccentricity $\frac{\tan \alpha}{\tan \theta}$; the section itself has eccentricity $\frac{\cos \theta}{\cos \alpha}$. Example: for the cone $x^2 + y^2 = \frac{9}{16} z^2$ and the plane $3x - 4z + 20 = 0$ the formula gives $\frac{9}{16}$, and the section is an ellipse of eccentricity $\frac{3}{4}$. The classification that follows is not affected: the two ratios are less than, equal to or greater than 1 together.

Hence proved.
Now, we know for i) $e=0$, conic is circle
Now $e=0 \Rightarrow \frac{\tan \alpha}{\tan \theta} = 0$ or $\tan \theta = \infty$
$\Rightarrow \theta = \frac{\pi}{2}$

ii) For $e=1, \tan \alpha = \tan \theta$
$\Rightarrow \theta = \alpha$
iii) For $e>1, \tan \alpha > \tan \theta \Rightarrow \theta < \alpha$
iv) For $e<1, \tan \alpha < \tan \theta \Rightarrow \theta > \alpha$

Obviously ii) refers to parabola, iii) to hyperbola and iv) to ellipse ["hyperbola" is written under a struck-out "ellipse"]
The end.

---
[`page51.jpg`, right-hand page. "Chapter-7" is written at the top of the page]

# Chapter 7
# Zeta function
It is a function $\zeta(x)$ defined as
$\zeta(x) = 1 + \frac{1}{2^x} + \frac{1}{3^x} + \dots \text{to } \infty$

Obviously for $x > 1$, $\zeta(x)$ is convergent. In this chapter, we'll denote $\zeta(x)$ by $S_x$ for simplicity.
A very important theorem :-
$S_x = \frac{1}{(1-\frac{1}{2^x})(1-\frac{1}{3^x})\dots(1-\frac{1}{p^x})\dots \infty}$
where $p$ is a prime no. and $x > 0$

> **[Note]** The series $1 + \frac{1}{2^x} + \frac{1}{3^x} + \dots$ has a sum only for $x > 1$, as the page says three lines above; $x > 0$ is the condition of the geometric series used in the second proof.

Proof:
$S_x = 1 + \frac{1}{2^x} + \frac{1}{3^x} + \frac{1}{4^x} + \frac{1}{5^x} + \dots \infty$
$= 1 + \frac{1}{2^x} (1 + \frac{1}{2^x} + \frac{1}{3^x} + \dots) + \frac{1}{3^x} + \frac{1}{5^x} + \frac{1}{7^x} + \dots$
$\therefore S_x (1 - \frac{1}{2^x}) = 1 + \frac{1}{3^x} + \frac{1}{5^x} + \frac{1}{7^x} + \frac{1}{9^x} + \dots$
$= 1 + \frac{1}{3^x} (1 + \frac{1}{3^x} + \frac{1}{5^x} + \frac{1}{7^x} + \dots)$
$+ \frac{1}{5^x} + \frac{1}{7^x} + \frac{1}{11^x} + \frac{1}{13^x} + \dots$
$\therefore S_x (1 - \frac{1}{2^x}) (1 - \frac{1}{3^x}) = 1 + \frac{1}{5^x} + \frac{1}{7^x} + \dots$

[`page52.jpg`, left-hand page]

Thus in each case, we see that RHS is deprived of all previous prime nos. and the next prime no. can be taken common. ~~Thus~~ [struck out on the page] But 1 in RHS always stays the same. Thus upto infinity
$S_x (1-\frac{1}{2^x}) (1-\frac{1}{3^x}) (1-\frac{1}{5^x}) \dots = 1$
$\Rightarrow S_x = \frac{1}{\prod (1-\frac{1}{p^x})}$
Hence proved.

Aliter: We know for $x > 0$, $0 < \frac{1}{m^x} < 1$
$\therefore \frac{1}{1-\frac{1}{m^x}} = 1 + \frac{1}{m^x} + \frac{1}{m^{2x}} + \dots + \infty$
(an infinite G.P with first term 1 and C.R. $\frac{1}{m^x}$)
$\therefore (\frac{1}{1-\frac{1}{2^x}}) (\frac{1}{1-\frac{1}{3^x}}) \dots (\frac{1}{1-\frac{1}{p^x}}) \dots$
$= (1 + \frac{1}{2^x} + \frac{1}{2^{2x}} + \frac{1}{2^{3x}} + \dots) (1 + \frac{1}{3^x} + \frac{1}{3^{2x}} + \dots) \dots$
Obviously in the overall expansion every term is a result of combination of
$\frac{1}{2^{m_1 x}}, \frac{1}{3^{m_2 x}}, \dots \frac{1}{p_n^{m_n x}} \dots$
where $m_i \ge 0$

---
[`page52.jpg`, right-hand page]

$\therefore$ That term $= \frac{1}{(2^{m_1} 3^{m_2} \dots p_n^{m_n} \dots)^x}$
Obviously, this is the general expression for any no. i.e. any no. $t$ can be expressed as product of some powers of all the prime nos. if a prime no. $\neq F(t)$, its power is 0. [one word is struck out after the first "any no."]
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
We consider $P$ to be odd only because even is a [the sentence breaks off here, at the edge of the page]
Proof: $a^2+b^2 = c^2+d^2$
$\Rightarrow a^2-c^2 = d^2-b^2$
$\Rightarrow (a+c)(a-c) = (d+b)(d-b)$
Now let $a$ and $c$ be odd and $b$ and $d$ be even.

[`page53.jpg`, left-hand page]

Hence $a+c$ and $b+d$ have 2 as a common factor.
Now if $a, b, c, d$ can be expressed as (i), (ii), (iii), (iv) then
$\frac{a+c}{b+d} = \frac{x}{y}$
Obviously $x^2+y^2 < P$
Also $\frac{a+c}{b+d} = \frac{\frac{a+c}{2}}{\frac{b+d}{2}}$
If $x = \frac{a+c}{2}, y = \frac{b+d}{2}$
then $x^2+y^2 = \frac{a^2+b^2+c^2+d^2+2(ac+bd)}{4}$
Now let $\frac{a^2+b^2+c^2+d^2+2(ac+bd)}{4} \gtrless a^2+b^2$
$\Rightarrow (ac+bd) \gtrless a^2+b^2$ ($\because c^2+d^2 = a^2+b^2$)
Now $ac+bd = (mx+ny)(mx-ny) + (my+nx)(my-nx)$
$= m^2 x^2 - n^2 y^2 + m^2 y^2 - n^2 x^2$
$= (m^2-n^2)(x^2+y^2)$
$\therefore (m^2-n^2)(x^2+y^2) \gtrless (m^2+n^2)(x^2+y^2)$
$\Rightarrow m^2-n^2 \gtrless m^2+n^2$ ($\because x^2+y^2 > 0$)
$\Rightarrow m^2-n^2 < m^2+n^2$ ($\because n \neq 0$)
$\therefore x^2+y^2 < a^2+b^2$
where $x = \frac{a+c}{2}, y = \frac{b+d}{2}$

---
[`page53.jpg`, right-hand page]

If $x = \frac{a+c}{k}, y = \frac{b+d}{k}$
where $k = HCF(a+c, b+d)$
Then $x^2+y^2 < a^2+b^2$
also $a+c = 2mx, b+d = 2my$
$\therefore HCF(a+c, b+d) = 2m$.
Also $x^2+y^2 = F(a^2+b^2)$, ~~since~~ [struck out on the page] hence $\frac{a^2+b^2}{x^2+y^2} = m^2+n^2$. Thus $P$ can be expressed as product of $x^2+y^2$ and $m^2+n^2$.

> **[Note]** Two things are missing. The two representations must be different: $5 = 1^2 + 2^2 = 1^2 + 2^2$ satisfies the hypothesis as written and is not such a product. And the proof assumes the forms (i) to (iv) in order to find $x$, $y$ and $m$, and then states $x^2 + y^2 = F(a^2 + b^2)$ without proof; that divisibility is the theorem. The statement is true when the two representations differ.

Hence proved.

Multiple theorem of Prime nos. in terms of exponent
Let $P$ be a prime no. and $a$ be a no. $\in C$
then $P = F(a)$, if and only if ${}^{P}E_{|a|} > 0$ and ${}^{P}E_{|a|} \in Q$. If $a = \frac{m}{n}$ then ${}^{P}E_{|\frac{m}{n}|} = {}^{P}E_{|m|} - {}^{P}E_{|n|}$
$\therefore P = F(a) \iff {}^{P}E_{|m|} > {}^{P}E_{|n|}$ and $({}^{P}E_{|m|}, {}^{P}E_{|n|}) \in Q$ [the sign was first written $\ge$; its lower stroke is blotted out]

For eg. i) If $a = Pq, q \in Z$
then ${}^{P}E_{|a|} = {}^{P}E_{a} > 0$
$\therefore P = F(a)$
ii) If $a = \frac{Pq}{r}, P=F(a)$, if $^P E_{Pq} > ^P E_r$
$\Rightarrow {}^{P}E_{q} + 1 > {}^{P}E_{r}$ [a $P$ is struck out before the $q$]
$\Rightarrow ^P E_q \ge ^P E_r$
iii) If $a = \frac{q \sqrt{P}}{P^{\frac{1}{6}}}$, ${}^{P}E_{q \sqrt{P}} \ge \frac{1}{2}$
and ${}^{P}E_{P^{\frac{1}{6}}} = \frac{1}{6}$
$\therefore \frac{1}{2} > \frac{1}{6}, P=F(a)$ etc.

[`page54.jpg`, left-hand page]

Chapter-2 Contd.
A very important note

So called vagueness about the multiple theorem can be removed by this concept, namely self contained entity. We define self contained entity as an algebraic function of a ~~integer~~ [struck out on the page] prime no. ["prime no." is written above the struck-out word]
To understand this consider a prime no. say 5. This is a self contained entity or, in short $S_1$.
In general, if $P$ is a prime no. then $P^x$ where $x \in Q, x \neq 0$ is a self contained entity.
Other than prime nos. only ~~two~~ [struck out on the page] three more self contained entities exist namely $\pi, e$ and $i$ and their exponents. Thus $\pi^x, e^x, i^x$ where $x \in Q$ are self contained entities.

Theorem - All expressions can be expressed as a function of one or more self entities.
Consider an Expression
$E = \sin(e^5 + i \log (\frac{72}{125}))$
Here $e^5 = S_1, i = S_2, 2^3 = S_3, 3^2 = S_4, 5^3 = S_5$
And $E = f(S_1, S_2, S_3, S_4, S_5)$

Thus we can see whatever the expression may be it can always be

---
[`page54.jpg`, right-hand page]

[Two footnotes: the first to the star at $a^x$ in the list of functions, the second to the star at "Prime".]

* $a \notin Q$
* $\pi, e, i$ in other cases

expressed as function of one or more self-contained entities.

Self contained layers $(S_L)$ - It is a function ($\sin, \cos, \tan, \sec, \text{cosec}, \cot$, their inverses, $\log$, $a^x$*) of $E$ where $E = \frac{S_1 S_2 S_3 \dots S_m}{S_{m+1} S_{m+2} \dots S_n}$ [one item of the list, between $\log$ and $a^x$, is struck out]
Thus if $E' = \sin(e^{\frac{3}{2}} + \log(90))$ [some words are struck out after "Thus"; "if" is inserted above]
then $SL_1 = \log 90$

Generator of self-contained entity -
If $S = P^x, x \in Q, P \in \text{Prime}$* then $P$ is called the generator of $S$. It is denoted by $G_S$.
Thus if $S_1 = 5^{\frac{3}{2}}, S_2 = 2^5$
Then $G_{S_1} = 5, G_{S_2} = 2$
Exponent of $S$ is $x$ which is denoted by $E_S$.
Thus $E_{S_1} = \frac{3}{2}, E_{S_2} = 5$
Thus, $S = (G_S)^{E_S}$

Multiple theorem in terms of self contained entities and layers -
If $E = S_1 S_2 S_3 \dots S_m \, SL_1 SL_2 \dots SL_n$
and $G_{S_i} \neq G_{S_j}$, if $i \neq j$
then $P = F(E)$ if $G_{S_i} = P$ for a certain value $i$ in $[1, m]$ and $E_{S_i} > 0$

[`page55.jpg`, left-hand page]

$E_{S_i} = {}^{P}E_{E}$, in this case.
If $E_1 = S_1 S_2 \dots S_m$ [a word, "Condition", is struck out before "If"]
and $E_2 = S_1' S_2' \dots S_n'$
then $P = F(E_1 - E_2)$ iff [the sign between $E_1$ and $E_2$ is a blot with a stroke above it, read here as a minus written over an earlier sign]
$P = F(E_1^a - E_2^a)$ where $a$ is the smallest integer such that $(E_1^a, E_2^a) \in Z$

If $E_1, E_2, \dots, E_n$ are expressions as above i.e. products of finite no. of self contained entities then for $P = F(E_1 + E_2 + \dots + E_n)$
we've $\triangle_P(E_1+E_2+\dots+E_n) = \triangle_P$
$\Rightarrow \triangle_P(E_1+E_2+\dots+E_{n-1}) = \triangle_P(-E_n)$
$\Rightarrow \triangle_P((E_1+\dots+E_{n-1})^a) = \triangle_P((-E_n)^a)$
such that $a \in Z, E_n^a \in Z$
we modify LHS and RHS in such a way such that after raising to integral powers and transposing for finite times all the additive terms have become integers. Then after final transposition of all terms to LHS if the resulting expression is a multiple of $P$, $E$ is a multiple of $P$.

Note :- 1) $P^x, x \notin Q$ is not a multiple of $P$.
2) $\sin x$ can be written as an algebraic function of $x$, i.e. as a sum

---
[`page55.jpg`, right-hand page]

of $E_1, E_2, \dots E_n$ where $E_i$ is product of finite $S_m$s. Thus $\sin x$ and $\cos x$ and also other trigonometric $f^n$s can be tested for multiplicity.
3) The rule $\triangle_a(E_1) = \triangle_a(E_2) \Rightarrow a = F(E_1 - E_2)$ applies only when $a$ is prime.

Exponent Rule :- (For all nos.)
Let $a$ and $x$ be two nos. such that
$a = S_1 S_2 \dots S_m$
$x = S_1' S_2' \dots S_n'$
where say, $G_{S_i} = G_{S_i'}$, for $1 \le i \le k$.
$\therefore a = P_1^{e_1} P_2^{e_2} \dots P_k^{e_k} \cdot t_1$
$x = P_1^{b_1} P_2^{b_2} \dots P_k^{b_k} \cdot t_2$
where $(t_1 \to t_2) \in P$ and $b_i$ and $e_i$ are of same sign.
It is obvious that coprimity of two nos. means that no generator of $t_1$ is equal to a generator of $t_2$.
Now ${}^{a}E_{x}$ is a no. defined as ${}^{a}E_{x} = e$, such that $e$ is the smallest no. satisfying $\triangle_a(\frac{x}{a^e}) \neq 0$
i.e. $(a^e \to x) \in P$
Obviously, since $(t_2 \to t_1) \in P, (t_2 \to a) \in P$ and $t_2$ is the largest no. satisfying it,
$\therefore t_2 = \frac{x}{a^e}$
or, $e = \log_a (\frac{x}{t_2})$

[`page56.jpg`, left-hand page]

If $a$ is prime, $x = a^{b_1} t_2$ (say)
and $a = a^1$.
$\therefore {}^{a}E_{x} = \log_a \frac{x}{t_2} = \log_a a^{b_1} = b_1$

Since $b_i \in Q$, ${}^{a}E_{x} \in Q$ if $a$ is prime. But if $a$ is not prime, ${}^{a}E_{x}$ may not $\in Q$. But
${}^{a}E_{x} \in R$, if $(a, x) \in R$

Properties of ${}^{a}E_{x}$ (without proof of those which are given in previous diary)
1) If $P_1, P_2, P_3 \dots P_n$ are the generators of $a$ which are also the generators of $x$, then
$^a E_x = \frac{1}{\log a} (^{P_1} E_x \log P_1 + ^{P_2} E_x \log P_2 + \dots + ^{P_n} E_x \log P_n)$

Proof: We've $a = P_1^{e_1} P_2^{e_2} \dots P_n^{e_n} t_1$
$x = P_1^{b_1} P_2^{b_2} \dots P_n^{b_n} t_2$
and $^a E_x = \log_a (\frac{x}{t_2})$
$= \log_a (P_1^{b_1} P_2^{b_2} \dots P_n^{b_n})$
$= \frac{1}{\log a} (b_1 \log P_1 + b_2 \log P_2 + \dots + b_n \log P_n)$
Now obviously, ${}^{P_i}E_{x} = b_i$
Hence the result.

---
[`page56.jpg`, right-hand page]

2) ${}^{a}E_{x_1 x_2} = {}^{a}E_{x_1} + {}^{a}E_{x_2}$
Proof: Let $x_2 = P_1^{c_1} P_2^{c_2} \dots P_n^{c_n} t_3$
$\therefore {}^{a}E_{x_2} = \log_a \frac{x_2}{t_3}$
${}^{a}E_{x_1} = \log_a \frac{x_1}{t_2}$

Also $x_1 x_2 = P_1^{b_1+c_1} P_2^{b_2+c_2} \dots P_n^{b_n+c_n} t_2 t_3$
$\therefore ^a E_{x_1 x_2} = \log_a \frac{x_1 x_2}{t_2 t_3}$
$= \log_a \frac{x_1}{t_2} + \log_a \frac{x_2}{t_3}$
$= ^a E_{x_1} + ^a E_{x_2}$
Hence proved.

Corollary -> i) $^a E_{\frac{x_1}{x_2}} = ^a E_{x_1} - ^a E_{x_2}$
ii) $^a E_{x^n} = n \ ^a E_x$, iii) $^a E_{x_1} = ^a E_{x_1 t}$ (if $a \to t \in P$)
3) $^a E_{x_1 + x_2} = ^a E_{x_1}$, if $^a E_{x_1} < ^a E_{x_2}$
$\ge ^a E_{x_1}$, if $^a E_{x_1} = ^a E_{x_2}$

> **[Note]** Property 3 is false when $a$ is not prime: ${}^{6}E_{2} = \frac{\log 2}{\log 6} < {}^{6}E_{4}$, and ${}^{6}E_{2+4} = {}^{6}E_{6} = 1$. In the proof the step $a = F(a^{e_2-e_1} t_2)$ needs $e_2 - e_1$ to be a whole number. For a prime $a$ the property holds.

Proof: let $^a E_{x_1} = e_1, ^a E_{x_2} = e_2$ where $e_1 < e_2$
Obviously $x_1 = a^{e_1} t_1, (t_1, t_2 \to a) \in P$
$x_2 = a^{e_2} t_2$
$\therefore x_1 + x_2 = a^{e_1} t_1 + a^{e_2} t_2$
$= a^{e_1} (t_1 + a^{e_2-e_1} t_2)$
Now $e_1 < e_2 \Rightarrow e_2 - e_1 > 0$
$\therefore a = F(a^{e_2-e_1} t_2)$, But $(a \to t_1) \in P$
$\therefore (a \to (t_1 + a^{e_2-e_1} t_2)) \in P$
($\because (a \to m) \in P \Rightarrow (a \to m + na) \in P$)

[`page57.jpg`, left-hand page]

$\therefore {}^{a}E_{x_1+x_2} = e_1$
$= {}^{a}E_{x_1}$

If $e_1 = e_2$, $e_2 - e_1 = 0$
$\therefore x_1 + x_2 = a^{e_1} (t_1 + t_2)$
We can't say whether $(t_1 + t_2 \to a) \in P$ or not.
$\therefore ^a E_{x_1+x_2} \ge e_1 = ^a E_{x_1}$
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
[`page57.jpg`, right-hand page]

For $i=0, j=1, 2, \dots n$
$= 1, j=2, 3, \dots n$
...
$= n-1, j=n$
Thus all possible combination is done.
No. of all possible combinations $= \ ^{n+1} C_2$
[The three lines that follow are crossed out on the page with slanting strokes.]
~~Now, consider the following two cases -~~
~~Case I: $^{n+1} C_2$ is even~~
~~No. of all possible combination $= \ ^{n+1} C_2$~~
[In the second of them "when $n$ is odd," and "odd" had been struck out before.]

There are two cases :-
1) If $i+j=n$, and 2) if $i+j \neq n$
Let no. of $i$ and $j$ satisfying (1) is $C$ and (2) is $\frac{n(n+1)}{2} - C$
$\therefore S = S_1 + S_2$ --- (i)
where $S_1$ corresponds to $\sum (i+j) f(C_i, C_j)$ where $i+j=n$
$\therefore S_1 = n \sum \sum_{0 \le i < j \le n,\ i+j=n} f(C_i, C_j)$

and,
$S_2 = \sum \sum_{0 \le i < j \le n,\ i+j \neq n} (i+j) f(C_i, C_j)$

Now, consider $i' = n-j, j' = n-i$
obviously $i' < j'$ ($\because j > i$)
Also $i' \neq i, j' \neq j$
$\therefore$ To the combination $i$ and $j$ there

[`page58.jpg`, left-hand page]

exists another pair $i', j'$ such that
$i' + j = j' + i = n$
Also $(i'+j') f(C_i', C_j')$
$= (2n-i-j) f(C_{n-j}, C_{n-i})$
$= (2n-i-j) f(C_i, C_j)$ ($\because C_{n-r} = C_r$ and $f$ is homogenous)
$\therefore (i+j) f(C_i, C_j) + (i'+j') f(C_i', C_j')$
$= 2n f(C_i, C_j)$ --- (ii)
But $f(C_i, C_j) + f(C_i', C_j')$
$= 2 f(C_i, C_j)$ --- (iii)

Since All these pairs of $i, j, i', j'$ constitute $S_2$.
We have,
$S_2 = \sum \sum (i+j) f(C_i, C_j) + (i'+j') f(C_i', C_j')$
all possibilities
$= n \sum \sum f(C_i, C_j) + f(C_i', C_j')$
all possibilities (From (ii) and (iii))
$= n \sum_{0 \le i < j \le n} \sum f(C_i, C_j)$
$i+j \neq n$

---
[`page58.jpg`, right-hand page]

$\therefore S = S_1 + S_2$
$= n (\sum_{0 \le i < j \le n} \sum f(C_i, C_j))$
Hence, proved.

[The Corollary that follows is crossed out on the page with slanting strokes.]
~~Corollary - If $S = \sum_{0 \le i < j \le n} \sum (i+j)^m f(C_i, C_j)$~~
~~then $S = n^m \sum_{0 \le i < j \le n} \sum f(C_i, C_j)$~~

Shorter proof :-
$S = \sum_{0 \le i < j \le n} \sum (i+j) f(C_i, C_j)$ --- (1)
$= \sum_{0 \le i < j \le n} \sum (n-i+n-j) f(C_{n-j}, C_{n-i})$
($\sum a_i = \sum a_{n-i}$ and if $i < j$, $n-j < n-i$)
$= \sum_{0 \le i < j \le n} \sum (2n - (i+j)) f(C_i, C_j)$ --- (2)
($\because C_{n-i} = C_i$ and $f(a, b) = f(b, a)$)

Adding (1) and (2), we get
$2S = 2n \sum_{0 \le i < j \le n} \sum f(C_i, C_j)$
Hence the result
The end

[`page59.jpg`, left-hand page]

[In the top margin of the left-hand page. It is the footnote to the star at "frequencies*" below.]

* bet. 0 and $\frac{m}{2} - 1$

Chapter 1 contd.
Let $P$ be a prime no. and $m$ be a no. $< P$. Then in the frequency distribution of multiple R-series, we've to find the no. of frequencies with value ${}^{P}Q_{m} + 1$.

Case I :- When $m$ is even,
let frequencies be $f_0, f_1, \dots f_{\frac{m}{2}-1}, f_{\frac{m}{2}}, \dots f_{m-1}$
Obviously $f_r = f_{m-1-r}$. Hence $f_0 = f_{m-1}, f_1 = f_{m-2}$
$\dots, f_{\frac{m}{2}-1} = f_{\frac{m}{2}}$
$\therefore f_0 + f_1 + \dots + f_{\frac{m}{2}-1} = \frac{P-1}{2}$ ($\because \sum f_i = P-1$, $\Rightarrow LHS = \frac{\sum f_i}{2}$)
Now let $x$ and $y$ denotes the no. of frequencies* with value $Q$ and $Q+1$ respectively [a word is struck out before $x$]
where $Q = \ ^P Q_m$.
$\therefore Qx + (Q+1)y = \frac{P-1}{2}$ --- (i)
Also $x+y = \frac{m}{2}$ --- (ii) (Total no. of frequencies $= \frac{m}{2}$)
Solving, we get
$y = \frac{P-1-Qm}{2}$
Now, $P - Qm = \ ^P R_m$
$\therefore y = \frac{{}^{P}R_{m} - 1}{2}$ [in a drawn box]

For the total frequency distribution, from 0 to $m-1$, reqd. no. of frequencies $(Z) = 2y$ [a struck-out "Case II" stands before these lines]
$= {}^{P}R_{m} - 1$

---
[`page59.jpg`, right-hand page]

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

[`page60.jpg`, left-hand page]

Subcase II :- If $Q$ is odd,
Here, $Qx + (Q+1)y = \frac{P-1-(Q+1)}{2}$ --- (i)
$x+y = \frac{m-1}{2}$ --- (ii)
Solving, $y = \frac{P-Qm}{2} - 1$
$= \frac{{}^{P}R_{m}}{2} - 1$
$\therefore z = 2y+1$ ($1$, for $f_{\frac{m-1}{2}} = Q+1$)
$= {}^{P}R_{m} - 1$
Thus we see, for all cases, we've
$Z = {}^{P}R_{m} - 1$
$\therefore$ No. of frequencies with value $= Q$
$= m - z$
$= m - {}^{P}R_{m} + 1 = {}^{P(m-1)}R_{m} + 1$

Aliter :-
$f_0 + \dots + f_{m-1} = P-1$
Let $x$ and $y$ denote the same in $0$ to $m-1$.
$\therefore Qx + (Q+1)y = P-1$ --- (i)
$x+y = m$ --- (ii)
Solving $y = P - 1 - Qm$
$= \ ^P R_m - 1$ (for all $m$)

---
[`page60.jpg`, right-hand page]

To prove that $f_m = f_{a-1-m}$ for frequency distribution of ${}^{an}Q_{q}$. [a symbol is struck out before ${}^{an}Q_{q}$]
We know $f_m = {}^{q}Q_{a} + k$, where $k=0$, if $\ ^{qm} R_a \le a-r$
$k=1$, if $\ ^{qm} R_a > a-r$,
$r = \ ^q R_a$
Now $\ ^{qm} R_a = \ ^{rm} R_a$
$\therefore$ If $k=1$, $\ ^{rm} R_a > a-r = a - \ ^r R_a = {}^{r(a-1)}R_{a}$
$\Rightarrow r + \ ^{rm} R_a > a$
Now $\triangle_{a}(r + \ ^{rm} R_a) = \triangle_{a}(r+rm)$ [an expression is struck out at the end of the line]
$= \triangle_{a}({}^{r(m+1)}R_{a})$
$\therefore r + \ ^{rm} R_a = a + \ ^{r(m+1)} R_a$
Now, ${}^{r(m+1)}R_{a} = {}^{r(a-(a-m-1))}R_{a} = a - \ ^{r(a-m-1)} R_a$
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

[`page61.jpg`, left-hand page]

To prove $f_m = Q+k$,
where $k=0$, if $\ ^{qm} R_a \le a-r$
$= 1$, if ${}^{rm}R_{a} > a-r$
Proof: In the multiple R-series of $a$ w.r.t. $q$, when ${}^{a(n+1)}R_{q} < {}^{an}R_{q}$, we've [the words "We've f" are struck out before "In"]
${}^{a(n+1)}Q_{q} = {}^{an}Q_{q} + 1$
Also, $f_0 = Q$ ($\because Q = {}^{q}Q_{a} \Rightarrow a + Qa > q$)
Now, let $n$ be such a no., such that
${}^{a(n+1)}Q_{q} = {}^{an}Q_{q} + 1 = m$ (say)
$\therefore ({}^{a(n+1)}R_{q} + f_m \cdot a) Q_q = 1$ [an expression is struck out before the 1]
(as no. of $n$ such that $\ ^{an} Q_q = m$ is $f_m$)
Now, ${}^{a(Q+1)}R_{q} = {}^{aQ+a}R_{q} = {}^{q-r+a}R_{q}$
($\because aQ+r = q$)
$= {}^{a-r}R_{q} = a-r$ ($\because a<q \Rightarrow a-r < q$)
$= {}^{q(a-1)}R_{a}$
Also let $n$ be a quotient breaker (Q.B.), i.e.
$\ ^{a(n+1)} R_q < \ ^{an} R_q$,
$\therefore n+f_m$ is also Q.B. where $m = \ ^{an} Q_q$
Let $\ ^{an} R_q = r_1$ and $\ ^{a(n+f_m)} R_q = r_2$

> **[Note]** As defined here $r_1$ and $r_2$ are the remainders at the ends of two blocks. Those lie between $q - a$ and $q$, so in general they are not below $a$, and $r_2$ cannot be a remainder on division by $a$: for $a = 2$, $q = 7$ the blocks are $2, 4, 6$ and $8, 10, 12$, the ends leave $r_1 = 6$, $r_2 = 5$, and ${}^{r_1+q(a-1)}R_{a} = 1$. The congruence $\triangle_{a}(r_2) = \triangle_{a}(r_1 + q(a-1))$ of the next page is right; the equality is true of the remainders at the starts of the blocks, which are below $a$. The notebook then uses it for the starts (${}^{an_1}R_{q} = m$, ${}^{an_2}R_{q} = {}^{2m}R_{a}$, ...), so the result is not affected.

Let $r_2 = {}^{r_1+m}R_{a}$
$\because (r_1 + a f_m) Q_q = 1$ [symbols are struck out before the bracket and before $Q_q$]
$\Rightarrow r_1 + a f_m \ge q \Rightarrow r_1 + a f_m = q + r_2$

---
[`page61.jpg`, right-hand page]

as ${}^{r_1+af_m}R_{q} = {}^{a(n+f_m)}R_{q} = r_2$
$\therefore \triangle_{a}(r_1+a f_m) = \triangle_{a}(q+r_2)$
$\Rightarrow \triangle_{a}(r_1-q) = \triangle_{a}(r_2) \Rightarrow \triangle_{a}(r_2) = \triangle_{a}(r_1-r)$
$= \triangle_{a}(r_1+a-r)$
$= \triangle_{a}(r_1+q(a-1))$
$\therefore r_2 = {}^{r_1+q(a-1)}R_{a}$
Let $q(a-1) = m$. $\therefore {}^{an_1}R_{q} = m$, $\Rightarrow {}^{an_2}R_{q} = {}^{2m}R_{a}$
, ${}^{an_3}R_{q} = {}^{3m}R_{a}$ and so on.
Now, if $f_k = Q+1$, we've [a symbol is struck out before $f_k$]
$\ ^{an_k} R_q + Qa < q < \ ^{an_k} R_q + a(Q+1)$
$\Rightarrow \ ^{an_k} R_q < \ ^q R_a = r$
Now ${}^{an_k}R_{q} = {}^{km}R_{a}$, $m = a-r$
$\Rightarrow r > \ ^{k(a-r)} R_a$
$\Rightarrow r > a - \ ^{kr} R_a$
$\Rightarrow \ ^{kr} R_a > a-r$
Thus $f_m = Q+1$, if $\ ^{rm} R_a > a-r$.
Hence proved.

Note: Obviously $n_1 = f_0+1, n_2 = f_0+f_1+1$
$\dots n_k = f_0+f_1+\dots+f_{k-1}+1$
We've $\ ^{a n_k} R_q = \ ^{k(a-r)} R_a$
$\therefore {}^{a(\sum_0^{k-1} f_i + 1)}R_{q} = a - \ ^{kr} R_a$

[`page62.jpg`, left-hand page]

Let $\sum_0^{k-1} f_i + 1 = S$
$\therefore {}^{aS}R_{q} = a - {}^{qk}R_{a}$ [an expression is struck out before $a$]
Also ${}^{aS}Q_{q} = k$
$\therefore aS = q \cdot {}^{aS}Q_{q} + {}^{aS}R_{q}$
$= qk + a - {}^{qk}R_{a}$
$= a \cdot ({}^{qk}Q_{a} + 1)$
$\Rightarrow S = {}^{qk}Q_{a} + 1$
$\Rightarrow \sum_0^{k-1} f_i = {}^{qk}Q_{a}$

We know, $f_t =$ [a gap is left here on the page] where $t = g_0 + g_1 + \dots + g_m$, $m < a-1$
$= Q+1$, where $g_0$ is frequency dist. of $rn$ w.r.t. $a$
$\therefore \sum_0^m g_i = {}^{r_1(m+1)}Q_{r}$, where $r_1 = {}^{a}R_{r}$

> **[Note]** By the result just above ($\sum_0^{k-1} f_i = {}^{qk}Q_{a}$), applied to the pair $(r, a)$, the sum is ${}^{a(m+1)}Q_{r}$, not ${}^{r_1(m+1)}Q_{r}$; and the range of $m$ three lines below should be $0 \le m < r-1$. For $a = 5$, $q = 7$: $r = 2$, $r_1 = 1$, the only frequency $Q+1$ is $f_2$, and ${}^{5 \cdot 1}Q_{2} = 2$ while ${}^{1 \cdot 1}Q_{2} = 0$. Lean: `high_places`, `high_places_example`.

Clearly, Since $m$ varies from $0$ to $r-2$, [the $r$ is written over an $a$]
$\therefore t$ can attain $r-1$ values. [a struck-out "$a-$" stands before $r-1$]
$\therefore f_t$ where $t = {}^{r_1(m+1)}Q_{r}, 0 \le m < a-1$
$= Q+1$.
Also $\sum_{i=0}^m f_i - \sum_{i=0}^{m-1} f_i = f_m$
$\Rightarrow {}^{b(m+1)}Q_{a} - {}^{bm}Q_{a} = f_m$

---
[`page62.jpg`, right-hand page]

[Two notes in drawn boxes at the head of the right-hand page. The first completes the starred line near the foot of the page ("as*"); the second refers to the framed lines of the proof, which are done again on the next page.]

* ${}^{ai}Q_{b} =$
$\circledast$ Correctly done on next page

A very important theorem :- If $a, b \in N$ such that $a < b$
$\sum_{i=0}^{k} {}^{ai}Q_{b} = kn - \sum_{i=0}^{n} {}^{bi}Q_{a}$ --- (i)
where $n = {}^{ak}Q_{b} \oplus 1, 0 < k < b$ [in a drawn box]

> **[Note]** Two conditions are not stated. (1) $a$ and $b$ must have no common factor: $a = 2$, $b = 4$, $k = 2$ gives $3 \neq 2$ (written as $\sum {}^{ai}Q_{b} + \sum {}^{bi}Q_{a} = kn$). In the pages before, $b$ is a prime, so this is understood. (2) The value of $n$ is settled only two pages on, as $n = {}^{a(k+1)}Q_{b}$; with that value the equation fails at $k = b-1$ ($a = 2$, $b = 3$, $k = 2$ gives $5 \neq 4$). It holds for $k < b-1$, and with $n = {}^{ak}Q_{b}$ for all $k < b$. Lean: `needs_coprime`, `fails_at_top`.

Proof: [the six lines that follow are in a drawn frame marked $\circledast$]
$n = {}^{ak}Q_{b} \oplus 1 \Rightarrow$ [a fraction is struck out after the arrow]
$\Rightarrow \frac{ak - {}^{ak}R_{b}}{b} \le n \le \frac{ak - {}^{ak}R_{b}}{b} + 1$
$\Rightarrow ak - r \ge bn - 1$ (where $r = {}^{ak}R_{b}$)
$\Rightarrow k \ge \frac{bn+r-1}{a}$ ($\because r < b \Rightarrow r-1 < b$)
$\therefore \frac{bn+r-1}{a} < \frac{b(n+1)}{a}$. Also $\frac{bn+r-1}{a} \ge {}^{bn}Q_{a}$
$\therefore \ ^{bn} Q_a \le k < \ ^{b(n+1)} Q_a$

Let $k = \ ^{bn} Q_a + m$
Now, $\ ^{bn} Q_a = f_0 + f_1 + \dots + f_{n-1}$
$\therefore \sum_{i=0}^{k} {}^{ai}Q_{b} = \sum_{i=0}^{f_0+f_1+\dots+f_{n-1}+m} {}^{ai}Q_{b} = S$ (say)

Thus $S = 0 \cdot f_0 + 1 \cdot f_1 + \dots + (n-1) f_{n-1} + n m$
as* $a$ occurs $f_a$ times and ${}^{ai}Q_{b} = n$ occurs $m$ times.
Now $f_m = \ ^{b(m+1)} Q_a - \ ^{bm} Q_a$

[`page63.jpg`, left-hand page]

$\therefore S = 1 (\ ^{2b} Q_a - \ ^b Q_a) +$
$2 (\ ^{3b} Q_a - \ ^{2b} Q_a) +$
$\dots$
$(n-1) (\ ^{nb} Q_a - \ ^{b(n-1)} Q_a) + nm$
$= (n-1) \cdot {}^{nb}Q_{a} + nm - \sum_{i=0}^{n-1} {}^{bi}Q_{a}$
$= n ({}^{nb}Q_{a} + m) - \sum_{i=0}^{n} {}^{bi}Q_{a}$
$= nk - \sum_{i=0}^n \ ^{bi} Q_a$
Hence proved.

[The nine lines that follow are in a drawn frame: the first half of the proof done again, as the boxed note on the page before says.]
$n = \ ^{ak} Q_b \oplus 1$
$\therefore \ ^{ak} Q_b \le n \le \ ^{ak} Q_b + 1$
$\Rightarrow b \cdot {}^{ak}Q_{b} \le bn \le b \cdot {}^{ak}Q_{b} + b$
$\Rightarrow ak - r \le bn \le ak - r + b$ (where $r = \ ^{ak} R_b$)
$\Rightarrow k \le \frac{bn+r}{a}$ and $k \ge \frac{b(n-1)+r}{a}$
$\therefore \frac{b(n-1)+r}{a} \le k \le \frac{bn+r}{a}$
$\Rightarrow \frac{bn - (b-r)}{a} \le k \le \frac{bn+r}{a}$
or $\ ^{bn} Q_a \le k < \ ^{b(n+1)} Q_a$
This is the original condition

> **[Note]** The last step does not follow from the line before it. $a = 1$, $b = 3$, $k = 1$, $n = {}^{ak}Q_{b} + 1 = 1$: ${}^{bn}Q_{a} = 3 > k$, and equation (i) is false for this $n$. The condition ${}^{bn}Q_{a} \le k < {}^{b(n+1)}Q_{a}$ holds for exactly one $n$, namely ${}^{a(k+1)}Q_{b}$, which the notebook finds on the next page. Lean: `plus_one_not_always`, `original_condition_iff`.

---
[`page63.jpg`, right-hand page]

Corollary :- $a \sum_{i=1}^{k} {}^{ai}R_{b} + b \sum_{i=1}^{n} {}^{bi}R_{a}$
$= \frac{(ak - bn)^2 + a^2 k + b^2 n}{2}$
This can be obtained by multiplying both sides by $ab$ and using the relation $a \cdot {}^{bi}Q_{a} = bi - {}^{bi}R_{a}$.

To find $n$ in term of $k$ [underlined]
Let $n = f(k)$.
Case I :- Let $f(k) = n$ and $f(k+1) = n$
$\therefore \sum_{i=1}^{k} {}^{ai}Q_{b} + \sum_{i=1}^{n} {}^{bi}Q_{a} = kn \dots (i)$
and $\sum_{i=1}^{k+1} {}^{ai}Q_{b} + \sum_{i=1}^{n} {}^{bi}Q_{a} = n(k+1) \dots (ii)$
$\therefore \ ^{a(k+1)} Q_b = n$ (Subtracting (i) from (ii))

Case II :- If $f(k+1) = n+1$.
Since $\ ^{bn} Q_a \le k < \ ^{b(n+1)} Q_a$
and $\ ^{b(n+1)} Q_a \le k+1 < \ ^{b(n+2)} Q_a$
Hence, obviously $k < \ ^{b(n+1)} Q_a \le k+1$
or, $\ ^{b(n+1)} Q_a = k+1$
Now $\sum_{i=1}^{k+1} {}^{ai}Q_{b} + \sum_{i=1}^{n+1} {}^{bi}Q_{a} = (n+1)(k+1) \dots (iii)$
Subtracting (i) from (iii), we've
${}^{a(k+1)}Q_{b} + \ ^{b(n+1)} Q_a = k+1+n$
or $n = {}^{a(k+1)}Q_{b}$ ($\because \ ^{b(n+1)} Q_a = k+1$)

[`page64.jpg`, left-hand page]

Thus in both cases, $n = {}^{a(k+1)}Q_{b}$. [the formula is in a drawn box]

> **[Note]** With this $n$ the theorem needs $k < b-1$: at $k = b-1$ it fails ($a = 2$, $b = 3$, $k = 2$: $5 \neq 4$). See the note at the theorem.

Mutual remainder series ($<(a, b) R_m>$) [underlined]
$<(a, b) R>$ is called the mutual remainder series (M.R) such that $R_1 = b, R_2 = a$ and
$R_{m+1} = {}^{R_{m-1}}R_{R_m}$, if $m \ge 2$
$\therefore R_3 = \ ^b R_a, R_4 = \ ^a R_{(\ ^b R_a)}$ and so on.
Always $a \le b$
In a similar way, Mutual quotient series (M.Q) denoted by $<(a, b) Q>$ is defined as
$Q_1 = b, Q_2 = a$ and $Q_{m+1} = \ ^{R_{m-1}} Q_{R_m}, m \ge 2$
Thus $R_m Q_{m+1} + R_{m+1} = R_{m-1}$ [three small expressions are struck out in this line]
Obviously, M.R. series terminates after $R_m$ becomes $0$ after which it oscillates becoming $0$ and $HCF(a, b)$ again and again. Thus no. of terms in M-R series is $n$ if $R_n = HCF(a, b)$
$n \ge 2$, equality holds if $a = F(b)$

Now eq$^n$ (i) becomes,
$\sum_{i=1}^{k_1} {}^{R_2 i}Q_{R_1} + \sum_{i=1}^{k_2} {}^{(Q_3 R_2 + R_3) i}Q_{R_2}$
$= k_1 k_2$

---
[`page64.jpg`, right-hand page]

where $k_2 = \ ^{a(k_1+1)} Q_b$
Here $Q_3 R_2 + R_3$
$= a \cdot {}^{b}Q_{a} + {}^{b}R_{a} = b$
Now, let $S_m = \sum_{i=1}^{k_m} {}^{R_{m+1} i}Q_{R_m}$
where $k_m = \ ^{R_m (k_{m-1}+1)} Q_{R_{m-1}}$
$\therefore$ (i) becomes $S_1 + Q_3 \sum_{i=1}^{k_2} i + S_2 = k_1 k_2$
($\because {}^{(Q_3 R_2 + R_3) i}Q_{R_2} = Q_3 i + {}^{R_3 i}Q_{R_2}$)
$\Rightarrow S_1 + S_2 + Q_3 \frac{k_2 (k_2+1)}{2} = k_1 k_2 \dots (i)$
Similarly, we can write
$S_2 + S_3 + Q_4 \frac{k_3 (k_3+1)}{2} = k_2 k_3 \dots (ii)$
$S_3 + S_4 + Q_5 \frac{k_4 (k_4+1)}{2} = k_3 k_4 \dots (iii)$
$\dots$
$S_{n-2} + S_{n-1} + Q_n \frac{k_{n-1} (k_{n-1}+1)}{2} = k_{n-2} k_{n-1} \dots (n-2)$
where $R_n = 1$
Adding all the eq$^n$(s), we get
P.T.O

[`page65.jpg`, left-hand page]

$S_1 + S_{n-1} + 2 \sum_{i=2}^{n-2} S_i + \sum_{i=1}^{n-2} \left( Q_{i+2} \frac{k_{i+1}(k_{i+1}+1)}{2} \right)$
$= \sum_{i=1}^{n-2} (k_i k_{i+1})$
Now $S_{n-1} = \sum_{i=1}^{k_{n-1}} {}^{R_n i}Q_{R_{n-1}} = \sum_{i=1}^{k_{n-1}} {}^{i}Q_{R_{n-1}}$ ($\because R_n = 1$)
Now $i < R_{n-1} \Rightarrow {}^{i}Q_{R_{n-1}} = 0$
$\therefore S_{n-1} = 0$
$\therefore \langle S_1 \rangle = \langle \frac{1}{2} \sum_{i=1}^{n-2} [k_{i+1} (Q_{i+2}(k_{i+1}+1) + 2 k_i)] \rangle$ ... ① [in a drawn box]

> **[Note]** Each equation of the chain needs $k_m + 1 < R_m$ (see the note at the theorem), and $S_{n-1} = 0$ needs $k_{n-1} < R_{n-1}$. Neither is stated and both can fail. $a = 5$, $b = 8$, $k_1 = 6$: formula ① gives an odd number ($61$) for the even sum $\sum_{i=1}^{6} {}^{5i}Q_{8} = 10$. $a = 8$, $b = 13$, $k_1 = 6 = \frac{b-1}{2}$: the last equation reads $5 = 4$ and $S_5 = 1$; the two errors cancel in parity and ① is right. For $k_1 = \frac{b-1}{2}$, the case used below, formula ① was right in every case tried by computer (odd $b < 400$). Lean: `formula_1_fails`, `two_errors_cancel`.

This is an expression for $\langle \sum_{i=1}^{k_1} {}^{ai}Q_{b} \rangle$
Putting $k_1 = \frac{q-1}{2}$, $b = q$, $a = r$, we get
$\langle \sum_{i=1}^{\frac{q-1}{2}} {}^{ri}Q_{q} \rangle = S$ where $S =$ RHS of ① [a $\frac{1}{2}$ is struck out before $S$]
$\therefore q^{\frac{P-1}{2}} R_P = (-1)^{\frac{(q-1)(2P+q-1)}{8} + \frac{r(q^2-1)}{8} + S}$ [in a drawn box]
where $S$ is as above
Also $\sum_{i=1}^{\frac{q-1}{2}} {}^{Pi}Q_{q} + \sum_{i=1}^{\frac{P-1}{2}} {}^{qi}Q_{P} = \frac{(P-1)(q-1)}{4}$
Now, $q^{\frac{P-1}{2}} R_P = (-1)^{\frac{(q-1)(P+q)}{4} + \sum_{i=1}^{\frac{q-1}{2}} {}^{Pi}Q_{q}}$
$= (-1)^{\frac{(q-1)(P+q)}{4} + \sum_{i=1}^{\frac{P-1}{2}} {}^{qi}Q_{P} - \frac{(q-1)(P-1)}{4}}$

---
[`page65.jpg`, right-hand page]

$= (-1)^{\frac{(q-1)(q+1)}{4} + S}$
where, $S = \sum_{i=1}^{\frac{P-1}{2}} {}^{qi}Q_{P}$
$\because \frac{q^2-1}{4}$ is always even.
$\therefore q^{\frac{P-1}{2}} R_P = (-1)^{\sum_{i=1}^{\frac{P-1}{2}} ({}^{qi}Q_{P})}$ [in a drawn box]
To prove :- $q^{\frac{P-1}{2}} R_P = (-1)^{\frac{P^2-1}{8} + \sum_{i=1}^{\frac{P-1}{2}} ({}^{qi}R_{P})}$ for all $0 < q < P$ [the formula is in a drawn box]

Proof :-
Case I: If $q$ is odd,
LHS $= q^{\frac{P-1}{2}} R_P = (-1)^{\sum_{i=1}^{\frac{P-1}{2}} {}^{qi}Q_{P}}$
(From here on, we'll write $\sum_{i=1}^{\frac{P-1}{2}}$ as $\sum$ only)
$= (-1)^{P \cdot \sum {}^{qi}Q_{P}} = (-1)^{q \sum i + \sum {}^{qi}R_{P}}$
$= (-1)^{\frac{P^2-1}{8} + \sum {}^{qi}R_{P}}$ = R.H.S

Case II: If $q$ is even,
we've $P-q$ is odd.
Also, LHS $= q^{\frac{P-1}{2}} R_P = (P-q)^{\frac{P-1}{2}} R_P \cdot (-1)^{\frac{P-1}{2}}$
$= (-1)^{\frac{P-1}{2} + \frac{P^2-1}{8} + \sum {}^{(P-q)i}R_{P}}$
$= (-1)^{\frac{P(P-1)}{2} + \frac{P^2-1}{8} + P \sum (1) + \sum {}^{qi}R_{P}}$
$= (-1)^{\frac{P(P-1)}{2} + \frac{P^2-1}{8} + \frac{P(P-1)}{2} + \sum {}^{qi}R_{P}}$
$= (-1)^{\frac{P^2-1}{8} + \sum {}^{qi}R_{P}}$
$=$ RHS
Hence proved for all $q \in [1, P-1]$

[`page66.jpg`, left-hand page]

[A note in a drawn box at the head of the left-hand page. It is the note to the star at "$n^*$" below.]

* $n = \frac{q-1}{2}$, if $q$ is odd
$= \frac{q}{2}$, if $q$ is even
$= {}^{q}Q_{2}$

Also, $(-1)^{\frac{P^2-1}{8} + \sum {}^{qi}R_{P}}$
$= (-1)^{\frac{P^2-1}{8} + q \sum i - P \cdot \sum {}^{qi}Q_{P}}$
$= (-1)^{(\frac{P^2-1}{8})(q-1) + \sum {}^{qi}Q_{P}}$ [in a drawn box]
$= (-1)^{\frac{(q-1)(P^2-1)}{8} + \frac{(P-1)n}{2} + \sum_{i=1}^{n} {}^{Pi}Q_{q}}$ [in a drawn box]
where $n^* = {}^{q(\frac{P+1}{2})}Q_{P}$

Any of these expressions can be used to find $q^{\frac{P-1}{2}} R_P$.

☆ To prove If $2^{\frac{P-1}{2}} R_P = -1$, ${}^{2}N_{P} = P-1$ [a large cross is drawn after this line]

> **[Note]** The claim is false, and the notebook's cross withdraws it. $P = 43$: $2^{21}$ leaves the remainder $42$ and $2^{14}$ leaves the remainder $1$, so ${}^{2}N_{43} = 14$. The attempt that follows shows only that $\frac{P-1}{{}^{2}N_{P}}$ is odd, and stops in Case I. Lean: `claim_false`, `order_has_full_power_of_two`.

Proof: We know, if $m^{\frac{P-1}{2}} R_P = P-1$, then ${}^{m}N_{P} \neq P-1$ only if ${}^{m}N_{P} = 2^a q$, $q$ is odd and $\frac{P-1}{2^a}$ is odd, i.e. ${}^{P-1}E_{2} = a$
This is because ${}^{m}N_{P} = F(P-1)$. $\therefore$ If ${}^{m}N_{P} = 2^a q$, $2^a q = F(P-1)$ or $q = F(\frac{P-1}{2^a})$. Now Since $2^{\frac{P-1}{2}} R_P = P-1$, ${}^{2}N_{P} \neq F(\frac{P-1}{2})$, i.e. $2^a q \neq F(\frac{P-1}{2})$ [a few symbols are struck out after "Now"]
This is possible only if $2^a \neq F(\frac{P-1}{2})$ as $q = F(\frac{P-1}{2})$.
$\therefore \frac{P-1}{2^a}$ is odd.
Now, $2^{\frac{P-1}{2}} R_P = (-1)^{\frac{P^2-1}{8}}$.
If LHS $= P-1$, then $\frac{P^2-1}{8} = \frac{(P-1)(P+1)}{8}$ is odd
Let $P \oplus 1 = 4a$ $\therefore a$ is odd.
Case I: If $\oplus = +$, then
$4 \neq F(P-1)$

---
[`page66.jpg`, right-hand page]

$\therefore \frac{P-1}{2}$ is odd. Thus ${}^{P-1}E_{2} = 1$ [in a drawn box]
☆ $\triangle_{P}({}^{\frac{P-1}{2}}C_{n}) = \triangle_{P}(\frac{(-1)^n}{2^{2n-1}} \cdot {}^{2n-1}C_{n-1}) = \triangle_{P}(\frac{(-1)^n}{2^{2n}} {}^{2n}C_{n})$
Proof :- LHS $= \triangle_{P}(\frac{(\frac{P-1}{2}) (\frac{P-3}{2}) \dots (\frac{P+1-2n}{2})}{\lfloor n})$
$= \triangle_{P}(\frac{1}{2^n} \cdot \frac{(P-1)(P-3) \dots (P+1-2n)}{\lfloor n} \cdot \frac{(P-2)(P-4) \dots (P-2n)}{(-1)^n 2 \cdot 4 \dots (2n)})$
$= \triangle_{P}(\frac{(-1)^n}{2^{2n}} \cdot \frac{\lfloor (P-1)}{\lfloor (P-2n-1) (\lfloor n)^2}) = \triangle_{P}(\frac{(-1)^n \lfloor 2n \lfloor (P-1)}{2^{2n} \lfloor 2n \lfloor (P-2n-1) (\lfloor n)^2})$
$= \triangle_{P}(\frac{(-1)^{n+2n}}{2^{2n}} {}^{2n}C_{n}) = \triangle_{P}(\frac{(-1)^n}{2^{2n}} {}^{2n}C_{n})$
Hence proved.

☆ To prove : $\langle \sum_{i=1}^{\frac{P-1}{2}} {}^{ai}R_{P} + \sum_{i=1}^{\frac{P-1}{2}} {}^{bi}R_{P} \rangle = \langle \sum_{i=1}^{\frac{P-1}{2}} {}^{abi}R_{P} + \frac{P^2-1}{8} \rangle$
Proof: Let $\phi({}^{ai}R_{P} > \frac{P-1}{2}) = t_1$, $\phi({}^{bi}R_{P} > \frac{P-1}{2}) = t_2$
where $1 \le i \le \frac{P-1}{2}$ [the 1 is written over another sign]
and $\phi(x)$ denotes no. of times $x$ occurs.
Now $\langle \sum {}^{ai}R_{P} \rangle = \langle t_1 + \frac{P^2-1}{8} \rangle$, $\langle \sum {}^{bi}R_{P} \rangle = \langle t_2 + \frac{P^2-1}{8} \rangle$
Now, $\sum {}^{abi}R_{P} = \sum {}^{a({}^{bi}R_{P})}R_{P}$
if ${}^{bi}R_{P} > \frac{P-1}{2}$, we can write
P.T.O.

[`page67.jpg`, left-hand page]

${}^{a({}^{bi}R_{P})}R_{P} = P - {}^{a(P - {}^{bi}R_{P})}R_{P}$
where $P - {}^{bi}R_{P} \le \frac{P-1}{2}$
Since $\phi({}^{bi}R_{P} > \frac{P-1}{2}) = t_2$, we can write
$\langle \sum {}^{a({}^{bi}R_{P})}R_{P} \rangle = \langle t_2 + \sum {}^{ai}R_{P} \rangle$
$= \langle t_2 + t_1 + \frac{P^2-1}{8} \rangle$
$= \langle t_1 + \frac{P^2-1}{8} + t_2 + \frac{P^2-1}{8} + \frac{P^2-1}{8} \rangle$
$= \langle \sum {}^{ai}R_{P} + \sum {}^{bi}R_{P} + \frac{P^2-1}{8} \rangle$
Hence the result.

Important result :- $\triangle_{a}(|A|)$ where $A$ is a square matrix, is given by ["is" is inserted]
$\triangle_{a}(|\langle a_n \rangle|) = \triangle_{a}(|\langle \triangle_{a}(a_n) \rangle|)$
e.g. If $A = \begin{bmatrix} p & q \\ r & s \end{bmatrix}$
then $\triangle_{a}(|A|) = \triangle_{a}(\begin{vmatrix} p & q \\ r & s \end{vmatrix})$
$= \triangle_{a}(\begin{vmatrix} \triangle_{a}(p) & \triangle_{a}(q) \\ \triangle_{a}(r) & \triangle_{a}(s) \end{vmatrix})$

---
[`page67.jpg`, right-hand page]

[In the top margin of the right-hand page. It is the footnote to the star at "$HCF(a, b)^*$" below.]

* $n$ must be the smallest no. satisfying it.

# Chapter-8
# Mutual Remainder Series ($M \cdot R$)
The definition is already given.
→ $M \cdot R$ series is a series such that its terms are denoted $R_n$ given by
$R_1 = a, R_2 = b$ $(a > b)$ $(a, b > 0)$
and $R_n = R_{n-2} \% R_{n-1}$, for $n > 2$

$M \cdot Q$ (mutual Quotient) series is a related series defined by $Q_1 = a, Q_2 = b$ and $Q_n = {}^{R_{n-2}}Q_{R_{n-1}}$
$\therefore R_{n-2} = R_{n-1} Q_n + R_n$
or, $Q_n = \frac{R_{n-2}-R_n}{R_{n-1}}$, or $Q_{n+1} = \frac{R_{n-1}-R_{n+1}}{R_n}$

It can be noted that this series is not indefinite
If $R_n = HCF(a, b)^*$ then no. of terms of M.R. denoted by $\phi(M \cdot R(a, b)) = n$
(As told earlier $\phi(x)$ denotes no. of terms/times $x$ occurs/~~or~~ continues).
It is obvious that $R_n > R_m$, if $n < m$
Also $R_n \neq 0$ for $1 \le n \le \phi(M \cdot R)$ [a symbol is struck out before the 1]
From here on, $\phi(M \cdot R(a, b))$ will be denoted by $\phi(a, b)$.

Properties of $R_n$
1. $R_n > R_m$, if $m > n$
2. $R_n \neq 0$, for $n \in [1, \phi(a, b)]$

[`page68.jpg`, left-hand page]

3. $\triangle_{R_n}(R_{n-1}) = \triangle_{R_n}(R_{n+1})$
Since $R_{n+1} = {}^{R_{n-1}}R_{R_n}$
$\therefore \triangle_{R_n}(R_{n+1}) = \triangle_{R_n}(R_{n-1})$
$\therefore R_n = F(R_{n-1} - R_{n+1})$

4. In a small range, $\phi(a, b)$ is maximum, if $a=F_k$ and $b=F_{k-1}$. The series is given in this case as $\{F_k, F_{k-1}, F_{k-2}, \dots, 3, 2, 1\}$
It can be seen easily that $M \cdot Q$ series is given by $\{F_k, F_{k-1}, 1, 1, \dots, 1, 1\}$
Since $1 < \frac{F_k}{F_{k-1}} < 2$, if $k > 2$

> **[Note]** At $k = 3$ the ratio is $\frac{F_3}{F_2} = 2$, so the bound holds for $k > 3$. Nothing depends on it: $\frac{F_3}{F_2}$ is not one of the quotients of the series. Lean: `fib_ratio`, `fib_ratio_fails_at_three`.

5. If $\frac{c}{a} = \frac{d}{b} \in$ ~~$Z$~~ $N$, then $\phi(a, b) = \phi(c, d)$
In this case $R_n(c, d) = \frac{c}{a} R_n(a, b)$
$\therefore R_{\phi(c, d)} = HCF(c, d) = \frac{c}{a} R_{\phi(a, b)} = \frac{c}{a} HCF(a, b)$

6. $HCF(R_m, R_n)$ is constant for $1 \le m, n \le \phi(a, b)$ and $m \neq n$

> **[Note]** False for terms that are not neighbours. For $a = 8$, $b = 5$ the series is $8, 5, 3, 2, 1$, and $HCF(R_1, R_4) = HCF(8, 2) = 2$ while $HCF(R_1, R_2) = 1$. True for neighbours: $HCF(R_n, R_{n+1}) = HCF(a, b)$ for $1 \le n < \phi(a, b)$. Lean: `property_6_as_written_false`.

7. If $b=F(a)$, $\phi(a, b) = 2$

---
[`page68.jpg`, right-hand page]

Now for a given $b$, $a$ can attain any values from $b+1$ to $\infty$. But it is interesting to know that $\phi(a, b)$ starts repeating after the fixed interval $b$, i.e. $\phi(b+m, b) = \phi(2b+m, b) = \phi(3b+m, b)$ and so on.
It is because $R_3$ in all the case is same $= \ ^m R_b$
So the series $<\phi(a, b)>$ where $a$ varies from $b+1$ to $2b$ is ~~called~~ denoted as $<\phi(b)>$

Properties of $<\phi(b)>$
1. $\phi(b+1, b) = 3$, if $b > 1$
Proof: $R_1 = b+1, R_2 = b \Rightarrow R_3 = \ ^{b+1} R_b = 1$
$= HCF(b, b+1)$.
$\therefore \phi(b+1, b) = 3$ ($\because R_n = HCF(a, b) \Rightarrow \phi(a, b) = n$)

2. $\phi(2b-1, b) = 4$, if $b > 2$
Proof: $R_1=2b-1, R_2=b \Rightarrow R_3 = \ ^{2b-1} R_b = b-1 \neq 1, \text{if } b > 2$
$\Rightarrow R_4 = \ ^b R_{b-1} = 1 = HCF(2b-1, b)$
$\therefore \phi(2b-1, b) = 4$

3. $\phi(2b, b) = 2$, if $b \ge 1$
Proof: $R_1 = 2b, R_2 = b = HCF(2b, b)$ $\therefore \phi(2b, b) = 2$

4. $\phi(b+m, b) = \phi(b, m) + 1$, if $1 \le m < b$, $m \in [1, b)$ [the $<$ is written over a $\le$; "$m \in [1, b)$" is added at the edge of the page]
Proof: $R_1 = b+m, R_2 = b \Rightarrow R_3 = \ ^{b+m} R_b = m$
$\therefore R_2(b+m, b) = R_1(b, m)$
$\Rightarrow R_3(b+m, b) = R_2(b, m)$ and so on.

[`page69.jpg`, left-hand page]

Also $HCF(b+m, b) = HCF(m, b) = HCF(b, m)$
$\therefore$ if $R_n(b+m, b) = HCF(b+m, b)$
$R_{n-1}(b, m) = HCF(b, m)$
or $\phi(b, m) = n-1 = \phi(b+m, b)$

> **[Note]** The page ends the line at $\phi(b+m, b)$. A "$- 1$" is missing after it: $\phi(b+m, b) = n$, and the line should read $\phi(b, m) = n-1 = \phi(b+m, b) - 1$, as Property 4 says.

Note - 1) By knowing the $<\phi(b)>$ completely we can determine $\phi(a, b)$ for all values of $a > b$, by the formula
$\phi(a, b) = \phi(b+r, b)$
where $r = \ ^a R_b$
Proof: $HCF(a, b) = HCF(b+r, b)$
And $R_3(a, b) = R_3(b+r, b) = r$. Q.E.D.
Here we may note that $\phi(m, b) = \phi(n, b)$ iff $^m R_b = \ ^n R_b$.

> **[Note]** "Only if" is false: $\phi(7, 5) = \phi(9, 5) = 4$, and $7$ and $9$ leave different remainders on division by $5$. "If" is right. Lean: `note_1_iff_false`.

2) If we know $<\phi(b)>$ for $1 \le b \le m$ (say) then $<\phi(m+1)>$ can be completely known.
As, $\phi(m+1+r, m+1)$ where $1 \le r \le m+1$
$= \phi(m+1, r) + 1$
For $r=1$ to $m$, $\phi(m+1, r)$ is known as we know $<\phi(r)>$, $\phi(m+1+r, m+1)$ is also known. Again for $r=m+1$
$\phi(2(m+1), m+1) = 2$ (known)
$\therefore <\phi(m+1)>$ is completely known.

---
[`page69.jpg`, right-hand page]

Chapter 5 contd.
$\therefore \triangle_{P}(c) = \triangle_{P}(m)$
Now from (2) $\triangle_{P}((a+b)(k(a+b)+Pb^{P-1})) = \triangle_{P}(c^P)$
$\Rightarrow \triangle_{P}(m^P (k m^P + P b^{P-1})) = \triangle_{P}(c)$
$\Rightarrow \triangle_{P}(m \cdot k m) = \triangle_{P}(c) = \triangle_{P}(m)$
$\Rightarrow \triangle_{P}(k) = \triangle_{P}(\frac{1}{m}) = \triangle_{P}(m^{P-2})$
To be contd.

☆ To prove, if $P$ is a prime no. and $P = F(c^2+d^2)$, then $4 = F(P-1)$ [a symbol is struck out before the 4]

> **[Note]** Two conditions are left out. It is false for $P = 2$ ($2 = F(1^2 + 1^2)$), and when $P$ is a factor of both $c$ and $d$ ($P = 3$, $c = d = 3$). With $P > 2$ and $P \neq F(c)$ it is true. Lean: `four_dvd_pred`.

Proof: $P = F(c^2+d^2)$
$= F(c^4-d^4)$
$\therefore 4 = F(P-1)$

☆ If $m = {}^{an}Q_{b}$
then,
${}^{bm}Q_{a} < n \le {}^{b(m+1)}Q_{a}$, where $a < b$ [a sign is struck out before the $<$]

> **[Note]** The strict sign on the left needs $r > 0$: with $a = 2$, $b = 4$, $n = 2$ we get $m = 1$ and ${}^{bm}Q_{a} = 2 = n$. The step "$\frac{bm+r}{a} > \frac{bm}{a}$" fails when $r = 0$. True with $\le$, or when $b$ is not a factor of $an$. Lean: `strict_bound_fails`.

Proof :- $m = {}^{an}Q_{b}$
$\therefore bm = an - {}^{an}R_{b}$
Let ${}^{an}R_{b} = r$. $\therefore an = bm + r$
$\Rightarrow n = \frac{bm+r}{a} > \frac{bm}{a} \ge {}^{bm}Q_{a}$
Also $\because r < b$, $n = \frac{bm+r}{a} < \frac{b(m+1)}{a}$
As $n \in N$
$\therefore n \le {}^{b(m+1)}Q_{a}$
$\therefore {}^{bm}Q_{a} < n \le {}^{b(m+1)}Q_{a}$

[`page70.jpg`, left-hand page]

To prove Relativistic energy of a body of rest mass $m_0$ is given by
$E = \sqrt{m_0^2 c^4 + p^2 c^2}$
Proof: We've $E = m c^2$
$= \frac{m_0 c^2}{\sqrt{1 - \frac{v^2}{c^2}}} = \frac{m_0 c^3}{\sqrt{c^2 - v^2}}$
RHS $= \sqrt{m_0^2 c^4 + p^2 c^2}$
$= \sqrt{m_0^2 c^4 + (m v)^2 c^2}$
$= \sqrt{m_0^2 c^4 + (\frac{m_0 v}{\sqrt{1-\frac{c^2}{v^2}}})^2 c^2}$

> **[Note]** On the page the fraction under the inner root is $\frac{c^2}{v^2}$: a slip of the pen for $\frac{v^2}{c^2}$, which the page has four lines above. The next line is right.

$= \sqrt{m_0^2 c^4 + \frac{m_0^2 c^4 v^2}{c^2 - v^2}}$
$= m_0 c^2 \sqrt{1 + \frac{v^2}{c^2-v^2}}$
$= \frac{m_0 c^3}{\sqrt{c^2-v^2}}$
$=$ L.H.S
Hence proved.

---
[`page70.jpg`, right-hand page]

Series - Let $a_1, a_2, \dots, a_k$ are arbitrary real constants and $f$ be a function from $N \to R$. Also let for $m > k, m \in N$ ["real" is inserted with a caret]
$a_m$ is defined as
$a_m = \sum_{i=1}^k a_i + \sum_{i=k+1}^{m-1} f(i) a_i$
To find the expression for $a_n$ in terms of $n$ and $f(n)$ only, we assume
$b_i = \frac{a_i}{f(i)}$ if $1 \le i \le k$
Since $a_i$ is arbitrary, $b_i$ is also arbitrary and can be replaced by $a_i$ for the time being
Then
$a_n = \sum_{i=1}^{n-1} f(i) a_i$
$= f(n) a_{n-1} + \sum_{i=1}^{n-2} f(i) a_i$
$= (f(n)+1) \sum_{i=1}^{n-2} f(i) a_i$ ($\because a_{n-1} = \sum_{i=1}^{n-2} f(i) a_i$)
Similarly, $a_n = (f(n)+1)(f(n-1)+1) \sum_{i=1}^{n-3} f(i) a_i$

> **[Note]** In this line and the two before it the arguments of $f$ are one too large: the last term of $\sum_{i=1}^{n-1} f(i) a_i$ is $f(n-1) a_{n-1}$, so the lines should have $f(n-1) a_{n-1}$, $(f(n-1)+1)$ and $(f(n-1)+1)(f(n-2)+1)$. The result below has the right range, $i = k+1$ to $n-1$. (The lower limit $i = k+1$ in the definition and the upper limit $n-3$ here are on the page.)

Continuing as above we find
$a_n = [\prod_{i=k+1}^{n-1} (f(i)+1)] (f(1)a_1 + f(2)a_2 + \dots + f(k)a_k)$
Now ~~$f(i)a_i = b_i$~~ $f(i)a_i$ can be replaced by original $a_i$ for $1 \le i \le k$.
$\therefore a_n = \prod_{i=k+1}^{n-1} (f(i)+1) \sum_{i=1}^k a_i$

[`page71.jpg`, left-hand page]

[In the top margin of the left-hand page. It is the footnote to the star at "$f(m)f(n)^*$" below.]

* $m, n$ must be coprime to satisfy the condition.

If $k=1, a_1=1$ ~~then~~ and
$f(x) = x-k-1$, ~~then~~ $= x-2$, then
$a_n = \lfloor (n-2)$

☆ To prove that if $a, b \in Z$ then there exists $x, y \in Z$ such that $ax+by = HCF(a, b)$
Proof: Let $HCF(a, b) = k$
$\Rightarrow HCF(\frac{a}{k}, \frac{b}{k}) = 1$
Let $\frac{a}{k} = p, \frac{b}{k} = q$
Now we know if $m = p^2+q^2$ then there is a integer $y \in Z$ such that $m = F(1+y^2)$
$\therefore$ let $\frac{1+y^2}{p^2+q^2} =$ ~~$x^2+y^2$~~ $r^2+s^2$
then $1 = pr+qs$, $y = ps-qr$
or there exists two integers $r, s \in Z$
such that $HCF(p, q) = pr+qs$
i.e. $HCF(a, b) = ar+bs$

> **[Note]** The proof does not hold. From $(pr+qs)^2 + (ps-qr)^2 = (p^2+q^2)(r^2+s^2) = 1 + y^2$ it does not follow that $pr + qs = \pm 1$: with $p = 4$, $q = 7$, $y = 8$ ($65 = F(65)$) we get $r^2 + s^2 = 1$, and none of $4r + 7s$, $4s - 7r$ is $\pm 1$. The $y$ that works is the one that comes from a pair $r, s$ with $pr + qs = 1$, which is what is to be proved. The theorem is true. Lean: `step_4_fails`.

Theorem (Not mine but proof is mine)
If $f(n)$ is a function of $n \in N$, such that $f(mn) = f(m)f(n)^*$, i.e. $f$ is a multiplicative function, then
$F(n) = \sum_{d|n} f(d)$ is also multiplicative.

---
[`page71.jpg`, right-hand page]

Proof: - Let $m, n$ be two relatively prime nos. Then $f(mn) = f(m)f(n)$
Let $F(n) = \sum_{d|n} f(d)$
$\therefore F(m)F(n) = \sum_{d|m} f(d) \sum_{d|n} f(d)$
$= \sum_{d_1|m,\ d_2|n} f(d_1) f(d_2)$ [a bit is struck out under the sign]
$= \sum_{d_1|m, d_2|n} f(d_1 d_2)$ ( $\because f(x)f(y) = f(xy)$ )
Now $d_1|m, d_2|n \Rightarrow d_1 d_2 | mn$. Since all possible combinations of $d_1, d_2$ are present in summation, $d_1 d_2$ explores all the factors of $mn$. If $d = d_1 d_2$, then $RHS = \sum_{d|mn} f(d)$
$= F(mn)$
Hence $F(m)F(n) = F(mn)$. Hence $F$ is also multiplicative.

[The lines under the heading are crossed out on the page with slanting strokes; the theorem is stated afresh on the next page.]

☆ Very important theorem
~~If $n$ elements are to be distributed among $m$ groups ($m < n$) such that $i^{th}$ group has $n_i$ elements then no. of ways of d~~ [the sentence breaks off]

[`page72.jpg`, left-hand page]

Consider the eq$^n$ $\sum_{i=1}^m x_i = n$ $(m \le n)$
Then if $<m_i>$ are the solution of the eq$^n$
then $\sum_{\text{all solutions}} \frac{\lfloor n}{\prod_{i=1}^{m} \lfloor (m_i)} = m^n$ ... (i) [a symbol is struck out before $m^n$]
Proof :- Let $m_1, m_2, \dots, m_m$ be a solution set. We observe that
$m_1, m_2, \dots, m_{m-1}$ is a solution set
of $n - m_m$ as $\sum m_i = n$
Let $P(m)$ be (i).
We observe that for $m=1$, $m_1 = n$ ($\because m \le n$)
No of solution $= 1$
$\therefore$ LHS $= \frac{\lfloor n}{\lfloor m_1} = 1 = 1^n =$ RHS
$\therefore P(1)$ is true.
Let $P(m)$ be true, $m \in N, m \le n$
We've to prove, $P(m+1)$ be true.
~~LHS $= \sum_{\text{all solutions}}$~~ [a start, scribbled out on the page] We shall denote eq$^n$
$\sum_{i=1}^m x_i = n$ as $E(m, n)$
LHS $= \sum_{\text{all sol}^n \text{ of } E(m+1, n)} \frac{\lfloor n}{\prod_{i=1}^{m+1} \lfloor (m_i)}$

---
[`page72.jpg`, right-hand page]

$= \sum_{i=0}^n \frac{\lfloor n}{\lfloor i} \sum_{\text{all sol}^n \text{ of } E(m, n-i)} \frac{1}{\prod \lfloor (m_j)}$
$= \sum_{i=0}^n \frac{\lfloor n}{\lfloor i \lfloor (n-i)} \sum_{\text{all sol}^n \text{ of } E(m, n-i)} \frac{\lfloor (n-i)}{\prod \lfloor (m_j)}$
$= \sum_{i=0}^n {}^{n}C_{i} m^{n-i}$ ($\because P(m)$ is assumed to be true) [an expression is struck out before ${}^{n}C_{i}$]
$= (m+1)^n$
$=$ RHS
Hence $P(m+1)$ is also true.
Hence $P(m)$ is true $\forall m \in N$. Q.E.D

Note :-
1) This is also the no. of ways of distributing $n$ distinct elements into $m$ groups, a group containing 0 to $n$ elements in it. ["distinct" is inserted above the line]
2) ~~Also it is the no. of ways of distributing $n$ distinct elements into one or more groups, each group containing atleast one element in it.~~ [crossed out on the page with large crosses]

☆ To prove if $f(a) = f'(a) = f''(a) \dots = f^{(n)}(a) = 0$
where $n = \infty$, then
$f(x) = 0$ $\forall x \in \text{Domain}(f)$

> **[Note]** False as stated: the function equal to $e^{-1/x}$ for $x > 0$ and to $0$ for $x \le 0$ has every derivative equal to $0$ at $0$ and is not zero. In the proof L'Hospital's rule is used without the limit of $\frac{f^{n}}{f^{n-1}}$ being known to exist, and "$l$ is undefined" is taken to give a derivative that is not zero. True for functions equal to their Taylor series near $a$. Lean: `all_derivatives_zero_does_not_force_zero`.

Proof
Consider the function $g(x) = \log f(x)$. ["$g(x) =$" is inserted above the line]
Clearly $g(x)$ is not continuous at $x=a$ and hence not differentiable at $x=a$

[`page73.jpg`, left-hand page]

Hence $\text{lt}_{x \to a} \frac{d}{dx} (\log f(x))$ is undefined [a "log" is struck out before $\frac{d}{dx}$]
But if $l$ is the above limit, we've
$l = \text{lt}_{x \to a} \frac{f'(x)}{f(x)} = \text{lt}_{x \to a} \frac{f''(x)}{f'(x)} = \dots = \text{lt}_{x \to a} \frac{f^{n}(x)}{f^{n-1}(x)}$
by L'Hospital's theorem, such that
$f(a) = f'(a) = \dots f^{n-1}(a) = 0$.
But since $l$ is undefined, there exists a
no. $n \in R$ such that $f^{n}(a) \neq 0$. ~~If $n = \infty$,~~

> **[Note]** The page has $n \in R$; a whole number is meant ($n \in N$).

~~we get~~ This contradicts our assumption.

Chapter 5 Contd.
☆ Theorem   If $q \equiv \frac{m^{n}-1}{P} \pmod P$
where $n = {}^{m}N_{P}$, $q_0 \equiv \frac{m^{a}-r}{P} \pmod P$, $0 \le r < P$
then if $q_k \equiv \frac{m^{a+kn}-r}{P} \pmod P$,
$q_k \equiv (q_0 + rkq) \bmod P$

Proof: $\triangle_{P}(q_k) = \triangle_{P}(\frac{m^{a+kn}-r}{P})$
and, $\triangle_{P}(q_0) = \triangle_{P}(\frac{m^a-r}{P})$
$\therefore \triangle_{P}(q_k - q_0) = \triangle_{P}(m^a (\frac{m^{kn}-1}{P}))$
$= \triangle_{P}(r (\frac{m^{kn}-1}{P}))$

---
[`page73.jpg`, right-hand page]

Now to prove $\triangle_{P}(\frac{m^{kn}-1}{P}) = \triangle_{P}(kq)$
let $P(k)$ denote the statement. Obviously,
$P(1)$ is true. Let $P(a)$ be true.
$\therefore \triangle_{P}(\frac{m^{an}-1}{P}) = \triangle_{P}(aq)$
Now, let $\triangle_{P}(\frac{m^{(a+1)n}-1}{P}) = \triangle_{P}(q_1)$.
$\therefore \triangle_{P}(\frac{m^{(a+1)n}-m^{an}}{P}) = \triangle_{P}(q_1 - aq)$
$\Rightarrow \triangle_{P}(q_1 - aq) = \triangle_{P}(m^{an} (\frac{m^n-1}{P}))$
$= \triangle_{P}(1 \cdot q)$
$\Rightarrow \triangle_{P}(q_1) = \triangle_{P}((a+1)q)$
$\therefore P(a+1)$ is also true. $\therefore P(k)$ is true $\forall k \in N$.
$\therefore \triangle_{P}(q_k - q_0) = \triangle_{P}(rkq)$
$\Rightarrow \triangle_{P}(q_k) = \triangle_{P}(q_0 + rkq)$
Hence proved.

Remark
1) It means that $q_0, q_1, \dots$ constitute an
A.P. with first term $q_0$ and common diff. $r q$.
2) Every no. $b$ can be expressed as
$b = n [\frac{b}{n}] + \ ^b R_n$
let $[\frac{b}{n}] = k, \ ^b R_n = r \Rightarrow b = n k + r$
$\therefore \frac{m^b - r_b}{P} \equiv [\frac{m^r - r_b}{P} + r_b k (\frac{m^n-1}{P})] \pmod P$

[`page74.jpg`, left-hand page]

[In the top margin of the left-hand page. It is the footnote to the star at "$P(a)^*$" below.]

* $P(a)$ denotes no. of primes before $a$ (included).

or, $[\frac{m^b}{P}] \equiv ([\frac{m^r}{P}] + R_r k [\frac{m^n}{P}]) \pmod P$ [the subscript of $R$ is written over another letter]
Or, $\frac{m^b - m^r}{P} \equiv (R_r k [\frac{m^n}{P}]) \pmod P$
To be contd.

# Chapter - 9
# Coprime Numbers
From my previous diary, we know that
$P(a)^* \approx a \prod_{i=1}^{P(\sqrt{a})} (1-\frac{1}{P_i}) + P(\sqrt{a})$
Since this is an approximation, we can add a no. $f(a)$ so that
$f(a) + P(a) = a \prod_{i=1}^{P(\sqrt{a})} (1-\frac{1}{P_i}) + P(\sqrt{a})$ [a "$+ f(a)$" is struck out after it]
Thus $f(a)$ denotes the deviation of R.H.S from $P(a)$. Hence $\frac{f(a)}{a}$ gives the relative deviation of R.H.S from $P(a)$ w.r.t $a$.
$\frac{f(a)}{a}$ is denoted by $d(a)$ and is given by
$d(a) = \prod_{i=1}^{P(\sqrt{a})} (1-\frac{1}{P_i}) - \frac{P(a) - P(\sqrt{a})}{a}$
Replacing $a$ by $x$, we get $d(x)$ is a function of $x$ from $R^+ \to Q^+$

> **[Note]** $d$ takes negative values, so the range is $Q$: $d(61) = \frac{8}{35} - \frac{14}{61} = -\frac{2}{2135}$. Lean: `d_sixty_one`.

and is given by

---
[`page74.jpg`, right-hand page]

$d(x) = \prod_{i=1}^{P(\sqrt{x})} (1-\frac{1}{P_i}) - \frac{P(x) - P(\sqrt{x})}{x}$
Properties :-
1) $d(x)$ is continuous in its domain and differentiable if $x \neq P^2$, $P$ is a prime no.

> **[Note]** $P(x)$ changes at every prime $x$, so $d$ is not continuous there: $d(y) = \frac{1}{2} - \frac{1}{y}$ on $(4, 5)$ and $d(5) = \frac{1}{10}$. For the same reason it is not monotonically increasing for $x > 4$, as is said below: $d(\frac{9}{2}) = \frac{5}{18} > d(5)$. The notebook corrects the first part itself later in this volume ("In Property 1, there will be a change … If $x \neq P$ and $x \neq P^2$, then $d(x)$ is continuous and differentiable"); the claim of monotonicity is not withdrawn there. Lean: `not_continuousAt_five`, `not_monotone_after_four`.

Proof: ~~That $d(x)$ is continuous everywhere in its domain is clear, as $x > 0$~~ [crossed out on the page]
Differentiability :-
$\frac{d}{dx} (d(x)) = d'(x) = \text{lt}_{h \to 0} \frac{d(x+h) - d(x)}{h}$
Case I: $x \neq P^2$
Since $x \neq P^2, \sqrt{x} \neq P$
Now, in the vicinity of $x$ and $\sqrt{x}$ both left and right of them, $P(x)$ and $P(\sqrt{x})$ remains constant and so $\prod_{i=1}^{P(\sqrt{x})} (1-\frac{1}{P_i})$ is constant.
$\therefore d(x+h) - d(x) = \frac{P(x)-P(\sqrt{x})}{x} - \frac{P(x+h) - P(\sqrt{x}+\frac{h}{2})}{x+h}$
$= \frac{(P(x)-P(\sqrt{x})) \cdot h}{x(x+h)}$
$\therefore \text{lt}_{h \to 0} \frac{d(x+h)-d(x)}{h} = \frac{P(x) - P(\sqrt{x})}{x^2} \ge 0$
Hence $d(x)$ is an ~~monoto~~ increasing function and is monotonically increasing for $x > 4$ and $x \neq P^2$

Case II: $x = P^2 \Rightarrow \sqrt{x} = P$
Now in the ~~left~~ right of $\sqrt{x}$ there's an interval where $P(\sqrt{x} + h) = P(\sqrt{x})$ ["right" is written above the struck word]

[`page75.jpg`, left-hand page. The starred footnote is written in the top margin]

* Similarly discontinuity can be proved at $x=P^2$ as L.H.L $\neq$ R.H.L.

But in the left of $\sqrt{x}, P(\sqrt{x}-h) = P(\sqrt{x})-1$ as $\sqrt{x}$ is itself prime. We shall find that $d(x)$ is not left differentiable in such case. Hence $d(x)$ is not differentiable at $x=P^2$. *

2) $d(x)$ ~~becom~~ approaches a constant quantity as $x$ approaches infinity, i.e. $\text{lt}_{x \to \infty} d(x) = k$
where $k$ is constant.
Proof :-
$\text{lt}_{x \to \infty} d(x) = \text{lt}_{x \to \infty} [\prod_{i=1}^{P(\sqrt{x})} (1-\frac{1}{P_i}) - \frac{P(x)-P(\sqrt{x})}{x}]$
Now if $\text{lt}_{x \to \infty} d(x) = k$ (constant)
$\frac{d}{dx} \{ \text{lt}_{x \to \infty} d(x) \} = 0$
LHS
$\Rightarrow \text{lt}_{x \to \infty} \frac{d}{dx} (d(x))$
$\Rightarrow \text{lt}_{x \to \infty} \frac{P(x) - P(\sqrt{x})}{x^2}$ ($\because x \to \infty$, we can assume $x \neq P^2$)
$= \text{lt}_{x \to \infty} \frac{P'(x) - \frac{1}{2\sqrt{x}} P'(\sqrt{x})}{2x}$ (By L. Hosp. theo)
Now $P'(x) = \text{lt}_{h \to 0} \frac{P(x+h)-P(x)}{h} = \text{lt}_{h \to 0} \frac{P(x)-P(x)}{h}$
$= 0$
$\therefore$ LHS $= 0 =$ RHS

> **[Note]** The argument does not prove the statement. It assumes the limit it is to prove ("Now if … $= k$"), and then exchanges the derivative with the limit; and $d'(x) \to 0$ would not give a limit of $d$ (the derivative of $\log x$ tends to $0$, and $\log x$ has no limit). The statement is true, with $k = 0$, as the Remark on the next page finds. Lean: `d_tendsto_zero`.

Hence, proved.

---
[`page75.jpg`, right-hand page. The starred footnote is written in the top margin; its star is at "5) $\sin()^*$" below]

* For (5), (6), the thing within bracket will be an expression. Hence they're called Secondary elements. Here prime elements will not include secondary elements if not mentioned

Remark :- Similarly we can prove
$\text{Lt}_{x \to \infty} \frac{P(x)-P(\sqrt{x})}{x} = 0$
$\therefore \text{lt}_{x \to \infty} d(x) = \text{lt}_{x \to \infty} \prod_{i=1}^{P(\sqrt{x})} (1-\frac{1}{P_i})$
or, $\text{Lt}_{x \to \infty} \prod_{i=1}^{P(\sqrt{x})} (1-\frac{1}{P_i}) = k$ (constant)
By the formula of $\zeta(x)$, we can say that
$k = \frac{1}{\zeta(1)}$ or, $k = \frac{1}{S(1)}$
Thus $\text{Lt}_{x \to \infty} d(x) = \frac{1}{\zeta(1)} = \frac{1}{1 + \frac{1}{2} + \frac{1}{3} + \dots \infty}$
$= \frac{1}{\infty} = 0$
To be contd.

Chapter 8 contd.
Self contained entity revisited and redefined :-
Prime elements - Under this category comes only the following nos. and functions
1) $P$, where $P$ is prime no.
2) $e$, 3) $i$, 4) $\pi$, 5) $\sin()^*$, 6) $\log()$. They're denoted by $S_n$.
Now an expression $E$ is called an expression of degree 1, iff $E$ can be expressed as a linear combination of $n$ expressions $E_1, E_2 \dots E_n$
such that $E_i$ is a product of $S_{m_1}, S_{m_2}$ ~~i.e. ea~~ for $i=1$ to $n$. It is denoted by $E(1)$ [two symbols are struck out between $S_{m_1}$ and $S_{m_2}$]
P.T.O →

[`page76.jpg`, left-hand page]

i.e. $E_i = \prod_{m_1=1,\ m_2=1}^{k} S_{m_1} S_{m_2}$ [$k$ is written above the product sign, "$m_1 = 1$" and "$m_2 = 1$" under it; two symbols are struck out between $S_{m_1}$ and $S_{m_2}$]
For eg $E = 2^3 \cdot e^5 \cdot 5^e + 3^2 \cdot (e)^5$ is an $E(1)$. [a word is blotted out between $3^2$ and $(e)^5$]
Expression of degree $n$. is denoted by $E(n)$ and is defined as an expression which can be expressed as a linear combination of $m$ exp., $E_1, E_2 \dots, E_m$ out of which there exists atleast one $i$ for which $E_i$ is the product of $\prod S_{m_1}^{E_1(n-1)}$, where $E_1(n-1)$ is an expression of degree $n-1$. [$E_1(n-1)$ is written raised, as an exponent]
For eg.
$E = (e+2)^5 = e^5 + 5 \cdot e^4 \cdot 2 + 5 \cdot e^3 \cdot 2^3$
$+ 5 \cdot e^2 \cdot 2^4 + 5 \cdot e \cdot 2^4$
$+ 2^5$

> **[Note]** This is not the binomial expansion, which is $e^5 + 5 e^4 \cdot 2 + 10 e^3 \cdot 2^2 + 10 e^2 \cdot 2^3 + 5 e \cdot 2^4 + 2^5$. The point made in the next lines, that a term such as $5 \cdot e^4 \cdot 2$ has an exponent that is itself an $E(1)$, does not depend on the coefficients. Lean: `example_expansion`.

Here in $5 \cdot e^4 \cdot 2$ and $5 \cdot e^2 \cdot 2^4$,
4 is $E(1)$. $\therefore$ Both are $E(2)$.
$\therefore (e+2)^5$ is $E(2)$.

Secondary elements - $\sin()$, $\log()$ are called secondary element. If $E$ is an expression then if $\sin(E)$ or $\log(E)$ is present in an expression either as a linear combination or in product form ~~and if there is no o~~ then degree of $E$ determines the degree of expression

---
[`page76.jpg`, right-hand page. The starred footnote is written in the top margin; its star is at "multiple of $P^*$" below]

* $P$ here is not only a prime no. but also one of the prime elements. For $P=e, i, \pi$ also this is true.

provided no higher degree exp. is present.
for eg. $E = 2^3 + 5^2 \sin(3^4)$
is an $E(2)$ as $3^4$ is $E(2)$
But
$E = (3+e)^6 + 5^2 \sin(3^2) + \log(e^7)$ is $E(2)$
although $3^2$ and $e^7$ are $E(1)$. Because $(3+e)^6$ is $E(2)$.

Note: 1) $\cos x = \sqrt{1-\sin^2 x} = (1-\sin^2 x)^{\frac{1}{2}}$. ~~Since~~

> **[Note]** True only where $\cos x \ge 0$; in general $\cos x = \pm\sqrt{1-\sin^2 x}$. It is used only to give $\cos$ the degree of $\sin$. Lean: `cos_eq_sqrt`.

$\therefore \cos x$ is same degree as $\sin x$.
2) $E = (\sin x)^n$ or $(\log x)^n$, where $x$ and $n$ are expressions then whichever has higher degree prevails. For eg. if $n = E(m_1), x = E(m_2)$ then
if $m_2 > m_1$, $E = E(m_2)$
else, $E = E(m_1+1)$.
3) If $E = \prod_{i=1}^n E_i$, then the $E_i$ with maximum degree gives the degree of $E$.
4) If $E = \sum_{i=1}^n E_i$, then also $E_i$ of max. degree gives the degree of $E$.

A ~~necessary~~ sufficient condition for $E$ to be a multiple of $P^*$ ["sufficient" is written above the struck word]
Let $E = \sum_{i=1}^n E_i$
Then if for all $i$ from 1 to $n$, $E_i$ can be expressed as

[`page77.jpg`, left-hand page. The starred footnote is written in the top margin]

* An associated condition is that $E_i'$ shouldn't have $\log P$ as a part of it.

$E_i = P^{E_i'} \prod_{j=1}^k E_j^{E_j'}$
where $E_j \neq P$ for any $j$
then $E$ is a multiple of $P$ if $E_i' > 0^*$ for all $i = 1$ to $n$.
In that case, the exponent of $P$ in $E$ is defined as the minimum of $E_1', E_2', \dots, E_n'$
Note: 1) This condition is sufficient but not necessary for $E$ to be a multiple of $P$.
2) If $E$ is a multiple of $P$, as usual we write $\triangle_{P}(E) = \triangle_{P}()$, or $E \equiv 0 \pmod P$.

Theorem :-
$\triangle_{P}(\frac{m^{P^a (P-1)}-1}{P^{a+1}}) = \triangle_{P}(\frac{m^{P^b (P-1)}-1}{P^{b+1}})$

> **[Note]** The theorem needs $P > 2$ (and $P \neq F(m)$). For $P = 2$, $m = 3$: $\frac{3^2-1}{4} = 2$ and $\frac{3-1}{2} = 1$. The lemma written for its proof on the next page has "$P > 2$". Lean: `theorem_false_for_two`.

Proof:
let $\frac{m^{P-1}-1}{P} = q$
$\therefore \triangle_{P}(\frac{m^{P^a (P-1)}-1}{P^{a+1}})$
$= \triangle_{P}(\frac{(m^{P-1})^{P^a}-1}{P^{a+1}})$
$= \triangle_{P}(\frac{(1+Pq)^{P^a}-1}{P^{a+1}})$
$= \triangle_{P}(\frac{P^{a+1} q + {}^{P^a}C_{2} (Pq)^2 + \dots}{P^{a+1}})$

---
[`page77.jpg`, right-hand page]

$= \triangle_{P}(q + P(\dots))$
$= \triangle_{P}(q)$
Similarly, $\triangle_{P}(\frac{m^{P^b (P-1)}-1}{P^{b+1}}) = \triangle_{P}(q)$.
Hence the result.

Note :- Let $\frac{m^n - r_1}{P} = q_1$
and let $\frac{m^{P^a n} - r_2}{P^{a+1}} = q$
and $r_2 = r_1 + P q_2$
$\therefore \triangle_{P}(q) = \triangle_{P}[\frac{(r_1 + P q_1)^{P^a} - r_2}{P^{a+1}}]$
$= \triangle_{P}[\frac{r_1^{P^a} + P^{a+1} q_1 r_1^{P^a-1} - r_2}{P^{a+1}}]$
$= \triangle_{P}[r_1^{P^a-1} q_1 + \frac{(r_2 - P q_2)^{P^a} - r_2}{P^{a+1}}]$
$= \triangle_{P}[q_1 + \frac{r_2^{P^a} - r_2 - P^{a+1} q_2 r_2^{P^a-1}}{P^{a+1}}]$ [a factor is struck out before $q_1$]
$= \triangle_{P}[q_1 - q_2 + r_2 (\frac{r_2^{P^a-1}-1}{P^{a+1}})]$ [factors are struck out before $q_1$ and $q_2$]
$= \triangle_{P}[q_1 - q_2 + r_1 (\frac{r_2^{P^a-1}-1}{P^{a+1}})]$

[`page78.jpg`, left-hand page]

To prove if $S = {}^{P^a}C_{r} P^r$
then if $r > 1, P > 2$,
then ${}^{S}E_{P} > a+1$
Proof: Let ${}^{S}E_{P} = E$
We've ${}^{S}E_{P} = {}^{({}^{P^a}C_{r})}E_{P} + r$
$= k+r$ (say)
Now when $r=1, k=a$
$\therefore E = a+1$
If $r > 1$, but $r < P$, $k=a$
$\therefore E = k+r > a+1$
When $r=P, k=a-1, E = a-1+P > a+1 (\because P>2)$
In a similar way till $r < P^2, k=a-1$
When $P^2 \le r < P^3, E = a-2+r > a+1$ (and so on)
Thus we see, rate of increase of $r$ is much more than the rate of decrease in $k$.
Also when $r=P^a, k=0 \Rightarrow E = 0 + P^a > a+1 (\because P>2)$
$\therefore$ If $r > 1, P > 2, E > a+1$.
Hence proved.

Now, $\triangle_{P^{a+1}}(r_2^{P-1}-1)$ [an expression is struck out after "Now,"]
$= \triangle_{P^{a+1}}(m^{P^a (P-1) n}-1)$
$= \triangle_{P^{a+1}}$ [nothing follows the triangle]
$\therefore \frac{r_2^{P^a-1}-1}{P^{a+1}} \equiv (\frac{r_2^{P-1}-1}{P^{a+1}}) (P^{a-1} + \dots + 1) \bmod (P^{a+1})$ [a first "mod $(P^{a+1})$" is struck out before the second factor]
$\therefore \bmod P$,
LHS $\equiv \frac{r_2^{P-1}-1}{P^{a+1}}$

---
[`page78.jpg`, right-hand page]

$\therefore q \equiv (q_1 - q_2 + r_1 (\frac{r_2^{P-1}-1}{P^{a+1}})) \pmod P$ ... (1)

Special case :-
When $n=P-1$, $r_1 = r_2 = 1$, $q_2 = 0$
$\therefore q \equiv (q_1) \bmod P$, as obtained earlier.
Now, $r_2 = m^{P^a n} - P^{a+1} q$
$\therefore q \equiv [q_1 - q_2 + r_1 (\frac{(m^{P^a n} - P^{a+1} q)^{P-1}-1}{P^{a+1}})] \pmod P$
For simplicity, we won't write $\pmod P$ for sometime
$\Rightarrow q \equiv q_1 - q_2 + r_1 (\frac{m^{P^a(P-1)n} - (P-1) P^{a+1} q \cdot m^{P^a n (P-2)} - 1}{P^{a+1}})$
$\equiv q_1 - q_2 + r_1 (\frac{m^{P^a(P-1)n}-1}{P^{a+1}}) + r_1 q m^{P^a n (P-2)}$
[The three lines that follow are crossed out on the page with long strokes.]
~~$\equiv q_1 - q_2 + r_1 Q n + \frac{r_1 q}{m}$ (where $Q = \frac{m^{P^a(P-1)}-1}{P^{a+1}} = \frac{m^{P-1}-1}{P}$)~~
~~$\Rightarrow (m - r_1) q \equiv m (q_1 - q_2 + r_1 Q n)$~~
~~$\Rightarrow q \equiv m (\frac{q_1 - q_2 + r_1 Q n}{m - r_1})$~~
$\equiv q_1 - q_2 + r_1 n Q + r_1 q m^{P^a n (P-2)}$ (where $Q = \frac{m^{P-1}-1}{P}$)
$\equiv q_1 - q_2 + r_1 n Q + r_1 q \cdot r_1^{(P-2)}$ ($\because m^{P^a n} \equiv m^n \equiv r_1$)
$\Rightarrow q_2 \equiv q_1 + r_1 n Q$ — (2) [the $+$ is written above a struck sign]
Putting value of $q_2$ in (1),
$q \equiv (r_1 (\frac{r_2^{P-1}-1}{P^{a+1}} - n Q))$ ... (3)

[`page79.jpg`, left-hand page]

Now again let $\frac{m^{P^b n} - r_3}{P^{b+1}} = q$
And $r_3 = r_1 + P q_3$
Then again $\triangle_{P}(q_3) = \triangle_{P}(q_1 + r_1 n Q)$
$= \triangle_{P}(q_2)$
$\therefore \triangle_{P^2}(P q_3) = \triangle_{P^2}(P q_2)$
$\Rightarrow \triangle_{P^2}(r_1 + P q_3) = \triangle_{P^2}(r_1 + P q_2)$
$\Rightarrow \triangle_{P^2}(r_2) = \triangle_{P^2}(r_3)$ [in this line and the one before it the moduli are written over; the last triangle has $P$ only]
$\Rightarrow P^2 = F(r_2 - r_3)$
Thus we conclude that if $a, b > 0$
then $({}^{m^{P^a n}}R_{P^{a+1}} - {}^{m^{P^b n}}R_{P^{b+1}})$ is divisible by $P^2$.

☆ If $a = 2^k P_1^{e_1} P_2^{e_2} \dots P_n^{e_n}$, where $n > 1$, $1 \ge k \ge 0$ [$2^k$ is written in before $P_1$, and "$1 \ge k \ge 0$" above the line with a caret]
$(e_1, e_2, \dots e_n) > 0$ and $P_1, P_2 \dots P_n$ are distinct prime nos. other than 1, then for every coprime no. $m < a$, ${}^{m}N_{a} \le \frac{(C_a)}{2}$.

> **[Note]** The reason given in the proof ("if $P_r$ is 2, $P_r^{e_r}$ is even") does not serve: the term for $P_r = 2$ is $2^{e_r-1}(2-1)$, which is odd when $e_r = 1$. With $k = 0$, $P_1 = 2$, $e_1 = 1$, $P_2 = 3$: $a = 6$, and ${}^{5}N_{6} = 2 > \frac{C_6}{2} = 1$. The inserted $2^k$, $1 \ge k \ge 0$ looks like a repair that takes a single factor 2 out of the list; the statement is true if the $P_i$ are odd. Lean: `theorem_3133`, `not_for_twice_a_prime_power`.

Proof: If the above conditions are satisfied ~~but~~ then $(m^n-1) \mid a \Rightarrow m^n - 1 \mid P_1^{e_1}, P_2^{e_2}, \dots P_n^{e_n}$

> **[Note]** The upright stroke is the notebook's sign of divisibility written with the multiple on the left: "$(m^n-1) \mid a$" says that $a$ is a factor of $m^n - 1$, and "$n \mid x$" that $x$ is a factor of $n$. It is used in the same way on the next photograph ("$kq \mid P$").

~~Now~~ $\Rightarrow n \mid P_1^{e_1-1}(P_1-1), P_2^{e_2-1}(P_2-1), \dots P_n^{e_n-1}(P_n-1)$
$\Rightarrow n \mid LCM [P_1^{e_1-1}(P_1-1), \dots, P_n^{e_n-1}(P_n-1)]$
$\therefore {}^{m}N_{a} \le LCM [P_1^{e_1-1}(P_1-1), \dots ]$
Note that $2 \mid m^n-1$ $\because (a, m)=1$

---
[`page79.jpg`, right-hand page]

Now Since 2 is obviously a common factor of all terms in RHS (note that if $P_r$ is 2, $P_r^{e_r}$ is even), hence [a word is struck out before "hence"]
RHS $< P_1^{e_1-1}(P_1-1) P_2^{e_2-1}(P_2-1) \dots P_n^{e_n-1}(P_n-1)$
$= C_a$
Since $HCF \ge 2$
we've $LCM = \frac{C_a}{HCF} \le \frac{C_a}{2}$
$\therefore {}^{m}N_{a} \le \frac{C_a}{2}$
Hence proved.

Note: 1) The theorem that if $q \equiv \frac{m^n-1}{P}$, $q_0 \equiv \frac{m^a-r}{P}$
and $q_k \equiv \frac{m^{a+kn}-r}{P}$, then
$q_k \equiv q_0 + rkq$
is true even when $P$ is composite and $m$ is relatively prime to $P$. Here $n = {}^{m}N_{P}$. Thus the theorem is general in nature.
2) Also $C_{a^n} = a^{n-1} C_a$
We've $\frac{m^{a^{n-1} C_a}-1}{a^n} \equiv \frac{m^{C_a}-1}{a} \pmod a$ $\forall m \in N$

> **[Note]** False for an even $a$: $a = 2$, $m = 3$, $n = 2$ gives $\frac{3^2-1}{4} = 2$ and $\frac{3-1}{2} = 1$. The proof keeps only the first-order term of $(1 + a q_0)^{a^{n-1}}$; the next term is a multiple of $a^{n+1}$ only for odd $a$. "$\forall m \in N$" also needs $m$ coprime to $a$. True for odd $a$ and $m$ coprime to $a$. Lean: `note_2`, `note_2_false_for_even`.

Proof: let $\frac{m^{a^{n-1} C_a}-1}{a^n} = q_1$ and $\frac{m^{C_a}-1}{a} = q_0$
$\therefore q_1 = \frac{(1+a q_0)^{a^{n-1}}-1}{a^n}$
$\therefore q_1 \pmod a \equiv \frac{a^n q_0}{a^n} \equiv q_0$
$\therefore \frac{m^{a^{n-1} C_a}-1}{a^n} \equiv \frac{m^{C_a}-1}{a} \pmod a$
Q.E.D

[`page80.jpg`, left-hand page]

Theorem: If ${}^{m}N_{P} = n$, then
${}^{m}N_{P^a} = P^{a-1} n$, if $P^2 \neq F(m^n-1)$

> **[Note]** The statement needs $P > 2$. For $P = 2$, $m = 3$: ${}^{3}N_{2} = 1$ and $4 \neq F(3-1)$, but ${}^{3}N_{8} = 2$, not $4$. Lean: `theorem_3163_false_for_two`.

Proof: We shall prove this by induction.
Let $P(a)$ denote the statement
${}^{m}N_{P^a} = P^{a-1} n$, $a \in N$
$P(1)$ is obviously true $\because {}^{m}N_{P} = n$
Let's assume $P(b)$ is true, $b \in N$.
$\therefore {}^{m}N_{P^b} = P^{b-1} n = c$ (say).
Also let $P^b = Q$.
and $\frac{m^c-1}{Q} = q$
Then $\frac{m^{kc}-1}{Q} \equiv kq \pmod P$
Now for $m^{kc}-1$ to be divisible $P^{b+1} = PQ$,
$\frac{m^{kc}-1}{Q}$ must be divisible by $P$, i.e. $kq \mid P$.
$\therefore$ Either $q \mid P$, or $k \mid P$.
$q \mid P \Rightarrow P^2 = F(m^n-1)$ and $k \mid P$ is satisfied when
$k = P$
$\therefore {}^{m}N_{PQ} = Pc = P^b n$.
Hence proved.

---
[`page80.jpg`, right-hand page]

# Chapter 10
# Differentiation as a modulus of prime nos.
This is a very interesting concept.
At first we'll define that all nos. are modulo infinity. That's true. Since $\infty$ is the biggest no. possible hence we can assume $n \equiv n \pmod \infty$. (Remember if $n < P$, $n \equiv n \pmod P$) ["that" is inserted with a caret]
Thus all operations in general mathematics are done w.r.t modulo $\infty$. Now if we introduce another no. say $P$ inplace of $\infty$, the operations and hence their definitions will change considerably. In this chapter, we shall learn about some operations with modulo $P$, where $P$ is a prime no. Let us first recall the basic properties of modulo $P$.
1) $0 \pmod \infty$ is equivalent to $n P \pmod P$ where $n \in Z$ (Here we discuss only about integral multiples)
2) $(x+n P) \pmod P \equiv x \pmod P$
Thus No. system is periodic with period $P$.
3) Number system (modulo $P$) has $P$ nos, i.e., $0, 1, 2, \dots, P-1$.
4) $\frac{m}{P} \pmod P$ is undefined if $P \neq F(m)$.
(This is equivalent to $\frac{m}{0} \pmod \infty$)
5) $\triangle_{P}(\frac{n P}{P})$ is $\triangle_{P}(\frac{0}{0})$ form or indeterminate forms. In this case the limit is found.

[`page81.jpg`, left-hand page]

# Limit
$\triangle_{P}(\text{lt}_{x \to a} f(x))$ is defined as the value say $l$ such that when $x \to a$, $(f(x)-l)$ is ~~div~~ tending to a multiple of $P$.
Note: If $\triangle_{P}(f(x))$ is periodic with period $d$
then $\triangle_{P}(\text{lt}_{x \to a} f(x)) = \triangle_{P}(\text{lt}_{x \to a} f(x+nd))$
where $n \in Z$

# Derivative
We know in (modulo $\infty$), $\frac{d}{dx} f(x)$ is defined as $\text{lt}_{\Delta x \to 0} \frac{f(x+\Delta x)-f(x)}{\Delta x}$
Now ~~since~~ $0 \pmod \infty = nP \pmod P$
Also if $f(x+\Delta x) \not\equiv f(x) \pmod P$, the above limit will be undefined (modulo $P$). ["above" is inserted with a caret]
Hence as $f(x+kd) \equiv f(x) \pmod P$, we can transform the above limit in the following form ["as" is inserted with a caret]
$l = \text{lt}_{h_1 \to d m_1,\ h_2 \to P m_2} (\frac{f(x+h_1)-f(x)}{h_2})$, $m_1, m_2 \in Z$
$l \pmod P$ is thus called the derivative of $f(x) \bmod P$. Denoted by $\frac{d^P}{dx} (f(x))$
~~Remark~~ :- We can observe that $m_1$ and $m_2$ can assume any value. ["Remark" is crossed out on the page]

---
[`page81.jpg`, right-hand page. The two footnotes are written in the top margin; the star is at "many values" and the two stars at the formula of L-Hospital's theorem]

* Since both $m_1, m_2$ attend $P$ values, no. of results is $P^2$.

> **[Note]** $P^2$ is the number of pairs $(m_1, m_2)$. The results are remainders on division by $P$, so there are at most $P$ of them; for $f(x) = x^n$ the value for $(m_1, 1)$ is $m_1$ times the leading derivative. Lean: `general_pow`.

** Not yet verified.

hence $\frac{d^P}{dx} f(x)$ can have ~~infinite~~ many values $\pmod P$. * ["many" is written above the struck word]
Remark :- ($\pmod \infty$) $\frac{d}{dx} f(x)$ have only one value
This is because here $h_2$ always tends to 0.
So if $h_1 \not\to 0$, $l$ will be undefined. Thus in all $h_1 = h_2 = h \to 0$ and we get only one result.

[A drawn frame encloses the passage that follows, down to "… and $\frac{d^P}{dx} g(x)$."]
# L-Hospital's theorem (Limit of indeterminate forms)
As in ($\bmod \infty$), $\triangle_{P}\, \text{lt}_{x \to a} (\frac{f(x)}{g(x)})$ can be obtained by L-Hospital's theorem if $f(a) = g(a) = 0$ or $\infty$.
This states that
$\triangle_{P}\, \text{lt}_{x \to a} (\frac{f(x)}{g(x)}) = \text{lt}_{x \to a} (\frac{\frac{d^P}{dx}(f(x))}{\frac{d^P}{dx}(g(x))})$ **
It should be noted that though $\frac{d^P}{dx} f(x)$ has ~~infinite values,~~ many values, only one value will satisfy the above theorem. That particular values of $\frac{d^P}{dx} f(x)$ and $\frac{d^P}{dx} g(x)$. ~~are called~~
When $m_1=m_2=1$, $\frac{d^P}{dx} f(x)$ is called the leading derivative of $f(x) \pmod P$. When $m_1, m_2$ are arbitrary, $\frac{d^P}{dx} f(x)$ is called the general derivative of $f(x) \pmod P$.

[`page82.jpg`, left-hand page]

# ~~Some~~ leading derivatives of some functions :-
1) $f(x) = m^x, m \in N$. Here $d=P-1$ (or ${}^{m}N_{P}$) [a struck-out "$m^x$" stands after "1)"]
$\frac{d^P}{dx} f(x) = \text{lt}_{h_1 \to P-1,\ h_2 \to P} \frac{m^{x+h_1} - m^x}{h_2}$
$= \frac{m^{x+P-1}-m^x}{P} = m^x (\frac{m^{P-1}-1}{P})$
This quotient $\frac{m^{P-1}-1}{P}$ will be denoted by $q_0$ henceforth.

2) $f(x) = x^n$. $d=P$ [a struck-out "$x^n$" stands after "2)"]
$\therefore \frac{d^P}{dx} f(x) = \text{lt}_{h \to P} \frac{(x+h)^n - x^n}{h}$
$= \triangle_{P}(\frac{(x+P)^n - x^n}{P})$
$= \triangle_{P}(\frac{n x^{n-1} P + P^2 (\dots)}{P})$
$= \triangle_{P}\, n x^{n-1}$
To be contd.

# Useful Theorem (Not discovered by me)
# Chinese Remainder Theorem -
If $(m_1, m_2, \dots m_r) \in Z^+$
and pairwise coprime
and $(a_1, a_2, \dots a_r) \in Z$
Then $x \equiv a_i (\pmod{m_i}), i=1, 2, \dots r$
have common solution given by

---
[`page82.jpg`, right-hand page]

$x = [\sum_{j=1}^r (\frac{m}{m_j}) (\frac{m}{m_j})^{-1}_{m_j} a_j] \pmod m$
Here $m = m_1 m_2 \dots m_r$
and $(n)^{-1}_a$ denotes a no. $n'$ such that
$n n' \equiv 1 \pmod a$ [a struck-out "Cont" stands under the line]

Chapter 1 Contd.
When $q$ is odd, we know
$q^{\frac{P-1}{2}} R_P = (-1)^{t+S}$
where $t = \frac{(q-1)(2P+q-1)}{8}$ and
$S = \sum_{i=1}^{\frac{q-1}{2}} {}^{ri}R_{q}$, $r = {}^{P}R_{q}$
This is a list of $<t>$ when $^q R_8$ is known
$^q R_8 \quad <t>$
$1 \quad 0$
$3 \quad \frac{P+1}{2}$
$5 \quad 1$
$7 \quad \frac{P-1}{2}$

Thus only when $^q R_8 = 3 \text{ or } 7$, $<t>$ depends on $P$. Thus when $^q R_8 = 1 \text{ or } 5, q^{\frac{P-1}{2}} R_p$ depends only on $^P R_q=r$ and not on $P$.

[`page83.jpg`, left-hand page]

# Chapter - 11
# Partition function
In the previous diary only, this chapter is included. Here is a Systematic approach from the beginning.
Partition function of a natural no. $n$ denoted by $P(n)$ is defined as the no. of ways by which $n$ can divided into parts, no. of parts being $\ge 1$ and $\le n$.
For eg.
$1=1 \Rightarrow P(1)=1$
$2=1+1, \Rightarrow P(2)=2$
$=2$
$5=1+1+1+1+1 = 1+1+1+2$
$= 1+2+2$
$= 1+1+3$
$= 2+3$
$= 1+4$
$= 5$
$\therefore P(5)=7$ and so on. [a figure is struck out before the 7]
Remark: Although for above examples $P(n)=n$, for $n > 5$, $P(n) \neq n$.

> **[Note]** $P(n) = n$ holds for $n = 1, 2, 3$ only: $P(4) = 5$, and $P(5) = 7$ is itself one of the examples above.

All the expressions of partition of $n$ constitute a set $E(n)$. Thus for $n=3$,
$E(3) = \{ (1+1+1), (1+2), (3) \}$
Elements of set $E(n)$ are denoted by $E_1, E_2, \dots, E_{P(n)}$. Thus $n(E(n)) = P(n)$.

---
[`page83.jpg`, right-hand page]

# Partition of $E(n)$.
Division of $E(n)$ into subsets $e_1, e_2, \dots$ etc. such that $e_1, e_2 \dots$ are pairwise disjoint and $e_1 \cup e_2 \cup \dots = E(n)$ is called Partition of $E(n)$.
Note: Since cardinal no. of set $A$ is denoted as $n(A)$, $n$ will be replaced here by $\phi$ to distinct it from $n \in N$.

Partition on the basis of some rule
1) Let $E(n)$ will be divided into $n$ parts such that $e_1$ contains expressions involving 1 only, $e_2$ contains exp. involving 1 and 2 only, $e_i$ ~~involves~~ contains exp involving $1, 2, \dots, i$ only.
Then $\phi(e_i)$ is denoted by $^n f_i$.
Obviously, $P(n) = \sum_{i=1}^n \ ^n f_i$

2) Let $E(n)$ will be divided into $n$ parts such that $f_i$ contains expressions having $i$ elements.
Then $\phi(f_i)$ is denoted $^n g_i$.
Here also, $P(n) = \sum_{i=1}^n \ ^n g_i$

[`page84.jpg`, left-hand page]

Theorem 1 :- $^n f_i = \sum_{j=1}^i \ ^{n-i} f_j$

> **[Note]** The theorem needs $i < n$: at $i = n$ the left side is $1$ and the right side is $0$. The notebook treats $i = n$ separately where it matters (${}^{n}g_{n} = {}^{n}f_{n} = 1$ on the facing page). Volume 2 has the same statement.

Proof : Let $e_i$ is the required subset of $E(n)$ such that $\phi(e_i) = \ ^n f_i$.
~~Now if from each element of $e_i$, $i$.~~
Now in each element of $e_i$, there's atleast one $i$ (if there's no $i$, it would be element of $e_k, k<i$). If one $i$ is removed, the expressions will be a part of $E(n-i)$ with every expression having $1, 2, \dots, i$ as its constituents. Since no $k > i$ is involved, the set is a union of $e_1' \cup e_2' \cup \dots e_i'$ where $e_j' \subset E(n-i)$ [a word is struck out before "set"]
Then, $\phi(e_i) = {}^{n-i}f_{1} + {}^{n-i}f_{2} + \dots {}^{n-i}f_{i}$
$\Rightarrow \ ^n f_i = \sum_{j=1}^i \ ^{n-i} f_j$
Hence proved.

Theorem 2 :- $^n g_i = \ ^n f_i \forall i \in [1, n]$
Proof : Let $f_i$ be the required subset such that $\phi(f_i) = \ ^n g_i$
Now, in each element of $f_i$, there are $i$ constituents. If 1 is subtracted from each constituent then no. of terms in each element will decrease by no. of 1 present.

---
[`page84.jpg`, right-hand page]

[In the top margin of the right-hand page. It is the footnote to the star at "$[\frac{n}{2}]^*$" in Theorem 3 below.]

* $i \ge \frac{n}{2}$ if $n$ is even
$i > \frac{n-1}{2}$, if $n$ is odd

Also ~~sum~~ the resulting element is a part ~~Thus~~ of $E(n-i)$.
Since no. of terms vary from $i$ to 1 in the resulting expressions
$\phi(f_i) = {}^{n-i}g_{1} + {}^{n-i}g_{2} + \dots + {}^{n-i}g_{i}$ [a sum sign is struck out before it]
$^n g_i = \sum_{j=1}^i \ ^{n-i} g_j$
Now $^n g_1 = \ ^n f_1 = 1 \rightarrow$ (Corresponding expressions are $n=n$ and $n = 1+1+1+1 \dots +1$)
and $^n g_n = \ ^n f_n = 1$.
and ${}^{n}g_{n+k} = {}^{n}f_{n+k} = 0$
By induction it can be proved that $^n g_i = \ ^n f_i \forall i \in [1, n]$
At first for $n=2$, it is true.
Then for $n=3$, RHS are same for both.
Then for $n=m$, it is true.
Finally, for $m+1$, for all $i=1$ to $m$, RHS are same ($\because n-i \le m$)
Hence for $m+1$, it is true.
Thus It is true $\forall n \in N, i \in [1, n]$
Hence proved.

[The line is struck out on the page: a first Theorem 3, given up.]

~~Theorem 3 :- $\sum_{i=1}^{n} {}^{n}f_{i} \cdot i =$ No. of terms in (~~ [the line breaks off]

Theorem 3 :- If $i \ge [\frac{n}{2}]^*$, then $^n f_i = P(n-i)$
Proof: If $i \ge [\frac{n}{2}]$
$\Rightarrow n-i \le i$
Now, $^n f_i = \ ^{n-i} f_1 + \ ^{n-i} f_2 + \dots + \ ^{n-i} f_i$
Since $n-i \le i$ and ${}^{a}f_{b}= 0$, when $b > a$
$\therefore \ ^n f_i = \ ^{n-i} f_1 + \ ^{n-i} f_2 + \dots + \ ^{n-i} f_{n-i}$
$= P(n-i)$
Hence proved.

[`page85.jpg`, left-hand page]

Now, ${}^{n}f_{i} = \sum_{j=1}^{i} {}^{n-i}f_{j}$

Also $\ ^{n-1} f_{i-1} = \sum_{j=1}^{i-1} \ ^{n-i} f_j$
$\therefore \ ^n f_i - \ ^{n-1} f_{i-1} = \ ^{n-i} f_i$
or, $^n f_i = \ ^{n-1} f_{i-1} + \ ^{n-i} f_i$
Now, $^n f_0 = 0$ as there's no element which have zero nos. in the expression.
Hence we can write
$\sum_{i=1}^n \ ^n f_i = \sum_{i=1}^n \ ^{n-1} f_{i-1} + \sum_{i=1}^n \ ^{n-i} f_i$
or, $P(n) = P(n-1) + \sum_{i=1}^n \ ^{n-i} f_i$

☆ Another definition of Partition function $P(n)$.
Partition function $P(n)$ of a natural no. $n$ is defined as the no. of whole no. solution of the equation : $\sum_{i=1}^n i x_i = n$, where $x_1, x_2, \dots x_n$ are the variables. Such that $x_i \in W$, $n \ge x_i \ge 0$
This definition is derived from the fact that when $n$ is partitioned, all nos. from 1 to $n$ are present in the expression, say $x_i$ times, where $n \ge x_i \ge 0$. Thus, no. of all solutions of $x_i, 1 \le i \le n$ gives the partition function $P(n)$. ["no. of" is inserted above the line]
Note: Similarly, $^n f_i$ is the no. of solutions of eq^n $\sum_{j=1}^i j x_j = n$

> **[Note]** That equation counts the partitions of $n$ with no part above $i$, whether or not $i$ occurs: its number of solutions is ${}^{n}f_{1} + \dots + {}^{n}f_{i} = {}^{n+i}f_{i}$. First failure $n = 2$, $i = 2$: $x_1 + 2x_2 = 2$ has two solutions and ${}^{2}f_{2} = 1$.

---
[`page85.jpg`, right-hand page]

Now no. of solutions of $\sum_{i=1}^n i x_i = n$
= Coefficient of $x^n$ in $\prod_{i=1}^n (1+x^i+x^{2i}+\dots+x^{ni})$
= Coefficient of $x^n$ in $\prod_{i=1}^n (\frac{x^{i(n+1)}-1}{x^i-1})$
Theorem 4 : Coefficient of $x^m, m \le n$ in the expansion of $M(x, n) = \prod_{i=1}^n (\frac{x^{i(n+1)}-1}{x^i-1})$ is $P(m)$
and coefficient of $x^m, m > n$, in $M(x, n)$ is $\ ^m f_n$.

> **[Note]** False. $n = 1$, $m = 2$: $M(x, 1) = 1 + x$ has no $x^2$, and ${}^{2}f_{1} = 1$. It rests on the Note of the page before, and overlooks that for $m > n$ the factors of $M(x, n)$ are cut off at $x^{ni}$. What is true: the coefficient of $x^m$ in $(1 + x + x^2 + \dots)(1 + x^2 + \dots) \dots (1 + x^n + \dots)$ is ${}^{m+n}f_{n}$. The first half of the theorem ($m \le n$) is right.

Proof: Coefficient of $x^m$ in expansion of $M(x, n)$ is equal to the no. of solution of eq^n
$\sum_{i=1}^m i x_i = m$, if $m \le n$
and $\sum_{i=1}^n i x_i = m$, if $m > n$
$\therefore$ If $m \le n$, ~~so~~ coefficient of $x^m = P(m)$
If $m > n$, Coefficient of $x^m = \ ^m f_n$

Note : When $n \to \infty, m \le n \forall m \in N$
$\therefore \text{lt}_{n \to \infty} M(x, n) = \text{lt}_{n \to \infty} \sum_{i=1}^n P(i) x^i$

> **[Note]** The constant term of $M(x, n)$ is $1$: the sum has to start at $i = 0$, with $P(0) = 1$.

[`page86.jpg`, left-hand page]

Now, $\text{lt}_{n \to \infty} M(x, n) = \text{lt}_{n \to \infty} \frac{1}{(1-x)(1-x^2)\dots(1-x^n)}$
if $|x| < 1$
$(M(x, n) = (1+x+x^2+\dots)(1+x^2+x^4+\dots) \dots = \frac{1}{(1-x)(1-x^2)}\dots \frac{1}{(1-x^n)}$ if $|x| < 1$)
$\therefore$ Coefficient of $x^m$ in $\text{lt}_{n \to \infty} \frac{1}{(1-x)(1-x^2)\dots(1-x^n)}$
$= P(m)$

Related concept
To find $\frac{1}{f(x)} = \frac{1}{\sum_{m=0}^{n} a_m x^m}$
Let $\frac{1}{\sum_{m=0}^{n} a_m x^m} = \sum_{k=0}^{\infty} T_k x^k$
On simplification, we can write
$1 = \sum_{k=0}^{\infty} T_k' x^k$, where
$T_k' = a_0 T_k + a_1 T_{k-1} + \dots + a_n T_{k-n}$
Since $T_0' = 1, T_k' = 0, \forall k > 0$
$\therefore$ we can write
$T_k = -(\frac{a_1}{a_0} T_{k-1} + \frac{a_2}{a_0} T_{k-2} + \dots + \frac{a_n}{a_0} T_{k-n})$

---
[`page86.jpg`, right-hand page]

let $-\frac{a_r}{a_0} = a_r'$
$\therefore T_m = \sum_{r=1}^n a_r' T_{m-r}$
Identifying this with series given in previous diary, we can write, if
$T_1 = T_2 = \dots T_{n-1} = 0, T_n = 1$

> **[Note]** The series moved up by $n$ places starts $0, \dots, 0, \frac{1}{a_0}$; "$T_n = 1$" needs $a_0 = 1$. That holds for $(1-x)(1-x^2) \dots (1-x^n)$, the case used on the next page, and is not stated.

and $T_m = \sum_{r=1}^n a_r' T_{m-r}, \forall m > n$
General formula : $T_m = \sum_{r=1}^n b_r k_r^m$
Where $k_1, k_2, \dots k_n$ are the solutions of eq^n
~~$a_n' x^n + a_{n-1}' x^{n-1}$~~ $a_n' + a_{n-1}' x + a_{n-2}' x^2 + \dots + a_1' x^{n-1} - x^n = 0$ [a false start is struck out]
or, $a_0 x^n + a_1 x^{n-1} + \dots + a_n = 0 \dots (1)$
Now, $f(x) = a_0 + a_1 x + \dots + a_n x^n$
if $y = \frac{1}{x}$, we can write
$f(y) = f(\frac{1}{x}) = \frac{1}{x^n} (a_0 x^n + a_1 x^{n-1} + \dots + a_n)$
Hence,
If $k_1, k_2, \dots, k_n$ are solutions of (1), then
$\frac{1}{k_1}, \frac{1}{k_2}, \dots, \frac{1}{k_n}$ are solutions of $f(x) = 0$
Thus reciprocals of solutions of $f(x) = 0$ gives $k_1, k_2, \dots, k_n$.

[`page87.jpg`, left-hand page]

[In the top margin of the left-hand page. It is the footnote to the star after the matrix equation below.]

* or $KB = M$ [a symbol is struck out before $K$]

Values of $b_1, b_2, \dots b_n$ are obtained by solving the eq$^n$s
$\sum b_r k_r = 0 \dots (i)$ [an expression is struck out before it]
$\sum b_r k_r^2 = 0 \dots (ii)$
...
$\sum b_r k_r^{n-1} = 0 \dots (n-1)$
$\sum b_r k_r^n = 1 \dots (n)$
or,
$\begin{bmatrix} k_1 & k_2 & k_3 & \dots & k_n \\ k_1^2 & k_2^2 & k_3^2 & \dots & k_n^2 \\ \vdots & \vdots & \vdots & \ddots & \vdots \\ k_1^n & k_2^n & k_3^n & \dots & k_n^n \end{bmatrix} \begin{bmatrix} b_1 \\ b_2 \\ \vdots \\ b_n \end{bmatrix} = \begin{bmatrix} 0 \\ 0 \\ \vdots \\ 1 \end{bmatrix}$ *

Now in our present context, let $f(x) = (1-x)(1-x^2)\dots(1-x^n)$
$= \sum_{m=0}^{n(n+1)/2} a_m x^m$
let $n' = \frac{n(n+1)}{2}$.
And, $\frac{1}{f(x)} = \sum_{m=0}^\infty T_{m+n'} x^m$
where $T_1 = T_2 = \dots T_{n'-1} = 0, T_{n'} = 1$
Then as proved above
$T_m = \sum_{r=1}^{n'} b_r k_r^m$, if $m > n'$
where $\frac{1}{k_r}$ is a root of $f(x)=0$

---
[`page87.jpg`, right-hand page]

Now roots of $f(x)=0$ ~~are~~ consist of roots of $1-x=0, 1-x^2=0, \dots, 1-x^n=0$
$\therefore k_1=1, k_2=-1, k_3=1, \dots$ and so on.
~~Together they can be combined to give $n$ distinct roots, i.e.~~ [crossed out on the page]
In general, $k = \cos \frac{2\pi a}{b} + i \sin \frac{2\pi a}{b}$
where $1 \le b \le n$, $1 \le a \le b$, i.e. $1 \le a \le b \le n$
$b_1, b_2, \dots b_n$ are given as earlier. $KB = M$
Then we can see that, if $m \le n$ then
$P(m)$ is given by $\sum_{r=1}^{n'} b_r k_r^{m+n'}$, $n' = \frac{n(n+1)}{2}$
~~All t~~ Note: All these formulaes fail when $K$ is a singular matrix. Thus these formulas are not real. (As when $k_{r_1} = k_{r_2} = 1, K$ is singular)
To be contd.

To prove:
If two ~~rods~~ straight conductors of same length $l$ are kept parallel to each other carrying currents $I_1$ and $I_2$ in same direction, then force experienced by one conductor due to magnetic field produced by other conductor is given by ["straight conductors" is written above the struck word]
$F = \frac{\mu_0}{4\pi} \frac{2 I_1 I_2}{r} (\sqrt{r^2+l^2}-r)$
where $r$ is the distance between them.

[`page88.jpg`, left-hand page]

Proof:
[Figure: two upright conductors, CD on the left (C at the top, D at the foot; both letters are written over struck ones) and AB on the right (A at the top, B at the foot), with arrows for the currents $I_2$ (in CD) and $I_1$ (in AB), both upward. P is a point of CD. A level line from P to AB is marked $r$; the lines from P to A and from P to B make the angles $\theta'$ and $\theta$ with it. On AB the part above the level line is marked $l-x$ and the part below it $x$. An arrow from P pointing down and to the left is marked $B$.]
Let P be a point on CD such that $PD=x$.
Let $\vec{B}$ be the magnetic field produced at P due to AB. [a "d" is struck out before $\vec{B}$]
Obviously
$B = \frac{\mu_0}{4\pi} \frac{I}{r} (\sin \theta + \sin \theta')$
$= \frac{\mu_0}{4\pi} \frac{I_1}{r} (\frac{x}{\sqrt{r^2+x^2}} + \frac{l-x}{\sqrt{r^2+(l-x)^2}})$
Now if $dF$ is the force on a small length $\vec{dx}$ of CD of which P is the midpoint then ["if" is inserted above the line]
$d\vec{F} = I_2 \vec{dx} \times \vec{B}$
Since $\vec{dx}$ and $\vec{B}$ are $\perp$ to each other
$dF = I_2 dx \cdot B$
$= \frac{\mu_0}{4\pi} \frac{I_1 I_2}{r} (\frac{x}{\sqrt{r^2+x^2}} + \frac{l-x}{\sqrt{r^2+(l-x)^2}}) dx$
Total Force on CD can be found by integrating $dF$ ~~over 0 to l~~.

---
[`page88.jpg`, right-hand page]

$\therefore F = \int_0^F dF = \int_0^l \frac{\mu_0}{4\pi} \frac{I_1 I_2}{r} (\frac{x}{\sqrt{r^2+x^2}} + \frac{l-x}{\sqrt{r^2+(l-x)^2}}) dx$
$= k \int_0^l (\frac{x}{\sqrt{r^2+x^2}} + \frac{l-x}{\sqrt{r^2+(l-x)^2}}) dx$
where $k = \frac{\mu_0}{4\pi} \frac{I_1 I_2}{r}$
$\therefore F = \frac{\mu_0}{4\pi} \frac{2 I_1 I_2}{r} (\sqrt{r^2+l^2} - r)$
Hence proved.
Also, $\frac{F}{l}$ = Force per unit length of conductor
$= \frac{\mu_0}{4\pi} \frac{2 I_1 I_2}{r} (\frac{\sqrt{r^2+l^2} - r}{l})$
If the conductors are of infinite length.
RHS $= \frac{\mu_0}{4\pi} \frac{2 I_1 I_2}{r} \text{lt}_{l \to \infty} (\frac{\sqrt{r^2+l^2}-r}{l})$
$= \frac{\mu_0}{4\pi} \frac{2 I_1 I_2}{r}$

Chapter-4 contd.

> **[Note]** The page has "Chapter-4 contd.". What follows continues the passage on expressions and their degrees, which stands under "Chapter-2 Contd." and "Chapter 8. contd." earlier in this volume; Chapter 4 of this volume is "Puzzles". The chapter number is the notebook's.

Let E be an expression of the form [a word is struck out before "an"]
$P_1^{e_1} P_2^{e_2} \dots P_n^{e_n}$
where $P_1, \dots P_n$ are all the prime nos. $< P$ another prime no. and $e_1, \dots e_n \in Z$, ["all the" is inserted with a caret]
then in $E \pmod P$, $e_1 \dots e_n$ can each take $(2n_1-1)(2n_2-1)\dots(2n_k-1)$ values where $n_m = {}^{P_m}N_{P}$ ["each" is inserted with a caret]

[`page89.jpg`, left-hand page]

It is because, for e.g. if $n_m = 3$,
$e_m$ can take values $-2, -1, 0, 1, 2$, i.e. [a figure is struck out before $-2$]
$5 = 2 \cdot 3 - 1$ values. All other values give repeated values of $E \pmod P$.
Thus total possible combinations of $E$
$= n(E) = (2n_1-1) \cdot (2n_2-1) \dots (2n_n-1)$
$= \prod_{m=1}^n (2n_m-1)$ [a product is struck out before it]
where $n = P_n(P)$ (i.e. no. of prime nos. before $P$)

From all these values, no. of values where
$E < 1$, $n'(E) = \frac{n(E)}{2} = \frac{1}{2} \prod_{m=1}^n (2n_m-1)$

> **[Note]** $n(E)$ is a product of odd numbers, so it is odd: the pairing of $E$ with $\frac{1}{E}$ leaves $E = 1$ (all exponents $0$) on its own, and $n'(E) = \frac{n(E)-1}{2}$.

This is because $E$ is of the form $\frac{p}{q}$ where
$p, q \in N$ and $n(E)$ is the all possible values of $p$ and $q$ so that $E \pmod P$ is unique

> **[Note]** Not so. Inside the range $-n_m < e_m < n_m$ the exponents $e$ and $e - n_m$ give the same value modulo $P$ ($P = 7$: $2^1 \equiv 2^{-2}$, since $2^1 \cdot 2^2 = 8$). $n(E)$ is a count of lists of exponents, not of values modulo $P$, and can far exceed the $P - 1$ possible values ($P = 7$: $n(E) = 5 \cdot 11 \cdot 11 = 605$).

But if $\frac{p_1}{q_1}$ is one possibility, $\frac{q_1}{p_1}$ is also a possibility and since $p_1 \neq q_1 \pmod P$, $\frac{p_1}{q_1} \not\equiv \frac{q_1}{p_1} \pmod P$ [the stroke through the second sign is faint]

> **[Note]** The step does not hold: $\frac{p_1}{q_1} \equiv \frac{q_1}{p_1}$ exactly when $p_1^2 \equiv q_1^2$, which also happens for $p_1 \equiv -q_1$ (modulo $5$: $2 \not\equiv 3$ and $2^2 \equiv 3^2$). It is not needed for the count.

~~Thus, toto~~ Also, if $p_1 > q_1$, $q_1 < p_1$ or $\frac{q_1}{p_1} < 1$ ["if" is inserted with a caret]

Thus total possibilities so that $E < 1$ is
$\frac{n(E)}{2}$.
Also if $E$ can be negative as well, there are two possibilities; hence total poss.
$= 2 \times \frac{n(E)}{2} = n(E)$

---
[`page89.jpg`, right-hand page]

~~Now~~ The previous example was for a first degree expression, i.e. where the exponents of each integer is integer itself. But when at least one exponent is itself a first degree expression then the exp. is called second degree. Thus if $E^2$ is a second degree exp. it is of the form
$E^2 = P_1^{E_1'} \cdot P_2^{E_2'} \dots P_n^{E_n'}$

☆ If $q(a) \equiv \frac{a^{P-1}-1}{P} \pmod P$
then $q(ab) \equiv q(a)+q(b)$
Proof :- $q(ab) \equiv \frac{(ab)^{P-1}-1}{P}$
Now $q(a) \equiv \frac{a^{P-1}-1}{P}$ and $q(b) \equiv \frac{b^{P-1}-1}{P}$
$\therefore q(a)q(b) \cdot P \equiv \frac{(a^{P-1}-1)(b^{P-1}-1)}{P}$
$\equiv \frac{(ab)^{P-1}-1}{P} - \frac{a^{P-1}-1}{P} - \frac{b^{P-1}-1}{P}$
$\equiv q(ab) - q(a) - q(b)$
But LHS $\equiv 0$
$\therefore q(ab) \equiv q(a)+q(b)$
Hence proved.

[`page90.jpg`, left-hand page]

Analogy of $\frac{m^{P-1}-1}{P}$ and $\log_e m$.
If $q(m) \equiv \frac{m^{P-1}-1}{P}$, then there's following similarities between $q(m)$ and $\log_e m$. [a mark is struck out before "If"]
1) $q(mn) = q(m) + q(n)$
2) $\frac{d}{dn} (m^n) = m^n \log_e m$, and $[\frac{d}{dn}]_{(\bmod P)} (m^n) = m^n q(m)$

A very important theorem :-
If $2^{2^n}+1 = P_1^{e_1} P_2^{e_2} \dots P_n^{e_n}$ such that $P_1, P_2, \dots, P_n$ are distinct prime nos. then
$2^{n+1} = F(P_i-1), i=1, 2, \dots n$
Proof :- let's assume that the smallest power of $2$ that divides one of $(P_i-1)$'s be $m_1$, i.e.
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
[`page90.jpg`, right-hand page]

We have to prove that $m_1 \ge n+1$.
let's denote $P_i' = \frac{2^{2^n}+1}{P_i} = \frac{M}{P_i}$ for simplicity.
Then we've, $P_i = F(2^{M-1}-1)$ ... (i) [a symbol is struck out after the bracket]
and $P_i = F(2^{P_i-1}-1)$ ... (ii)
$\therefore P_i = F(2^{P_i-1}(2^{M-P_i}-1))$
$= F(2^{P_i(P_i'-1)}-1)$
$= F(2^{P_i'-1}-1)$ ... (iii)
From (ii) and (iii), we've
$P_i = F(2^{HCF(P_i-1, P_i'-1)} - 1)$
~~Now $HCF(P_i-1, P_i'-1) = 2^{m_1}, \forall i=1, 2, \dots n$~~
~~$\therefore P_i = F(2^{2^{m_1}}-1)$~~ [both lines are struck out on the page, the second scribbled over]
Also From (i) and (ii), we've
$P_i = F(2^{HCF(M-1, P_i-1)} - 1)$
~~But~~ $\therefore P_i = F(2^{HCF(P_i-1, P_i'-1, M-1)} - 1)$
But $HCF(P_i-1, P_i'-1, M-1) = 2^{m_1}$ [a start is scribbled out before $HCF$]

> **[Note]** False in general ($2^{m_1}$ being the smallest power of 2 among the $P_j - 1$). For $n = 9$, $M = 2^{512} + 1$ has the prime factor $2424833$, with $2424833 - 1 = 37 \cdot 2^{16}$, and for this prime the HCF is $2^{16}$, while another prime factor $Q$ of $M$ has $2^{12}$ not a factor of $Q - 1$, so $m_1 \le 11$. For $n = 5, 6, 7$ the claim holds. In general the HCF is the power of 2 in $P_i - 1$ itself, which is enough for the theorem. The notebook wrote "Not so good proof" over the end of this proof, on the next page, and gives a second proof there.

$\forall i=1, 2, \dots n$

[`page91.jpg`, left-hand page]

[Written across the top of the left-hand page and underlined, with an arrow pointing down at the first line.]

Not so good proof

$\therefore P_i = F(2^{2^{m_1}}-1), \forall i=1, 2, \dots n$
$\therefore P_1 P_2 \dots P_n = F(2^{2^{m_1}}-1)$ ($\because P_i$'s are distinct)

> **[Note]** The statement of the theorem has $2^{2^n}+1 = P_1^{e_1} \dots P_n^{e_n}$; the product of the distinct primes is the Fermat number only if every $e_i = 1$. The exponents are dropped here. (Whether a Fermat number can have a square factor is not known.)

i.e. $2^{2^n}+1 = F(2^{2^{m_1}}-1)$
But this is possible only when $m_1 \ge n+1$
Hence proved.
Note : Here we've used the fact that $HCF(P_i-1, P_i'-1) = 2^{m_1} a$ [two words are struck out before $HCF$]
where $a$ is odd. Proof of this is given below.
First if $i=1$, $P_1' = (1+2^{m_2} a_2) (1+2^{m_3} a_3) \dots (1+2^{m_n} a_n)$
$= 1+2^{m_2} a_2 + 2^{m_3} k$
where $k$ is odd
$= 1+2^{m_2} a'$ where $a'$ is odd.

> **[Note]** "$a'$ is odd" fails when two of the exponents are equal: $(1 + 2 \cdot 1)(1 + 2 \cdot 1) = 9 = 1 + 2^3$. The case $i \neq 1$ below supposes that $P_1$ alone has the smallest exponent. The exponents $e_i$ are left out as well. See the note on the facing page for the failure of the conclusion.

$\therefore HCF(P_1-1, P_1'-1)$
$= HCF(2^{m_1} a_1, 2^{m_2} a') = 2^{m_1} a$
where $a$ is odd.

If $i \neq 1$,
$P_i' = (1+2^{m_1} a_1) \dots$
$= 1+2^{m_1} a_1 + 2^{m} k'$ where $m > m_1$ and $k$ is odd
$= 1+2^{m_1} a'$, where $a'$ is odd
$\therefore HCF(P_i-1, P_i'-1)$
$= HCF(2^{m_i} a_i, 2^{m_1} a') = 2^{m_1} a$
where $a$ is odd.
Hence proved.

---
[`page91.jpg`, right-hand page]

Aliter Proof of the theorem :-
Let $2^{2^n}+1 = P_1^{e_1} \cdot P_2^{e_2} \dots P_m^{e_m}$
Then $P_i^{e_i} = F(2^{2 \cdot 2^n}-1)$
Let ${}^{2}N_{P_i^{e_i}} = 2^{m_i}$ *, i.e. $P_i^{e_i} = F(2^{2^{m_i}}-1)$
(* ${}^{2}N_{P_i^{e_i}} = F(2 \cdot 2^n)$, it is of the form $2^{m_i}$)
Now $P_i^{e_i} = F(2^{2^n}+1)$
$= F(2^{2^{m_i}}-1)$
$\therefore P_i^{e_i} = F(2^{2^{m_i}(2^{n-m_i}-1)}+1)$ (if $m_i < n_i$) [parts of the exponent are written over]
We can see, if $n_i = m_i$, $P_i^{e_i} = F(2)$, N.A.
But $2^{2^{m_i}} = P_i^{e_i} q + 1$
$\therefore P_i^{e_i} = F((P_i^{e_i} q+1)^{(2^{n-m_i}-1)}+1)$
$= F(2)$, N.A.
$\therefore m_i \nless n_i$ and $m_i \neq n_i$

> **[Note]** Here and in the three lines around it the page has $n_i$; $n$ is the fixed exponent of the Fermat number and has no index. A slip of the pen, of no consequence. This second proof is correct and complete.

$\therefore m_i > n_i$ for which
$P_i^{e_i} = F(2^{2^n(2^{m_i-n}-1)}+1)$
which is ~~possible~~ true ($\because P_i^{e_i} = F(2^{2^n}+1)$)
$\therefore m_i \ge n+1$ $\forall i=1, 2, \dots, m$
Also $P_i^{e_i} = F(2^{P_i^{e_i-1}(P_i-1)}-1)$

[`page92.jpg`, left-hand page]

[In a drawn box at the top of the left-hand page. It is the footnote to the star at the Note below.]

* $\because P_i^{e_i} = F(2^{2^n}+1)$
$= F(2^{2^{n+1}}-1)$
and ${}^{2}N_{P_i^{e_i}} \ge n+1$

$\therefore HCF(P_i^{e_i-1}(P_i-1), 2^{m_i}) = 2^{m_i}$, $m_i \ge n+1$
$\therefore 2^{m_i} = F(P_i-1)$ ($\because P_i^{e_i-1}$ is odd)
or $2^{n+1} = F(P_i-1) \forall i=1, 2, \dots m$
Hence proved.
Note :- In fact ${}^{2}N_{P_i^{e_i}} = 2^{n+1}$ $\forall i=1, 2, \dots, m$ *

Alternative statement of Four colour theorem [a drawn frame encloses this heading and the statement]

> **[Note]** The statement (five regions cannot each touch the other four) is true and follows from the four colour theorem. It does not imply it, so it is not an alternative statement of it: a classical confusion.

If there are four closed figures of any shape such that ~~every~~ each one of them ~~touches the other~~ have more than one consecutive points common with the other three, then there cannot exist a fifth closed figure which have more than one consecutive points ~~with~~ common to all the other four. [two words are struck out after "closed"; "each" is written above "every"]
For e.g. if $1, 2, 3, 4$ are the closed figures.

[Figure: a first drawing, scribbled out; beside it the figure. Three regions lie together, 1 at the left, 2 at the upper right and 3 below 2, and a fourth region, 4, is drawn round all three. Points are marked on the boundaries: A at the top, B where 1 and 2 meet the boundary of 4, C at the top right of 2, D at the foot where 1 and 3 meet the boundary of 4, E in the middle where 1, 2 and 3 meet, F at the lower left.]

We see $AB$ and $FD$ is common to 1 and 4,
$BC$ common to 2 and 4
$DE$ common to 1 and 3
$CE$ common to 2 and 3
$CD$ common to 3 and 4
and, $BE$ common to 1 and 2.

---
[`page92.jpg`, right-hand page]

The theorem states that there cannot exist any other closed figure 5 s.t. 5 has some points common to all of $1, 2, 3, 4$

Thus if adjacency is the criterion which is defined by as ~~if 1 and 2 are~~ two shapes are called adjacent if they share more than one consecutive points between them.
$\Rightarrow$ Thus if $1, 2, 3, 4$ are four shapes mutually
adjacent to each other there can't exist a shape
5 which is adjacent to all of $1, 2, 3$ and $4$.
This is four colour theorem.

Chapter 9 Contd.
In Property 1, there will be a change.
This is as follows :-
If $x \neq P$ and $x \neq P^2$, then $d(x)$ is
continuous and differentiable.
For $x \neq P^2$ it is already proved. Lets prove non differentiability at $x=P$ (Prime no.)
Here $\text{lt}_{x \to P^-} P(x) = \text{lt}_{x \to P^+} P(x) - 1$
$\therefore \text{Lt}_{h \to 0^-} \frac{d(x+h)-d(x)}{h} \neq \text{Lt}_{h \to 0^+} \frac{d(x+h)-d(x)}{h}$
Hence the result.

[`page93.jpg`, left-hand page]

Now lets calculate ~~in $d(x)$~~ the change in $d(x)$ in the infinitesimally small interval in the vicinity of $P$ and $P^2$.
Here $\text{lt}_{x \to P^-} d(x) = \text{lt}_{x \to P^-} \prod_{i=1}^{P(\sqrt{x})} (1-\frac{1}{P_i}) - \frac{P(x)-P(\sqrt{x})}{x}$ [the numerator is written again above a struck one]
Let $P(P) = a, P(\sqrt{P}) = b$
$\prod_{i=1}^{P(\sqrt{P})} (1-\frac{1}{P_i}) = m$
$\therefore$ Above limit $= \text{lt}_{x \to P^-} m - \frac{a-1-b}{P}$
Since $\text{lt}_{x \to P^-} P(x) = a-1$ but $\text{lt}_{x \to P^-} (P(\sqrt{x})) = b$
Also $d(P) = m - \frac{a-b}{P}$
$\therefore d(P) - \text{lt}_{x \to P^-} d(x) = -\frac{1}{P}$
Thus $d(x)$ takes an abrupt fall when $x \to P^-$,

---
[`page93.jpg`, right-hand page]

Similarly, if $\text{lt}_{x \to P^{2-}} d(x) = m - \frac{a-b}{P^2}$ ["if" is inserted above the line]
and $d(P^2) = m(1-\frac{1}{P}) - \frac{a-(b+1)}{P^2}$
$= m - \frac{a-b}{P^2} - \frac{m}{P} + \frac{1}{P^2}$
$\therefore d(P^2) - \text{lt}_{x \to P^{2-}} d(x) = \frac{1}{P^2} (1-mP)$
Now, $m = (1-\frac{1}{P_1}) \dots (1-\frac{1}{P_y})$
such that $P_y < P$
Hence $m > (1-\frac{1}{2})(1-\frac{1}{3}) \dots (1-\frac{1}{P})$
or $m > \frac{1}{P}$
$\therefore mP > 1$
or $1-mP < 0$
$\therefore$ Here also $d(P^2) - \text{lt}_{x \to P^{2-}} d(x) < 0$
Thus $d(x)$ takes a fall when $x \to P^{2-}$.
~~In the r~~ We have seen earlier that $d(x)$ is an increasing function in the regions of differentiability. Since they ~~but~~ decreases when a prime no. is encountered, they donot go out of bound and as obtained earlier,
$\text{lt}_{x \to \infty} d(x) = 0$
To be contd.

[`page94.jpg`, left-hand page. The page has "Ch-12" for the chapter number]

# Chapter 12 Series revisited
If $T_n = \sum_{i=1}^r a_i T_{n-i}$
then, $T_n = \sum_{i=1}^r b_i k_i^n$
Such that
$a_m = (-1)^{m-1} \sum k_{m_1} k_{m_2} \dots k_{m_m}$
$m = 1, 2, \dots r$
and, $\begin{bmatrix} k_1 & k_2 & \dots & k_r \\ k_1^2 & k_2^2 & \dots & k_r^2 \\ \vdots & \vdots & & \vdots \\ k_1^r & k_2^r & \dots & k_r^r \end{bmatrix} \begin{bmatrix} b_1 \\ b_2 \\ \vdots \\ b_r \end{bmatrix} = \begin{bmatrix} T_1 \\ T_2 \\ \vdots \\ T_r \end{bmatrix}$
or $KB = T$ [a symbol is struck out before it]
provided $K$ is not a singular
matrix. $(k_i \neq 1 \forall i$ and $k_i \neq k_j, \text{if } i \neq j)$

> **[Note]** The determinant of $K$ is $(\prod k_i) \cdot \prod_{i<j} (k_j - k_i)$: the condition is $k_i \neq 0$, not $k_i \neq 1$. ($r = 1$: $k_1 = 1$ gives $K = [1]$.)

In general, $k_1, k_2, \dots k_r$ are the
solutions of the equation
$a_r + a_{r-1} x + a_{r-2} x^2 + \dots a_1 x^{r-1} - x^r = 0$
So, $k_1, \dots, k_r$ may be imaginary
for e.g. if $F_n = -F_{n-1} - F_{n-2}$ ($F_1=F_2=1$)
Then, $k_1 = \omega, k_2 = \omega^2, b_1=b_2=-1$
$\therefore F_n = -(\omega^n + \omega^{2n})$

---
[`page94.jpg`, right-hand page]

Properties
1. $\text{lt}_{n \to \infty} \frac{T_n}{T_{n-1}} = k_m$, where $1 \le m \le r$ since $m$ has no preference

> **[Note]** The limit, when one $k$ is larger in size than the others, is that $k$; and there may be none. For the example on the facing page ($F_n = -F_{n-1} - F_{n-2}$, $F_1 = F_2 = 1$: the series $1, 1, -2, 1, 1, -2, \dots$) the ratios are $1, -2, -\frac{1}{2}, 1, -2, -\frac{1}{2}, \dots$

If the series is as
$T_n = \sum_{m=1}^r a_m T_{n-m} + f(n)$
then $T_n = \sum_{m=1}^r b_m k_m^n + R_n$
where $R_n = f(n) T_1 + f(n-1) T_2 + \dots f(1) T_n$
$= \sum_{m=1}^n f(n+1-m) T_m$
$= \sum_{m=1}^n (f(n+1-m) \sum_{a=1}^r b_a k_a^m)$

> **[Note]** The series that multiplies $f$ must be the unit series (first terms $0, \dots, 0, 1$), not the series $\sum b_a k_a^m$ of the first part. Order 1, $T_n = 2T_{n-1} + 1$, $T_0 = 3$: $T_1 = 7$, and the formula gives $12$. Volume 2 has the same formula.

Special cases -
1. If $f(n) = a = \text{constant}$
then $R_n = \sum_{m=1}^n (a \sum_{p=1}^r b_p k_p^m)$
$= a \sum_{m=1}^n \sum_{p=1}^r b_p k_p^m$

[`page95.jpg`, left-hand page]

$\therefore T_n - T_{n-1}$
$= \sum b_m k_m^n - \sum b_m k_m^{n-1}$
$+ a [\sum_{m=1}^n \sum b_p k_p^m - \sum_{m=1}^{n-1} \sum b_p k_p^m]$
$= \sum b_m k_m^{n-1} (k_m-1) + a \sum_{p=1}^r b_p k_p^n$
$= \sum b_m k_m^{n-1} [k_m(1+a)-1]$
If $<T_n>$ is an A.P., RHS must be constant $\neq 0$

> **[Note]** The term of $k_m$ also drops out of the difference when $k_m = \frac{1}{1+a}$. With $a = 1$, $k = (1, \frac{1}{2})$, $b = (1, 1)$ the difference is $1$ for every $n$. So $k_m = 1$ or $0$ does not follow. Volume 2 has the same sentence.

$\therefore k_m=1$ or $0$ (all $k$'s shouldn't be 0)
$\therefore T_n - T_{n-1} = \sum b_m k_m a$
$= d (\text{constant}) (\because k_m^{n-1}=k_m \text{ if } k_m=1, 0)$
Thus, $T_n = T_0 + nd$
$= \sum b_m + n a \sum b_m k_m$
$= C + nd$
where $C = T_0$

> **[Note]** For $n \ge 1$ the value is $\sum b_m k_m + n a \sum b_m k_m$, so $C = \sum b_m k_m$. $T_0 = \sum b_m$ also contains the $b_m$ that belong to $k_m = 0$, which appear in no later term ($r = 1$, $k_1 = 0$, $b_1 = 1$: the series is $1, 0, 0, \dots$).

---
[`page95.jpg`, right-hand page]

# Part 2 Continuous Series
If instead of $T_n = \sum_{i=1}^r a_i(T_{n-i})$, $n > r$
We have,
$T(n) = \int_0^r f(x) T(n-x) dx, n > r$
$= \phi(n), 0 \le n \le r$
where $\phi(n)$ is a function of $n$,
then $T(n)$ is a continuous function iff
1) $\phi$ is continuous in $[0, r]$ and
2) $\text{lt}_{n \to r^+} T(n) = \phi(r) = \text{lt}_{n \to r^-} \phi(n)$
Otherwise, $T(n)$ is continuous everywhere except at $n=r$. (if (2) is not valid)
Note: 1) Here $n, r \in R$ whereas in earlier cases $n, r \in N$ in case of discrete series.
2) We have $\text{lt}_{n \to r^+} T(n) = \phi(r) = T(r) = \int_0^r f(x) T(r-x) dx$
$\therefore \phi(r) = \int_0^r f(x) \phi(r-x) dx$
in case of continuous $f^n$ $T(n)$.

[`page96.jpg`, left-hand page]

In general,
$T(r+dr) = \int_0^{dr} f(x) T(r+dr-x) dx$
$+ \int_{dr}^r f(x) T(r+dr-x) dx$
$= \int_0^{dr} f(dr-x) T(r+x) dx$
$+ \int_{dr}^r f(r+dr-x) T(x) dx$
Special case :- $f(x) = 1$
$\therefore T(r+dr) = \int_0^{dr} T(r+x) dx + \int_{dr}^r T(x) dx$
$= \int_0^{dr} T(r+x) dx + \int_{dr}^r \phi(x) dx$
if $dr > 0$
$= \int_r^{r+dr} T(x) dx + \int_{dr}^r \phi(x) dx$
Taking $n = r+dr$, we have
$T(n) = \int_r^n T(x) dx + \int_{n-r}^r \phi(x) dx$
if $n - r \le r$
$\Rightarrow n \le 2r$

---
[`page96.jpg`, right-hand page]

In general, if $dr < r$, then
~~$T(n) =$~~ $T(n+dr) = \int_0^{dr} T(n+x) dx + \int_{dr}^r T(n-r+x) dx$
$= \int_n^{n+dr} T(x) dx + \int_{dr}^r T(n-r+x) dx$
s.t if $mr < n \le (m+1)r$
then $mr < n-r+x \le (m+1)r$

> **[Note]** For the $x$ of the second integral ($dr \le x \le r$) this does not hold: $m = 1$, $r = 1$, $n = \frac{3}{2}$, $x = \frac{1}{4}$ give $n - r + x = \frac{3}{4}$. It holds with $(m-1)r$ on the left.

Note: We can write $\int_0^r f(x) T(n-x) dx$
or $T(n) = \int_{n-r}^n f(n-x) T(x) dx$
This form is more useful in finding the soln of $T(n)$. ["more" is inserted with a caret]
Related Topic :- Continuous equation
We know a polynomial eq$^n$ is of the form
$a_0 x^n + a_1 x^{n-1} + \dots + a_n = 0$
In continuous form, we can write

[`page97.jpg`, left-hand page]

$\int_0^n a(r) x^r dr = 0$ [a symbol is struck out inside $a(\;)$]
where $a(x)$ is a continuous $f^n$ in $[0, n]$
$n^n - {}^{n}C_{1} (n-1)^n + {}^{n}C_{2} (n-2)^n - \dots + (-1)^{n-1} \, {}^{n}C_{n-1} 1^n = n!$ [in a drawn box, marked with a star]

An important note :-
Theorem :
$D^n f(x) = \text{lt}_{dx \to 0} \frac{\sum_{r=0}^n (-1)^r \, {}^{n}C_{r} f(x + (n-r) dx)}{(dx)^n}$
where $n \in N$.
Proof: ~~We~~ $D' f(x) = \text{lt}_{dx \to 0} \frac{f(x+dx) - f(x)}{dx}$
So $P(1)$ holds.
Let $P(m)$ holds, $m \in N$.
$\therefore D^m f(x) = \text{lt}_{dx \to 0} \frac{\sum_{r=0}^m (-1)^r \, {}^{m}C_{r} f(x+(m-r) dx)}{(dx)^m}$

---
[`page97.jpg`, right-hand page]

$\therefore D^{m+1} f(x)$
$= \text{lt}_{dx \to 0} \frac{D^m f(x+dx) - D^m f(x)}{dx}$
$= \text{lt}_{dx \to 0} \frac{\sum (-1)^r \, {}^{m}C_{r} f(x+(m+1-r) dx) - \sum (-1)^r \, {}^{m}C_{r} f(x+(m-r) dx)}{(dx)^{m+1}}$

> **[Note]** The two values of $D^m f$ are replaced by their difference quotients taken with the same $dx$ as the outer limit: an iterated limit is written as a single one, and no condition on $f$ is stated. For a function with $n$ continuous derivatives the theorem is true.

After simplification, we'll obtain
$= \text{lt}_{dx \to 0} \frac{\sum_{r=0}^{m+1} (-1)^r \, {}^{m+1}C_{r} f(x+(m+1-r) dx)}{(dx)^{m+1}}$
(By applying, ${}^{m}C_{r} + {}^{m}C_{r-1} = {}^{m+1}C_{r}$)
Hence $P(m+1)$ holds if $P(m)$ holds.
Hence by MI, $P(n)$ is true $\forall n \in N$.
Hence proved.

[`page98.jpg`, left-hand page]

In view of the above theorem,
we can similarly define
$D^m(x) = \text{lt}_{dx \to 0} \frac{[\sum_{r=0}^\infty (-1)^r \frac{m(m-1)\dots(m-r+1)}{r!} f(x+(m-r) dx)]}{(dx)^m}$
where $m \in R$.

# Chapter-13
# Summation
$S_m = 1^m + 2^m + \dots + n^m$
Some results :-
1) $S_m = \frac{1 - (n+1)^{m+1} + \sum_{r=0}^{m-1} {}^{m+1}C_{r} S_r}{m+1}$ [the upper limit is written after a struck-out $m+1$; two symbols are scribbled over]

> **[Note]** The numerator has the wrong sign throughout ($m = n = 1$: $\frac{1 - 4 + 1}{2} = -1$, and $S_1 = 1$). The notebook puts it right in the boxed equation (i) of the facing page.

Proof: Look at the identity
$(n+1)^{m+1} - n^{m+1} = \sum_{r=0}^m \ ^{m+1} C_r n^r$
$n^{m+1} - (n-1)^{m+1} = \sum_{r=0}^{m} {}^{m+1}C_{r} (n-1)^r$ [a struck-out expression stands before the sum]
Similarly, $(n-1)^{m+1} - (n-2)^{m+1} = \sum_{r=0}^{m} {}^{m+1}C_{r} (n-2)^r$
...
$2^{m+1} - 1 = \sum_{r=0}^m \ ^{m+1} C_r 1^r$

---
[`page98.jpg`, right-hand page]

Adding;
$(n+1)^{m+1} - 1 = \sum_{r=0}^m \ ^{m+1} C_r S_r$
Similarly, $(n+1)^{m+1} - 1 = \sum_{r=0}^{m} {}^{m+1}C_{r} S_r$
$= S_m (m+1) + \sum_{r=0}^{m-1} \ ^{m+1} C_r S_r$
$\therefore S_m = \frac{-(\sum_{r=0}^{m-1} {}^{m+1}C_{r} S_r) + (n+1)^{m+1} - 1}{m+1}$ [in a drawn box, marked "eq$^n$ (i)"]
2) Similarly by using the identity
$n^{m+1} - (n-1)^{m+1} = \sum_{r=0}^m (-1)^{r+1} \, {}^{m+1}C_{r} n^r$

> **[Note]** The sign of $n^r$ is $(-1)^{m-r}$; $(-1)^{r+1}$ agrees with it only for odd $m$ ($m = n = 2$: $8 - 1 = 7$, and the right-hand side is $-1 + 6 - 12 = -7$). The result (ii) drawn from it has the right sign.

we can get ["can" is inserted]
$S_m = \frac{n^{m+1} + \sum_{r=0}^{m-1} (-1)^{m+1-r} \, {}^{m+1}C_{r} S_r}{m+1}$ [marked "eq$^n$ (ii)"; the exponent of $-1$ is written above a struck-out one, and a struck-out factor stands before the bracket]

[`page99.jpg`, left-hand page]

So, results are
1) $S_m = \frac{(n+1)^{m+1} - 1 - \sum_{r=0}^{m-1} {}^{m+1}C_{r} S_r}{m+1}$ [a struck-out symbol stands before $(n+1)$]
2) $S_m = \frac{n^{m+1} + \sum_{r=0}^{m-1} (-1)^{m+1-r} \ ^{m+1} C_r S_r}{m+1}$
Properties
1) If, $S_m = \frac{a_0 n^{m+1} + a_1 n^m + \dots + a_m n}{a_{m+1}}$ [a struck-out symbol stands before the denominator]
then,
$a_0 + a_1 + \dots + a_m = a_{m+1}$
Proof: Since $S_m = 1$ if $n=1$
Hence the result.
2) $m+1 = F[n^{m+1} + \sum_{r=0}^{m-1} (-1)^{m+1-r} \, {}^{m+1}C_{r} S_r]$
$= F[(n+1)^{m+1} - 1 - \sum_{r=0}^{m-1} {}^{m+1}C_{r} S_r]$
Since $S_m$ is a whole no. the result follows from (1) and (2).
3) $n(n+1) = F(S_m), m \neq 0$
(Algebraically)
i.e. $S_m = n(n+1) \phi(n)$ where $\phi(n)$ is a polynomial of $n$. [here and in 3) above, a 2 is struck out under $n(n+1)$]

---
[`page99.jpg`, right-hand page]

Proof: We know result is valid for $m=1, 2$.
let result $R(m)$ be valid for
$m=1, 2, \dots (r-1)$
Then
$S_r = \frac{(n+1)^{r+1} - 1 - n - \sum_{k=1}^{r-1} {}^{m+1}C_{k} S_k}{r+1} \quad (\because S_0 = n)$ [the $k$'s are written over $r$'s]

> **[Note]** The page has ${}^{m+1}C_{k}$; ${}^{r+1}C_{k}$ is meant (equation (i) with $r$ for $m$).

Since $R(m)$ is valid for $S_k, k=1, 2, \dots r-1$
we have
$S_r = \frac{(n+1)^{r+1} - (n+1)}{r+1} - n(n+1) \psi(n)$ [under $n(n+1)$ a 2 is struck out]
$= \frac{(n+1) [(n+1)^r - 1]}{r+1} - n(n+1) \psi(n)$
$= \frac{n(n+1) [(n+1)^r - 1]}{n(r+1)} - n(n+1) \psi(n)$
$= n(n+1) f(n) \quad (\because n = F((n+1)^r - 1))$
Hence proved.
by the principle of MI.

[`page100.jpg`, left-hand page]

4) ~~If~~ $n(n+1)(2n+1) = F(S_m)$
if $m$ is even $> 0$
Proof: Let the result be denoted by $R(m)$.
$\therefore R(2)$ is true.
Let $R(2), R(4), \dots R(2r)$ be true.
Now adding (1) and (2) we obtain
$S_m = \frac{(n+1)^{m+1} + n^{m+1} - 2 (\sum_{r=0}^{m-2} {}^{m+1}C_{r} S_r) - 1}{m+1}$ [the minus sign before the 2 is written above a struck-out sign]
if $m$ is even.

> **[Note]** Adding (1) and (2) gives $2(m+1) S_m = (n+1)^{m+1} + n^{m+1} - 1 - 2 \sum {}^{m+1}C_{r} S_r$, the sum over the even $r$ from 0 to $m-2$: the denominators here and in the next formula should be $2(m+1)$ and $2(2r+3)$. The conclusion is not affected.

~~Now, $S_{2(r+1)} = (n+1)^{2r+3} + n^{2r+3} - (2n+1) - 2 \sum_{r=1} {}^{2r+3}C_{r} S_r$~~ [crossed out on the page with slanting strokes; the upper limit and the denominator are scribbled over]
Now, $S_{2(r+1)} = \frac{(n+1)^{2r+3} + n^{2r+3} - (2n+1) - 2 \sum_{k=2}^{2r} {}^{2r+3}C_{k} S_k}{2r+3}$ [the $k$'s are written over $r$'s]
Since ~~$S_k$~~ $R(k)$ is true; $k = 2, 4, \dots 2r$
$\therefore S_{2(r+1)} = \frac{n^{2r+3} + (n+1)^{2r+3} - (2n+1)}{2r+3}$
$- 2(2n+1) \phi(n)$

---
[`page100.jpg`, right-hand page]

$= (2n+1) \psi(n) - (2n+1) \phi(n)$
$= (2n+1) f(n) \quad (\because n^{2r+3} + (n+1)^{2r+3} = (2n+1) \psi(n))$
Also $S_n = n(n+1) \phi(n) \forall m > 0$ [written in between the lines]

> **[Note]** $S_m$ is meant; the page has $S_n$ as far as it can be read.

Hence by principle of MI,
$R(m)$ is valid $\forall m \in 2N$. [a struck-out word stands before $2N$]
5) $n^2(n+1)^2 = F(S_m)$, if $m$ is odd $> 1$
We can prove this by considering
$S_m$ obtained by subtracting
(1) from (2) [a struck-out symbol stands before (1)]
$S_m$ in terms of a polynomial [underlined; a small square is drawn before it]
If,
$S_m = a_0 n^{m+1} + a_1 n^m + \dots + a_m n$
then, we need to find $a_0, a_1, \dots a_m$
to know the complete polynomial.
Properties :- $a_3 = a_5 = a_7 = \dots = 0$
Proof: Before we prove this lets [a struck-out word stands after "Proof:"]
denote coefficient of $n^k$ in the
expansion of $S_r$ by $C(r, k)$.
$\therefore$ From (2), we have
$C(m, r) = \frac{1}{m+1} \sum_{k=r-1}^{m-1} (-1)^{m+1-k} \, {}^{m+1}C_{k} C(k, r)$ ... (3)
$(\because C(k, r) = 0$
if $(k - r) <$ [the number after the sign is lost at the edge of the paper]
and $C(m, m+1) = \frac{1}{m+1} = a_0$

[`page101.jpg`, left-hand page]

$\therefore a_1 = C(m, m)$
$= \frac{1}{m+1} \cdot {}^{m+1}C_{m-1} C(m-1, m)$
Now, $C(m-1, m) = \frac{1}{m}$
$\therefore a_1 = \frac{1}{m+1} \frac{(m+1)(m-1)}{2} \cdot \frac{1}{m}$

> **[Note]** The page has $(m+1)(m-1)$; ${}^{m+1}C_{m-1} = \frac{(m+1)m}{2}$ is meant, and the value $\frac{1}{2}$ that follows is right.

$= \frac{1}{2} \quad \forall m$.
Now, coming back to the proof,
we know
$n+1 = F(S_m) \quad \forall m \ge 1$
$\therefore$ By factor theorem we have
$a_0 (-1)^{m+1} + a_0 (-1)^m + \dots + a_m (-1) = 0$

> **[Note]** The second coefficient is written $a_0$ on the page; $a_1$ is meant, as the next line shows.

or $a_0 - a_1 + a_2 - a_3 + \dots = 0 \dots (i)$
~~Als~~ Also, $a_0 + a_1 + a_2 + \dots + a_m = S_m |_{n=1} = 1$ ... (ii)
Subtracting (i) from (ii), we get
$a_1 + a_3 + a_5 + \dots = \frac{1}{2}$
or, $\frac{1}{2} + a_3 + a_5 + a_7 + \dots = \frac{1}{2}$
$(\because a_1 = \frac{1}{2})$

---
[`page101.jpg`, right-hand page]

$\therefore a_3 + a_5 + \dots = 0$ ... (iii)
$\forall m \ge 1$
When $m=3, a_3=0$
$m=5, a_3 + a_5 = 0 \Rightarrow a_5 = 0 (\because a_3 = 0)$
and so on.
This assumption that if $a_3=0$ for $m=3$ ["for" is written above a struck-out $\forall$]
$a_3=0 \forall m$, is due to the fact that
$a_3 = C(m, m-2) = \frac{1}{m+1} \sum (-1)^{m+1-k} \ ^{m+1} C_k C(k, m-2)$
So $C(m, m-2)$ depends on $C(k, m-2)$ [a struck-out word stands after $C(m, m-2)$]
$k < m$
If all the $C(k, m-2), k < m = 0$
then by MI principle $C(m, m-2) = 0$

> **[Note]** $a_3$ is a different number for each $m$, as the notebook sees; but the reason given does not hold. The numbers $C(k, m-2)$ for $k < m$ are other coefficients (of $n^{m-2}$ in $S_k$) and are not zero: $C(4, 3) = \frac{1}{3}$. The form found on the next page, $C(m, r) = b_{m+1-r} \frac{\lfloor m}{\lfloor r}$ with $b$ free of $m$, closes the gap: $a_3 = 0$ for $m = 3$ gives $b_3 = 0$, and so on.

Same is valid for $a_5, a_7$ etc.
Hence proved.
From (i) and (iii), we get
$a_0 + a_2 + \dots = \frac{1}{2}$
We have $a_0 = \frac{1}{m+1}$
$\therefore a_2 + a_4 + \dots = \frac{1}{2} - \frac{1}{m+1} = \frac{m-1}{2(m+1)}$

[`page102.jpg`, left-hand page]

Now lets put $C(m, r) = b_{m+1-r} \frac{\lfloor m}{\lfloor r}$
Then from (3) we have
$b_{m+1-r} \frac{\lfloor m}{\lfloor r} = \frac{1}{m+1} \sum_{k=r-1}^{m-1} (-1)^{m+1-k} \frac{\lfloor m+1}{\lfloor m+1-k \; \lfloor k} \frac{\lfloor k}{\lfloor r} b_{k+1-r}$
$= \frac{\lfloor m}{\lfloor r} \sum_{k=r-1}^{m-1} (-1)^{m+1-k} \frac{b_{k+1-r}}{\lfloor m+1-k}$
$\therefore b_{m+1-r} = \sum_{k=r-1}^{m-1} \frac{b_{k+1-r}}{\lfloor m+1-k} (-1)^{m+1-k}$ --- (4)
Now, $C(m, r) = a_{m+1-r}$
$\therefore b_{m+1-r} = a_{m+1-r} \frac{\lfloor r}{\lfloor m}$
$\therefore b_3 = b_5 = \dots = 0$
and $b_1 = \frac{1}{2}$. Also $b_0 = 1$
In (4) putting $k = m+1-t$ and
$r = m+1-a$
we ultimately get
$b_a = \sum_{t=2}^{a+1} (-1)^t \frac{b_{a+1-t}}{\lfloor t}$ --- (5)
Thus value of $b_a$ is independent [a struck-out word stands after $b_a$]
of $m$. Hence
$b_0, b_1, \dots$ are constants

---
[`page102.jpg`, right-hand page]

Thus we have
$S_m = \lfloor m \sum_{r=0}^m \frac{b_r}{\lfloor m+1-r} n^{m+1-r}$ --- (8)
where $<b_r>$ is given by relation (5)
and $b_0=1$.
From (5) we also get $\sum_{t=1}^{a+1} (-1)^t \frac{b_{a+1-t}}{\lfloor t} = 0$ ... (6)
Putting $k = a+1-t$, we get
$\sum_{k=0}^a (-1)^{a+1-k} \frac{b_k}{\lfloor a+1-k} = \sum_{k=0}^a (-1)^k \frac{b_k}{\lfloor a+1-k} = 0 \quad \forall a \ge 1$ ... (7) [the second sum and what follows it are in a drawn box]
Also from (8), putting $n=1$, we have
$\sum_{k=0}^a \frac{b_k}{\lfloor a+1-k} = \frac{1}{\lfloor a}$ ... (9) [in a drawn box]
Adding (7) and (9), we have
for $a \ge 1$, $\sum_{k=0}^{[a/2]} \frac{b_{2k}}{\lfloor a+1-2k} = \frac{1}{2 \lfloor a}$ ... (10)
Since $b_1, b_3, b_5 \dots$ are known,
(10) is more important result than (7) and (9).

[`page103.jpg`, left-hand page]

Thus, $b_{2k} = \frac{1}{2 \lfloor 2k} - \sum_{r=0}^{k-1} \frac{b_{2r}}{\lfloor 2(k-r)+1}$
for $k \ge 1$ --- (11)

# Harmonic series
When $m < 0$, $S_m = \frac{1}{1^{-m}} + \frac{1}{2^{-m}} + \dots + \frac{1}{n^{-m}}$
We cannot find a general expression for
$S_m$ in terms of $n$ in this case. We denote
$S_m$ by $H_{-m}$. [a struck-out symbol stands before $H_{-m}$]
Thus, $H_m = \frac{1}{1^m} + \frac{1}{2^m} + \dots + \frac{1}{n^m}, m > 0$ [first written $m \ge 0$; the lower stroke of the sign is scribbled out]
Obviously $H_m (\lfloor n)^m \in W$
We denote $H_m (\lfloor n)^m$ by $N_m$ [a struck-out symbol stands after "denote"]
Properties :-
i) If $P$ is a prime no. and $n = P-1$, then ["and $n = P-1$" is inserted above the line with a caret; "i)" is written beside a struck-out "1)"]
$P = F(N_m)$ ~~if $n = P-1$~~ [the subscript $m$ is written after a struck-out one]
Proof: ~~Let~~ We know that [a struck-out word stands before "that"]
$\frac{1}{r} \equiv r^{P-2} (\pmod P)$

---
[`page103.jpg`, right-hand page]

$\therefore H_m \equiv 1^{m(P-2)} + 2^{m(P-2)} + \dots n^{m(P-2)}$ [a struck-out symbol stands before the first term]
$(\pmod P)$
for all $m$
$\equiv S_{m(P-2)} (\pmod P)$
~~Now $n$~~
Now $n+1 = F(S_m) \forall m \ge 1$
$\therefore$ If $n=P-1, P = F(S_{m(P-2)})$
$\therefore H_m \equiv 0 (\pmod P) \Rightarrow P = F(N_m)$

> **[Note]** The factor $n+1$ of $S_m$ is a factor of the polynomial, whose coefficients are fractions; it is a factor of the number only when $P$ does not divide a denominator. Property i) is true exactly when $P-1$ is not a factor of $m$: for $P = 3$, $m = 2$, $H_2 = \frac{5}{4}$.

Hence proved.
(ii) If $m$ is odd, $(n+1)^2 = F(S_m)$ ~~$\therefore P^2 = F(S_{m(P-2)})$~~
$\therefore P^2 = F(N_m)$ if $m$ is odd and $n=P-1$

> **[Note]** False for $P = 3$, $m = 1$ ($H_1 = \frac{3}{2}$) and $P = 5$, $m = 3$ ($H_3 = \frac{2035}{1728}$); true when $P-1$ is not a factor of $m+1$ (for $m = 1$ and $P \ge 5$ it is Wolstenholme's theorem). The step fails as in i). The congruence modulo $P$ of i) cannot give $P^2$; the page has a first step struck out here, and iv) gives the congruence modulo $P^n$ that is needed.

(iii) $P = F(N_{2m})$ if $n = \frac{P-1}{2}$
We know $2n+1 = F(S_{2m}), m \ge 1$
$\therefore$ if $n = \frac{P-1}{2}, P = F(S_{2m(P-2)})$
$= F(N_{2m})$

> **[Note]** False for $P = 3$, $m = 1$ ($H_2 = 1$ for $n = 1$) and $P = 5$, $m = 2$ ($\frac{17}{16}$); true when $P-1$ is not a factor of $2m$.

(iv) Since $\frac{1}{r} \equiv r^{P^{n-1}(P-1)-1} (\pmod {P^n})$
$\therefore H_m \equiv S_{m[P^{n-1}(P-1)-1]} (\pmod {P^n})$
$P^{n-1}(P-1)-1$ is always odd [struck-out words follow]
if $P$ is prime $> 2$. [a struck-out "prime" follows]

[`page104.jpg`, left-hand page]

If $S_p = \sum_{n=1}^\infty \frac{1}{n^p}, p > 1$
then,
$S_p = 1 + \frac{1}{(p-1)2^{p-1}} + \frac{1}{(p-1)} \sum_{r=0}^\infty (-1)^r \, {}^{p+r}C_{r+2} (S_{p+r+1}-1)$ --- (i) [in a drawn box]

> **[Note]** Two gaps in the proof that follows. The double series is summed by columns with no word on the change of order (it is allowed: the series converges absolutely). And the proof starts from $\sum \frac{1}{(n+1)^p} = S_p - 1$ and ends by replacing $p+1$ by $p$, so it proves the theorem for $p - 1 > 1$ only; it is stated for $p > 1$ and used at $p = 2$, where the starting sum $S_1$ diverges. The theorem is true at $p = 2$ as well.

Proof: We have $\sum_{n=1}^\infty \frac{1}{(n+1)^p} = S_p - 1$ ... (i) ["We have" is inserted above the line]
Now, LHS
$= \sum_{n=1}^\infty \frac{1}{n^p} (1+\frac{1}{n})^{-p}$
$= \frac{1}{2^p} + \sum_{n=2}^\infty \frac{1}{n^p} (1 - \frac{p}{n} + \frac{p(p+1)}{2 n^2} - \dots)$
$= \frac{1}{2^p} + \sum_{n=2}^\infty \frac{1}{n^p} \sum_{r=0}^\infty (-1)^r \ ^{p+r-1} C_r \frac{1}{n^r}$ [a symbol is struck out in the last exponent]
$= \frac{1}{2^p} + \sum_{r=0}^\infty (-1)^r \ ^{p+r-1} C_r (S_{p+r} - 1) \dots (ii)$
From (i) and (ii), we get
$0 = \frac{1}{2^p} + \sum_{r=1}^\infty (-1)^r \ ^{p+r-1} C_r (S_{p+r} - 1)$
or,

---
[`page104.jpg`, right-hand page]

$S_{p+1} = 1 + \frac{1}{p 2^p} + \frac{1}{p} \sum_{r=2}^\infty (-1)^r \ ^{p+r-1} C_r (S_{p+r}-1)$
Replacing $p+1$ by $p$ and $r$ by $r+2$, [struck-out symbols stand before "Replacing" and after the second $p$]
we get the desired result.
Hence proved.
Similarly, since
$S_p = \sum_{n=2}^\infty \frac{1}{(n-1)^p}$
$= \sum_{n=2}^\infty \frac{1}{n^p} (1-\frac{1}{n})^{-p}$
$\Rightarrow S_p = \sum_{r=0}^\infty \ ^{p+r-1} C_r (S_{p+r}-1)$
or, $1 = \sum_{r=1}^\infty \ ^{p+r-1} C_r (S_{p+r}-1)$
or, $p(S_{p+1}-1) + 1 = \sum_{r=2}^\infty \ ^{p+r-1} C_r (S_{p+r}-1)$
$S_{p+1} = 1 - \frac{1}{p} + \frac{1}{p} \sum_{r=2}^\infty \ ^{p+r-1} C_r (S_{p+r}-1)$ [the minus sign is written after a struck-out plus]
Or
$S_p = 1 - \frac{1}{(p-1)} [ 1 - \sum_{r=0}^\infty \ ^{p+r} C_{r+2} (S_{p+r+1}-1) ]$ --- (ii) [in a drawn box]

> **[Note]** Three lines above, the 1 has gone to the wrong side: the line before it gives $1 - p(S_{p+1}-1) = \sum_{r=2}^\infty {}^{p+r-1}C_{r} (S_{p+r}-1)$. The boxed (ii) should read $S_p = 1 + \frac{1}{p-1} [1 - \sum_{r=0}^\infty {}^{p+r}C_{r+2} (S_{p+r+1}-1)]$; as written it is false for every whole $p \ge 2$.

Adding (i) and (ii) and putting $p=2$, we can get ["can" is inserted above the line with a caret]
$S_2 = \frac{\pi^2}{6} = \frac{3}{4} + \sum_{r=1}^\infty (S_{2r+1}-1)$

> **[Note]** False: $\sum_{r \ge 1} (S_{2r+1}-1) = \frac{1}{4}$ (the notebook's own result two pages on), so the right-hand side is 1. It follows from the boxed (ii) as written. With (ii) put right, the sum of (i) and (ii) at $p = 2$ is $S_2 = \frac{7}{4} - \sum_{r \ge 2} (S_{2r}-1)$, which is the result ★ of the next page again.

[`page105.jpg`, left-hand page]

From the entry at (30th Dec)
we can see that
$\frac{\pi^{2p}}{2(2p+1)} = \sum_{r=1}^p [(-1)^{r+1} \pi^{2(p-r)} \; {}^{2p}P_{2r-1} (1-\frac{1}{2^{2r-1}}) S_{2r}]$ --- (12)
We can easily prove by induction that
$S_{2p}$ is of the form $\frac{\pi^{2p}}{a_p}, p \ge 1$
Then (12) becomes
$[\frac{1}{2(2p+1)} = \sum_{r=1}^p [(-1)^{r+1} \; {}^{2p}P_{2r-1} (1-\frac{1}{2^{2r-1}}) (\frac{1}{a_r})]]$ --- (13) [in a large drawn bracket]

By using this formula, we can determine
$a_p$ when $a_{p-1}, a_{p-2}, \dots, a_1$ are known.
for e.g. $\rightarrow a_1=6, a_2=90, a_3=945$ etc.
Also, from (4) on that page,
$[\frac{\pi^m}{2^{m+1}} = \sum_{r=0}^{\frac{m-1}{2}} (-1)^r \; {}^{m}P_{2r} \, \pi^{m-1-2r} \sum_{n=0}^\infty \frac{(-1)^n}{(2n+1)^{2r+1}}]$ --- (14)

---
[`page105.jpg`, right-hand page]

From (14) we can find $\sum_{n=0}^\infty \frac{(-1)^n}{(2n+1)^p}$
where $p$ is odd.
e.g.,
Putting $m=1$, we get $\sum \frac{(-1)^n}{2n+1} = 1 - \frac{1}{3} + \frac{1}{5} - \frac{1}{7} + \dots$
$= \frac{\pi}{4}$
Let $\frac{1}{a_r} (1-\frac{1}{2^{2r-1}}) = b_r$
Then, from (13), we have
$\sum_{r=1}^p (-1)^{r+1} \frac{b_r}{\lfloor 2(p-r)+1} = \frac{1}{2 \lfloor 2p+1}$ --- (15) [in a drawn bracket]
[$\therefore \sum_{n=1}^\infty \frac{1}{n^{2p}} = \pi^{2p} b_p (\frac{2^{2p-1}}{2^{2p-1}-1})$
where $b_p$ is given by (15)]
★ ~~$S_2$~~ $\sum_{n=1}^\infty (S_{2n}-1) = \sum_{n=1}^\infty (\frac{1}{2^{2n}} + \frac{1}{3^{2n}} + \dots)$
$= \sum_{m=2}^\infty \frac{1}{m^2} (\frac{1}{1-\frac{1}{m^2}})$ [struck-out symbols stand before the sum, in the exponent of $m$ and inside the bracket]
$= \sum_{n=2}^\infty \frac{1}{n^2-1} = \frac{1}{2} \sum_{n=2}^\infty (\frac{1}{n-1} - \frac{1}{n+1})$
$= \frac{1}{2} (\sum_{n=1}^\infty \frac{1}{n} - \sum_{n=3}^\infty \frac{1}{n}) = \frac{1}{2} \cdot \frac{3}{2} = \frac{3}{4}$

> **[Note]** Here, and in the proof at the head of the next page ($\sum_{n=1}^\infty \frac{1}{n} - \sum_{n=2}^\infty \frac{1}{n} = 1$), a value is written as the difference of two divergent series. The values are right: the sums telescope. The change of order of the two summations at the first step is not mentioned either (it is allowed: the terms are positive).

[`page106.jpg`, left-hand page]

★ Similarly, $\sum_{n=2}^\infty (S_n-1) = 1$ [a struck-out expression stands under the sum]
Proof:
$\sum_{n=2}^\infty (S_n-1) = \sum_{n=2}^\infty (\frac{1}{2^n} + \frac{1}{3^n} + \dots)$
$= \sum_{n=2}^\infty \frac{1}{n^2} (\frac{1}{1-\frac{1}{n}}) = \sum_{n=2}^\infty \frac{1}{n(n-1)}$
$= \sum_{n=2}^\infty (\frac{1}{n-1} - \frac{1}{n}) = \sum_{n=1}^\infty \frac{1}{n} - \sum_{n=2}^\infty \frac{1}{n}$
$= 1$ QED
★ Similarly, $\sum_{n=2}^\infty (S_{2n-1}-1) = \sum_{n=2}^\infty (S_n-1) - \sum_{n=1}^\infty (S_{2n}-1)$
$= 1 - \frac{3}{4} = \frac{1}{4}$

An important formula
1) Since $\text{Cos} nx = \text{Re} \{ (\text{Cos} x + i \text{Sin} x)^n \}$
We've,
$\text{Cos} nx = \sum_{r=0}^{m} (-1)^r \text{Cos}^{(n-2r)} x ({}^{n}C_{2(r+1)} + {}^{n}C_{2r})$ ["$(-1)^r$" is inserted with a caret]

> **[Note]** False for $n \ge 4$: for $n = 4$ it gives $7c^4 - 7c^2 + 1$ (with $c = \cos x$), and $\cos 4x = 8c^4 - 8c^2 + 1$. It is right for $n = 0, 1, 2, 3$. The coefficient of $(-1)^r \cos^{n-2r} x$ is $\sum_{j \ge r} {}^{n}C_{2j} \, {}^{j}C_{r} = {}^{n}C_{2r} + (r+1) \, {}^{n}C_{2r+2} + \dots$

where $m = \frac{n}{2}$, if $n$ is even
$= \frac{n-1}{2}$, if $n$ is odd
[The last six lines, from "An important formula", are in a drawn box; an arrow leads from the box to the definition at the foot of the facing page.]

---
[`page106.jpg`, right-hand page]

Chapter 2 (contd.)
We already know that if ${}^{m}N_{P}$ $= n$ ["$= n$" is written above a struck-out word]
then
$(\frac{m^2+1}{2m}) \equiv (\text{Cos} \frac{2\pi k}{n}) \pmod P$ ... (i)
for ($\forall k$ coprime to $n$) [struck-out words follow]
Now putting $x = \frac{2\pi}{n}$ in (1), we've
$\text{Cos} 2\pi = 1 = \sum_{r=0} (\text{Cos} \frac{2\pi}{n})^{n-2r} (\ ^n C_{2(r+1)} + \ ^n C_{2r}) (-1)^r$
and by (i),
$\sum_{r=0}^l (-1)^r (\frac{m^2+1}{2m})^{n-2r} ({}^{n}C_{2(r+1)} + {}^{n}C_{2r}) \equiv 1 \pmod P$ [$(-1)^r$ is written above a struck-out symbol]

> **[Note]** False as written, being built on the formula of the facing page: $P = 11$, $m = 3$, $n = 5$ give $\frac{m^2+1}{2m} \equiv 9$ and the sum $\equiv 0$. It is true with the coefficients given in the note there.

where $l = \frac{n}{2}$, if $n$ is even
or $= \frac{n-1}{2}$, if $n$ is odd.
To be contd.

~~Theorem~~ Def$^n$ :- Define a function [a line is ruled across the page above this entry; the arrow from the box of the facing page leads to it]
$D(m, n)$ such that
$D(m, n) = \sum_{d|n} D(m-1, d)$
and $D(0, n) = 1 \forall n \in N$

[`page107.jpg`, left-hand page]

Thus $D(1, n) = \sum_{d|n} (1) = d(n)$
= no. of factors of $n$.

Theorem :- $(S_p)^m = \sum_{n=1}^\infty \frac{D(m-1, n)}{n^p}$
Proof: We will prove this by induction.
Case for $m=1$ is clear.
Let for some $m \in N$, the ~~theo~~ result
is true.
Then $(S_p)^m = \sum \frac{D(m-1, n)}{n^p}$
$\therefore (S_p)^{m+1}$
$= S_p^m \cdot S_p$
$= \sum \frac{D(m-1, n)}{n^p} \cdot \sum \frac{1}{n^p}$
$= \sum_{n_1=1, \, n_2=1}^\infty \frac{D(m-1, n_1)}{(n_1 n_2)^p}$ [one summation sign, with the two conditions written one under the other]
Let $n = n_1 n_2$, then no. of
possible values for $n_1 = d(n)$
Also $n_1 | n$.

---
[`page107.jpg`, right-hand page]

$\therefore$ RHS $= \sum \frac{1}{n^p} \sum_{n_1|n} D(m-1, n_1)$
$= \sum \frac{D(m, n)}{n^p}$ (By def$^n$ of $D(m, n)$)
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
Finally replacing $m-1$ by $m$ we
get the result.
(2) $D(m, n)$ is multiplicative
for $\forall m \in N$

[`page108.jpg`, left-hand page]

i.e. $D(m, n_1) \cdot D(m, n_2) = D(m, n_1 n_2)$
provided $gcd(n_1, n_2) = 1$
Since $D(1, n)$ is known to be multiplicative
and $D(m, n) = \sum_{d|n} D(m-1, d)$ the
result follows from induction.
Result (3): If $n = p^q$, $p$ is prime [a struck-out symbol stands before $p^q$]
Then $D(m, n) = {}^{q+m}C_{m}$ [a struck-out symbol stands before $n$]
Proof: Result is clear for $m=1$;
let for $m \in N$ this is true.
$\therefore D(m+1, n) = \sum_{d|n} D(m, d)$
Now, if $d|n$ then $d = p^k, k=0, 1, \dots q$
$\therefore D(m+1, n) = \sum_{k=0}^q {}^{k+m}C_{m}$
$= {}^{q+m+1}C_{m+1}$ * [$q$ is written over a struck-out symbol]
Hence the result.

---
[`page108.jpg`, right-hand page]

Theorem :- If $n = p_1^{q_1} \dots p_r^{q_r}$
then, $D(m, n)$
$= \prod_{k=1}^r ({}^{q_k+m}C_{m})$
The proof follows ~~from~~ directly from
results (2) and (3).
* Proof: By induction,
Let $\sum_{k=0}^{q-1} {}^{k+m}C_{m} = {}^{q+m}C_{m+1}$
$\therefore \sum_{k=0}^{q} {}^{k+m}C_{m} = {}^{q+m}C_{m+1} + {}^{q+m}C_{m}$
$= {}^{q+m+1}C_{m+1}$. Hence
proved [the proof, from the star, is enclosed in a drawn bracket]
To be contd.

[`page109.jpg`, left-hand page. "Ch-14" is written above the first line and underlined; the 4 is written over another figure]

# Ch-14
# ~~Theorem~~: Proposition (Unsolved)
Take a no. a. Then follow the [a struck-out "If" stands before "Then"]
following algorithm.
Step 1. If a is even, then $a = \frac{a}{2^n}$
Such that a is odd now.
Step 2: If a is odd, $a = 3a+1$.
Step 3: If a is 1, terminate
else, go back to Step 1.

> **[Note]** As ordered, the test for 1 comes straight after $a = 3a+1$, which is never 1, so the procedure as written does not stop. The test is meant after Step 1; the statement on the facing page ($T_n = 1$ for a finite $n$) has it right. The order of the steps is the notebook's.

The proposition states that no. of
steps required to ~~reach~~ terminate
the algorithm is finite for any given
no. a, i.e. we will always reach
1 by following the algorithm.
The proof is yet not done. But
I've proceeded (I think) in doing [a struck-out symbol stands before "I've"]
the proof. Here is my [struck-out symbols stand after "proof" and before "my"]
progress.

---
[`page109.jpg`, right-hand page]

We can assume that a is odd
since 'a is even' reduces [a struck-out "a eve" stands before the quotation]
to the former only after step 1.
~~Thus, after 1st step,~~ Instead of
~~denoting a~~ replacing a by $3a+1$
we assume, the following sequence
$T_0 = a$
$T_1 = \frac{3a+1}{2^{m_1}}$
$T_2 = \frac{3T_1+1}{2^{m_2}}$ and $T_n = \frac{3T_{n-1}+1}{2^{m_n}}$
where $T_i$ is odd integer
$\forall i=1, 2, \dots$ [a struck-out symbol follows]
Thus, the proposition now states
that
$T_n=1$ for a finite n & for
any given $T_0=a$
We also define a sequence $M_1, M_2, \dots M_n$
such that
$M_1 = m_1, M_2 = m_1+m_2$,
$\dots M_n = m_1+m_2+\dots+m_n$
Then, we'll find that
~~$T_n = \frac{3^n a + 3^{n-1} + 3^{n-2} M_1 + \dots + M_{n-1}}{2^{M_n}}$~~ [crossed out on the page with slanting strokes and written afresh at the head of the next page; given here as far as it can be read under the strokes]

[`page110.jpg`, left-hand page]

$T_n = \frac{3^n a + 3^{n-1} + 2^{M_1} \cdot 3^{n-2} + \dots + 2^{M_{n-1}}}{2^{M_n}}$
We can prove it using Mathematical
Induction.
Let $m = \text{Max}(m_1, m_2, \dots, m_n)$
$\therefore T_n < \frac{3^n a + 3^{n-1} + 2^m \cdot 3^{n-2} + \dots + 2^{m(n-1)}}{2^{M_n}}$
$T_n < \frac{3^n a + \frac{2^{mn} - 3^n}{2^m-3}}{2^{M_n}}$ if $m > 1$

> **[Note]** This inequality and the one before it, and the two at the head of the facing page, hold with $\le$ and not always with $<$: there is equality when all the $m_i$ are equal ($a = 1$, $n = 1$, $m = 2$) and, in the last step, when $m = 2$.

and $T_n = \frac{3^n a + 3^n-2^n}{2^n}$, if $m=1$
In the last case we see that
$T_n$ is not an integer if $2^n \neq F(a+1)$
which must be true for
sufficiently large $n$.
Thus $m > 1$.

---
[`page110.jpg`, right-hand page]

$\therefore T_n < \frac{3^n a (2^m-3) + 2^{mn} - 3^n}{2^{M_n} (2^m-3)}$
$< \frac{3^n [a(2^m-3)-1] + 2^{mn}}{2^{M_n}}$
Now, $\text{lt}_{n \to \infty} [RHS] = \text{lt}_{n \to \infty} 2^{(mn-M_n)} \cdot [1+(\frac{3}{2^m})^n k]$
where $k = a(2^m-3)-1$
$= \text{constant}$

> **[Note]** $m$ is the largest of $m_1, \dots, m_n$ and may grow with $n$, so neither $k$ nor $\frac{3}{2^m}$ is a constant in the limit. For a fixed $m \ge 2$ the bracket does tend to 1.

$= \text{lt}_{n \to \infty} 2^{(mn-M_n)} \cdot 1$ [a struck-out symbol stands before the sign of equality]
[The four lines that follow are crossed out on the page with three long slanting strokes.]
~~Now, as $n \to \infty, M_n \to mn$~~
~~$\therefore \text{lt}_{n \to \infty} [RHS] = 1$~~
~~$\therefore$ Since $T_n$ is a positive integer,~~
~~it should also approach 1 as $n \to \infty$~~
To be contd.

[`page111.jpg`, left-hand page]

Chapter - 10 Contd.
Thus for a prime no. we can
only define a set of derivatives and
denote each element by a specific symbol
This is defined as follows.
Let, $f$ be a periodic function
modulo P, such that
~~The~~ $f(x+d) \equiv f(x) (\pmod P)$
~~where~~ and $f(x+d') \not\equiv f(x) (\pmod P)$
$\forall d' < d$, for all $x$.
Then we define
$f_1(a, b) \equiv \text{lt}_{\substack{dx_1 \to a \\ dx_2 \to b}} \frac{f(x+ad)-f(x)}{bP}$
$(\pmod P)$
Such that $0 \le a \le P-1$
and $0 < b \le P-1$
Also $f_1(0, 0) \equiv f'(x) (\pmod P)$
Thus there are in total $(P)(P-1)+1$
derivatives modulo P.
Set of all these derivatives is
denoted as $F_1 (\pmod P)$ [a struck-out symbol stands after $F_1$]
Thus
$n(F_1(\pmod P)) \le P^2 - 2P$ [struck-out symbols stand before and after $P^2 - 2P$]
if $f(x)$ is a
periodic function modulo P.

> **[Note]** $P^2 - 2P$ (the $P(P-2)$ of the facing page) is smaller than the $P(P-1)+1$ counted just above and does not follow from it. The number of different values is at most $P$ (the multiples of $f_1(1, 1)$, as the notebook finds on the page of Monday 20 September), which is below $P(P-2)$ only for $P \ge 3$.

---
[`page111.jpg`, right-hand page]

If $f$ is a non-periodic $f^n$ $(\pmod P)$ it has ["(mod P)" is inserted above the line with a caret]
only a single derivative which is
equal to $f_1(0, 0)$ or $f'(x)$.
If $f(x+d) \equiv f(x) (\pmod P)$ [a struck-out "If" and a struck-out symbol stand before it]
but $f(x+d) \neq f(x)$
then
$n(F_1(\pmod P)) \le P(P-2)$ [struck-out words stand before $P(P-2)$]
But if $f(x+d) = f(x) \forall x$
then $n(F_1(\pmod P)) = 1$ [a struck-out symbol stands before 1]
and $f'(x) = f_1(0, 0)$ [first written $f_1(x)$: the 1 is struck out and a dash added]
Examples :-
1) $m^x$ Since $m^{x+n} \equiv m^x (\pmod P)$ [$x+n$ is written above a struck-out exponent]
$\therefore d = n$, where $n = {}^{m}N_{P}$ [a struck-out symbol stands before $n$]
Thus
$F_1 (\pmod P) = \{ m^x \log m \} \cup \{ m^x \frac{a}{b} q; \substack{0 < a \le P-1 \\ 0 < b \le P-1} \}$ [a struck-out symbol stands inside the first bracket]
where $q \equiv \frac{m^n-1}{P} (\pmod P)$ [$n$ is written above a struck-out exponent]
$n = {}^{m}N_{P}$
This is also written as
$m^x [ \{ \log m \} \cup \{ \frac{a}{b} q; \substack{0 < a \le P-1 \\ 0 < b \le P-1} \} ]$

[`page112.jpg`, left-hand page]

Principle value of $F_1(\pmod P)$ -
$f_1(0, 0)$ is called the principal value
of $F_1$.
2nd Principal of $F_1(\pmod P)$ -
$f_1(1, 1)$ is called the 2nd Principal or
Simple P-value of $F_1(\pmod P)$ in case
$f$ is periodic modulo P.
Thus in the above example,
Principal value = $m^x \log m$
2nd Principal / P-value = $m^x q$
★ Modification in the concept of Ch-4. [underlined; a star in the margin]

> **[Note]** The page has "Ch-4". The modulo relation that is modified here is the subject of Chapter 2, "Modifiable Entity" (Chapter 4 of this volume is "Puzzles"); the notebook headed a continuation of that subject "Chapter-4 contd." once before (`page88.jpg`). The chapter number is the notebook's.

The modulo operator is valid only
when the operand is a rational no. ["a" is inserted with a caret]
or a ~~proper~~ surd with ~~integral~~ rational
powers. In the relation, these are
defined as follows :-
If a is an integer, and
1) If $p$ and $q$ are two relatively prime integers ["relatively prime" is inserted above the line with a caret]
such that $q \not\equiv 0 (\pmod P)$ [a struck-out symbol stands before $q$]

---
[`page112.jpg`, right-hand page. The footnote is written in the top margin; its star is at "$f(p) = 0$" below]

* Such a polynomial always exist for a given $p$
according to the theorem in (Dec 21).

then $\frac{p}{q} \equiv a (\pmod P)$
$\Rightarrow p \equiv aq (\pmod P)$
2) If $p, q$ are two integers, ~~su~~ then
$\sqrt[q]{p} \equiv a (\pmod P)$
$\Rightarrow p \equiv a^q (\pmod P)$
3) If $b, a_1, a_2 \dots a_n, p_1, p_2 \dots p_n$ are
integers such that
$p = \sqrt[p_1]{a_1} + \sqrt[p_2]{a_2} + \dots \sqrt[p_n]{a_n} + b$
then $p \equiv a (\pmod P)$
$\Rightarrow f(a) \equiv 0 (\pmod P)$
where $f(x)$ is a polynomial in
$x$ with integral coefficients and
$f(p) = 0$ *
Note :- Here, if $p \equiv a (\pmod P)$
and $p \equiv b (\pmod P)$
$\not\Rightarrow a \equiv b (\pmod P)$ [a struck-out symbol stands before the sign]
Since $\sqrt[p]{a}$ has $p$ roots.

[`page113.jpg`, left-hand page]

It is in the same way that
$f(a) = f(b) \not\Rightarrow a = b$
for ~~not~~ polynomial $f^n$s.
[a line is ruled here, with a cross at each end]
~~No. of dist~~
2) Algebraic polynomials :- $f(x)$
$= a_0 x^n + \dots a_n$
In this case,
Principal value of $F_1 = f_1(0, 0)$
$= n a_0 x^{n-1} + \dots + a_{n-1}$ [the exponent is written above a struck-out one]
and P-value $= f_1(1, 1) = f_1(0, 0)$
Also, $f_1(a, b) = \frac{a}{b} f_1(0, 0) = \frac{a}{b} f_1(1, 1)$
In our earlier example too,
$f_1(a, b) = \frac{a}{b} f_1(1, 1)$
Since there are only $P-1$ ~~modulo~~ remainders ["remainders" is written above the struck-out word]
available, we can write
$F_1 = \{ n f_1(1, 1) ; 1 \le n \le P-1 \} (\pmod P)$
if $f(x) = \sum a_r x^{m-r}$
or, $f(x) = m^x$

---
[`page113.jpg`, right-hand page]

If $f_1(1,1) \not\equiv 0 (\pmod P)$
then $F_1 = \{ n; 1 \le n \le P-1 \} (\pmod P)$
as $<n f_1(1,1)>$ is a residual system. [a struck-out symbol stands before "is"]

★ An important note :-
An ordered set - If $a_1, a_2, \dots, a_n$ is
a set of elements such that the order
is important then the set is represented
as follows :-
$A = \{ a_1, \{a_1, a_2\}, \{a_1, a_2, a_3\}, \dots, \{a_1, a_2, \dots, a_n\} \}$
Quite clearly, $A$ is unique for
a particular order of $<a_n>$.
[The note, from the star, is enclosed in a drawn bracket; a line is ruled across the page under it.]

Ch-12 contd →
If $T_n = \sum_{m=1}^r a_m T_{n-m} + c$, $c$ is a
real constant
We find the closed form as follows :-
Let $T_n = \sum a_m T_{n-m} + c$
and $T_{n-1} = \sum a_m T_{n-m-1} + c$
$\therefore$
$T_n - T_{n-1} = \sum a_m (T_{n-m} - T_{n-m-1})$
Let $S_n = T_n - T_{n-1}$

[`page114.jpg`, left-hand page]

$\therefore S_n = \sum a_m S_{n-m}$
Closed form of $S_n$ is, as we know
$S_n = \sum b_m K_m^n$
$\therefore T_n = T_{n-1} + \sum b_m K_m^n$ [a struck-out symbol stands after $T_n$]
Similarly, $T_{n-1} = T_{n-2} + \sum b_m K_m^{n-1}$
...
$T_1 = T_0 + \sum b_m K_m$
Adding, $T_n = T_0 + \sum \frac{b_m K_m}{(K_m-1)} (K_m^n-1)$ --- (i)

Now,
$T_n = \sum a_m T_{n-m}$ [a struck-out expression stands before the sum]

> **[Note]** The constant is left out of the rule here ($T_n = \sum a_m T_{n-m} + c$); it comes back two lines below.

~~$\therefore T_0$~~ Let $Z_n = \sum \frac{b_m K_m}{K_m-1} (K_m^n-1)$
$\therefore$
$Z_n + T_0 = \sum a_m T_0 + \sum (a_m \sum \frac{b_r K_r}{K_r-1} (K_r^{n-m}-1)) + c$ [the end of the line runs into the fold of the notebook]
Simplifying, we get
$\sum \frac{b_m K_m^{n+1-r}}{K_m-1} (a_r + a_{r-1} K_m + \dots + a_1 K_m^{r-1} - K_m^r)$
$= (1-\sum a_i) [T_0 - \sum \frac{b_m K_m}{K_m-1}] - c$

---
[`page114.jpg`, right-hand page]

Since this is an identity, the
following terms must vanish
1) $a_r + a_{r-1} K_m + \dots + a_1 K_m^{r-1} - K_m^r$
for $m=1, 2, \dots, r$
2) $(1-\sum a_i) (T_0 - \sum \frac{b_m K_m}{K_m-1}) - c$
From 1), $K_m$ = root of eq$^n$
$x^r - a_1 x^{r-1} - a_2 x^{r-2} - \dots - a_r = 0$
for $m=1, 2, \dots r$
From 2), $T_0 = \sum \frac{b_m K_m}{K_m-1} + \frac{c}{1-\sum a_i}$
$\therefore$ from (i),
$T_n = T_0 + \sum \frac{b_m K_m}{K_m-1} (K_m^n-1)$
$= \frac{c}{1-\sum a_i} + \sum \frac{b_m K_m}{K_m-1} (K_m^n)$
Putting, $C_m = \frac{b_m K_m}{K_m-1}$, we get
$T_n = \sum_{m=1}^r C_m K_m^n + \frac{c}{1-\sum a_i}$ [in a drawn box]
where $K_i$ are roots of eq$^n$
$x^r - a_1 x^{r-1} - \dots - a_r = 0$

> **[Note]** The derivation divides by $K_m - 1$ and by $1 - \sum a_i$ and uses the closed form of $S_n$ for different roots; none of the conditions ($K_m \neq 1$, the roots different, hence $\sum a_i \neq 1$) is stated. "Since this is an identity, the following terms must vanish": 1) holds already because the $K_m$ are the roots, and 2) is then the relation itself, so the appeal to an identity in $n$ is not needed. The boxed result is right under the conditions named.

[`page115.jpg`, left-hand page]

and $\begin{bmatrix} K_1 & K_2 & \dots & K_r \\ K_1^2 & K_2^2 & \dots & K_r^2 \\ \dots & \dots & \dots & \dots \\ K_1^r & K_2^r & \dots & K_r^r \end{bmatrix} \begin{bmatrix} c_1 \\ c_2 \\ \dots \\ c_r \end{bmatrix} = \begin{bmatrix} T_1 - d \\ T_2 - d \\ T_3 - d \\ \dots \\ T_r - d \end{bmatrix}$

where $d = \frac{c}{1-\sum a_i}$, provided $K$ is not a
singular matrix.
★ Similarly, if $T_n = \sum_{m=1}^r a_m T_{n-m} + c_1 n + c_2$ [a struck-out symbol stands before $c_2$]
then we'll write $S_n = T_n - T_{n-1}$
so that
$S_n = \sum a_m S_{n-m} + c_1$
and we get
$T_n = T_{n-1} + \sum c'_m K_m^n + \frac{c_1}{1-\sum a_i}$
and solve for $T_0$ accordingly.
[The closed form in this case is
$T_n = \sum c_m K_m^n +$ ~~$\frac{c_1 n + c_2 - c_1 \sum m a_m}{1-\sum a_m}$~~ [crossed out with slanting strokes]
$\frac{c_1 n + c_2}{1-\sum a_m} - c_1 \frac{\sum m a_m}{(1-\sum a_m)^2}$]

In general, we see that if
$T_n = \sum a_m T_{n-m} + f(n)$
where $f(n)$ is a polynomial in $n$
then $T_n = \sum c_m K_m^n + \phi(n)$

---
[`page115.jpg`, right-hand page. The two footnotes are written in the top margin; their stars are at "exponential part" and "polynomial part" below]

* also called characteristic
** also called particular polynomial

where $\phi(n)$ is a polynomial in $n$
such that
$\phi_n = \sum a_m \phi_{n-m} + f(n)$
As such, ~~$\phi_n$ is~~ $T_n$ is composed of two
parts :-
1) $\sum c_m K_m^n$ is called the exponential
part* $E(n)$, which satisfies
$E(n) = \sum a_m E(n-m)$
and 2) $\phi(n)$ is called the polynomial part**,
which itself satisfies the general
relation: $\phi(n) = \sum a_m \phi(n-m) + f(n)$

Another method of ~~solv~~ finding the closed form
of $T_n$ is by successive differentiation on both
sides.
For eg. If $T_n = \sum a_m T_{n-m} + c$
$\Rightarrow \frac{d T_n}{dn} = \sum a_m \frac{d T_{n-m}}{dn}$
$\therefore \frac{d T_n}{dn} = \sum c_m K_m^n$ [a struck-out symbol stands before $\therefore$]

> **[Note]** This does not follow from the line above. For a real index $n$ the relation is satisfied by sums of exponentials whose coefficients are any functions of period 1: $T_n = K^n (1 + \sin 2\pi n)$ satisfies $T_n = K \, T_{n-1}$. The closed forms reached are right, since at whole $n$ such coefficients are constants. The same step is taken on the next page and in eg. 2 of "Ch-12 contd." (`page127.jpg`).

or $\int_{T_0}^{T_n} d T_n = \int_0^n \sum c_m K_m^n dn$
or, $T_n - T_0 = \sum \frac{c_m}{\log K_m} (K_m^n - 1)$
or, $T_n = T_0 + \sum c'_m (K_m^n - 1)$
Rest ~~of~~ procedure is
similar.

[`page116.jpg`, left-hand page]

Sometimes, the form in which
$T_n$ is related to $T_0$ only is
important, so the method of calculus
readily finds the sol$^n$ even if $f(n)$ is not a
polynomial.
for eg; Let $T_n = \sum a_m T_{n-m} + a^n$
So, $\frac{d T_n}{dn} = \sum a_m \frac{d T_{n-m}}{d(n-m)} + a^n \log a$
or, we've
$S_n = T_n \log a - \frac{d T_n}{dn}$
$= \sum a_m S_{n-m}$
$\therefore \frac{d T_n}{dn} - T_n \log a = \sum c'_m K_m^n$
This is a linear differential eq$^n$ with
the I.F = $a^{-n}$ [a struck-out expression stands before $a^{-n}$]
$\therefore \frac{d}{dn} (a^{-n} T_n) = \sum c'_m K_m^n$

> **[Note]** The factor $a^{-n}$ is left out on the right: multiplying by the integrating factor gives $\sum c'_m K_m^n a^{-n}$, that is $\sum c'_m (K_m/a)^n$. From here on $K_m$ stands for $K_m/a$. The facing page takes $K_i$ as the roots of the equation with $b_m = a_m/a^m$, which are the roots of the first equation divided by $a$; with that meaning the closed form reached there is right.

or, $d(a^{-n} T_n) = \sum c'_m K_m^n \, dn$
~~Integrating LHS from~~
when $n=0, a^{-n} T_n = T_0$
$\therefore$ Integrating both sides from $n=0$ to $n$
$a^{-n} T_n - T_0 = \sum c_m (K_m^n - 1)$ [the minus sign is written after a struck-out plus]
where $c_m = \frac{c'_m}{\log K_m}$

---
[`page116.jpg`, right-hand page]

$\therefore T_n = a^n (T_0 + \sum c_m (K_m^n - 1))$
Closed form in this case, is
$T_0 = \sum c_m + \frac{1}{1-\sum b_m}$ [the subscript 0 is written heavily; a struck-out symbol stands before $b_m$]
and $K_i$ is the sol$^n$ of eq$^n$
$x^r - b_1 x^{r-1} - b_2 x^{r-2} \dots - b_r = 0$
where $b_m = \frac{a_m}{a^m}$
$\therefore T_n = a^n (\sum c_m K_m^n + \frac{1}{1-\sum b_m})$
$= a^n (\sum c_m K_m^n + d)$
where, $d = \frac{1}{1-\sum \frac{a_m}{a^m}}$, and,
$\begin{bmatrix} K_1 & K_2 & \dots & K_r \\ \dots & \dots & \dots & \dots \\ K_1^r & K_2^r & \dots & K_r^r \end{bmatrix} \begin{bmatrix} c_1 \\ \dots \\ c_r \end{bmatrix} = \begin{bmatrix} T_1 - a d \\ T_2 - a^2 d \\ \dots \\ T_r - a^r d \end{bmatrix}$
provided $K$ is not a singular
matrix.
To be contd.

[`page117.jpg`, left-hand page]

Ch-14 contd.
We can derive an expression of $T_n$ in the
following too :-
Here $T_1 = a$, and
$T_n = \frac{3 T_{n-1}+1}{2}$ if ${}^{T_{n-1}}R_{2} = 1$ [a struck-out symbol stands before the 1]
$= \frac{T_{n-1}}{2}$, if ${}^{T_{n-1}}R_{2} = 0$
$= f_{n-1} (\frac{3 T_{n-1}+1}{2}) + (1-f_{n-1}) (\frac{T_{n-1}}{2})$
where $f_{n-1} = {}^{T_{n-1}}R_{2}$
$= T_{n-1} (f_{n-1} + \frac{1}{2}) + \frac{f_{n-1}}{2}$
By induction we can prove that
$T_n = T_1 (f_1+\frac{1}{2}) (f_2+\frac{1}{2}) \dots (f_{n-1}+\frac{1}{2}) +$
$\frac{f_{n-1}}{2} + \frac{f_{n-2}}{2} (f_{n-1}+\frac{1}{2}) + \dots + \frac{f_1}{2} (f_2+\frac{1}{2}) \dots (f_{n-1}+\frac{1}{2})$
Now, since $f_1=f_2=\dots f_{n-1}=1$ or $0$
$\therefore \prod_{i=k}^{n-1} (f_i+\frac{1}{2}) = \frac{3^{m_k}}{2^{n-k}}$, where $m_k \le n-k$ [on the page "$i = n-1$" is written below the sign and "$k$" above, each after a struck-out expression; the end of the line runs into the fold of the notebook]

---
[`page117.jpg`, right-hand page]

$\therefore T_n = T_1 \cdot \frac{3^m}{2^{n-1}} + f_1 \frac{3^{m_1}}{2^{n-1}} + f_2 \frac{3^{m_2}}{2^{n-2}}$ [a struck-out symbol stands after the first exponent $m$]
$\dots\dots + f_{n-1} \cdot \frac{3^{m_{n-1}}}{2}$
Such that, $m \ge m_1 \ge \dots \ge m_{n-1} = 0$
$= \frac{a \cdot 3^m + f_1 3^{m_1} + f_2 \cdot 2 \cdot 3^{m_2} + \dots + f_{n-1} 2^{n-2} 3^{m_{n-1}}}{2^{n-1}}$
To be contd.

Chapter-13 contd.
Sum of series :- (From known series)
(1) We know, $e = \sum_{n=0}^\infty \frac{1}{n!}$ [the numeral is circled, here and at (2), (3) and (4) below]
Also, $\frac{1}{n!} = 0$ if $n < 0$
Using these two results, we can deduce
a recursive relation for the series
$S(m) = \sum_{n=0}^\infty \frac{(1+n)^m}{n!}, m \ge 0$
Obviously, $S(m)$ depends only on $m$.
Now, $S(m) = \sum_{k=0}^m \ ^m C_k \sum_{n=0}^\infty \frac{n^k}{n!}$
$= \sum_{k=0}^m \ ^m C_k \sum_{n=0}^\infty \frac{(n+1-1)^{k-1}}{(n-1)!}$

[`page118.jpg`, left-hand page]

Now $\sum_{n=0}^\infty \frac{(n-1+1)^{k-1}}{(n-1)!} = S(k-1)$ ($\because \frac{1}{(-1)!} = 0$)
$\therefore S(m) = \sum_{k=0}^m \ ^m C_k S(k-1), m > 0$
This is the required relation.
~~Another relation can be found out~~
Here $S(0) = \sum_{n=0}^\infty \frac{1}{n!} = e$ [struck-out words follow]
and $S(-1) = \sum_{n=0}^\infty \frac{1}{(n+1)!} = e - 1$

> **[Note]** The term $k = 0$ of the relation is ${}^mC_0 \sum \frac{n^0}{n!} = e$, not $S(-1) = e - 1$: for $k = 0$ the step $\frac{n^k}{n!} = \frac{n^{k-1}}{(n-1)!}$ loses the term $n = 0$. As written $S(1) = (e - 1) + e = 2e - 1$; and $S(1) = \sum \frac{1+n}{n!} = 2e$. The relation holds as $S(m) = e + \sum_{k=1}^m {}^mC_k S(k-1)$.

From above, we also get
$\sum \frac{(1+n)^m}{n!} = \sum \frac{n^m}{(n-1)!}, m \ge 0$ [a struck-out symbol stands after the second exponent]
From now on we'll not give the limits for
summation. Unless otherwise
stated, it is from 0 to infinity
(2) If $S = \sum_{n=0}^\infty \frac{f(n)}{n!}$
Where $f(n)$ is a function of $n$ which can be
expanded into Taylor series upto
infinity in the domain $[0, \infty)$.

---
[`page118.jpg`, right-hand page]

let $f(n) = a_0 + a_1 n + a_2 n^2 + \dots + a_m n^m + \dots$
$\therefore S = \sum_{m=0}^\infty a_m \sum_{n=0}^\infty \frac{n^m}{n!}$
$= a_0 \sum \frac{1}{n!} + a_1 \sum \frac{1}{(n-1)!} + \sum_{m=2}^\infty a_m \sum_{n=0}^\infty \frac{n^m}{n!}$
$= (a_0+a_1) e + \sum_{m=2}^\infty a_m S(m-1)$
$= (a_0+a_1) e + \sum a_{m+2} S(m+1)$
$= (a_0+a_1) e + S'$
where $S' = \sum a_{m+2} S(m+1)$
$\therefore S$ is finite according as $S'$ is finite
(3) $S = \sum_{n=1}^\infty \frac{1}{n^2+an+b}$, ~~we can write~~
let $n^2+an+b = (n+p)(n+q)$ [struck-out words follow]
Case I : If $q > p$ [written small in the left margin, before the next line]
$\therefore S = \frac{1}{q-p} \sum (\frac{1}{n+p} - \frac{1}{n+q})$
If $p$ and $q$ differ by an integer $>0$ [a struck-out case heading stands before "If"]
i.e, $q-p > 0$ and $q-p \in Z$
Then, $S = \frac{1}{q-p} (\sum \frac{1}{n+p} - \sum \frac{1}{n+q})$
$= \frac{1}{q-p} (\frac{1}{p+1} + \frac{1}{p+2} + \dots + \frac{1}{q})$

[`page119.jpg`, left-hand page]

Case II : If $p=q \in W$ [a struck-out symbol stands before $W$]
$\therefore S = \sum \frac{1}{(n+p)^2}$
$= \sum \frac{1}{n^2} - (1 + \frac{1}{2^2} + \dots + \frac{1}{p^2})$
$= \frac{\pi^2}{6} - \sum_{m=1}^p \frac{1}{m^2}$
Case III :- If $p=q \in R^+$ [a struck-out expression stands before "$\in R^+$"]
Let $[p] = r \in W$, where $r \le p < r+1$
$\therefore S = \sum \frac{1}{(n+p)^2}$
$= \sum_{n=1}^r \frac{1}{(n+p)^2} + \sum_{n=r+1}^\infty \frac{1}{(n+p)^2}$
$= \alpha +$ ~~$\sum_{n=r+1}^\infty \frac{1}{(n+p)^2}$~~ $S_1$ ($\alpha$ is a finite quantity)
where $\alpha = \frac{1}{(p+1)^2} + \dots + \frac{1}{(p+r)^2}$
and $S_1 = \sum_{n=r+1}^\infty \frac{1}{(n+p)^2}$
Now, $\frac{1}{(n+p)^2} = \frac{1}{n^2} (1+\frac{p}{n})^{-2}$

---
[`page119.jpg`, right-hand page]

$= \sum_{m=0}^\infty (-1)^m (m+1) \frac{p^m}{n^{m+2}}$
$\therefore S_1 = \sum_{m=0}^\infty (-1)^m p^m [S(m+2)$ ~~$- T(m+2)$~~ $] (m+1)$ [a further scribbled-out expression stands inside the bracket]
where $S(m+2) = \sum_{n=r+1}^\infty \frac{1}{n^{m+2}}$ [a struck-out numerator stands before the 1]
~~$T(m+2) = \sum_{n=1}^r \frac{1}{n^{m+2}}$~~ , a finite quantity [the formula is crossed out; the last words are not]

$\therefore S = \sum_{n=1}^r [\frac{1}{(p+n)^2}] + \sum_{m=0}^\infty (-1)^m p^m S(m+2) (m+1)$ [a scribbled-out sum stands between the two terms; "$(m+1)$" is written under the end of the line]

Case IV If $p \neq q, p, q \in R^+, q > p$
~~Let S be~~ $\frac{1}{(n+p)(n+q)} = \frac{1}{(n+q)^2 (1+\frac{p-q}{n+q})}$ [a scribble follows the struck-out words]
$= \frac{1}{(n+q)^2} (1 + \frac{q-p}{n+q} + \frac{(q-p)^2}{(n+q)^2} + \dots)$
if $(n+q) > q-p$
or $n > -p$ (which is true)
[Two lines at the foot of the page are scribbled out: a sum of $\frac{1}{(n+p)(n+q)}$, begun twice.]

[`page120.jpg`, left-hand page]

$\therefore S = \sum \frac{1}{(n+q)^2} (1 + \frac{q-p}{n+q} + \frac{(q-p)^2}{(n+q)^2} + \dots)$ [the end of the line runs into the fold of the notebook]
$= \sum_{m=0}^\infty (q-p)^m (\sum_{n=1}^\infty \frac{1}{(n+q)^{m+2}})$
To be contd.

Chapter-11 contd.
Last part in the previous section need
to be modified like this :-
If $m \le n$ [written in between the lines]
$P(m)$ is given by $P(m) = T(m+\frac{n(n+1)}{2})$
$T(m) = \sum_{r=1}^l (b_{q_r+1} + b_{q_r+2} m + \dots + b_{q_r+p_r} m^{p_r-1}) K_r^m$
where, $q_r = \sum_{j=1}^{r-1} p_j, q_1=0$
[A struck-out line follows on the page.]
$K_1, K_2, K_3, \dots, K_l$ are the distinct
solutions of the eq$^n$
$(1-x)(1-x^2)\dots(1-x^n) = 0$
such that $(1-x)(1-x^2)\dots(1-x^n) = (x-K_1)^{p_1} (x-K_2)^{p_2} \dots (x-K_l)^{p_l}$
Also, $T_1 = T_2 = \dots = T_{n(n+1)/2 - 1} = 0, T_{n(n+1)/2} = 1$
To be contd.

---
[`page120.jpg`, right-hand page]

★ An useful result [underlined; a drawn bracket opens here and closes at "The end." on the next page]
1) $\sum_{r=0}^m (-1)^r \ ^m C_r (m-r)^m = m! \forall m \ge 1$
Differentiating (1) term by term w.r.t $r$, another ["term" is inserted above the line with a caret]
result follows :-
2) $\sum_{r=0}^m (-1)^r \ ^m C_r (m-r)^{m-1} = 0$
In fact on continuous differentiation, we get [a struck-out "& integration" stands above "we get"]
the following general result.
3) $S(m, n) = \sum_{r=0}^m (-1)^r \ ^m C_r (m-r)^n$ is
given by
$S(m, n) = 0, \text{if } 0 \le n < m$
$= m!, \text{if } n=m$
Proof: (Not so elegant)
~~Lets~~ We'll prove 1st part of (3). We undoubtedly have the ["1st part of" is inserted above the line with a caret]
result
$S(m, n) = \sum_{r=0}^m (-1)^r \ ^m C_r (m-r)^n$
$= \sum_{r=0}^m (-1)^r \ ^m C_r r^n$ ($\because$ if (3) holds
and $n < m$)

> **[Note]** Turning the sum round ($m - r$ for $r$) gives the second sum with the sign $(-1)^m$: for $m = 1$, $n = 1$ the first sum is 1 and the second is $-1$. Where (3) holds and $n < m$, the case the notebook names, both sums are 0 and the sign does no harm.

[`page121.jpg`, left-hand page]

Now for $n=0$, obviously
$\sum_{r=0}^m (-1)^r {}^mC_r = (1-1)^m = 0$ ... (i) [a struck-out symbol stands before $(1-1)^m$]

Integrating (i) w.r.t $r$, we get
$\sum_{r=0}^m (-1)^r {}^mC_r \cdot r = C \quad \forall m$

~~Again integrating term~~ for $m=2$,
${}^2C_0 \cdot 0 - {}^2C_1 \cdot 1 + {}^2C_2 \cdot 2 = C$ or $C=0$.

~~Again integr~~ ~~Let~~ $\therefore$ for $n=1$, result holds too.
Let for $n = p < m-1$, the result holds,
$\therefore \sum_{r=0}^m (-1)^r {}^mC_r r^p = 0$ ... (ii)

Integrating (ii) w.r.t $r$, we get
$\frac{1}{p} \sum_{r=0}^m (-1)^r {}^mC_r r^{p+1} = C$
Since $p+1 < m$, let $m=3, p+1=2$
$\therefore C = {}^3C_0 \cdot 0 - \frac{{}^3C_1 \cdot 1^2}{1} + {}^3C_2 \cdot 2^2 - {}^3C_3 \cdot 3^2$ [the bar with the divisor 1 stands under the second term only]
$= 0$
Hence (3) holds for $n = p+1 < m$.
Hence (3) holds for all $n < m$.
The end. [a struck-out word follows; the drawn bracket of "An useful result" closes here]

> **[Note]** Result 2 is obtained by differentiating (1) "term by term w.r.t $r$", and result 3 by integrating (i) and (ii) "w.r.t $r$", with the constant found from one value of $m$ ($m = 2$, then $m = 3$). But $r$ is the index of summation: (i) is one number for each $m$, not a function of $r$; and a constant found at one $m$ is used for all (at $m = 1$ the sum $\sum (-1)^r \, {}^mC_r \, r$ is $-1$, not the $C = 0$ found at $m = 2$). The statements 1) to 3) are true; this proof of them is not valid. The notebook heads it "Not so elegant".

---
[`page121.jpg`, right-hand page]

~~Diffe~~ Ch-11 contd [underlined; struck-out words stand above and before it]

The E operator :-
E operator when operated on a function $f(x)$ gives $f(x+1)$
$\therefore E f(x) = f(x+1)$ $\therefore E^n f(x) = f(x+n)$
$\therefore$ For a recurrence relation,
$y_{n+2} = a y_{n+1} + b y_n$
We may write $(E^2 - aE - b)y_n = 0$
If $f$ is a function of two or more variables $x,y,z,t...$ then
$E_x f(x,y,...) = f(x+1, y, ...)$
$E_y f(x,y,...) = f(x, y+1, ...)$ and so on.
$E_x, E_y, ...$ are called partial E operators.
In case of partition functions, we have two recurrence relations for ${}^{n}f_{i}$.

[`page122.jpg`, left-hand page]

(1) ${}^{n}f_{i} = \sum_{j=1}^i {}^{n-i}f_j$ [the numerals (1), (2) and (3) are circled on this page]
(2) ${}^{n}f_{i} = {}^{n-1}f_{i-1} + {}^{n-i}f_i$
If we write ${}^n f_i = F(n,i)$, then in terms of E operator, we can write
(1) $E_n^i E_i^{i-1} F(n-i, 1) = (\sum_{j=1}^i E_i^{j-1}) F(n-i, 1)$
(2) $(E_n^i E_i) F(n-i, i-1) = (E_n^{i-1} + E_i) F(n-i, i-1)$

From (2), we get
$E_i = \frac{E_n^{i-1}}{E_n^i - 1}$
Putting value of $E_i$ in (1) and simplifying we obtain
(3) $E_n^{i^2 - i + 1} - \sum_{j=1}^i E_n^{(i-1)(j-1)} (E_n^i - 1)^{i-j} = 0$

~~This is~~ or $\phi(E_n) = 0$ [the struck-out words are followed by others, scribbled out]
~~where $\phi(E_n)$ is the poly~~
where $\phi(x)$ is the polynomial
$x^{i^2-i+1} - \sum_{j=1}^i x^{(i-1)(j-1)} (x^i - 1)^{(i-j)}$

> **[Note]** An operator is divided by another here, and the $i$ in the exponents is treated as a fixed number although $E_i$ acts on $i$. The result is right for $i = 2$ (the example of the facing page) and false for $i = 3$: there $\phi(x) = x^7 - x^6 - x^5 - x^4 + 2x^3 + x^2 - 1$, and ${}^{8}f_{3} - {}^{7}f_{3} - {}^{6}f_{3} - {}^{5}f_{3} + 2 \, {}^{4}f_{3} + {}^{3}f_{3} - {}^{1}f_{3} = 5 - 4 - 3 - 2 + 2 + 1 - 0 = -1$, not 0.

---
[`page122.jpg`, right-hand page]

Solutions of this polynomial are functions of $i$. Let them be $f_1(i), f_2(i), \dots f_m(i)$
When $E_n = f_1(i) \implies E_n F(n,i) = f_1(i) F(n,i)$
or $F(n,i) = f_1(i)^{n-i} F(i, i)$ [a scribbled-out expression stands before $f_1$]
$= C_1 f_1(i)^{n-i}$ [struck-out words stand before it]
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

[`page123.jpg`, left-hand page]

Solving (1), (2), (3), we get $C_1 = -1/4, C_3 = 1/4$
$C_2 = 1/2$
$\therefore {}^n f_2 = \frac{1}{4} ((-1)^n - 1) + \frac{n}{2}$

$\phi(x) = 0$ can be further simplified to
$(x^i - 1) \frac{(x^{i(i-1)}(x-1) - (x^i - 1)^{i-1})}{(x^i - x^{i-1} - 1)} = 0$ [struck-out symbols stand before $(x^i - 1)$]

To be contd.

Chapter 9 Contd.
Result :- $|1 - P(\sqrt{x}) + f(x)| < 2^{P(\sqrt{x}) - 1}$

> **[Note]** As stated the Result fails at $x = 4$ ($m = 1$, $f(4) = 2 + 1 - 2 = 1$: the left side is 1 and the right side 1), and at $x = 6$ and $x = 8$. Two things in the proof: the sum in the proof below is $\pi(x) - m + 1$, not $\pi(x)$ (next note); and on the facing page "$x \prod + m - 1 - f(x)$" is put for $\pi(x)$, where the definition of $f$ in Chapter 9 ("$f(a) + P(a) = a \prod (1 - \frac{1}{P_i}) + P(\sqrt{a})$") gives $\pi(x) = x \prod + m - f(x)$. With both put right the argument yields $|f(x) - 1| < 2^{P(\sqrt{x}) - 1}$.

Proof: From now on, we'll international Standard representation for $P(x)$ which is $\pi(x)$
Let $\pi(\sqrt{x}) = m$
$\therefore \pi(x) = x - \sum [\frac{x}{P_i}] + \sum [\frac{x}{P_i P_j}] - \dots$

> **[Note]** The sum counts the numbers up to $x$ that have no prime factor up to $\sqrt{x}$: 1 and the primes above $\sqrt{x}$. So it is $\pi(x) - \pi(\sqrt{x}) + 1$, as Volume 1 has it, not $\pi(x)$. For $x = 10$: $10 - 5 - 3 + 1 = 3$, and $\pi(10) = 4$.

Now $y - 1 < [y] \le y$
or $[y] \le y, -[y] < 1 - y$ [the sign is written over "$\le$"]
$-[y] \ge -y, [y] > y-1$

---
[`page123.jpg`, right-hand page]

$\therefore \pi(x) < x + ({}^mC_1 - \sum \frac{x}{P_i}) + \sum \frac{x}{P_i P_j} + ({}^mC_3 - \sum \frac{x}{P_i P_j P_k}) + \dots$ [the sign is written over "$\le$"; struck-out symbols stand inside the first bracket]
$= {}^mC_1 + {}^mC_3 + \dots + x(1 - \frac{1}{P_1}) \dots (1 - \frac{1}{P_m})$
$= 2^{m-1} + x \prod_{i=1}^m (1 - \frac{1}{P_i})$

or, $x \prod_{i=1}^m (1 - \frac{1}{P_i}) + m - 1 - f(x) < 2^{m-1} + x \prod_{i=1}^m (1 - \frac{1}{P_i})$

or, $f(x) > m - 1 - 2^{m-1}$ [struck-out words stand after $f(x)$; the minus sign is written over a struck-out sign]
Also, $\pi(x) > (x - {}^mC_0) - \sum \frac{x}{P_i} + (\sum \frac{x}{P_i P_j} - {}^mC_2) + \dots$ [a struck-out symbol stands before ${}^mC_0$]
$= x \prod_{i=1}^m (1 - \frac{1}{P_i}) - 2^{m-1}$

or $m-1 + 2^{m-1} > f(x)$ [a struck-out symbol stands before "$>$"]
$\therefore m-1 - 2^{m-1} < f(x) < m-1 + 2^{m-1}$
$\implies |f(x) + 1 - m| < 2^{m-1} = 2^{\pi(\sqrt{x}) - 1}$

[`page124.jpg`, left-hand page]

Ch-14 contd [underlined]

> **[Note]** The numeral is the notebook's as far as it can be read (the second figure is small and raised). The subject is item (4) of "Sum of series", which continues "Chapter-13 contd." of the pages of 30 September to 7 October (`page117.jpg` to `page120.jpg`); Chapter 14 is the proposition on $3a + 1$.

(4) $S = \sum_{n=1}^\infty \frac{1}{(n+p)^m}, p \in R^+$
$= \alpha + S_1$
where $\alpha = \sum_{n=1}^{[p]} \frac{1}{(n+p)^m}$
$S_1 = \sum_{n=[p]+1}^\infty \frac{1}{(n+p)^m}$
$= \sum \frac{1}{n^m} (1 + \frac{p}{n})^{-m}$
$= \sum \frac{1}{n^m} \sum_{r=0}^\infty (-1)^r {}^{m+r-1}C_r \frac{p^r}{n^r}$
$= \sum_{r=0}^\infty (-1)^r {}^{m+r-1}C_r p^r [ S(m+r) - T(m+r) ]$

where $S(m+r) = \sum_{n=1}^\infty \frac{1}{n^{m+r}}$
$T(m+r) = \sum_{n=1}^{[p]} \frac{1}{n^{m+r}}$ [a struck-out symbol stands after $[p]$]
We should remember that [two struck-out words stand after "should"]
$\sum_{r=0}^\infty (-1)^r {}^{m+r-1}C_r p^r S(m+r)$ [a struck-out "$S(m+r)$" stands before the sum]
is diverging. [the two words are written a second time and struck out]

> **[Note]** True when $p \ge 1$, where the terms do not tend to 0; that is the case in which $T$ is not empty. For $0 < p < 1$ the series converges. The notebook has $p \in R^+$ above.

---
[`page124.jpg`, right-hand page]

# Chapter-15
# Boolean functions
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
$f : R \to \{0, 1\}$ defined by [struck-out symbols stand before $f$, before $R$ and before $\{0, 1\}$]
I $f(x,y) = 1$, if $x==y$
$0$ if $x!=y$
II $f(x,y) = 1$, if $x > y$
$0$ if $x \le y$
III $f(x,y) = 1$, if $x < y$
$0$ if $x \ge y$

[`page125.jpg`, left-hand page]

$F_1(x), F_2(x), F_3(x)$ are called the fundamental func^ns defined by
$F_1(x) = 1$, if $x==0$
$0$, if $x!=0$
$F_2(x) = 1$, if $x > 0$
$0$, if $x \le 0$
$F_3(x) = 1$, if $x < 0$
$0$, if $x \ge 0$

All other boolean f^ns can be written in terms of these 3 func^ns.
Actually, one of this 3 itself can be written in terms of the other two. ["one of this 3" is written above a scribbled-out "$F_3(x)$"]
$F_1(x) =$ ~~$\overline{F_2(x) F_3(x)}$~~ $= \overline{F_2(x)} \cdot \overline{F_3(x)}$
$F_2(x) =$ ~~$\overline{F_1(x) F_3(x)}$~~ $= \overline{F_1(x)} \cdot \overline{F_3(x)}$
$F_3(x) =$ ~~$\overline{F_1(x) F_2(x)}$~~ $= \overline{F_1(x)} \cdot \overline{F_2(x)}$ [in each of the three lines a first form, with one bar over the product, is crossed out]
as can be verified easily.
So any 2 of these func^ns constitute a complete set.
If there's no ambiguity, $F_1(x)$ ~~can~~ is also written as $F_1$ and so on. ["is" is written above the struck-out "can"]

---
[`page125.jpg`, right-hand page]

Properties :-
If $f_1, f_2, f_3$ are boolean f^ns then
i) ~~If~~ $f_3$ defined as
$f_3 = 1$, if either $f_1$ or $f_2$ holds
$0$ otherwise
Can be written as $f_3 = f_1 + f_2 - f_1 f_2$
$= 1 - (1-f_1)(1-f_2)$

$= 1 - \bar{f_1} \bar{f_2}$

$= \overline{\bar{f_1} \bar{f_2}}$ ($\because f + \bar{f} = 1$)
ii) If $f_4$ defined as [a struck-out "Also" stands above it]
$f_4 = 1$, if both $f_1$ and $f_2$ holds
$0$ otherwise
Can be written as $f_4 = f_1 f_2$

Thus $f_3 + f_4 = f_1 + f_2$
Note: $f_3$ is also denoted as $f_1$ or $f_2$ ($f_1 || f_2$)
$f_4$ " " " $f_1$ and $f_2$ ($f_1 \& f_2$)

Thus, $(f_1 || f_2) + (f_1 \& f_2) = f_1 + f_2$
iii) $f^2 = f$
iv) $\overline{\bar{f_1} || \bar{f_2}} = f_1 f_2 = f_1 \& f_2$ [a struck-out "(iii)" stands before it]
$\overline{\bar{f_1} \bar{f_2}} = f_1 || f_2$
De Morgan's law.

[`page126.jpg`, left-hand page]

Some important ~~rel$^n$s~~ func$^n$s in terms of $F_1, F_2, F_3$ ["func$^n$s" is written above the struck-out word]

1. $f(x,y) = 1$, iff $x==y$
$\implies f(x,y) = F_1(x-y)$
2. $f(x,y) = 1$, iff $x > y \implies f(x,y) = F_2(x-y)$
3. $f(x,y) = 1$, iff $x < y \implies f(x,y) = F_3(x-y)$
5. $f(x) = 1$, iff $x \notin Z$ [the number is a 4 changed to 5; an arrow drawn from this item leads to below the next one]
$\implies f(x) = \sum_{n=0}^\infty F_2(|x|-n) F_3(|x|-n-1)$
Then $\overline{f(x)} = 1$, iff $x \in Z$
4. $f(x) = |x| = x$ if $x \ge 0$, $-x$ if $x < 0$ [the number is a 5 changed to 4]
$\implies f(x) = -x F_3(x) + x \overline{F_3(x)}$
$= x \overline{F_3} - x F_3 = x(\overline{F_3} - F_3)$
Also, $|x| = x$ if $x > 0$
$= -x$ if $x \le 0$
$= x(F_2 - \overline{F_2})$
[Beside and under these three lines a first start of item 6 is crossed out with slanting strokes: "6. $f(x) = [x] =$ / $\to f(x) = F_2(x - [x]) F_3(x - [x]$".]

---
[`page126.jpg`, right-hand page]

6. $f(x) = [x] = x$ iff $x \in Z$, $n$ where $n < x < n+1$ and $n \in Z$. [a struck-out symbol stands before $n$]
$\therefore f(x) = x \overline{f_z(x)} + \sum_{n=-\infty}^\infty n F_2(x-n) F_3(x-n-1)$ [a scribbled-out expression stands after the sign of summation]
where $\overline{f_z(x)} = 1$, iff $x \in Z$, $0$ otherwise
$= x \overline{\sum_{n=0}^\infty F_2(|x|-n) F_3(|x|-n-1)} + \sum_{n=-\infty}^\infty n F_2(x-n) (x-n-1)$
$= x \overline{\sum_{n=-\infty}^\infty F_2(x-n) F_3(x-n-1)} + \sum_{n=-\infty}^\infty n F_2(x-n) (x-n-1)$

> **[Note]** The factor $F_3$ is left out before $(x-n-1)$ in the second sum of this line and of the line above: a slip of the pen (the first form has $F_2(x-n) F_3(x-n-1)$).

Any of these forms is valid.
Another useful ~~form~~ and less ambiguous form is
$f(x) = x \overline{f_z(x)} + \sum_{n=0}^\infty [n F_2(x) - (n+1) F_3(x)] [F_2(|x|-n) F_3(|x|-n-1)]$ [the minus sign is written over a struck-out symbol]

Now that $|x|$ and $[x]$ are defined in terms of $F_1, F_2, F_3$ we can directly use them.
7. $f(x,y) = x \% y$
$= x - [\frac{x}{y}] y$

[`page127.jpg`, left-hand page]

[At the head of the left-hand page, crossed out with slanting strokes.]

~~7. $f(x) = 1$, iff $x \in Q$, $0$, otherwise~~
~~$\hookrightarrow f(x) = F_2 ( \sum_{n=1}^\infty \overline{f_z(xn)} )$~~ [a blot covers the place of the bar; a second start of the formula, "$f(x) = F_2 ( \sum_{n=1}^\infty$", is also struck out]

7. $f(x) = 1$, iff $x$ is prime, $x \in P$, $0$ otherwise. [the last letters of the first line run into the fold of the notebook]
$f(x) = \overline{f_z(x)} \, \overline{F_2} ( \sum_{n=2}^{[x-1]} \overline{f_z(\frac{x}{n})} )$

> **[Note]** The test also gives 1 at $x = 1$ (the sum from 2 to 0 is empty), at 0 and at the negative whole numbers; no range is given for $x$.

[The next three lines are crossed out on the page with four slanting strokes.]
~~8. $f(x) = 1$, iff $x \notin Q$, $0$ otherwise.~~
~~$f(x) = F_2 ( \overline{f_z(x)} + \sum_{n=2}^\infty f_p(n) \overline{f_z(xn)} )$~~ [scribbled-out symbols stand before $F_2$]
~~where $f_p(x) = 1$, iff $x \in P$, $0$, otherwise.~~

8. $f(x,y) = HCF(x,y)$
$f(x,y) = f(y, x\%y)$, $y != 1$ [a scribbled-out word stands before $f(x,y)$; "$y != 1$" is written above a struck-out word]
$= 1$, $y == 1$
$= 0$, $x \notin Z$ or $y \notin Z$

> **[Note]** The rule reaches $y == 1$ only when $x$ and $y$ have no common factor; otherwise it arrives at $y == 0$ and has no value ($(4, 2) \to (2, 0) \to (0, 2 \% 0)$). Both the HCF and the constant 1 satisfy the equation, so it does not define the HCF. It does with "$f(x,y) = f(y, x\%y)$, $y != 0$; $= x$, $y == 0$".

---
[`page127.jpg`, right-hand page]

$\therefore f(x,y) = (\overline{F_1}(y-1) f(y, x\%y) + F_1(y-1)) \, \overline{f_z(x) f_z(y)}$ [the last factor is written in the top margin, with an arrow to its place, above a first form that is partly struck out; the subscript of the first $F$ is written over another]

> **[Note]** The last factor has one bar over the product; that is 0 only when neither $x$ nor $y$ is whole. The case "$= 0$, $x \notin Z$ or $y \notin Z$" needs a bar over each: $\overline{f_z(x)} \cdot \overline{f_z(y)}$.

9. $f(x) = 1$, iff $x \in Q$, $0$, otherwise.
$f(x) = \overline{f_z(x)} + \sum_{n=2}^\infty \overline{f_z(xn)} F_1(HCF(n, xn)-1)$
To be contd.

Ch-12 contd.
eg. 2. $T_n = \sum a_m T_{n-m} + c \sin n$
Here $S_n = \sum a_m S_{n-m}$,
where $S_n = \frac{d^2 T_n}{dn} + T_n$

> **[Note]** The page has $dn$ under $d^2 T_n$, here and in the next line, for $dn^2$: a slip of the pen.

$\therefore \frac{d^2 T_n}{dn} + T_n = \sum c'_m K_m^n$
$T_n = (A \cos n + B \sin n) + \frac{1}{D^2+1} \sum c'_m K_m^n$ [a scribbled-out expression stands before the bracket]

$T_n = A \cos n + B \sin n + \sum \frac{c'_m K_m^n}{1+(\log K_m)^2}$

When $n=0, T_0 = A + \sum \frac{c'_m}{1+(\log K_m)^2}$
When $n=1, T_1 = A \cos 1 + B \sin 1 + \sum \frac{c'_m K_m}{1+(\log K_m)^2}$

[`page128.jpg`, left-hand page]

# Chapter - 16
# A specific problem :-
Suppose there $n$ physically indistinguishable balls (or any other objects), out of which $m_1$ balls ~~have~~ each have weight $W_1$ and $m_2$ balls have weight $W_2$, such that $W_1 > W_2$. $n = m_1 + m_2$. You are given a physical balance and nothing else. How many minimum no. of weighing is needed to separate the balls in different weight groups, assuming worst case scenario?

We will denote $t(n, m_1)$ as the no. of weighing required.
I. It is clear that $t(n, m_1) = t(n, m_2)$
II. Also, $t(n, 1) = [\log_2 n]$, as can be proved by induction.

> **[Note]** The proof below shows that halving takes $[\log_2 n]$ weighings. That is not the minimum the problem asks for: with $n = 8$, weigh 3 against 3; then 1 against 1 among the three that are heavier, or the two left out if the pans balance: two weighings, and $[\log_2 8] = 3$. The minimum is the least $k$ with $3^k \ge n$.

Proof: For $n=1$, this is trivial.
Let the result be true for $n=m$. [a struck-out symbol stands before "result"]
Then, for $n=2m$,
we will divide the balls into two equal parts of $m$ each. ["equal" is inserted above the line]
Then we will put the two parts in two sides of the balance. The part which weighs more has the ball with weight $W_1$. This contributes to 1 weighing.

---
[`page128.jpg`, right-hand page]

Then we will find the defective ball (defective in the sense that only it has weight different from the rest) in $t(m, 1)$ steps. [the first "defective" is inserted above the line with a caret]
Now, $t(m, 1) = [\log_2 m]$
$\therefore t(2m, 1) = 1 + [\log_2 m]$ [$2m$ is written above a struck-out expression]
$=$ ~~$\log_2 2 + [\log$~~ $[1 + \log_2 m]$
$= [\log_2 2m]$
Hence it is also true for $n=2m$. [a struck-out start "$= [\log_2$" stands before "Hence"]

Now, for $n=2m+1$,
we will take out one ball and continue the first step for remaining $2m$ balls. If on the first weighing, both sides of the balance are balanced, the taken out ball is the defective one.
Otherwise, no. of weighing required is again $[\log_2 2m]$
Now for $m \ge 1$, $[\log_2 2m+1] = [\log_2 2m]$
Hence, the result is true for $n=2m+1$ also.
Since it is true for 1, it is also true for 2, 3 and hence for 4, 5, 6, 7 and so on.
Hence result is true for all $n \in N$.
III. $t(n, 0) = t(n, n) = 0$, as is obvious.

[`page129.jpg`, left-hand page]

Chapter 15 contd.
$F_2(x)$ and $F_3(x)$ can be written in terms of $|x|$ as follows :-
$|x| = x(\overline{F_3} - F_3)$ ... (i) [a scribbled-out expression stands before $|x|$]
Also, $F_3 + \overline{F_3} = 1$ ... (ii)
From (i), $\overline{F_3} - F_3 = \frac{|x|}{x}$ [scribbled-out limits stand before and after the fraction]
$= \text{lt}_{y \to x^+} \frac{|y|}{y} = \text{lt}_{y \to x^+} \frac{y}{|y|}$ ... (iii)
The R.H.L is chosen as a convention.
$\therefore$ ~~Adding (ii)~~ Subtracting (iii) from (ii),
$2F_3 = 1 - \text{lt}_{y \to x^+} \frac{y}{|y|}$
$\implies F_3 = \text{lt}_{y \to x^+} \frac{|y|-y}{2|y|}$ ... (iv) [a struck-out start "$1 - \text{lt}$" stands before the limit]
Similarly, we can obtain
$F_2 = \text{lt}_{y \to x^+} \frac{|y|+y}{2|y|}$ ... (v)

> **[Note]** At $x = 0$ this gives 1, and $F_2(0) = 0$ by the definition of Chapter 15 ($F_2(x) = 1$ if $x > 0$, 0 if $x \le 0$). (i) to (iv) are right for every $x$ with the right-hand limit; adding (ii) and (iii) gives $\overline{F_3} = \text{lt}_{y \to x^+} \frac{|y|+y}{2|y|}$, and $\overline{F_3} = F_1 + F_2$. So the expression of (v) is $F_2$ everywhere except at 0.

---
[`page129.jpg`, right-hand page]

This results can further be extended to the complex domain, such that
$F_2(z) = | \text{lt}_{y \to z} \frac{|y|+\bar{y}}{2|y|} |$, $F_3(z) = | \text{lt}_{y \to z} \frac{|y|-\bar{y}}{2|y|} |$
let, $z = r e^{j\theta}$ [a drawn square bracket opens to the left of these two lines; it closes on the next page]
$\therefore$ If $r \neq 0$,
$F_2(z) = \left| \frac{|z|+\bar{z}}{2|z|} \right| = \left| \frac{r + r e^{-j\theta}}{2r} \right| = \left| \frac{1 + e^{-j\theta}}{2} \right|$
$F_2(z) = \cos \frac{\theta}{2}$ ... (vi) [the bars of an absolute value on either side are scribbled out]
And, $F_3(z) = \left| \frac{|z|-\bar{z}}{2|z|} \right| = |\sin \frac{\theta}{2}|$ ... (vii)

Thus, we can see that for complex numbers, these functions give values in the range $[0, 1]$. Thus all the complex numbers along with their $F_2(z)$ and $F_3(z)$ constitute two fuzzy sets.
$F_1(z) = (1 - F_2(z)) (1 - F_3(z))$
~~$= (1 - |\cos \frac{\theta}{2}|)(1 - \sin \frac{\theta}{2})$~~
$= (1 - \cos \frac{\theta}{2})(1 - \sin |\frac{\theta}{2}|)$ [a scribbled-out condition follows]
~~$(1 - \cos (\pi - \frac{\theta}{2}))(1 - \sin (\pi - \frac{\theta}{2}))$ (if $\pi \le \theta < 2\pi$)~~

[`page130.jpg`, left-hand page]

[At the head of the left-hand page, crossed out.]

~~or, $F_1(z) = 2 \sin^2 \frac{\theta}{4} (1 - \sin \frac{\theta}{2})$, $0 \le \theta \le \pi$~~
~~$2 \cos^2 \frac{\theta}{4} (1 - \sin \frac{\theta}{2})$, $\pi \le \theta < 2\pi$~~ [a struck-out "Sin" stands above the first line]

Note that $F_1(z)$ in this form can never reach 1. It is because $z = 0 + i0$ has an indeterminate value of $\theta$. Thus $F_1, F_2, F_3$ are undefined in this way at $z=0$.
Thus, complete definitions of $F_1, F_2, F_3$ are
$F_2(z) = 0$, if $z == 0$
$\cos \frac{\theta}{2}$, if $z \neq 0$ [the bars of an absolute value are scribbled out, as on the page before]
$F_3(z) = 0$, if $z == 0$
$\sin |\frac{\theta}{2}|$, if $z \neq 0$
and $F_1(z) = \overline{F_2(z)} \cdot \overline{F_3(z)}$, where $\theta$ is the argument of $z$ ] ★ [the drawn square bracket closes here, marked with a star]

The things in the square bracket needs to be changed a little to support analytical capabilities. Instead of taking $F_2(z)$ and $F_3(z)$ to be a real no. in $[0, 1]$,
$F_2(z) = \frac{1 + e^{-j\theta}}{2} = \cos \frac{\theta}{2} e^{-\frac{j\theta}{2}}$, if $z != 0$
$F_3(z) = \frac{1 - e^{-j\theta}}{2} = \sin \frac{\theta}{2} e^{\frac{j(\pi-\theta)}{2}}$, if $z != 0$
and $F_2(z) = F_3(z) = 0$, if $z == 0$

---
[`page130.jpg`, right-hand page. Five lines; the rest of the page is blank]

But $F_1(z) = 1$, if $z == 0$
$0$, if $z!=0$
Thus, $F_1(z) \neq \overline{F_2(z)} \cdot \overline{F_3(z)}$ is not valid. [the sign is a sign of equality with a stroke through it]
But the other true cyclic expressions are valid
$\therefore F_2(z) = \overline{F_1(z)} \cdot \overline{F_3(z)}$
$F_3(z) = \overline{F_1(z)} \cdot \overline{F_2(z)}$

[`page131.jpg`, left-hand page. From this page on the writing is in black ink]

[In a drawn box at the head of the left-hand page.]

Incomplete proof

Theorem (n-function) [underlined]
If $m_1, m_2 < P$ and ${}^{m_1}N_P = n_1$, ${}^{m_2}N_P = n_2$, then ${}^{(m_1 m_2)}N_P = l$, where $l = LCM(n_1, n_2)$

> **[Note]** False as stated: $P = 7$, $m_1 = 2$, $m_2 = 4$: ${}^{2}N_{7} = {}^{4}N_{7} = 3$, and $2 \cdot 4 = 8$ leaves remainder 1, so the n-function of the product is 1, not 3. The notebook marks the proof "Incomplete proof". The statement holds when $HCF(n_1, n_2) = 1$; in general ${}^{(m_1 m_2)}N_P = \frac{l}{t}$, where $t$ is a factor of $HCF(n_1, n_2)$.

Proof :- Let $HCF(n_1, n_2) = g$
Then, $n_1 = g k_1$
$n_2 = g k_2$, and $l = g k_1 k_2$
$\therefore (m_1 m_2)^l = m_1^l m_2^l$
$= (m_1^{g k_1})^{k_2} \cdot (m_2^{g k_2})^{k_1}$
$= (m_1^{n_1})^{k_2} \cdot (m_2^{n_2})^{k_1} \equiv 1 \pmod P$
$\therefore {}^{m_1 m_2}N_P = F(l)$, by definition.
Let ${}^{m_1 m_2}N_P = n = \frac{l}{t}$, where $t \in N$.
We need to prove $t=1$, so that $n=l$.
Now, since $t = F(l) = F(g k_1 k_2)$, there are 3 possibilities.
1. $t = F(g)$
2. $t = F(k_1)$
3. $t = F(k_2)$.

> **[Note]** A factor of the product $g k_1 k_2$ need not be a factor of one of the three ($t = 6$, $k_1 = 2$, $k_2 = 3$). The argument of case 2 covers the gap when it is applied to a common factor of $t$ and $k_1$.

---
[`page131.jpg`, right-hand page]

First, lets consider (2) $\implies t = F(k_1)$
$\implies k_1 = t q_1 \implies q_1 = k_1/t$
$\therefore (m_1 m_2)^n = m_1^n m_2^n$
$= (m_1^{\frac{l}{t}}) (m_2^{\frac{l}{t}})$
$= (m_1^{\frac{g k_1 k_2}{t}}) (m_2^{\frac{g k_1 k_2}{t}})$
$= (m_1^{n}) \cdot (m_2^{g k_2})^{q_1}$
$\equiv m_1^n \pmod P$
Now, since $n = (g k_1) (\frac{k_2}{t})$
where $g k_1 = n_1 = {}^{m_1}N_P$ and $\frac{k_2}{t} \notin N$ (if $t \neq 1$)
$m_1^n \neq 1 \pmod P$
↳ By lemma 1
$\therefore$ Case 2 proved.
Similarly, Case 3 can be proved.
That leaves us with Case 1. $t = F(g)$
Let $g = tq$
$\therefore (m_1 m_2)^n = (m_1^{q k_1 k_2}) (m_2^{q k_1 k_2})$
where $m_1^{q k_1 k_2} \neq 1 \pmod P$
$m_2^{q k_1 k_2} \neq 1 \pmod P$

[`page132.jpg`, left-hand page]

Lemma 1 [written above the struck-out "Side theorem"; the lemma and its proof stand in a large drawn bracket]
~~Side theorem~~ :- If ${}^m N_P = n$, and $m^{n_2} \equiv 1 \pmod P$, then $n = F(n_2)$. [struck-out symbols stand before the two $n$'s of the first clause]
Proof :- ${}^m N_P = n \implies m^n \equiv 1 \pmod P$
Also, $m^{n_2} \equiv 1 \pmod P$
Let $n_2 = nq + r$, where $r < n$
$\therefore m^{n_2} \equiv (m^{nq}) \cdot m^r \equiv (m^n)^q \cdot m^r$
$\equiv m^r \pmod P$
$\because r < n$
and $n = {}^m N_P$, by def^n, $r=0$.
$\therefore n_2 = nq \implies n = F(n_2)$

From Ch 1, we had,
$q^{\frac{P-1}{2}} R_P = (-1)^M$, where
$M = \frac{(q-1)(P^2-1)}{8} + (\frac{P-1}{2}) n + \sum_{i=1}^n {}^{Pi}Q_{q}$
where, $n = {}^q Q_2$ ... (i)

---
[`page132.jpg`, right-hand page]

Since, for $q=2$, we ~~already~~ have
$<M> = <\frac{P^2-1}{8} + \frac{P-1}{2} + {}^P Q_2>$
$= <\frac{P^2-1}{8} + 2 (\frac{P-1}{2})> = <\frac{P^2-1}{8}>$
We can restrict ourselves for $q=$ odd prime and find a simpler formula;
If $q$ is odd prime, $n = \frac{q-1}{2}$. Then, eq(i), becomes,
$<M> = (\frac{q-1}{8}) (P^2-1 + 2(P-1)) + S_1$
where $S_1 = \sum_{i=1}^{\frac{q-1}{2}} {}^{Pi}Q_{q}$
$\therefore <M> = (\frac{q-1}{8}) (P+3)(P-1) + S_1$
$S_1$ can be simplified as follows :-
Let ${}^P Q_q = Q$ and ${}^P R_q = R$
$\therefore P = Qq + R$
$\implies nP = nQq + nR$
$\therefore {}^{nP}Q_{q} = nQ + {}^{nR}Q_{q}$ [a struck-out symbol stands after $\therefore$]

[`page133.jpg`, left-hand page]

$\implies \sum_{i=1}^{\frac{q-1}{2}} {}^{iP}Q_{q} = Q \sum_{i=1}^{\frac{q-1}{2}} i + \sum_{i=1}^{\frac{q-1}{2}} {}^{iR}Q_{q}$ [a struck-out $q$ stands before $Q$]
$\implies S_1 = \frac{Q(q-1)(q+1)}{8} + S$
where, $S = \sum_{i=1}^{\frac{q-1}{2}} {}^{iR}Q_{q}$, $R = {}^P R_q$
Then,
$<M> = \frac{(q-1)(P-1)(P+3)}{8} + \frac{(q-1)Q(q+1)}{8} + S$
$M = \frac{(q-1)}{8} ((P-1)(P+3) + Q(q+1)) + S$ ... (ii) [in a drawn box]

Example :- $q=5$; From (ii),
$M = \frac{(P-1)(P+3)}{2} + 3Q + S$
or, $<M> = <$ ~~$\frac{(P-1)(P+1)}{2}$~~ $Q + S>$ [the first term is crossed out]
$= <Q + S>$
Let ${}^{P}R_{10} = 1 \implies P = 10t + 1, t \in N$ [the 10 is written over another subscript]
$\therefore Q = 2t, R=1, S=0$
$\therefore <M> = <2t + 0>$
$= <0>$

---
[`page133.jpg`, right-hand page]

If ${}^{P}R_{10} = 9, P = 10t - 1$ [the 10 and the 9 are written over other figures]
$\therefore Q = 2t - 1, R = 4$
$\implies S = {}^4 Q_5 + {}^8 Q_5$
$= 1$
$\therefore Q + S = 2t \implies <M> = 0$ again.
For ${}^P R_5 = 2, P = 5t + 2$ [a struck-out expression stands before $5t$]
$\therefore Q = t, R = 2 \implies S = {}^2 Q_5 + {}^4 Q_5$
$= 0$
$\therefore Q + S = t, <M> = <t>$
But since $P$ is odd, $t$ is odd. So $M=1$
For ${}^P R_5 = 3, Q=t, S = {}^3 Q_5 + {}^6 Q_5$
$= 1$
$\therefore Q + S = t + 1$, But $t$ is even, so $M=1$.
~~Hence, only when~~ Hence, only when ${}^P R_5 = 1$ or $4$, and ${}^P Q_5$ is even,
$5^{\frac{P-1}{2}} R_P = 1$,
i.e. $P = 10t \pm 1$

[`page134.jpg`, left-hand page]

If $q = 4K+1$
$\implies <M> = < \frac{K}{2} [(P-1)(P+3)] + K Q (2K+1) + S >$ [struck-out symbols stand after the square bracket and before $KQ$]
$= < K Q + S >$ [a scribbled-out expression stands before "$=$"]

If $q = 4K-1$,
$<M> = < \frac{(2K-1)}{4} [(P-1)(P+3)] + K Q + S >$
$= < (\frac{P-1}{2}) (\frac{P-1}{2} + 2) + K Q + S >$
$= < \frac{P-1}{2} + K Q + S >$

Thus, $q^{\frac{P-1}{2}} = (-1)^M$, where [a drawn frame opens here and runs on to "... (iii)" on the facing page]
$M = K Q + S$, if ${}^q R_4 = 1$
and $K = {}^q Q_4, Q = {}^P Q_q$
and, $S = \sum_{i=1}^n {}^{iR}Q_{q}$, $n = \frac{q-1}{2} = 2K$.
$R = {}^P R_q$

---
[`page134.jpg`, right-hand page]

and, $M = \frac{P-1}{2} + K Q + S$
if ${}^q R_4 = 3$,
and $K = \frac{q+1}{4}$, rest being same ... (iii) [the drawn frame closes under the label]

Special Case 1 :-
If ${}^q R_4 = 1$, ${}^P R_q = 1$.
From (iii), $<M> = K Q + S$;
$S = \sum_{i=1}^{\frac{q-1}{2}} {}^{i}Q_{q} = 0$, since, $i < q$
and $Q = \frac{P-1}{q} =$ even ;
$\therefore <M> = 0$.
Hence, if $q = 4K+1$, then $q^{\frac{P-1}{2}} R_P = 1$
if ${}^P R_q = 1$

Spl Case 2 :-
If ${}^q R_4 = 1, {}^P R_q = q-1$
$S = \sum {}^{iR}Q_{q}$ [a scribbled-out sign stands before the sum]

[`page135.jpg`, left-hand page]

Now, $R = q-1 \implies Q_1 = 1 - 1$
$2R = 2q-2 \implies Q_2 = 2 - 1$
...
$(\frac{q-1}{2}) R = (\frac{q-1}{2}) q - (\frac{q-1}{2})$
$\implies Q_{\frac{q-1}{2}} = \frac{q-1}{2} - 1$
$\therefore <S> = (\frac{q-1}{2}) (\frac{q+1}{4}) - (\frac{q-1}{2})$
$\because q = 4K+1, \frac{q-1}{2} = 2K$
$\therefore <S> = < \frac{q+1}{2} > = < 2K+1 >$
$= <1>$
$\therefore <M> =$ ~~$<KQ + S>$~~ [the right-hand side is scribbled out]
Also, ${}^q Q_4 = K$, ${}^P Q_q = \frac{P+1}{q} - 1$ [two symbols are scribbled out after $K$]
$= odd$.
$\therefore <M> = <K \cdot odd + 1>$
$= <K+1>$
$<M> = < \frac{q+3}{4} >$ [in a drawn box]

> **[Note]** From $<S> = (\frac{q-1}{2})(\frac{q+1}{4}) - (\frac{q-1}{2})$ with $\frac{q-1}{2} = 2K$: the first product is $K(2K+1)$, which has the parity of $K$, not of $2K+1$. So $<S> = <K>$, $<M> = <K \cdot odd + K> = <0>$, and $q^{\frac{P-1}{2}} R_P = 1$ always in this case. The box is wrong when $K$ is even: $q = 17$, $P = 67 = 4 \cdot 17 - 1$: $S = 28$, $17^{33}$ leaves remainder 1 on division by 67, and $\frac{q+3}{4} = 5$.

---
[`page135.jpg`, right-hand page]

Now,
We know,
$q^{\frac{P-1}{2}} R_P = (-1)^{\frac{P^2-1}{8} (q-1) + \sum_{i=1}^{\frac{P-1}{2}} {}^{qi}Q_{P}}$ ... (i)
$= (-1)^{\frac{(q-1)(P^2-1)}{8} + \frac{(P-1)(q-1)}{2 \cdot 2} + \sum_{i=1}^{\frac{q-1}{2}} {}^{Pi}Q_{q}}$ ... (ii)

Hence, $P^{\frac{q-1}{2}} R_q = (-1)^{\frac{(P-1)(q^2-1)}{8} + \sum_{i=1}^{\frac{q-1}{2}} {}^{Pi}Q_{q}}$ ... (iii)
[Exchanging P and q]

> **[Note]** Formula (i) was proved for $0 < q < P$ (Chapter 1). After the exchange it is used for the number $P$ and the modulus $q < P$. It is true there too, and the step that shows it is the notebook's own (${}^{nP}Q_{q} = nQ + {}^{nR}Q_{q}$ of the page of Thursday 4 November, with $P - 1 + Q$ and $R - 1$ of the same parity), but it is not taken here.

$\therefore (q^{\frac{P-1}{2}} R_P) (P^{\frac{q-1}{2}} R_q) = (-1)^{\frac{(q-1)(P-1)(P+1)}{8} + \frac{(q-1)(P-1)(q+1)}{8} + (\frac{P-1}{2}) (\frac{q-1}{2})}$
$= (-1)^{\frac{(q-1)(P-1)}{8} (P+q+2) + (\frac{P-1}{2}) (\frac{q-1}{2})}$
Let $q = 2 K_1 + 1, P = 2 K_2 + 1$ [the $P$ is written over another letter]
$\therefore < \frac{(q-1)(P-1)(P+q+2)}{8} > = < K_1 K_2 (K_1 + K_2 + 2) >$ [partly written over the printed calendar of December]
$= < K_1 K_2 (K_1 + K_2) >$
Now, $\forall K_1, K_2 \quad < K_1 K_2 (K_1 + K_2) >$ is even, $= <0>$
$\therefore (q^{\frac{P-1}{2}} R_P) (P^{\frac{q-1}{2}} R_q) = (-1)^{(\frac{P-1}{2}) (\frac{q-1}{2})}$

[The end of the right-hand page of `page135.jpg`, the last photograph of the notebook.]
