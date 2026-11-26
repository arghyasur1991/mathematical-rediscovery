# Volume 2: Raw Research Notebook (2004-2009)

A working notebook, transcribed from the handwritten pages and compared page by page with the photographs.
Experiments, dead ends and unfinished derivations are left as they stand: this is the process of the work, not a
fair copy. Context and a guide to the contents: [README](README.md).

**How to read this transcript**

- A line such as [`page12.jpg`, left-hand page] names the photograph and the page that the text below it is on
  ([photographs of the notebook](https://drive.google.com/drive/folders/13eS6i_ZYTVhrSu2eXApB6CAw6LEMO5oa?usp=sharing)).
- ~~Struck-out text~~ is struck out in the notebook.
- Remarks in [square brackets] describe the page: a drawn box, an insertion, a figure, a word written over another.
- A line that begins **[Note]** is an editorial note, usually on a slip or a gap in the notebook's own text. The
  notebook's text is left as written.
- The results of this volume are checked one by one in the [Lean formalization](/lean/README.md).
- The notebook was written from both ends. A note in the text marks the place where the forward part ends; from
  there the transcript keeps the order of the photographs, which runs against the order of writing.

---

**Equiangular (Logarithmic) spiral**

$\angle OPQ = \alpha$ is constant.
Let $OP = r$, $\angle POQ = \theta$
$\tan \angle PQX = [\frac{dy}{dx}]_P = \frac{\frac{d(r \sin \theta)}{d\theta}}{\frac{d(r \cos \theta)}{d\theta}}$
$= \frac{\frac{dr}{d\theta} \tan \theta + r}{\frac{dr}{d\theta} - r \tan \theta}$

Now $\angle PQX = \theta + \alpha$
or $\frac{dr}{d\theta} \tan \theta + r = (\frac{dr}{d\theta} - r \tan \theta) \tan (\theta + \alpha)$

Simplifying, $\frac{dr}{d\theta} \tan \alpha = r$
or $\frac{dr}{r} = d\theta \cot \alpha$
or $\int \frac{dr}{r} = \int \cot \alpha d\theta$
$\Rightarrow \ln r = \theta \cot \alpha + C$
$\Rightarrow r = A e^{\theta \cot \alpha}$

---

Now, if on a body of mass m, four forces are applied with two in a pair acting face to face along a straight line. Let the magnitude of the forces be P, Q, R and S where P and Q, R and S acts along a straight line. And let in each pair, P and R be the greater force. The angle between P and R, i.e. the greater forces be $\theta$.

Then in time (t) the displacement (S) in the body =
$S = \frac{t^2}{2m} \sqrt{(P-Q)^2 + (R-S)^2 + 2(P-Q)(R-S) \cos \theta}$

The body moves in the direction equal to the combined direction of the greater forces.
If the line joining the initial and the final position of the body makes an angle $\xi$ with the horizontal, then, $\tan \xi = \frac{(P-Q) + (R-S) \cos \theta}{(R-S) \sin \theta}$
If diff in P and Q is taken as 'a' and difference between R and S is taken as 'b', then
$S = \frac{t^2}{2m} \sqrt{a^2 + b^2 + 2ab \cos \theta}$
and $\tan \xi = \frac{a + b \cos \theta}{b \sin \theta}$

Now, if 3 forces act on a body none acting along a same line, then if the magnitude of the force be a, b and c and b and c makes angles $\theta$ and $\phi$ with a.
then, displacement,
$S = \frac{t^2}{2m} \sqrt{a^2+b^2+c^2 + 2[ab \cos \theta + ac \cos \phi + bc \cos (\theta + \phi)]}$

In the figure,
Displacement =
$\frac{t^2}{2m} \sqrt{a^2+b^2+c^2 + 2[ab \cos C + bc \cos A + ac \cos B]}$

Let x forces act on the body with mass m. Let the magnitude of all the forces are $F_1, F_2, F_3 ... F_x$. Let the angle bet. two forces $= F_a - F_b$
Then, displacement (S) in time t, is
$S = \frac{t^2}{2m} \sqrt{(F_1)^2 + (F_2)^2 + ... (F_x)^2 + 2 [F_1 F_2 \cos (F_1-F_2) + F_1 F_3 \cos (F_1-F_3) + ...}$
                                       all the possible combinations]

No. of possible combinations = $\frac{x(x-1)}{2}$

1) An algebraic rational polynomial expression of n degree has n roots having some solutions. If 1 solution is known or taken as an independent variable, other solutions are its functions or can be found out.
(Note: If $n \ge 6$, they may not be found out)

2) How to find square roots of numbers having radicals? (eg. $\frac{3 \pm \sqrt{5}}{2}$)
If the expression is of the general form $\frac{a \pm c\sqrt{b}}{d}$, where a,b,c,d are constants, let
The square root is of the form $\frac{x \pm z\sqrt{y}}{t}$
or $\frac{\frac{x}{z} \pm \sqrt{y}}{\frac{t}{z}}$, or $\frac{p \pm \sqrt{y}}{q}$, where $p=x/z, q=t/z$
then, $y = b$ (when prime factors of b are relatively prime)
$p = \frac{a \pm \sqrt{a^2-bc^2}}{c}$, and
$q = \frac{\sqrt{2d(a \pm \sqrt{a^2-bc^2})}}{c}$
then the square root = $\frac{a \pm (\sqrt{a^2-bc^2}) + \sqrt{bc^2}}{\sqrt{2d(a \pm \sqrt{a^2-bc^2})}}$

* This formula gives equal sq. rt. in both $\pm$. $\therefore$ The exact formula is $\pm$ of the whole formula.

If we are to find $\sqrt[e]{i}$, then: —
Case 1: if ${}^eR_4 = 1$,
$\sqrt[e]{i} = i$, or $\frac{i+a}{\sqrt[e]{1 - {}^eC_2 a^2 + {}^eC_4 a^4 \dots {}^eC_1 a^{e-1}}}$
where a is such that
$a^{e-1} - a^{e-3} \cdot {}^eC_2 + \dots + {}^eC_1 = 0$
Case 2: if ${}^eR_4 = 2$,
$\sqrt[e]{i} = \frac{i+a}{\sqrt[e]{{}^eC_1 a - {}^eC_3 a^3 + \dots {}^eC_1 a^{e-1}}}$
where a is such that
$a^e - {}^eC_2 \cdot a^{e-2} + \dots - 1 = 0$
Case 3: if ${}^eR_4 = 3$,
$\sqrt[e]{i} = -i$, or $-\frac{i+a}{\sqrt[e]{1 - {}^eC_2 a^2 + \dots - {}^eC_1 a^{e-1}}}$
where a is such that
$a^{e-1} - a^{e-3} \cdot {}^eC_2 + \dots - {}^eC_1 = 0$
P.T.O →

To find $\sqrt[2^n]{i}$, when $\sqrt[2^{n-1}]{i}$ is known
Let $\sqrt[2^{n-1}]{i} = \frac{a+i}{b}$. Then by formulae,
substituting b for (-1), we get $\sqrt[2^n]{i} =$
It can be proved that $b = \sqrt{a^2+1}$, $\{ \frac{a + \sqrt{a^2+1} + i}{\sqrt{2b(a+\sqrt{a^2+1})}} \}$
in case the number under
radical is (-1). $\therefore \sqrt[2^n]{i} = \frac{a+b+i}{\sqrt{2b(a+b)}}$

case 4: if $4 = F(e)$
$\sqrt[e]{i} = \frac{i+a}{\sqrt[e]{{}^eC_1 a^{e-1} - {}^eC_3 a^{e-3} ... - {}^eC_1 a}}$
where a is such that
$a^e - {}^eC_2 \cdot a^{e-2} + ... + 1 = 0$

Note: When $e \ge 10$, the above method is not applicable as then the value of a cannot be found other than by trial.

De moivre's theorems
1. $(\cos \theta + i \sin \theta)^n = \cos n\theta + i \sin n\theta$, $n \in Z$
2. $(\cos \theta + i \sin \theta)^{1/n} = \cos (\frac{2k\pi + \theta}{n}) + i \sin (\frac{2k\pi + \theta}{n})$
   $k = 0, 1, 2, ... (n-1)$

Proof 1. For n=1, it is true. Let for m it is true.
   T.P $P(m+1)$ is true. -
   $(\cos \theta + i \sin \theta)^{m+1} = \cos(m+1)\theta + i \sin(m+1)\theta$
   L.H.S = $(\cos \theta + i \sin \theta)^m (\cos \theta + i \sin \theta)$
   = $(\cos m\theta + i \sin m\theta) (\cos \theta + i \sin \theta)$
   = $(\cos m\theta \cos \theta - \sin m\theta \sin \theta) + i (\sin m\theta \cos \theta + \sin \theta \cos m\theta)$
   = $\cos(m+1)\theta + i \sin(m+1)\theta$. Hence proved.

2) $\cos (\frac{2k\pi + \theta}{n}) + i \sin (\frac{2k\pi + \theta}{n})$
   $= [\cos (\frac{2k\pi + \theta}{n}) + i \sin (\frac{2k\pi + \theta}{n})]^{\frac{1}{n} \cdot n}$
   $= (\cos \theta + i \sin \theta)^{1/n} = L.H.S$   Hence proved.

Note: - $0 \le k \le n-1$, because if $k \ge n$, $\frac{2k\pi}{n} = \frac{2(k-n)\pi + 2n\pi}{n}$
                                       $= \frac{2(k-n)\pi}{n} + 2\pi$
   which gives the same result.

3) Putting $\theta = \frac{\pi}{2}$, we get from (ii),
   $i^{1/n} = \cos (\frac{(4k+1)\pi}{2n}) + i \sin (\frac{\pi(4k+1)}{2n})$

---

$\sin(x+y), \cos(x+y)$
[Diagram of a triangle with angles x, y and construction lines]
Given: $\sin x = \frac{r}{q}, \cos x = \frac{n}{q}$
       $\sin y = \frac{r}{s} = \frac{p}{m+n}, \cos y = \frac{m}{s} = \frac{l+s}{m+n}$
1) To find : $\sin(x+y) = \frac{p}{q}$
Solution: $\frac{r}{s} = \frac{p}{m+n}$ (Given)
   $\Rightarrow P = \frac{r}{s} (m+n) \Rightarrow \frac{p}{q} = \frac{r}{q} (\frac{m+n}{s})$
   $\therefore \sin(x+y) = \sin x (\frac{m+n}{s})$
   $= \sin x \frac{m}{s} + \sin x \frac{n}{s}$
   $= \sin x \cos y + \sin x \frac{n}{q} \cdot \frac{r}{s} \cdot \frac{q}{r}$
   $= \sin x \cos y + \sin x \cos x \frac{\sin y}{\sin x}$
   $= \sin x \cos y + \cos x \sin y$
                               Ans.

ii) To find : $\cos(x+y) = \frac{l}{q}$
Solution: $\frac{m}{s} = \frac{l+s}{m+n}$ (Given)
   $\Rightarrow l = \frac{m(m+n)}{s} - s \Rightarrow \frac{l}{q} = \frac{m}{s} (\frac{m+n}{q}) - \frac{s}{q}$
   $\therefore \cos(x+y) = \cos y \cdot \frac{m}{q} + \cos y \cdot \frac{n}{q} - \frac{s}{r} \cdot \frac{r}{q}$
   $= \cos y \cdot \frac{m}{s} \cdot \frac{s}{r} \cdot \frac{r}{q} + \cos x \cos y - \frac{\sin x}{\sin y}$
   $= \cos^2 y \frac{\sin x}{\sin y} + \cos x \cos y - \frac{\sin x}{\sin y}$
   $= \cos x \cos y + \frac{\sin x}{\sin y} (\cos^2 y - 1)$
   $= \cos x \cos y - \frac{\sin x}{\sin y} (\sin^2 y)$
   $= \cos x \cos y - \sin x \sin y$
                               Ans.

**Very important formula**

$\sin(na)$
When n is odd,
$\sin(na) = \sin a [ 2^{n-1} \cos^{n-1} a - {}^{n-2}C_1 2^{n-3} \cos^{n-3} a + {}^{n-3}C_2 2^{n-5} \cos^{n-5} a - ... + (-1)^{\frac{n-1}{2}} ]$

When n is even,
$\sin(na) = \sin a [ 2^{n-1} \cos^{n-1} a - {}^{n-2}C_1 2^{n-3} \cos^{n-3} a + ... - (-1)^{\frac{n}{2}} {}^{\frac{n}{2}}C_{\frac{n-2}{2}} 2 \cos a ]$
Terms
${}^{n-1}C_0 \cdot 2^{n-1} \cdot \cos^{n-1} a - {}^{n-2}C_1 \cdot 2^{n-3} \cos^{n-3} a, ... - (-1)^{n-a} \cdot {}^{a}C_{n-a+1} \cdot 2^{2n-2a+1} \cos^{2n-2a+1} a$

> **[Note]** This general term (given again as $t_n$ below) does not agree with the terms listed before it: for n = 3 the first term has upper index a = 2, and the formula gives ${}^2C_2 \cdot 2^3 \cos^3 a$ where the series has ${}^2C_0 \cdot 2^2 \cos^2 a$. A general term that fits is $(-1)^{n-1-a} \cdot {}^aC_{n-1-a} \cdot (2 \cos a)^{2a-n+1}$.

If a=1, the above formula,
$\sin n = \sin 1 ( 2^{n-1} (\cos 1)^{n-1} - {}^{n-2}C_1 (2 \cos 1)^{n-3} + ... \pm 1 )$

$t_n = (-1)^{n-a+1} {}^{a}C_{n-a+1} \cdot (2 \cos a)^{2n-2a+1}$

$\cos na$
when n is odd,
$\cos na = 2^{n-1} \cos^n a - ({}^nC_1) 2^{n-3} \cos^{n-2} a + ({}^{n-1}C_2 - 1) 2^{n-5} \cos^{n-4} a$
         $- ({}^{n-2}C_3 - {}^{n-4}C_1) 2^{n-7} \cos^{n-6} a + \dots$
         $({}^{n-a}C_{a+1} - {}^{n-a-2}C_{a-1}) 2^{n-(2a+3)} \cos^{n-(2a+2)} a$
         $\dots$

$t_n =$

[jotted at the foot of the page, unfinished: $\frac{\lfloor n-a}{\lfloor a+1 \; \lfloor}$]

$\sin(ab) = \sin a [ (2 \cos a)^{b-1} - {}^{b-2}C_1 (2 \cos a)^{b-3} + ... ]$ ... (i)
$\sin ab = \sin b [ (2 \cos b)^{a-1} - {}^{a-2}C_1 (2 \cos b)^{a-3} + ... ]$ ... (ii)
Equating and transposing (i) and (ii),
$\frac{\sin b}{\sin a} = \frac{(2 \cos a)^{b-1} - {}^{b-2}C_1 (2 \cos a)^{b-3} + ...}{(2 \cos b)^{a-1} - {}^{a-2}C_1 (2 \cos b)^{a-3} + ...}$ ... (iii)
Again, when $(a=F(b))$
$\sin b = \sin a [ (2 \cos a)^{b/a - 1} - {}^{b/a-2}C_1 (2 \cos a)^{b/a - 3} + ... ]$
$\Rightarrow \frac{\sin b}{\sin a} = (2 \cos a)^{b/a - 1} - {}^{b/a-2}C_1 (2 \cos a)^{b/a - 3} + ...$ ... (iv)

Again equating (iii) and (iv) (when $a=F(b)$), and transposing,
$\frac{(2 \cos a)^{b-1} - {}^{b-2}C_1 (2 \cos a)^{b-3} + ...}{(2 \cos a)^{b/a - 1} - {}^{b/a-2}C_1 (2 \cos a)^{b/a - 3} + ...} = (2 \cos b)^{a-1} - ... + ...$

**Summation**
$1^x + 2^x + 3^x + ... + n^x = S_x (\Sigma a^x)$
$S_x = \frac{n^{x+1} + {}^{x+1}C_2 S_{x-1} - {}^{x+1}C_3 S_{x-2} + \dots - (-1)^x S_0}{x+1}$

Theorems
1) If $S_x = \frac{a_0 n^{x+1} + a_1 n^x + ... + a_x n}{a_{x+1}}$
   Then, $a_0 + a_1 + ... + a_x = a_{x+1}$
Proof: Let n=1,
   $\therefore S_x = \frac{a_0 + a_1 + ... + a_x}{a_{x+1}}$
   Now $S_x = 1^x = 1$ ($\because n=1$)
   $\therefore \frac{a_0 + a_1 + ... a_x}{a_{x+1}} = 1$
   $\Rightarrow a_0 + a_1 + ... a_x = a_{x+1}$   Proved.

2) $(x+1) = F(n^{x+1} + {}^{x+1}C_2 S_{x-1} - {}^{x+1}C_3 S_{x-2} + \dots - (-1)^x S_0)$
Proof: As $S_x$ is a whole no., the above must be true.

3) $\frac{n(n+1)}{2} = F(S_x)$, $x \neq 0$ (Algebraically)
Proof: We know, $S_1 = \frac{n(n+1)}{2}$, $S_2 = \frac{n(n+1)(2n+1)}{2 \cdot 3}$
   Let's assume $\frac{n(n+1)}{2} = F(S_{x-1}, \dots S_1)$

then $S_x = \frac{n^{x+1} + {}^{x+1}C_2 S_{x-1} - \dots + (-1)^x S_1 - (-1)^x n}{x+1}$
$= \frac{n^{x+1} - (-1)^x n + \frac{n(n+1)}{2} (\phi(n))}{x+1}$ ($\because$ Rest is a multiple of $\frac{n(n+1)}{2}$)
$= \frac{n^{x+1} - (-1)^x n}{x+1} + \frac{n(n+1)}{2} (\frac{\phi(n)}{x+1})$
For x = odd,
$\frac{n^{x+1} + n}{x+1} = \frac{n(n+1)(n^{x-1} - n^{x-2} + \dots)}{2 \cdot (\frac{x+1}{2})} + \frac{\phi(n)}{x+1} \cdot \frac{n(n+1)}{2}$
For x = even = 2y,
$\frac{n^{x+1} - n}{x+1} + \phi(n) \cdot \frac{n(n+1)}{2} = \frac{n(n^{2y} - 1)}{2y+1} + \phi(n) \cdot \frac{n(n+1)}{2}$
$= \frac{n(n+1)(n-1)(n^{2y-2} + \dots)}{2 \cdot (\frac{2y+1}{2})} + \phi(n) \cdot \frac{n(n+1)}{2}$ [the exponent $2y-2$ is hard to read on the page; it is what the algebra gives]
$\therefore S_x$ is a multiple of $\frac{n(n+1)}{2}$ for all values of x when $S_{x-1}, S_{x-2}, \dots S_1$ are the multiples of $\frac{n(n+1)}{2}$.
$\therefore$ As $S_1, S_2$ are the multiples of $\frac{n(n+1)}{2}$, So do $S_3, S_4$ and others.
                                        Proved.

4) $S_x$ where x is odd and greater than 1 is a
   algebraic multiple of $\frac{n^2(n+1)^2}{4}$, $\{S_3\}$, $(S_1)^2$
5) $S_x$ where x is even is a algebraic multiple of $S_2$.

Numerator polynomial - It is the polynomial
numerator of n in $S_x$ when the denominator
is equal to $\lfloor x+1$.
   e.g. Num. Polynomial of $S_3 =$
   $6n^4 + 12n^3 + 6n^2$

It is denoted as $N_x$.
Theorems and formulaes regarding $N_x$.
1) $N_x$ in terms of $N_0$ to $N_{x-1}$.
   $= \lfloor x n^{x+1} + {}^{x+1}C_2 N_{x-1} - \frac{\lfloor x}{\lfloor x-1} {}^{x+1}C_3 N_{x-2} + \frac{\lfloor x}{\lfloor x-2} {}^{x+1}C_4 N_{x-3}$
   ... $- (-1)^x \lfloor x N_0$.

3) $\lfloor x+1 = F(N_x)$
Proof:
   As $S_x$ is a whole no. it is always true.

3) If $N_x = a_0 n^{x+1} + a_1 n^x + ... + a_x n$,
   then $a_p = 0$, where p is odd.
   (Except $a_1$)

4) If $N_x = a_0 n^{x+1} + a_1 n^x + \dots a_x n$,
   $a_0 = \frac{\lfloor x \lfloor x+1}{1 \cdot \lfloor x+1}$, $a_1 = \frac{\lfloor x \lfloor x+1}{2 \cdot \lfloor x}$, $a_2 = \frac{\lfloor x \lfloor x+1}{12 \lfloor x-1}$,
   $a_3, a_5, \dots a_{2n+1} = 0$, $\dots a_{2n} = \frac{\lfloor x \lfloor x+1}{C_{2n+1} \lfloor x-2n+1}$
   where $C_x = \frac{\lfloor x \lfloor x+1}{\lfloor x+1 - (a_0 + a_1 + \dots a_{x-1})}$, where x is odd.

> **[Note]** As written this cannot be meant for odd x: by Theorem 1 the denominator is the last coefficient $a_x$, and by item 3) that is 0 when x is odd. The formula is right for even x and the next constant, the one that goes with $a_x$: $C_{x+1} = \frac{\lfloor x \lfloor x+1}{a_x}$ (x = 2: $N_2 = 2n^3 + 3n^2 + n$ and $C_3 = \frac{2 \cdot 6}{1} = 12$, the 12 of $a_2$ above). Note(1) below gives the same $a_x$.

   Note(1): If $N_x = a_0 n^{x+1} \dots + a_x n$, where x is even,
   $a_x$ is not related to $C_{x+1}$. In that case,
   $a_x$ is given by the formula,
   $a_x = \lfloor x+1 - (a_0 + \dots + a_{x-1})$
   where, $a_0, a_1, \dots a_{x-1}$ are known
   or can be calculated by the above formula.
   Note (2): $C_2$ cannot be found out by the formula.
   $C_2$ is equal to 2.

5) If x is odd and $4 = F(x-1)$, then $C_x$ is negative
   else it is positive (when $4 = F(x+1)$)
   e.g. $C_5$ is negative, $C_7$ is positive.
   $\therefore N_x = \lfloor x n^{x+1} + \frac{\lfloor x+1}{2} n^x + \frac{\lfloor x \lfloor x+1}{12 \lfloor x-1} n^{x-1} - \frac{\lfloor x \lfloor x+1}{720 \lfloor x-3} n^{x-3}$
   $+ \dots \dots + a_x n$

6) $(n^2+n)^2$ is a factor of $N_x$, where x is odd and > 1
7) $(2n^3+3n^2+n)$ is a factor of $N_x$, where x is even.
8) $(n^2+n)$ is a factor of $N_x$, for all values of x > 0
9) $C_x$ is always less than or equal to $\lfloor x+1$, and
   greater than $\lfloor x$.
   $\therefore \lfloor x < C_x \le \lfloor x+1$.

> **[Note]** By item 5) $C_5$ is negative ($C_5 = -720$), so as written this fails. In absolute value it holds for x = 3, 5 and 7 ($C_3 = 12$, $|C_5| = 720 = \lfloor 6$, $C_7 = 30240$).

Common Factor :- If $N_x = a_0 n^{x+1} + a_1 n^x + \dots a_x n$
   Then, HCF $(a_0, a_1, a_2, \dots a_x)$ is known
   as the common factor of $N_x$. It is denoted
   as $F_x$. $F_x$ is always a factor of $\lfloor x+1$.
   Another form of $S_n$
   $S_n = \frac{(x+1)^{n+1} - ({}^{n+1}C_2 S_{n-1} + {}^{n+1}C_3 S_{n-2} + \dots + S_0 + 1)}{n+1}$ ...(i)
   Now,
   We earlier knew,
   $S_n = \frac{x^{n+1} + {}^{n+1}C_2 S_{n-1} - {}^{n+1}C_3 S_{n-2} + \dots - (-1)^n S_0}{n+1}$ ...(ii)
   Adding (i) and (ii), we get,
   $S_n = \frac{x^{n+1} + (x+1)^{n+1} - 2({}^{n+1}C_3 S_{n-2} + {}^{n+1}C_5 S_{n-4} + \dots) - 1}{2(n+1)}$

10) To prove that $a_3 = a_5 = \dots = a_{2k+1} = 0$
   We know $n(n+1) = F(N_x) \Rightarrow n+1 = F(N_x)$
   If $N_x = f(n)$
   $\therefore$ By factor theorem $f(-1) = 0$
   $\Rightarrow a_0(-1)^{x+1} + a_1(-1)^x + \dots + a_x(-1) = 0$

$\Rightarrow a_0 - a_1 + a_2 - a_3 + ... + (-1)^x a_x = 0$ ...(i)
Again,
   $a_0 + a_1 + a_2 + a_3 + ... + a_x = \lfloor x+1$ ...(ii)

Subtracting (i) from (ii), we get
   $2(a_1 + a_3 + ...) = \lfloor x+1$
   $\Rightarrow a_1 + a_3 + a_5 + ... = \frac{\lfloor x+1}{2}$
Now, $a_1 = \frac{\lfloor x+1}{2} \therefore a_3 + a_5 + ... = 0$

For x=3, $a_3=0$
For x=5, $a_3+a_5=0 \Rightarrow a_5=0$ ($\because a_3=0$)
Similarly, all odd positioned coefficients are
0. (except $a_1$)
We have,
$(x+1)^{n+1} - x^{n+1} = {}^{n+1}C_1 x^n + {}^{n+1}C_2 x^{n-1} + ... + x^0$
$x^{n+1} - (x-1)^{n+1} = {}^{n+1}C_1 (x-1)^n + {}^{n+1}C_2 (x-1)^{n-1} + ... + (x-1)^0$
...
$2^{n+1} - 1 = {}^{n+1}C_1 1^n + {}^{n+1}C_2 1^{n-1} + ... + 1^0$
Adding,
$(x+1)^{n+1} - 1 = {}^{n+1}C_1 S_n + {}^{n+1}C_2 S_{n-1} + ... + S_0$
or $S_n = \frac{(x+1)^{n+1} - 1 - ({}^{n+1}C_2 S_{n-1} + {}^{n+1}C_3 \dots + S_0)}{n+1}$

**Fibonacci series**

**Definition:**
If a and b are two integers,
then $a, b, a+b, a+2b, 2a+3b, \dots$ etc. are
known as fibonacci series and each no of this
series is called Fibonacci no. It is denoted as $F_n$.

**General Fibonacci series:** The series with 0 and 1 as the starting nos. is called the general fibonacci series. It is $0, 1, 1, 2, 3, 5, 8, 13, 21 \dots$

**Golden Ratio:** The ratio between $F_{n+1}$ and $F_n$ tends to a definite real no. as n increases. This definite real no. is called the golden ratio.
It is equal to $\frac{1+\sqrt{5}}{2}$.

**Factors of $F_n$**
If for 0, n=1, then $F_{mk}$ has a definite prime factor. for eg. if k=3, $F_{mk+1}$ is a multiple of 2, i.e. it is an even no. m being any whole no.
Again, if k=4, $F_{mk}$ is a multiple of 3, m being any whole no.
If for a specific k, $P=F(F_{mk+1})$, then $F_{mk+1}$ follows a general pattern. It is equal to
$\frac{F_{mk}}{P} = \frac{F_{k(m-1)}}{P} \times c \pm \frac{F_{k(m-2)}}{P}$

> **[Note]** On the page every index in this formula, in the line "Or, …" after it and in the first and third $F$ of the paragraph above was first written with "+1" ($F_{mk+1}$, $F_{k(m-1)+1}$, $F_{k(m-2)+1}$), and the "+1" was then blotted out in darker ink. The same was done to the line "Or, …" before "For, certain k", where the right-hand side was changed from $F_k + F_{k+2}$ to $F_{k-1} + F_{k+1}$, and to the left-hand side of the Ultimate formula. With the "+1" the formulas are in this page's numbering, $F_1 = 0$ (so the example $F_{10} = 34$, $F_7 = 8$, $F_4 = 2$, and $c = F_k + F_{k+2}$); without it they are in the numbering $F_0 = 0$, where $c = F_{k-1} + F_{k+1}$. Each version is true in its own numbering. Where the "+1" was left, the first numbering stands.

Or, $F_{mk} = c \times F_{k(m-1)} \pm F_{k(m-2)}$,
where c is another constant which depends on k.
e.g. if k=3, then c=4. Let m be 3
$\therefore F_{10} = 4 \times F_7 + F_4$
$F_{10}=34, F_7=8, F_4=2$
It is true, that
$34 = 4 \times 8 + 2$

In the above formula, $\pm$ denotes that for a specific k, either + or - is valid for the formula. It can also be seen that
k depends on P and c depends on k.
$\therefore$ k and c both depends on P.
Not exactly,
k doesn't depends on P.
$c = F_k + F_{k+2} = \frac{F_{2k+1}}{F_{k+1}} = \frac{F_{3k+1} \pm F_{k+1}}{F_{2k+1}}$

Here $\pm$ depends on this fact, whether
$F_k (F_k + F_{k+2}) = (F_{2k}+1)$ or $(F_{2k}-1)$
Derivation of $C = F_k + F_{k+2}$
We know,
$0 \times F_k + 1 \times F_{k+1} = F_{k+1}$
$\Rightarrow F_1 F_k + F_2 F_{k+1} = F_{k+1}$
$\Rightarrow F_2 F_k + F_3 F_{k+1} = F_{k+2}$
[jotted in the top margin of the next page: $k-1 \;\; k \;\; k+1 \;\; k+2$]
...
$F_k F_{k+1} + F_{k+2} F_{k+1} = F_{2k+1}$
$\Rightarrow F_{k+1} (F_k + F_{k+2}) = F_{2k+1}$
But, $F_{k+1} C = F_{2k+1}$
$\therefore C = F_k + F_{k+2} = F_{k-1} + F_{k+1}$
This way again, it follows that
$F_{2k} = (F_k)^2 + (F_{k+1})^2$ (Thus every $F_n$, when n is even is a ${}_2T^2$ no.)
and,
$F_{k-1} F_{k+2} - F_k F_{k+1} = (-1)^{k+1}$
This are the very important results in the fibonacci series.
Thus, for, every four consecutive fibonacci nos. the product of the extremes differ by 1 from the product of the means.
Thus, $F_{1+km} = (F_k + F_{k+2}) F_{1+k(m-1)} - (-1)^k F_{1+k(m-2)}$
Or, $\frac{F_{km} + (-1)^k F_{k(m-2)}}{F_{k(m-1)}} = F_{k-1} + F_{k+1}$
For, certain k, $F_k + F_{k+2}$ is a constant
$\therefore$ For, any value of m, $\frac{F_{1+km} + (-1)^k F_{1+k(m-2)}}{F_{1+k(m-1)}}$
is a constant when k is constant.

**Ultimate formula**
$F_{km} = F_k ( c^{m-1} - (-1)^k {}^{m-2}C_1 c^{m-3} + {}^{m-3}C_2 c^{m-5} - \dots + x )$
where $c = F_k + F_{k+2} = 2 F_k + F_{k+1}$
and $x = -(-1)^{\frac{m + k(1+(-1)^{m/2})}{2}} \frac{mc}{2}$, if $(-1)^m = 1$
and $x = -(-1)^{\frac{m-1 + k(1-(-1)^{\frac{m+1}{2}})}{2}}$, if $(-1)^m = -1$

> **[Note]** $F_{km}$ and $F_k$ were first written $F_{1+km}$ and $F_{1+k}$ and the "1+" blotted out (see the note above); $c = F_k + F_{k+2} = 2F_k + F_{k+1}$ and the substitution below ($c = F_1 + F_3 = 1$, m+1 for n) belong to the first numbering, $F_1 = 0$. The rule for x when m is even is right. The rule for m odd, as read, gives the wrong sign when k is even (k = 2, m = 3: $F_7 = 8 = F_3 (3^2 - 1)$, so x = −1; the rule gives +1). With $m+1$ in place of $m-1$ and $1+(-1)^{\frac{m+1}{2}}$ in the bracket it is right. The signs in this exponent are written over on the page and are hard to read.

Substituting k for 1, $c = F_1 + F_3 = 1$ and m+1 for n
we have
$\therefore F_n = 1 + {}^{n-3}C_1 + {}^{n-4}C_2 + \dots + x$
where $x = 1 + \frac{n-3}{4} (1 - (-1)^n)$

**Universal Fibonacci series**
If a and b are the starting nos, where a and b are any integers, then $a, b, a+b, \dots$ is the fibonacci series.
Here each fibonacci no. is denoted as ${}^a_b F_n$.
${}^a_b F_n = a F_{n-1} + b F_n$ where $F_n$ is the $n^{th}$ fibonacci no. of general fibonacci series.
Thus if a and b are two consecutive general fibonacci nos say $F_m$ and $F_{m+1}$, then
${}^{F_m}_{F_{m+1}} F_n = F_m F_{n-1} + F_{m+1} F_n = F_{m+n-1}$

**Prime no. and Fibonacci series**
1) In the general fibonacci series, if $F_n$ is a prime no. then $n-1$ is also a prime no. ($n>5$)
Proof: Assume $n-1$ is not a prime no. It is equal to ak, when a and k are natural nos. greater than 1.
$\therefore n = 1 + ak$.
But we know $F_{1+ak}$ is a multiple of $F_{1+k}$.
$\therefore$ when $F_{1+k} > 1$ or $k > 2$, $F_n$ is not a prime no.
$\therefore$ $F_n$ to being a prime no, $n-1$ must be a prime no. (exception, $F_5$).
                                        Hence, proved.

[A heading is scribbled out here and cannot be read.]

**Leading prime factor**
~~Let P is a prime no.~~ [struck out on the page]
If $P = F(F_{1+n})$, but $P \neq F(F_{1+a})$, where $a=F(n)$
then P is called the leading prime factor of $F_{n+1}$. A fibonacci no. may or may not have a leading prime factor. It is denoted as $P_{1+n}$.

**An important hypothesis** - If $P_{n+1}$ is the leading prime factor of $F_{n+1}$, then

$n = F(P_{n+1} \pm 1)$, or $n = F(P_{n+1})^*$. (*Exceptions)
~~If $F_1, F_2, \dots F_n$ are the factors of n, then $P_{n+1} = F(LCM(F_1, F_2, \dots, F_n))$~~ [struck out on the page]
If $m_1, m_2, \dots, m_r$ are the factors of n,
then $P_{1+n} = F(\frac{F_{1+n}}{LCM(F_{1+m_1}, F_{1+m_2}, \dots F_{1+m_r})})$.

**Corollary :-**
If P is a prime no., $P = F(F_{1+P} \pm 1)$
Proof - ~~We know, when $F_{1+P}$ is a prime no. P is a prime no.~~ [struck out on the page] We know, When P is a prime no. $F_{1+P}$ may or may not be a prime no. But as P is prime, all the prime factors of $F_{1+P}$ is its leading PF.
$\therefore$ According to the above hypothesis,
$P = (P_{1+P} \pm 1)$. In any case, $F_{1+P}$ being the product of all the leading PFs,
$P = F(F_{1+P} \pm 1)$, Hence proved.
But, its converse isn't true.

We have previously read,
$Lt_{n \to \infty} \frac{F_n}{F_{n-1}} = \frac{\sqrt{5}+1}{2}$
Proof:-
$\frac{F_n}{F_{n-1}} = 1 + \frac{F_{n-2}}{F_{n-1}}$
When $n \to \infty$
$\frac{F_{n-2}}{F_{n-1}} \Rightarrow \frac{F_{n-1}}{F_n}$
$\therefore \frac{F_n}{F_{n-1}} = 1 + \frac{F_{n-1}}{F_n}$
Taking $\frac{F_n}{F_{n-1}} = x$, the above equation becomes
$x = 1 + \frac{1}{x}$ or $x^2 - x - 1 = 0$
or $x = \frac{1 \pm \sqrt{5}}{2}$
But $\frac{F_n}{F_{n-1}}$ is positive. $\therefore Lt_{n \to \infty} \frac{F_n}{F_{n-1}} = \frac{1+\sqrt{5}}{2}$

We know,
$F_1 F_m + F_2 F_{m+1} = F_{m+1}$
$F_2 F_m + F_3 F_{m+1} = F_{m+2}$
and in the process,
$F_n F_m + F_{n+1} F_{m+1} = F_{m+n}$. This is an important formula.
It immediately follows, that
$\frac{F_{m+n}}{F_n} = F_m + F_{m+1} \frac{F_{n+1}}{F_n}$

Now, $Lt_{n \to \infty} \frac{F_{n+1}}{F_n} = \frac{1+\sqrt{5}}{2} = 1.61803$
$\therefore Lt_{n \to \infty} \frac{F_{m+n}}{F_n} = F_{m+1} (\frac{1+\sqrt{5}}{2}) + F_m$
Thus, if $F_a$ and $F_b$ are two fibonacci nos. where $a-b=c$ is a constant then,
$Lt_{b \to \infty} \frac{F_a}{F_b} = F_{c+1} (\frac{1+\sqrt{5}}{2}) + F_c$
or, $\frac{F_a}{F_b} \approx F_{c+1} (\frac{1+\sqrt{5}}{2}) + F_c$, when $a, b \to \infty$
This is the approximate ratio of 2 fibonacci nos.

We know,
$\frac{F_{1+km} + (-1)^k F_{1+k(m-2)}}{F_{1+k(m-1)}} = F_k + F_{k+2}$
It follows, that
$\frac{F_{1+km}}{F_{1+k(m-1)}} = (F_k + F_{k+2}) - (-1)^k \frac{F_{1+k(m-2)}}{F_{1+k(m-1)}}$
But,
$\frac{F_{1+k(m-2)}}{F_{1+k(m-1)}} \approx \frac{1}{F_{1+k}}$
$\therefore Lt_{m \to \infty} \frac{F_{1+km}}{F_{1+k(m-1)}} = F_{k+1} (\frac{1+\sqrt{5}}{2}) + F_k \approx F_k + F_{k+2} - \frac{(-1)^k}{F_{k+1}}$

It also follows that,
$Lt_{m \to \infty} \frac{F_{1+k(m-2)}}{F_{1+k(m-1)}} = Lt_{m \to \infty} \frac{F_{1+k(m-1)}}{F_{1+km}}$
$= -(-1)^k (F_{k+1} (\frac{\sqrt{5}-1}{2}) - F_k)$
An important ratio:-
$\frac{F_{1+mk}}{F_{1+k}} = c^{m-1} - (-1)^k \, {}^{m-2}C_1 c^{m-2} + {}^{m-3}C_2 c^{m-3} - (-1)^k \, {}^{m-4}C_3 c^{m-4} + \dots$
where, $c = F_k + F_{k+2}$
$= 2F_k + F_{k+1}$

> **[Note]** The powers of c as written in "An important ratio" ($c^{m-2}$, $c^{m-3}$, $c^{m-4}$) follow the upper indices of the binomial coefficients. In the Ultimate formula above they are $c^{m-3}$, $c^{m-5}$ and so on, which is right: for k = 2, m = 4, $\frac{F_9}{F_3} = 21 = 3^3 - 2 \cdot 3$, while this line gives $27 - 18 = 9$.

**Another important result -**
We know, $P = F((F_P)^2 - 1)$ (Here it is assumed that $F_1=1$)
But, $F_P = 1 + {}^{P-2}C_1 + {}^{P-3}C_2 + \dots + 1$ (Last element = 1, if P is odd which it is, $P \neq 2$)
$\therefore P = F(1 + {}^{P-2}C_1 + {}^{P-3}C_2 + \dots + 1 \pm 1)$ ($\because P = F(F_P \pm 1)$)
But, $1 + {}^{P-2}C_1 + 1 = 1 + (P-2) + 1 = P = F(P)$
$\therefore P = F( {}^{P-3}C_2 + {}^{P-4}C_3 + \dots \pm 1 )$
$= F( \frac{(P-3)(P-4)}{\lfloor 2} + \frac{(P-4)(P-5)(P-6)}{\lfloor 3} + \dots \frac{(P - \frac{P-1}{2})(\dots)(P-3)}{\lfloor \frac{P-3}{2}} \pm 1 )$

$= F( (\frac{12}{\lfloor 2} - \frac{120}{\lfloor 3} + \dots \frac{\lfloor P-3}{\lfloor \frac{P-3}{2}}) \pm 1 )$ (Multiplying only the numericals as P = F(P))
$= F[ ({}^4C_2 - {}^6C_3 + {}^8C_4 - \dots \frac{\lfloor P-3}{\lfloor \frac{P-3}{2}}) \pm 1 ]$
Let $S = {}^4C_2 - {}^6C_3 + \dots + {}^{P-3}C_{\frac{P-3}{2}} (-1)^{\frac{P-3}{2}}$
$\therefore P = F(S \pm 1)$
$= F(S^2 - 1)$, only if $P \in$ Prime $(P > 5)^*$
Note:
Not only $P = F(F_P \pm 1)$, but also $2P = F(F_{2P} \pm 1)$, because it has factors 1, 2, P, 2P, where $F_2 = 1$ and
$2 = F(\frac{F_P \pm 1}{P})$ (when $P > 5$)
$\Rightarrow 2P = F(F_P \pm 1)$
$\therefore$ (Factors of $(F_{2P}) \pm 1$) are multiples of 2P.
Hence, the result.
No, other no. n is a factor of $(F_n)^2 - 1$.

> **[Note]** False as written: 8 is neither a prime nor twice a prime, and $F_8 = 21$, $21^2 - 1 = 440 = 8 \cdot 55$; 88 is another such number. The two statements before it are true for $P > 5$.

$^*$ for $P = 5$, $S = 0$ $\therefore F_5 = 1 + {}^{5-2}C_1 + 1$
$= 1 + 3 + 1$
$= 5$
$= F(5)$.

**Convergent Series**
If $\overset{\infty}{S}$ is an infinity series, and $\overset{\infty}{\Sigma}$ be the sum of its elements, then if $\overset{\infty}{\Sigma}$ is finite, $\overset{\infty}{S}$ is convergent.
**Generalised condition for $\overset{\infty}{\Sigma}$ to be finite :-**
1) If $\overset{\infty}{\Sigma}$ $= a_1 + a_2 + a_3 + \dots$, and there is a no. 'n' present, however large (but not $\infty$), such that
$1 > \frac{a_n}{a_1} \ge \frac{a_{n+1}}{a_2} \ge \frac{a_{n+2}}{a_3} \ge \dots$
then $\overset{\infty}{\Sigma}$ is finite.

Proof :-
Let $\overset{\infty}{\Sigma}$ $= a + ar_1 + ar_1 r_2 + \dots + ar_1 r_2 \dots r_n + ar_1 \dots r_n r_{n+1} + \dots$
such that $\frac{a r_1}{a} \ge \frac{a r_1 \dots r_n r_{n+1}}{a r_1 \dots r_n}$,
$\frac{a r_1 r_2}{a r_1} \ge \frac{a r_1 \dots r_{n+1} r_{n+2}}{a r_1 \dots r_{n+1}}$, and so on.
$\therefore r_1 \ge r_{n+1}, r_2 \ge r_{n+2}$, etc.
$\therefore$ $\overset{\infty}{\Sigma}$ $\le a + a r_1 + \dots a r_1 \dots r_n + a r_1 \dots r_n r_1 + a r_1 \dots r_n r_1 r_2 + \dots$
$\Rightarrow$ $\overset{\infty}{\Sigma}$ $\le \frac{a (1 + r_1 + r_2 r_1 + \dots + r_1 r_2 r_3 \dots r_{n-1})}{(1 - r_1 r_2 \dots r_n)}$
and $a <$ $\overset{\infty}{\Sigma}$. $\therefore$ $\overset{\infty}{\Sigma}$ is finite.
$\frac{a_2}{a_1} \ge \frac{a_{n+1}}{a_n} \Rightarrow \frac{a_n}{a_1} \ge \frac{a_{n+1}}{a_2}$
and so on.
Hence, proved.

~~**Conversely,**
If $\overset{\infty}{\Sigma}$ $= a_1 + a_2 + a_3 + \dots$, and $\overset{\infty}{\Sigma}$ is finite, there must be a number 'n' for which,
$1 > \frac{a_n}{a_1} \ge \frac{a_{n+1}}{a_2} \ge \frac{a_{n+2}}{a_3} \ge \dots$~~ [struck out on the page]

**The exact condition :-**
If $\overset{\infty}{\Sigma}$ $= a_1 + a_2 + a_3 + \dots$
such that $\frac{a_q}{a_{q-1}} = f(q)$
then $\overset{\infty}{\Sigma}$ is finite, if and only if
$Lt_{q \to \infty} \frac{a_1(q-1)f(q) - a_2}{q-2} < a_1$

**More exact condition (final)**
If $\overset{\infty}{\Sigma}$ $= a_1 + a_2 + a_3 + \dots$
such $\frac{a_q}{a_{q-1}} = f(q)$
then $\overset{\infty}{\Sigma}$ is finite, if and only if
$Lt_{q \to \infty} f(q) < 1$

> **[Note]** "Only if" fails here and in the condition before it: $1 + \frac{1}{4} + \frac{1}{9} + \dots$ is finite and its ratio tends to 1. The notebook's own last lines of this proof say the test fails at 1. (The converse stated just above was struck out on the page.)

**Proof:** Let $\overset{\infty}{\Sigma}$ $= a_1 + a_2 + a_3 + \dots = a_1 (1 + \frac{a_2}{a_1} + \frac{a_3}{a_1} + \dots$
Now,
$1 + \frac{a_2}{a_1} + \frac{a_2(a_2+k)}{2a_1^2} + \frac{a_2(a_2+k)(a_2+2k)}{6a_1^3} + \dots$
$= 1 + \frac{a_2}{k} (\frac{k}{a_1}) + \frac{\frac{a_2}{k} (\frac{a_2}{k}+1)}{2} (\frac{k}{a_1})^2 + \frac{\frac{a_2}{k} (\frac{a_2}{k}+1) (\frac{a_2}{k}+2)}{\lfloor 3} (\frac{k}{a_1})^3 + \dots$
$= (1 - \frac{k}{a_1})^{-\frac{a_2}{k}} = (\frac{a_1}{a_1-k})^{\frac{a_2}{k}}$, when $k < a_1$
$\therefore$ If $\frac{\overset{\infty}{\Sigma}}{a_1} \le (\frac{a_1}{a_1-k})^{\frac{a_2}{k}}$, it is finite.
In other words, If $\frac{\overset{\infty}{\Sigma}}{a_1} \le Lt_{k \to a_1} (\frac{a_1}{a_1-k})^{\frac{a_2}{k}}$, it is finite.

> **[Note]** As $k \to a_1$ the bracket grows without bound, so this sentence gives no condition.

Now, in the expansion,
$1 + \frac{a_2}{a_1} + \frac{a_2(a_2+k)}{2a_1^2} + \dots$
$= \frac{1}{a_1} (a_1 + a_2 + \frac{a_2(a_2+k)}{2a_1} + \frac{a_2(a_2+k)(a_2+2k)}{6a_1^2} + \dots)$
$\therefore$ if $\overset{\infty}{\Sigma}$ $\le a_1 + a_2 + \frac{a_2(a_2+k)}{2a_1} + \dots$
$\Rightarrow \frac{a_3}{a_2} \le \frac{a_2+k}{2a_1}$, $\frac{a_4}{a_3} \le \frac{a_2+2k}{3a_1}$, and so on.
$\therefore \frac{a_2 + k(q-1)}{a_1 (q)} \ge \frac{a_{q+1}}{a_q}$, when $q \to \infty$ ...(i)
$k \ge Lt_{q \to \infty} \frac{a_1 q (\frac{a_{q+1}}{a_q}) - a_2}{q-1}$
But $k < a_1$. $\therefore$ if $Lt_{q \to \infty} \frac{a_1 q (\frac{a_{q+1}}{a_q}) - a_2}{q-1} < a_1$
on further simplifications, we get $Lt_{q \to \infty} \frac{a_{q+1}}{a_q} < 1$.

If $Lt_{q \to \infty} \frac{a_{q+1}}{a_q} > 1$, it is non-convergent or divergent.
But, when $Lt_{q \to \infty} \frac{a_{q+1}}{a_q} = 1$, it follows to (i)
$Lt_{q \to \infty} \frac{a_2 + k(q-1)}{a_1 q} = 1$
$\Rightarrow Lt_{\frac{1}{q} \to 0} \frac{a_2 + k(\frac{1}{q} - 1)}{a_1 (\frac{1}{q})} = a_1$
$\Rightarrow k = a_1$, which is absurd.
$\therefore$ the test fails.

To prove P(n): $\frac{\sum_1^n a_m}{n} \ge (\Pi a_m)^{\frac{1}{n}}$ i.e. AM > GM is true,
Let P(m) be true i.e. $\frac{\sum_1^m a_r}{m} \ge (\Pi a_r)^{\frac{1}{m}}$
to prove P(m+1) be true, i.e. $\frac{\sum_1 a_r}{m+1} \ge (\Pi a_r)^{\frac{1}{m+1}}$
if $\frac{\sum a_r}{m} = k_1$ and $(\Pi a_r)^{\frac{1}{m}} = k_2$ then to prove
$\frac{mk_1 + a}{m+1} \ge (k_2^m a)^{\frac{1}{m+1}}$
                              where $a = a_{m+1}$
Now let $c = k_2^m a$ and $y = \frac{mk_2 + a}{m+1}$
and let c is constant when y varies.
$\therefore \frac{dy}{dk_2} = \frac{1}{m+1} (m - \frac{mc}{k_2^{m+1}})$ or if $\frac{dy}{dk_2} = 0$, $k_2^{m+1} = c$
Now, $\frac{d^2y}{dk_2^2} = \frac{m(m+1)c}{(m+1) k_2^{m+2}} > 0$. $\therefore$ y is minimum when $k_2 = c^{\frac{1}{m+1}}$
Now, $a = \frac{c}{k_2^m} = k_2$
$\therefore$ Min value of $y = k_2 = c^{\frac{1}{m+1}} = (k_2^m a)^{\frac{1}{m+1}}$
$\therefore (k_2^m a)^{\frac{1}{m+1}} \le \frac{mk_2 + a}{m+1} \le \frac{mk_1 + a}{m+1}$ ($\because k_1 \ge k_2$)
                                        Hence proved.

**A very important theorem :-**
$\rightarrow$ If $4k+1 = {}_2T^2 = m^2+n^2$,
then for every integer p, where $|p| \le 2k$,
there's a distinct integer q, where $|q| \le 2k$.

> **[Note]** q is fixed only up to sign: for 4k+1 = 5, p = 1, both q = 2 and q = −2 serve. In the proof, "p = mx+ny, q = my−nx" does not follow from the line before it (the product is also $(mx-ny)^2 + (my+nx)^2$); that is where the sign is lost.

such that $4k+1 = F(p^2+q^2)$

Proof :- According to the property of totalnos. [this word is not clear on the page]
we know $\frac{{}_2T^2}{{}_2T^2}$ is also a ${}_2T^2$.
$\therefore (4k+1)$ being a factor of $(p^2+q^2)$,
$\frac{p^2+q^2}{4k+1}$ must be of the form $x^2+y^2, (x,y) \in Z$.
$\therefore p^2+q^2 = (4k+1)(x^2+y^2)$
$= (m^2+n^2)(x^2+y^2)$
$= (mx+ny)^2 + (my-nx)^2$
$\therefore p = mx+ny$, $q = my-nx$

By solving for x and y, we get
$x = k_1 p + nt$,
$y = k_2 p - mt$
where $mk_1 + nk_2 = 1$, and t is
any integer.

Now $-2k \le q \le 2k$
$q = my-nx$
$= m(k_2 p - mt) - n(k_1 p + nt)$
$= p(mk_2 - nk_1) - t(m^2+n^2)$
$= pl - t(4k+1)$, where $4k+1 = F(1+l^2)$
$\therefore -2k \le pl - t(4k+1) \le 2k$.
$\Rightarrow \frac{pl-2k}{4k+1} \le t \le \frac{pl+2k}{4k+1}$
As, $\frac{pl+2k}{4k+1} - \frac{pl-2k}{4k+1} = \frac{4k}{4k+1} < 1$
$\therefore$ there will be only t satisfying the
condition. Hence q is distinct.
proved.

**This theorem also follows that**
$4k+1 = F(1 + \frac{1}{2^2} + \frac{1}{3^2} + \dots + \frac{1}{(2k)^2}) (2k!)^2$
As there in the R.H.S series, there always
exists a pair, say $\frac{1}{p^2}$ and $\frac{1}{q^2}$ which add
up to a multiple of $(4k+1)$ according to the
above theorem.

[On the right-hand page, above the printed heading.]

By formula,
$q = pl - {}^{pl+2k}Q_{4k+1} \cdot (4k+1)$

**Alternative Proofs of q to be distinct.**
1) Let us assume, if possible for $p_1 \neq p_2$,
$4k+1 = F(p_1^2+q^2)$
$= F(p_2^2+q^2)$, and $p_2 > p_1$
$\therefore$ According to the formula,
$p_1 l - t_1(4k+1) = p_2 l - t_2(4k+1)$
where $t_1$ corresponds to $p_1$ and $t_2$ corr. to $p_2$.
$\Rightarrow l(p_2-p_1) = (4k+1)(t_2-t_1)$
$\Rightarrow \frac{p_2-p_1}{t_2-t_1} = \frac{4k+1}{l}$
Now, let's write $p_2-p_1 = \Delta p$ and $t_2-t_1 = \Delta t$.
$\therefore \Delta t = {}^{\Delta p l}Q_{4k+1} < \frac{l \Delta p}{4k+1}$, since,
both l and $\Delta p$ are less than $4k+1$, $4k+1 \neq F(l \Delta p)$
$\therefore \frac{\Delta p}{\Delta t} > \frac{\Delta p}{\frac{l \Delta p}{4k+1}}$
$\Rightarrow \frac{\Delta p}{\Delta t} > \frac{4k+1}{l}$, which is contrary to our
assumption.
Hence, q is distinct and
unique for a certain p.

2) If $4k+1 = F(p_1^2 + q^2)$
$= F(p_2^2 + q^2)$
$\Rightarrow 4k+1 = F(p_1^2 - p_2^2)$
$= F((p_1+p_2)(p_1-p_2))$
Now, $(p_1, p_2) < 4k+1$
$\therefore 4k+1 \neq F(p_1-p_2)$
$\Rightarrow 4k+1 = F(p_1+p_2)$
$\therefore p_1+p_2 \ge 4k+1$.
As such atleast one of them must be
greater than 2k, which is contrary to the
condition. Hence, q is unique.

If $P = F(a^2+b^2+c^2)$ and $P = F(\frac{a^6-b^6}{a^2-b^2})$
$\Rightarrow P = F(a^2b^2+a^2c^2+b^2c^2)$
$P = F(\frac{a^6-b^6}{a^2-b^2}) \Rightarrow P = F(a^4+b^4+a^2b^2)$
Similarly $P = F(\frac{a^6-c^6}{a^2-c^2}) = (a^4+c^4+a^2c^2)$
$= F(\frac{b^6-c^6}{b^2-c^2}) = (b^4+c^4+b^2c^2)$
$= F(2(a^4+b^4+c^4) + a^2b^2+b^2c^2+a^2c^2)$ ... (i)
Now, $P = F(a^2+b^2+c^2)$
$= F(a^2b^2+b^4+b^2c^2)$
$= F(a^2c^2+b^2c^2+c^4)$
$= F(a^4+a^2b^2+a^2c^2)$
$= F(a^4+b^4+c^4 + 2(a^2b^2+b^2c^2+a^2c^2))$ ... (ii)
Multiplying (ii) by 2 and subtracting (i)
from that we get
$P = F(3(a^2b^2+b^2c^2+a^2c^2))$
$= F(a^2b^2+b^2c^2+a^2c^2)$, if $P>3$

* If $4k+1 = m^2+n^2$, $(m \to n \in P)$, then
$4k+1 = F(1+l^2)$,
where $l = mt + \frac{n(tn-1)}{m}$,
where $t = n^{C_m-1} R_m$

Proof: Let $r(4k+1) = 1+l^2$
$\Rightarrow m^2 r(4k+1) = m^2 + (ml)^2$
$\Rightarrow 4k+1 = F(m^2+(ml)^2 + n^2-n^2)$
$= F((ml+n)(ml-n))$
Let $ml+n = t(4k+1)$
$= t(m^2+n^2)$
$\Rightarrow l = \frac{t(m^2+n^2)-n}{m} = tm + \frac{n(tn-1)}{m}$
$\therefore t = n^{C_m-1} R_m$. Q.E.D.
or $t = n^{{}^nN_m-1} R_m$.
Again, if ${}^nN_m$ is even, $ml-n = t(4k+1)$
$\Rightarrow l = tm + \frac{n(tn+1)}{m}$
$\Rightarrow t = n^{({}^nN_m/2)-1} R_m$

> **[Note]** This needs $n^{{}^nN_m/2}$ to leave the remainder $m-1$ on division by m, which holds when m is prime and can fail otherwise: m = 8, n = 3 ($73 = 8^2 + 3^2$) gives ${}^nN_m = 2$, t = 1 and $\frac{n(tn+1)}{m} = \frac{12}{8}$.

Note:- If $4k+1 = F(1+l^2)$ then
$(4k+1) = F(1+(4k+1-l)^2)$

$\therefore l = \frac{Pt-n}{m}$, where $P = m^2+n^2$, $t = n^{C_m-1} R_m$
   $\therefore Pr = 1+l^2$
   $= 1 + (\frac{Pt-n}{m})^2 = 1 + \frac{P^2 t^2 + n^2 - 2Ptn}{m^2}$
   $= \frac{m^2 + n^2 + P^2 t^2 - 2Ptn}{m^2} = \frac{P(1+Pt^2-2tn)}{m^2}$
   $\Rightarrow r = \frac{Pt^2+1-2tn}{m^2} = \frac{t^2(m^2+n^2)-2tn+1}{m^2}$
   $= t^2 + (\frac{tn-1}{m})^2$

If $\frac{Pt-n}{m} > \frac{P-1}{2}$, $l = P - \frac{Pt-n}{m} = \frac{P(m-t)-n}{m}$
   $\therefore r = \frac{1+l^2}{P} = (m-t)^2 + (\frac{n(m-t)-1}{m})^2$

> **[Note]** A sign: $P - \frac{Pt-n}{m} = \frac{P(m-t)+n}{m}$, and then $r = (m-t)^2 + (\frac{n(m-t)+1}{m})^2$. For P = 13, m = 2, n = 3, t = 1: $l = 13 - 5 = 8$ and $\frac{1+64}{13} = 5 = 1^2 + 2^2$.

l being know, and a, where $|a| \le \frac{P-1}{2}$ given
$|b| \le \frac{P-1}{2}$ can be easily found out
   where $P = F(a^2+b^2)$, in this way :-
   Let $P = F(1+l^2) \Rightarrow P = F(a^2+(al)^2) = F((al)^2-b^2)$
   $\Rightarrow P = F((al+b)(al-b))$
   $\therefore$ Let $al+b = Pk \Rightarrow b = Pk-al$
   Now $0 \le b \le \frac{P-1}{2} \Rightarrow 0 \le Pk-al \le \frac{P-1}{2}$
   $\Rightarrow \frac{al}{P} \le k \le \frac{al}{P} + \frac{P-1}{2P}$
   Now, $\frac{P-1}{2P} < 1 \therefore k = [\frac{al}{P}] + 1$
   $\therefore b = Pk-al$, where $k = [\frac{al}{P}] + 1$ and $P = F(1+l^2)$
In other words,
   $b = {}^{al}R_P$ or $P - {}^{al}R_P$, whichever is lesser

Fermat's Last Theorem:
It says that there can't be three
such natural nos. a, b and c such that
m being another natural no. > 2
   $a^m + b^m = c^m$ or $a^m - b^m = c^m$
My proceedings towards proof :-
Let $a^m - b^m = c^m$ is possible, where m
is a prime no. ($\because$ All other nos. are derived from prime nos.)
$\Rightarrow (a-b)(a^{m-1} + a^{m-2}b + \dots + ab^{m-2} + b^{m-1})$
   Now let
   $c = p_1^{e_1} \cdot p_2^{e_2} \cdot \dots p_n^{e_n}$
   $\Rightarrow c^m = (p_1^{e_1})^m \cdot (p_2^{e_2})^m \dots (p_n^{e_n})^m$
Now, let's assume,
   some of the above factors are both the
   factor of $(a-b)$ and $\frac{a^m-b^m}{a-b}$, i.e.
$(a-b) \to (a^{m-1} + a^{m-2}b + \dots b^{m-1}) \neq P_r$
   (i.e. they aren't coprime)
But if we divide $(a^{m-1} + \dots b^{m-1})$ by $(a-b)$ the
remainder is $m b^{m-1}$.
Then, for the above proposition to be
true, m must be a factor of $(a-b)$, since

if $b^{m-1}$ is not coprime $(a-b) \Rightarrow a \to b \neq P_r$ which
contradicts an assumption that a, b and c are
relatively prime.
   either $m = F(a-b)$ or
   $(a-b) \to \frac{a^m-b^m}{a-b} = P_r$
Now, since
   the remainder contains only one m, i.e. $m^1$
   and (m is a prime no. $\Rightarrow m = F(c)$)
   $m^{m-1} = F(a-b)$
$\Rightarrow m^m = F(m(a-b))$
Now since all other factors of $(a-b)$ are
rel. coprime to every factor of $(\frac{a^m-b^m}{m(a-b)})$, we
can assume $m(a-b) = p^m$ and $\frac{a^m-b^m}{m(a-b)} = q^m$
   Such that $pq = c$ and $p \to q = P_r$
Now, $m(a-b) = p^m \Rightarrow a-b = \frac{p^m}{m}$
$\therefore a^m - b^m = c^m$
$\Rightarrow a^m - b^m - (a-b) = c^m - \frac{p^m}{m}$
$\Rightarrow a(a^{m-1}-1) - b(b^{m-1}-1) = \frac{m c^m - p^m}{m}$
Now, since m is prime, the L.H.S is
divisible by m. $(m = F(a^{m-1}-1) = F(b^{m-1}-1))$

$\therefore m = F(\frac{m c^m - p^m}{m})$
$\Rightarrow m^2 = F(m c^m - p^m)$
$\Rightarrow m^2 = F(p^m (m q^m - 1))$ ($\because p^m q^m = c^m$)

Now, we know if $m = F(a+b) \Rightarrow m = F(c)$.
   Then $m = F(a+b-c)$
   Now we can easily prove that of the
   other 2 combinations $a^m = c^m - b^m$ and
   $b^m = c^m - a^m$, $(c-a)$ and $(c-b)$ both
   are not divisible by m, since if they do,
   for e.g. if $m = F(c-a)$, then
   $m = F(a+b-c + (c-a))$
   $= F(b)$
   Thus, of the expressions $a+b, b-c, a-c$
   only 1 can be divisible by m. The other
   two are non-divisible by m and hence
   are coprime to $\frac{c^m-b^m}{c-b}$ and $\frac{c^m-a^m}{c-a}$
respectively.
   Now let $c=c_1 c_2$, where $c_1 \to c_2 \in P$
   $a^m+b^m = c^m = c_1^m \cdot c_2^m$
   Now $a^m+b^m = (a+b)(a^{m-1} - a^{m-2}b + \dots + b^{m-1})$
   Now, dividing $a^{m-1} - a^{m-2}b + \dots + b^{m-1}$ by
   $a+b$, we get the remainder $m b^{m-1}$
   $\because a$ and b are coprime to each other
   $(a+b) \to m b^{m-1} \in P$, except when
   $m = F(a+b)$

Lets $m \neq F(a+b)$
$\therefore (a+b) \to \frac{a^m+b^m}{a+b} \in P$
$\therefore a+b = c_1^m, \frac{a^m+b^m}{a+b} = c_2^m$
To prove $GM \ge HM$ ie P(n): $(\Pi_1^n a_m)^{1/n} \ge \frac{n}{\sum_1^n (1/a_m)}$

Proof: Let $P(r)$ be true.
   $\therefore (\Pi_1^r a_m)^{1/r} \ge \frac{r}{\sum_1^r (1/a_m)}$
   let $L.H.S = k_1, R.H.S = k_2$   $\therefore k_1 \ge k_2$
   T.P $P(r+1)$ is true. $\therefore (k_1^r a)^{\frac{1}{r+1}} \ge \frac{r+1}{\frac{r}{k_2} + \frac{1}{a}}$
   where $a = a_{r+1}$
   let $C = \frac{r}{k_2} + \frac{1}{a}$ and $y = k_2^r a$ and let c is constant
   as y varies. $\therefore a = \frac{1}{c - \frac{r}{k_2}} \Rightarrow \frac{da}{dk_2} = \frac{-r a^2}{k_2^2}$
   $\frac{dy}{dk_2} = r (k_2^{r-1} a - k_2^{r-2} a^2) = 0$ for y to be extremes
   or $k_2 = a$
   $\frac{d^2y}{dk_2} > 0$ (can be obtained $\therefore y$ is minimum at $a = k_2$

> **[Note]** The second derivative is not worked out, and a positive second derivative at a stationary point gives only a local minimum. The conclusion is true.

   $\therefore C = \frac{r+1}{k_2}$ or $k_2 = \frac{r+1}{C} = \frac{r+1}{\frac{r}{k_2} + \frac{1}{a}}$
Also $y = k_2^{r+1} \therefore y^{\frac{1}{r+1}} \ge k_2 \ge \frac{r+1}{\frac{r}{k_2} + \frac{1}{a}}$
   (min value)
   Now $y^{\frac{1}{r+1}} = (k_2^r a)^{\frac{1}{r+1}} \le (k_1^r a)^{\frac{1}{r+1}}$ ($\because k_1 \ge k_2$)
   $\therefore \frac{r+1}{\frac{r}{k_2} + \frac{1}{a}} \le (k_1^r a)^{\frac{1}{r+1}}$ (for all values of $\frac{r}{k_2} + \frac{1}{a}$)
   Hence $P(r+1)$ is true.
   Since $P(1)$ is true, $P(n)$ is true for all $n \in N$

$\mu = \frac{v_1}{v_2} = \frac{\sin i}{\sin r}$
To prove that if speed of light
at two mediums are $v_1$ and $v_2$, then
refractive index = $\frac{v_1}{v_2} = \frac{\sin i}{\sin r}$, where i is the
incident ray and r is the refracted ray.
Proof -
We know, to travel a distance, light chooses
the distance with shortest time.
Let AFES and FEBR be the
two mediums, $AF = a$, $FR=b$,
are constants. $EF=c$
incident ray i, refracted ray
r.
$\therefore$ time taken (t) = $\frac{AO}{v_1} + \frac{BO}{v_2}$
   $= \frac{a}{v_1 \cos i} + \frac{b}{v_2 \cos r}$
Now, $OF = a \tan i, OE = b \tan r$
   $\therefore OF+OE = EF = c = a \tan i + b \tan r$
   $\Rightarrow r = \tan^{-1} (\frac{c - a \tan i}{b})$
Now for t to be shortest, $\frac{dt}{di} = 0$
   $\therefore \frac{d}{di} (\frac{a}{v_1 \cos i}) + \frac{d}{di} (\frac{b}{v_2 \cos r}) = 0$
   $\Rightarrow \frac{a}{v_1} (\sec i \tan i) = - [ \frac{b}{v_2} \frac{d (\sec r)}{di} ]$
   [Figure: a rectangle with S, E, B along the top and A, F, R along the bottom; O is on EF. The incident ray runs from A to O (the angle i is marked at A and at O) and the refracted ray from O to B (angle r). $AF = a$, $FR = b$; c is written beside the right-hand side.]

R.H.S.
   $- \frac{b}{v_2} \frac{d}{di} (\sec r)$
   $= - \frac{b}{v_2} [ \frac{d}{dr} (\sec r) \cdot \frac{d(r)}{d(\frac{c-a \tan i}{b})} \cdot \frac{d}{di} (\frac{c-a \tan i}{b}) ]$
   $= - \frac{b}{v_2} [ \sec r \tan r \cdot \frac{1}{1 + (\frac{c-a \tan i}{b})^2} \cdot \frac{-a}{b} (\sec^2 i) ]$
   ($\because \frac{d(\tan^{-1} x)}{dx} = \frac{1}{1+x^2}$)
   $= - \frac{b}{v_2} [ \sec r \frac{(c-a \tan i)}{b} \cdot \frac{b^2}{b^2 + (c-a \tan i)^2} \cdot \frac{-a}{b} \sec^2 i ]$
   $= \frac{ab (\sec r)(c-a \tan i) \sec^2 i}{v_2 (b^2 + (c-a \tan i)^2)}$
   $\therefore L.H.S = R.H.S$
   $\Rightarrow \frac{a}{v_1} (\sec i \tan i) = \frac{ab \sec r \sec^2 i (c-a \tan i)}{v_2 (b^2 + (c-a \tan i)^2)}$
   $\Rightarrow \frac{v_1}{v_2} = \frac{\sin i (b^2 + (c-a \tan i)^2)}{b \sec r (c-a \tan i)}$
   ~~$\Rightarrow \frac{v_1}{v_2} = \sin$~~ [struck out on the page]
   But, 1) $b^2 + (c-a \tan i)^2 = BE^2 + OE^2 = BO^2$
   2) $\sec r = \frac{BO}{BE} = \frac{BO}{b}$,
   3) $c - a \tan i = OE$
   $\therefore \frac{v_1}{v_2} = \frac{\sin i \cdot BO^2}{b \cdot \frac{BO}{b} \cdot OE} = \frac{\sin i \cdot BO}{OE}$
   $\Rightarrow \frac{v_1}{v_2} = \frac{\sin i}{\sin r}$ ($\because \frac{BO}{OE} = \frac{1}{\sin r}$)
   Hence, proved.

Similarly, if we start from $\mu = \frac{\sin i}{\sin r} = \frac{v_1}{v_2}$, we
could end up proving that light
covers the shortest distance while changing the
medium.

**Fibonacci Series (Contd)**
Leading Prime Factor theorem (once again)
We know if $P = F(F_a)$ and $P \neq F(F_b)$ where
$b = F(a)$, then P is called LPF of
$F_a$. But this also means that the lowest multiple
of P which is a general fibonacci no. is $F_a$. And
therefore $P = F(F_k)$, where $a = F(k)$.
Now the theorem states that if P is the LPF
of $F_a$, then $a = F(P^2-1) = F(P+1)$ or $F(P-1)$.
But in that case, $P = F(F_{P-1})$ or $F(F_{P+1})$
$= F(F_{P^2-1})$
This is the modified version of LPF theorem.
Now, we also know if P is prime, $P = F(F_P + 1)$ or
$= F(F_P - 1)$
Then if $P = F(F_{P-1})$, then $P = F(F_{P-1} + F_P \pm 1)$
$= F(F_{P+1} \pm 1)$
and if $P = F(F_{P+1})$, then $P = F(F_{P+1} - F_P \mp 1)$
$= F(F_{P-1} \mp 1)$
Now, we can prove $P = F(F_{P-1} + F_{P+1} - 1)$
Proof:-
$F_{P-1} + F_{P+1} - 1$
$= 1 + {}^{P-3}C_1 + {}^{P-4}C_2 + \dots + {}^{P-1}C_{\frac{P-3}{2}} +$
$1 + {}^{P-1}C_1 + {}^{P-2}C_2 + {}^{P-3}C_3 + \dots + {}^{P+1}C_{\frac{P-1}{2}} - 1$ [the "1 +" at the head of this line and the "− 1" at its end are crossed out against each other]
$= (1 + {}^{P-1}C_1) + ({}^{P-3}C_1 + {}^{P-2}C_2) + \dots + ({}^{P-r-2}C_r + {}^{P-r-1}C_{r+1})$
$+ \dots + ({}^{P-1}C_{\frac{P-3}{2}} + {}^{P+1}C_{\frac{P-1}{2}})$

> **[Note]** The upper indices of the last terms are written $P-1$ and $P+1$; they are $\frac{P-1}{2}$ and $\frac{P+1}{2}$, as the next page has them.

[jotted in the top margin: $P-r-2$, $-r+1$, and under a rule $P-2r-1$; beside it $P-r+1$]
Now, ${}^nC_r + {}^{n+1}C_{r+1}$
$= \frac{\lfloor n}{\lfloor n-r \; \lfloor r} + \frac{\lfloor n+1}{\lfloor n-r \; \lfloor r+1}$
$= \frac{\lfloor n \, (r+1) + \lfloor n+1}{\lfloor n-r \; \lfloor r+1}$
$= \frac{\lfloor n \, (n+1+r+1)}{\lfloor n-r \; \lfloor r+1}$
Now, substituting n by $P-r-2$, we get
$\frac{P \lfloor P-r-2}{\lfloor P-2-2r \; \lfloor r+1} = \frac{P}{r+1} \cdot {}^nC_r$ ($\because n+r+2 = P-r-2+r+2 = P$)
$\therefore$ Each of the terms $(1 + {}^{P-1}C_1)$, $({}^{P-3}C_1 + {}^{P-2}C_2)$ etc.
are divisible by P. ($\because$ P being prime, $\frac{P}{r+1} \notin W$)
$\therefore P = F(F_{P-1} + F_{P+1} - 1)$.
$\therefore$ We can say, that if $P = F(F_{P-1})$
then, $P = F(F_{P+1} - 1)$
$= F(F_P - 1)$
and if $P = F(F_{P+1})$
then, $P = F(F_{P-1} - 1)$
$= F(F_P + 1)$

   Note: If P is composite, out of 2 to $\frac{P-1}{2}$ atleast
   one (r+1) will be a factor of P. Then $\frac{P}{r+1} ({}^nC_r)$
   may not be divisible by P. In that case,
   $P \neq F(F_{P-1} + F_{P+1} - 1)$
   Hence the above proposition or theorem is
   true only when P is prime. If P is composite,
   $P \neq F(F_{P-1} + F_{P+1} - 1)$. But L.H.S is a SF of R.H.S.
   If $r+1 = F(P)$, then ${}^{P-r-2}C_r$ isn't div by (r+1)
   (can be proved but not needed to show here.)

> **[Note]** Both statements of this Note fail. $705 = 3 \cdot 5 \cdot 47$ is composite and is a factor of $F_{704} + F_{706} - 1$; and for $P = 18$, $r = 5$: $r+1 = 6$ is a factor of P and of ${}^{11}C_5 = 462$. (The same claim is in Volume 1, §6.6.)

Now $F_{P-1} = 1 + {}^{P-3}C_1 + {}^{P-4}C_2 + \dots + {}^{\frac{P-1}{2}}C_{\frac{P-3}{2}}$
$= 1 + \frac{P-3}{1} + \frac{(P-4)(P-5)}{2} + \dots +$ [the last term is written out as a quotient and is hard to read]
If $P = F(F_{P-1})$, then removing P from
the expressions we get
$P = F(1 - {}^3C_1 + {}^5C_2 - \dots (-1)^{\frac{P-3}{2}} \, {}^{P-2}C_{\frac{P-3}{2}})$
Similarly, If $P = F(F_{P+1})$
$\Rightarrow P = F(1 + {}^{P-1}C_1 + {}^{P-2}C_2 + \dots + {}^{\frac{P+1}{2}}C_{\frac{P-1}{2}})$
$= F(1 - {}^1C_1 + {}^3C_2 - {}^5C_3 \dots + (-1)^{\frac{P-1}{2}} \, {}^{P-2}C_{\frac{P-1}{2}})$
But ${}^1C_1 = 1$, ${}^3C_2 = {}^3C_1$, ${}^5C_3 = {}^5C_2$ and so on.
$\therefore P = F(1 - (1 - {}^3C_1 + {}^5C_2 - \dots (-1)^{\frac{P-3}{2}} \, {}^{P-2}C_{\frac{P-3}{2}}))$
Now, if we denote $k = 1 - {}^3C_1 + \dots + (-1)^{\frac{P-3}{2}} \, {}^{P-2}C_{\frac{P-3}{2}}$
then if $P = F(F_{P-1}) \Rightarrow P = F(k)$
and if $P = F(F_{P+1}) \Rightarrow P = F(k-1)$
Now, ${}^5C_2 - {}^3C_1 = {}^5C_2 - {}^3C_2$, ${}^9C_4 - {}^7C_3 = {}^9C_4 - {}^7C_4$,
$\dots$, ${}^{4r+1}C_{2r} - {}^{4r-1}C_{2r}$.
We can prove that ${}^{4r+1}C_{2r} - {}^{4r-1}C_{2r}$
$= \frac{6r+1}{4r} ({}^{4r}C_{2r-1})$
$\therefore k = 1 + \frac{7}{4} \, {}^4C_1 + \frac{13}{8} \, {}^8C_3 + \dots + \frac{3P-1}{2(P-1)} \, {}^{P-1}C_{\frac{P-3}{2}}$,
if $\frac{P-1}{2}$ is even and
$k = 1 - {}^{P-2}C_{\frac{P-3}{2}} + \frac{7}{4} \, {}^4C_1 + \frac{13}{8} \, {}^8C_3 + \dots + \frac{3P-7}{2(P-3)} \, {}^{P-3}C_{\frac{P-5}{2}}$

> **[Note]** As equations both formulas for k are off by one pairing. The first (for $\frac{P-1}{2}$ even) has one pair too many: its right side is $k + {}^PC_{\frac{P-1}{2}}$ (P = 13: k = −363, right side 1353), so it is right only as a remainder on division by P. The second has an unpaired term together with a last pair that belongs to the case $\frac{P-1}{2}$ odd (P = 7: it gives −2; k = 8). For $\frac{P-1}{2}$ odd, $k = 1 + \frac{7}{4} \, {}^4C_1 + \dots + \frac{3P-7}{2(P-3)} \, {}^{P-3}C_{\frac{P-5}{2}}$; for $\frac{P-1}{2}$ even, $k = 1 - {}^{P-2}C_{\frac{P-3}{2}} + \frac{7}{4} \, {}^4C_1 + \dots + \frac{3P-13}{2(P-5)} \, {}^{P-5}C_{\frac{P-7}{2}}$.

Now if $P = F(F_{P-1})$, we have $P = F(F_P - 1)$
$\therefore {}^{F_P}R_P = 1$
${}^{F_{P-1}}R_P = 0$
$\Rightarrow {}^{F_P - F_{P-1}}R_P = {}^{F_{P-2}}R_P = 1 - 0 = 1$
$\Rightarrow {}^{F_{P-1} - F_{P-2}}R_P = {}^{F_{P-3}}R_P = 0 - 1 = -1$
$\Rightarrow \dots$
$\Rightarrow {}^{F_{P-n}}R_P = (-1)^n F_{n-1}$
If $P = F(F_{P+1})$, we have $P = F(F_P + 1)$
$\therefore {}^{F_P}R_P = -1$
${}^{F_{P-1}}R_P = 1$
$\dots$
${}^{F_{P-n}}R_P = (-1)^{n-1} F_{n+1}$
$\therefore$ Either, $P = F(F_{P-n} - (-1)^n F_{n-1})$
when $P = F(F_{P-1})$ ...(i)
or, $P = F(F_{P-n} - (-1)^{n-1} F_{n+1})$
$= F(F_{P-n} + (-1)^n F_{n+1})$ ...(ii)
Now, if $P-n = n-1 \Rightarrow n = \frac{P+1}{2}$.
Then, from (i),
$P = F(F_{P - \frac{P+1}{2}} - (-1)^{\frac{P+1}{2}} F_{\frac{P+1}{2} - 1})$
$= F(F_{\frac{P-1}{2}} + (-1)^{\frac{P-1}{2}} F_{\frac{P-1}{2}})$
$= F(F_{\frac{P-1}{2}} (1 + (-1)^{\frac{P-1}{2}}))$
Similarly
If $P-n = n+1 \Rightarrow n = \frac{P-1}{2}$
Then, from (ii),
$P = F(F_{\frac{P+1}{2}} (1 + (-1)^{\frac{P-1}{2}}))$

It's clear, that if $\frac{P-1}{2}$ is even, i.e. $4 = F(P-1)$
then
$P = F(F_{\frac{P-1}{2}})$ or $F(F_{\frac{P+1}{2}})$ depending upon
whether $P = F(F_{P-1})$ or $P = F(F_{P+1})$
Sum of Series in Fibonacci
Let $S = F_1 + F_2 + F_3 + \dots + F_{n-1} + F_n$
1) Let n be odd
   Now, $F_1 = 1$
   $F_2 = 1$
   $F_3 = 1 + {}^1C_1$
   $F_4 = 1 + {}^2C_1$
   $F_5 = 1 + {}^3C_1 + {}^2C_2$
   ...
   $F_{n-1} = 1 + {}^{n-3}C_1 + {}^{n-4}C_2 + \dots + \frac{n-1}{2}$
   $F_n = 1 + {}^{n-2}C_1 + {}^{n-3}C_2 + \dots + 1$
   Adding,
   $\therefore S = [1 + (1+1) + (1 + {}^2C_1 + {}^2C_2) + \dots (1 + {}^{\frac{n-1}{2}}C_1 + \dots + {}^{\frac{n-1}{2}}C_{\frac{n-1}{2}})]$
   $+ [1 + (1+{}^{n-2}C_1) + (1+{}^{n-3}C_1+{}^{n-3}C_2) + \dots (1 + {}^{\frac{n+1}{2}}C_1 + {}^{\frac{n+1}{2}}C_2 + \dots + {}^{\frac{n+1}{2}}C_{\frac{n-3}{2}})]$
   [two lines are struck out on the page here; the first began "$= [1 + 2 + 4 + 8 + \dots$"]
   $= [1 + 2 + 2^2 + 2^3 + \dots + 2^{\frac{n-1}{2}}]$
   $+ [(1 + 1 + \dots$ to $(\frac{n-1}{2})$ terms$) + ({}^{n-2}C_1 + \dots + {}^{\frac{n+1}{2}}C_1)$
   $+ ({}^{n-3}C_2 + {}^{n-4}C_2 + \dots + {}^{\frac{n+1}{2}}C_2) + \dots ({}^{\frac{n+1}{2}}C_{\frac{n-3}{2}})]$
   Now, ${}^rC_r + {}^{r+1}C_r + \dots + {}^nC_r = {}^{n+1}C_{r+1}$
   $\therefore S = 2^{\frac{n+1}{2}} - 1 + [{}^nC_1 - {}^{\frac{n+1}{2}}C_1 + {}^{n-1}C_2 - {}^{\frac{n+1}{2}}C_2 + \dots + {}^{\frac{n+3}{2}}C_{\frac{n-3}{2}} - {}^{\frac{n+1}{2}}C_{\frac{n-3}{2}} + {}^{\frac{n+1}{2}}C_{\frac{n-1}{2}} - {}^{\frac{n+1}{2}}C_{\frac{n-1}{2}}]$
   $= 2^{\frac{n+1}{2}} - 1 + [F_{n+2} - 2 - (2^{\frac{n+1}{2}} - 2)]$
   $= 2^{\frac{n+1}{2}} - 1 + F_{n+2} - 2 - 2^{\frac{n+1}{2}} + 2$
   $= F_{n+2} - 1$ ...(i)
   Now, $F_m + \dots + F_n$
   $= F_1 + \dots F_{m-1} + \dots F_n - (F_1 + \dots F_{m-1})$
   $= F_{n+2} - 1 - (F_{m+1} - 1)$
   $= F_{n+2} - F_{m+1}$

General Series: $S = F_m + F_{m+r} + \dots + F_n$
For common difference, we have to find
$S_1, S_2, \dots S_r$ separately where,
$S_1 = F_1 + F_{1+r} + \dots + F_{1+r(k-1)}$
$S_2 = F_2 + F_{2+r} + \dots + F_{2+r(k-1)}$
$S_{r-1} = F_{r-1} + F_{2r-1} + \dots + F_{rk-1}$
$S_r = F_r + F_{2r} + \dots + F_{rk}$
$\therefore S_1 + S_2 + \dots + S_r = F_{rk+2} - 1$ ...(1), from (i)
$S_{r-1} + S_r = F_{1+r} + \dots + F_{1+r(k-1)} + F_{1+rk}$
$= S_1 - 1 + F_{1+rk}$ (2)
$S_{r-2} + S_{r-1} = S_r \dots (3)$
$S_{r-3} + S_{r-2} = S_{r-1} \dots (4)$
$S_2 + S_3 = S_4 \dots (m-1)$
$S_1 + S_2 = S_3 \dots (m)$
from (m), $S_2 = S_3 - S_1 \dots (m+1)$
$r \cdot (m-1) \Rightarrow 2 S_3 - S_1 = S_4 \Rightarrow S_3 = \frac{S_4+S_1}{2} \dots (m+2)$
$r \cdot (m-2) \Rightarrow \frac{S_4+S_1}{2} + S_4 = S_5 \Rightarrow S_4 = \frac{2S_5 - S_1}{3}$

Similarly,
$\dots$
$S_{n-1} = \frac{F_{n-2} S_n + (-1)^n S_1}{F_{n-1}}$
$\Rightarrow S_{r-1} = \frac{F_{r-2} S_r + (-1)^r S_1}{F_{r-1}}$ ...(m+3)
Solving (2) and (m+3), we get
$S_r = \frac{S_1 (F_{r-1} + (-1)^{r-1})}{F_r} + \frac{F_{r-1}}{F_r} (F_{rk+1} - 1)$ ...(m+4)
and
$S_{r-1} = \frac{S_1 (F_{r-2} + (-1)^{r-2})}{F_r} + \frac{F_{r-2}}{F_r} (F_{rk+1} - 1)$ ...(m+5)
Subtracting (m+5) from (m+4), we get $S_{r-2}$ and so on such that
$S_n = \frac{S_1 (F_{n-1} + (-1)^{n-1} F_{r-n+1})}{F_r} + \frac{F_{n-1}}{F_r} (F_{rk+1} - 1)$ ...(r+6)
$S_2 = \frac{S_1 (F_1 + (-1)^1 F_{r-1})}{F_r} + \frac{F_1}{F_r} (F_{rk+1} - 1)$ ...(r+7)
$S_1 = \frac{S_1 F_r}{F_r}$ ...(r+8)
[On this page the letter m is written over with r in most places (they stand for the same number here, the number of sums), so the labels run (m+3), (m+4), (m+5), (r+6), (r+7), (r+8). In (r+6) the index of the second numerator is written over; it is read as $n-1$, which the line after it confirms.]

Adding $S_1, S_2 \dots S_r$ we get from (1)
$F_{rk+2}-1 = \frac{S_1 (F_{r+1}-1+(-1)^{r+1} (F_1-F_2 + \dots + (-1)^{r-1} F_r))}{F_r}$
   $+ \frac{(F_{r+1} - 1)}{F_r} (F_{rk+1}-1) \dots (n)$
   $F_1 - F_2 + \dots + (-1)^{r-1} F_r$
   $= 1 + (-1)^{r-1} F_{r-1}$ (can be obtained tenaciously)
   Simplifying (n), we ultimately get
   $S_1 = \frac{F_r(F_{rk+2}-1) - (F_{r+1}-1)(F_{rk+1}-1)}{F_{r+1} + F_{r-1} - (1+(-1)^r)}$
   Which on further simplification, gives
   $S_1 = \frac{F_r F_{rk} - (F_{r-1}-1)(F_{rk+1}-1)}{F_r + 2 F_{r-1} - (1+(-1)^r)}$
   Putting $n = r(k-1)+1, rk = n+r-1$
   and, $m = r k+1, rk = m-1$

> **[Note]** The letters of this line are written over on the page. For the formula that follows one needs $n = r(k-1)+1$ (the index of the last term of $S_1$) and $m = 1$ (the index of its first term); with these it is the formula for $S_1$ just found. In the boxed form, for a sum starting at any $F_m$, it is true as it stands.

   $S = \frac{F_r (F_{n+r-1} - F_{m-1}) - (F_{r-1}-1)(F_{n+r}-F_m)}{F_r + 2 F_{r-1} - (1+(-1)^r)}$
It can be proved, the above formula is true
not only for $S_1$ but also for $S_2, S_3 \dots$ etc.
                                        Contd.

**Partition function**
If a no. n can be written as a
sum of certain natural nos. in m different
ways, then m is called the partition
function of n. It is written as $m = P_n$.
for eg. $P_1 = 1, P_2 = 2 (1+1, 2), P_4 = 5$
and so on.
Now, it can be seen that by putting
1 before each partition expression
of n-1, we get a partition exp. of n, i.e.
if we add 1 to $5 = 1+2+2$, we get
$6 = 1+1+2+2$.
Now, lets divide all the partition expressions
of n into parts such that the expressions in
the first part contain only 1s, the second
contains only 1 and 2, third contains
1, 2 and 3 and so on. Obviously there will be

> **[Note]** "contains only 1 and 2", "1, 2 and 3" mean: the largest number in the expression is 2, is 3 (not every number up to it need occur). The proof below uses it so.

n parts 1st and last of which contains only 1
expression. Now lets denote the no. of
exp. in each part by ${}^n f_1, {}^n f_2, \dots {}^n f_n$
$\therefore P_n = {}^n f_1 + {}^n f_2 + \dots + {}^n f_n$
A very important theorem :-
(1) ${}^n f_m = {}^{n-m} f_m + {}^{n-m} f_{m-1} + \dots + {}^{n-m} f_1$

> **[Note]** This needs $m < n$: for $m = n$ the left side is 1 and the right side 0. Where the notebook uses $m = n$ below, it writes the right value.

Proof :-          → P.T.O

The expressions of this part will contain
only $m, m-1, m-2, \dots, 1$.
Therefore, there will be atleast 1 expression
in that part which contains only 1 'm'.
If we subtract m from that expression we'll
get an expression without m which belongs
to a part of (n-m). Similarly if we subtract
m from each exp. of that part, all the
exp. will be a part of n-m. Since, some of these
expressions do not contain m but
all other nos. less than m, we can say it is
equal to ${}^{n-m} f_1 + {}^{n-m} f_2 + \dots + {}^{n-m} f_m$.
Hence proved.
Corollary :- If ${}^n Q_m = 1$, or $n=2m$
then ${}^n f_m = P_{n-m}$
Proof: We know ${}^n f_m = {}^{n-m} f_1 + {}^{n-m} f_2 + \dots {}^{n-m} f_m$
Now if ${}^n Q_m = 1$, or $n=2m$,
$n-m < m$ or ${}^{n-m} f_m = 0$.

> **[Note]** For $n = 2m$ this is not so ($n - m = m$ and ${}^m f_m = 1$); the conclusion ${}^n f_m = P_{n-m}$ holds all the same, since the sum then runs to ${}^{n-m} f_{n-m}$.

$\therefore {}^n f_m = {}^{n-m} f_1 + {}^{n-m} f_2 + \dots + {}^{n-m} f_{n-m}$
$= P_{n-m}$
Now, $P_n = {}^n f_1 + {}^n f_2 + \dots + {}^n f_n$
$= {}^n f_1 + ({}^{n-2} f_2 + {}^{n-2} f_1) + ({}^{n-3} f_3 + {}^{n-3} f_2 + {}^{n-3} f_1)$
$+ \dots + ({}^{\frac{n+1}{2}} f_{\frac{n-1}{2}} + \dots + {}^{\frac{n+1}{2}} f_1$ [the page ends here; the line is not finished]
Calculating ${}^n f_m$.
We know ${}^n f_1 = 1$.
Now ${}^n f_2 = {}^{n-2} f_2 + 1$
$= {}^{n-4} f_2 + 2$ ($n-2 f_2 = n-4 f_2 + 1$)
$\dots$
$= {}^{{}^nR_2} f_2 + {}^n Q_2$
Now ${}^n R_2 =$ either 0 or 1 but in both
cases ${}^{{}^nR_2} f_2 = 0$.
$\therefore {}^n f_2 = {}^n Q_2$
Similarly, ${}^n f_3 = {}^{n-3} f_3 + {}^{n-3} f_2 + 1$
$= {}^{n-6} f_3 + {}^{n-6} f_2 + {}^{n-3} f_2 + 2$
$= \dots$
$= {}^{{}^nR_3} f_3 + {}^{{}^nR_3} f_2 + {}^{{}^nR_3+3} f_2 + \dots + {}^{n-3} f_2 + {}^n Q_3$
But ${}^{{}^nR_3} f_3 = 0$.
$\therefore {}^n f_3 = {}^n Q_3 + {}^{n R_3} Q_2 + {}^{n R_3+3} Q_2 + \dots + {}^{n-3} Q_2$
On further simplification, we get
${}^n f_3 = {}^n Q_3 + {}^{{}^nR_3 + ({}^nR_3+3) + \dots (n-3)}Q_2 - {}^{({}^nQ_3 - {}^nR_2)}Q_4$
$= {}^n Q_3 + {}^{\frac{{}^nQ_3 (n + {}^nR_3 - 3)}{2}}Q_2 - {}^{({}^nQ_3 - {}^nR_2)}Q_4$

> **[Note]** The closed form is wrong when ${}^nQ_3 - {}^nR_2$ leaves the remainder 3 on division by 4: for n = 10 it gives 9, and ${}^{10}f_3 = 8$ (also n = 13, 22, 25, 34, 37, …). With the last term ${}^{({}^nQ_3 + 1 - {}^nR_2)}Q_4$ it agrees with the sum in the line before for every n tried.

In similar fashion, we can evaluate
${}^n f_4, {}^n f_5$ and so on. But it'll get
more complex each time.

General form of ${}^n f_m$.
${}^n f_m = ({}^{n-m} f_{m-1} + {}^{n-2m} f_{m-1} + \dots {}^{{}^nR_m} f_{m-1})$
$+ ({}^{n-m} f_{m-2} + \dots {}^{{}^nR_m} f_{m-2}) + \dots$
$({}^{n-m} f_2 + \dots {}^{{}^nR_m} f_2) + {}^n Q_m$.
See, in this form, ${}^{n-m} f_m$ is not present, i.e. it is eliminated.
Another corollary:- ${}^n f_n = {}^n f_{n-1} = 1$
We know $n = n$ $\therefore {}^n f_n = 1$
Now using 1 to n-1 only 1 expression is possible which adds to n. i.e. $n = 1 + (n-1)$.
$\therefore {}^n f_{n-1} = 1$
We can also prove that if $m = {}^n Q_2$, then
${}^n f_n = P_0$, ${}^n f_{n-1} = P_1$, $\dots$ ${}^n f_{(n-m)} = P_m$
Based on the above fact, a formula for $P_n$ is
$P_n = 3 + \sum_{m=2}^{n-2} ({}^n Q_m + \sum_{r=2}^{m-1} (\sum_{a=1}^{{}^nQ_m} {}^{n-ma} f_r))$
                                        for $n \ge 3$

**Logarithmic spirals (& Golden Ratio)**
**Golden Ratio (R) = $\frac{1+\sqrt{5}}{2}$**

In Fibonacci series, $\frac{F_n}{F_{n-1}}$ tends to this Ratio as discussed before.
**Golden Rectangle** $\to$ Rectangle with length and breath in the golden ratio is called golden rect.
A property of G. Rect - If a square is cut from a golden rect of a side equal to the breadth, then a new golden rect. is formed.
i.e. if $\frac{AB}{AD} = R$,
$\Rightarrow \frac{AD}{AB-AD} = R$
Proof. If $\frac{AD}{AB-AD} = R \Rightarrow \frac{AB-AD}{AD} = \frac{1}{R}$
$\Rightarrow \frac{AB}{AD} = 1 + \frac{1}{R}$
$\Rightarrow R = 1 + \frac{1}{R}$
Solving we get $R = \frac{1+\sqrt{5}}{2}$. Hence only if $R = \frac{1+\sqrt{5}}{2}$, this is proved.
~~Now if the diagonals~~ [struck out on the page] If it's done continuously infinity of times, it will converge to a point. If all the diagonals of the squares are joined by a curve, it will form a spiral called logarithmic spiral.

**Property of Logarithmic spiral -**
All lines joining the central point and a point in the spiral subtends equal angles with the tangents at that point.
$\angle OEA = \angle OPB = \angle OQC = \angle ORF$
But $\because AB || DC$, and $\angle AEO = \angle OQC$
$\therefore EQ$ is the transversal and hence a straight line.
Similarly $PD$ is a straight line.
Now $\angle EPQ = 90^\circ$ ($\because \angle EPQ = 180^\circ - (\angle EPB + \angle QPC)$
$= 180^\circ - (45^\circ + 45^\circ) = 90^\circ$)
In $\Delta s$ ENM and $\Delta POM$,
1. $\angle NEM = \angle POM$ ($\because \angle AEO = \angle OPB$
$\Rightarrow \angle AEN + \angle NEM = \angle BPN + \angle POM$
$\Rightarrow \angle NEM = \angle POM$, as $\angle AEN = \angle BPN = 90^\circ$)
2. $\angle EMN = \angle PMO$ (Vertically opp. $\angle s$)
$\therefore \Delta ENM \sim \Delta POM$
$\therefore \angle ENM = \angle POM = 90^\circ$
$\therefore \angle POQ = 180^\circ - \angle POM = 90^\circ$

[Figure, marked "Fig-1": the golden rectangle ABCD with E on AB and F on DC (AEFD is the first square), P on BC, Q on FC, R on EF, N and M on the line through P parallel to AB, O the central point, the lines EQ and PD through O, a point X on the arc from E to P, and an arrow from D down to Y. The figure is drawn again, larger, three pages on.]

Now $\Delta EPQ \sim \Delta EOP \sim \Delta POQ$
$\therefore \frac{EO}{OP} = \frac{OP}{OQ} = \frac{EP}{PQ} = \frac{\sqrt{2} BP}{\sqrt{2} PC} = \frac{BP}{PC} = \frac{PN}{PC} = R$
$\therefore \frac{EO}{OP} \cdot \frac{OP}{PQ} = R \Rightarrow \frac{EO}{OP} \cdot \frac{OP}{PQ} = \frac{EO}{PQ} = R^2$

> **[Note]** PQ is written here for OQ: by the line before, $\frac{EO}{OP} = \frac{OP}{OQ} = R$, so $\frac{EO}{OP} \cdot \frac{OP}{OQ} = \frac{EO}{OQ} = R^2$ (the next line uses $\frac{EO}{OQ}$).

Similarly $\frac{EO}{ON} = \frac{EO}{OQ} \cdot \frac{OQ}{ON} = R^2 \cdot R^2 = R^4$

> **[Note]** The point of the spiral a whole turn from E, on the line EOQ, is M (the proof (4) below shows that EQ passes through M in PN), so this should read $\frac{EO}{OM}$.

$\therefore$ On a logarithmic spiral, the line passing through the central point and joining any two point on the spiral, is divided by the central point in the ratio $R^{4n}$, where R is the golden ratio and $n$ is the turn difference.
and, If a perpendicular is drawn from the central point to the given line AB, then $\frac{AO}{OP} \cdot \frac{OP}{OB} = R$

> **[Note]** It is not clear what this sentence means: A, B and P are corners and a point of the figure, and the perpendicular is not named. Left as on the page.

Conversely if A and P are two points on the spiral, then $\frac{AO}{OP} = K = R^{4n}$
$\Rightarrow n = \frac{1}{4} \log_R K = \frac{1}{4 \log_e R} \log_e K$
But $\frac{1}{4 \log_e R}$ is a constant, say a.
$\therefore n = a \log_e K$.
$\Rightarrow n \propto \log_e K$

**Logarithmic spiral in coordinate system (Polar)**
In fig-1, let's take $\overline{ROP}$ as the x-axis and $\overline{EOQ}$ as the y-axis, O being the origin.
Let X be a point on the spiral.
$\therefore OX = r$ and $\angle XOP = t$
Now as we know, $\frac{EO}{OX} = k = R^{4n}$.
If we take EO as constant = l, then
$R^{4n} = \frac{l}{r}$
Now $n = \frac{\angle EOX}{2\pi} = \frac{\frac{\pi}{2} - t}{2\pi}$ ($\because$ Total $= 2\pi$)
$\therefore R^{\frac{4(\frac{\pi}{2} - t)}{2\pi}} = \frac{l}{r}$
$\Rightarrow R^{1 - \frac{2t}{\pi}} = \frac{l}{r}$
$\Rightarrow 1 - \frac{2t}{\pi} = \log_R \frac{l}{r}$
$\Rightarrow \frac{2t}{\pi} = \log_R r - \log_R l + 1$
Now since l is constant, we take $l = R$.
$\therefore \frac{2t}{\pi} = \log_R r$ ($\because \log_R R = 1$)
$\Rightarrow t = \frac{\pi}{2} \log_R r = \frac{\pi}{2 \log R} \cdot \log r$
Let $\frac{\pi}{2 \log R} = k$ = constant. $\therefore t = k \log r$

[written in the top margin of the page and marked *; it belongs to the line marked * below:] Since both R and l are constant, we take $\frac{l}{R} = m$.
$\therefore r = m e^{kt}$, where m is an arbitrary constant whose value can be anything.

**The actual formula is**
$t + 2\pi n = k \log r$, $n \in Z$
because a spiral has different r for same t when the no. of complete turns are different.
This can be also said that for a logarithmic spiral the polar coordinates $(r, t)$ are such that * is a constant for same no. of complete turns.
[boxed beside the next lines: * $\frac{t}{\log r}$]
Now $t = k \log r$
$\Rightarrow r^k = e^t$
$\Rightarrow r = e^{t/k}$
If we take $k = \frac{2 \log R}{\pi}$,
then $r = e^{kt}$, where $k = \frac{2 \log R}{\pi}$
(If we don't take $l=R$, the formula is * $r = \frac{l}{R} e^{kt}$ where l is arbitrary constant.)
Angle that a line joining central point O and any other point on the spiral subtends to the tangent at that point -
We can easily see $\angle AEQ$ is such angle
Now $\angle AEQ = 90^\circ + \angle FEQ$
$= 90^\circ + \tan^{-1} \frac{FQ}{EF} \dots (i)$
$\frac{FQ}{EF} = \frac{FQ}{EN+FN} = k \Rightarrow \frac{1}{k} = \frac{EN}{FQ} + \frac{FN}{FQ} = \frac{EN}{FQ} + R \dots (ii)$
$\frac{EN}{FQ} = \frac{EN}{MN} = \frac{EN}{PN-PM} = k_1 \Rightarrow \frac{1}{k_1} = \frac{PN}{EN} - \frac{PM}{EN}$
$= 1 - \frac{1}{R}$
$\Rightarrow k_1 = \frac{R}{R-1} \dots (iii)$
$\therefore \frac{1}{k} = R + \frac{R}{R-1} \Rightarrow k = \frac{R-1}{R^2} = \sqrt{5}-2$

$\therefore$ Angle subtended $= 90^\circ + \tan^{-1} (\sqrt{5}-2)$
$= 90^\circ + 13^\circ 17'$
$= 103^\circ 17'$

> **[Note]** The arithmetic is right, but this is the angle between EO and the side AB of the rectangle, which is the tangent of the spiral made of quarter circles. For the logarithmic spiral through E, P, Q, … (growth R in a quarter turn, as found above: $k = \frac{2 \log R}{\pi}$, not $\sqrt{5} - 2$) the angle is $90^\circ + \tan^{-1} \frac{2 \log R}{\pi} \approx 107^\circ 2'$.

**(4) Proof:**
This proof is in three stages.
1) $1^{st}$ stage - To prove PD passes through R in EF and EQ passes through M in PN.
Let PD passes through X in EF. Then
let $EX = x$
In $\Delta s$ DFX and $\Delta DCP$,
$\angle D = \angle D$ (common)
$\angle DFR = \angle DCP = 90^\circ$ (Given)
$\therefore \Delta DFX \sim \Delta DCP$
$\Rightarrow \frac{DC}{DF} = \frac{PC}{FX} = R$
$\Rightarrow \frac{PC}{x} = R$
But $\frac{PC}{FR} = R \Rightarrow x = FR$. Hence PD passes through R.
Similarly we can prove that EQ passes through M.
It implies that the line EQ and PD cuts the corners of all the subsequent smaller squares.

2) $2^{nd}$ Stage - To prove that EQ and PD intersects at the central point of the spiral.
This implies that both EQ and PD passes through the central point O, or EOQ and POD are straight lines.
Proof Since, EQ and PD cuts the corners of all smaller rectangles, no other line can cut all these corners. Then if O does not lie on EQ and PD, it cannot lie within all the smaller golden rectangles, which is a contrary to the definition.
Hence EOQ and POD are straight lines and EQ and PD intersects at O.

3) $3^{rd}$ Stage - To prove that $\angle OEA = \angle ODY = \angle OPB = \angle OQC$
In $\Delta s$ DCP and $\Delta EFQ$,
$\angle DCP = \angle EFQ = 90^\circ$ (Given)
$\frac{DC}{EF} = \frac{PC}{FQ} = R$ (Given)
$\therefore \Delta PDC \sim \Delta EFQ$ (SAS)
$\Rightarrow \angle FEQ = \angle PDC$
$\Rightarrow \angle AEF + \angle FEQ = \angle PDC + \angle CDY$
($\because \angle AEF = \angle CDY = 90^\circ$)
$\Rightarrow \angle AEQ = \angle PDY$
$\Rightarrow \angle AEO = \angle ODY$ ($\because \overline{EO} \in \overline{EQ}, \overline{OD} \in \overline{PD}$)
Now $\angle ODY = \angle BPO$ (Alternate $\angle s$)
and $\angle OEA = \angle OQC$ ( „ „ )
Hence, proved.

[The facing page has only a figure: "Fig-1" drawn again, larger.]

**Infinite numbers**
Nos. like $x = k_1 + 10 k_2 + 10^2 k_3 + \dots$ to $\infty$
such that $x^2 = x$ ~~are called infinite nos.~~ [struck out on the page]
To any limit say $y = k_1 + 10 k_2 + \dots + 10^n k_{n+1}$
$y^2 = k_1 + 10 k_2 + \dots + 10^n k_{n+1} + 10^{n+1} q$, where
q is any whole no. and
$0 \le k_1, k_2 \dots \le 9$
$k_1$ must be 0, 1, 5 or 6. If $k_1 = 0$ or 1, $k_2=k_3 \dots = 0$
If $k_1 = 5$, then $k_2=2, k_3=6, k_4=0, k_5=9$, and so on.
i.e. $y = \dots 5, 25, 625, 90625, \dots$
$\therefore y^2 = 25, 625, 390625, \dots$
$= 20+5, 600+25, 390000+625, \dots$
If $k_1 = 6$, then $k_2 = 7, k_3 = 3, k_4 = 9$, and so on.
i.e. $y = 6, 76, 376, 9376, 109376$
$\therefore y^2 = 30+6, 5700+76, 87909376$, etc.
We see, for such nos,
$y^2 - y = 10^{n+1} q$
$\Rightarrow 10^{n+1} = F(y(y-1))$
if $k_1 = 5, 5^{n+1} = F(y), 2^{n+1} = F(y-1)$
if $k_1 = 6, 2^{n+1} = F(y), 5^{n+1} = F(y-1)$

Let denote, $y_1 = k_1$; $y_2 = k_1 + 10k_2$ and so on.
then if $k_1 = 6$, let's find $y_{n+1}$ when $y_n$ is known
We know, $y_{n+1} = y_n + 10^n k$, where k is any whole no.

$\therefore (y_n + 10^n k)^2 = 10^{2n} k^2 + 2 y_n \cdot 10^n k + y_n^2$
   $= 10^{2n} k^2 + 10^n k (2y_n - 1) + y_n (y_n - 1)$
   $+ 10^n k + y_n$
   Now since, $10^{n+1} = F(10^{2n} k^2 + 10^n k (2y_n - 1) + y_n (y_n - 1))$
   $= F(10^n k (2y_n - 1) + y_n (y_n - 1))$
   $\because k_1 = 6$, $2y_n - 1$ has 1 in its unit place.
   Let $2y_n - 1 = 10q + 1$ and $y_n^2 - y_n = 10^n (10q_1 + a)$
   where a is the $(n+1)^{th}$ digit of $y_n^2$ from
   the right.
   $\therefore 10^{n+1} = F(10^n k (10q + 1) + 10^n (10q_1 + a))$
   $= F(10^{n+1} k q + 10^n k + 10^{n+1} q_1 + 10^n a)$
   $\Rightarrow 10^{n+1} = F(10^n (k+a))$
   $\Rightarrow 10 = F(k+a)$
   $\because$ k and a are unit digit,
   $\therefore 10 = k+a$
   $\Rightarrow k = 10-a$

> **[Note]** When $a = 0$ this gives 10; then $k + a = 0$ and $k = 0$ (the notebook's own list has such a step: 9376, 09376, 109376). In general $k_{n+1}$ is the remainder of $10 - a$ on division by 10. The same holds for formula (4) further on.

   $\therefore k_{n+1} = 10-a$, where $a = \frac{y_n^2 - y_n}{10^n} R_{10}$
   ... (1)

   When $k_1 = 5$,
   $10^{n+1} = F(10^n k (2y_n - 1) + 10^n (10q_1 + a))$
   Here $2y_n - 1$ has unit digit = 9.
   $\therefore 2y_n - 1 = 10q - 1$
   $\therefore 10^{n+1} = F(10^n k (10q - 1) + 10^n (10q_1 + a))$
   $= F(10^{n+1} k q - 10^n k + 10^{n+1} q_1 + 10^n a)$
   $\Rightarrow 10 = F(a-k) \Rightarrow a-k = 0 \Rightarrow a = k$
   ($\because$ a and k are unit digit)
   $\therefore k_{n+1} = a$, where $a = \frac{y_n^2 - y_n}{10^n} R_{10}$
   ... (2)

Again taking $y_{n+1} = y_n + 10^n k_{n+1}$
                    where $k_{n+1}$ is the above numbers,
and then find
$k_{n+2} = R = \frac{y_{n+1} (y_{n+1} - 1)}{10^{n+1}} R_{10}$
or $= 10 - R$,
            depending whether $k_1 = 5$ or 6.
We shall find on simplification,
$k_{n+2} = [q + \frac{y_n^2 (y_n^2 - 1)}{10^{n+1}}] R_{10}$, if $k_1 = 5$ ...(3)
and
$k_{n+2} = 10 - [q + 1 + \frac{y_n'^2 (y_n'^2 - 1)}{10^{n+1}}] R_{10}$, if $k_1 = 6$ ...(4)
where $y_n' = y_n - 1$
and $q = {}^{y_n (y_n - 1)}Q_{10^{n+1}}$
Note: Simplification is not shown here

**Properties of $\Sigma$ operation**
let $a_r$ is a function of r
(also $b_r$ etc.) r is the indepen-
dent variable varying from c to n etc.
1) $\sum_{r=c}^m (a_r \pm b_r) \rightleftharpoons \sum_{r=c}^m a_r \pm \sum_{r=c}^m b_r$
2) $\sum_{r=c}^n b a_r \rightleftharpoons b \sum_{r=c}^n a_r$, where $b = I(r)$
3) $\sum_{r=c}^n a_r \pm \sum_{r=c}^m b_r \rightleftharpoons \sum_{r=c}^m (a_r \pm b_r) + \sum_{r=m+1}^n a_r$
                               (where $n > m$)
4) $\sum_{r=c}^n a_r \rightleftharpoons \sum_{r=d}^{n+d-c} a_{r+c-d}$

Proof : L.H.S = $a_c + a_{c+1} + \dots + a_n$
   For R.H.S, first term = $a_{d+c-d} = a_c$.
   2nd term = $a_{c+1}$
   last term = $a_{n+d-c+c-d} = a_n$.
   $\therefore R.H.S = a_c + a_{c+1} + \dots + a_n = L.H.S$.
   This is the rule of changing the range.

5) $(\sum_{r=c}^m a_r) (\sum_{k=d}^n b_k) \rightleftharpoons \sum_{r=c}^m (a_r \sum_{k=d}^n b_k)$
   $\rightleftharpoons \sum_{k=d}^n (b_k \sum_{r=c}^m a_r)$
   where ($k = I(r)$ and $r = I(n)$ and $k = I(m)$)

Proof: Since $r = I(k, n)$, hence $\sum_{k=d}^n b_k = I(r)$
   $\therefore$ Acc. to prop. (2),
   $R.H.S = \sum_{r=c}^m (a_r \sum_{k=d}^n b_k) = (\sum_{k=d}^n b_k) (\sum_{r=c}^m a_r) = L.H.S$

6) Similarly, other one is also proved.
   $\frac{d}{dx} (\sum_{r=c}^n a_r) = \sum_{r=c}^n (\frac{d}{dx} (a_r))$
7) $\sum_{r=0}^n a_r = \sum_{r=0}^n a_{n-r}$

---

**An important theorem (unproved)**
   If a no. (a) is changed continuously as follows, it
   will ultimately come to 1. Firstly, if a is even, it is
   halved until an odd no. comes. Then this odd no. is
   multiplied by 3 and added to 1. Then it is again
   halved until an odd no comes. After a certain time,
   1 will definitely come.
   i.e. if a is odd, $\frac{3a+1}{2^k}$ is also odd then $\frac{3(\frac{3a+1}{2^k}) + 1}{2^m}$
   is also odd , after a certain time $3 \{ \frac{3(\frac{3a+1}{2^k})+1}{2^h} \} + 1 \dots = 1$
                                      $2^m$

   Multiplying by $2^m$, we get
   $3 \{ 3(\dots)+1 \} + 1 = 2^m$
          $2^{m_2}$
   $\Rightarrow 3 ( \frac{3(\dots)+1}{2^{m_2}} ) + 1 = \frac{2^{m_1}-1}{3}$
   $\Rightarrow 3 ( \frac{3(\dots)+1}{2^{m_3}} ) + 1 = \frac{2^{m_2}(\frac{2^{m_1}-1}{3})-1}{3}$

> **[Note]** In these two lines the left sides are written loosely: it is the bracket alone, without the outer "3( … ) + 1", that equals the right side.

   and so on.
   Since, $3 = F(2^m-1)$, if m is even.
   say $m = 2u$.
   $\therefore$ We get,
   $a = \frac{2^{m_k} ( 2^{m_{k-1}} ( \dots 2^{m_1} (\frac{2^{2u}-1}{3} \dots )) \dots ) - 1}{3}$

By simplifying, we get
   $a = \frac{2^{m_1+m_2+\dots+m_k} (2^{2u}-1) - (3 \cdot 2^{m_2+\dots+m_k} + 3^2 (2^{m_3+\dots+m_k}) + \dots + 3^k)}{3^{k+1}}$
   ...(i)

   If we take $m_1+m_2+\dots+m_k = 2m$,
   $m_2+m_3+\dots+m_k = 2m_1$,
   ...
   $m_k = m_{k-1}$
   then,
   $a = \frac{2^m (2^{2u}-1) - (3 \cdot 2^{m_1} + 3^2 \cdot 2^{m_2} + \dots + 3^k)}{3^{k+1}}$ ...(ii)
   where, $(u, k) \in W$, and
   $m > m_1 > m_2 > \dots m_{k-1} \ge 1$
   Since a is odd, replace it by $2a+1$.
   After further simplifications we get
   $a = \frac{2^m (2^{2u}-1) - (3 \cdot 2^{m_1} + \dots + 3^k + 3^{k+1})}{2 \cdot 3^{k+1}}$
   $\Rightarrow a = \frac{2^{m-1} (2^{2u}-1) - (3 \cdot 2^{m_1-1} + \dots + 3^{k-1} 2^{m_{k-1}-1} + 3^k \cdot 2)}{3^{k+1}}$
   ($\because \frac{3^k + 3^{k+1}}{2} = \frac{3^k(3+1)}{2} = 2 \cdot 3^k$)

   If we take $m-1=2m, m_1-1=2m_1$, and so on,
   then we get, $a = \frac{2^m (2^{2u}-1) - (3 \cdot 2^{m_1} + 3^2 \cdot 2^{m_2} + \dots + 3^{k-1} 2^{m_{k-1}} + 2 \cdot 3^k)}{3^{k+1}}$
   where, $(u, k) \in W$ and $m > m_1 > \dots > m_{k-1} \ge 0$ ...(iii)

---

   Thus every no can be expressed as a where a is
   the above no. When $m_{k-1} = 0$, a is odd otherwise
   a is even.
   Note: if $k=0$, then $a = \frac{2^{2u}-1}{3}$
   In eq$^n$ (i),
   When, $m=k$, then it can be easily seen that
   $m_1 = k-1, m_2 = k-2, \dots m_{k-1} = 1$
   $\therefore 2a+1 = \frac{2^k (2^{2u}-1) - (3 \cdot 2^{k-1} + 3^2 \cdot 2^{k-2} + \dots + 3^{k-1} \cdot 2 + 3^k)}{3^{k+1}}$
   $= \frac{2^k (2^{2u}-1) - 3 (2^{k-1} + 3 \cdot 2^{k-2} + \dots + 3^{k-2} \cdot 2 + 3^{k-1})}{3^{k+1}}$
   $= \frac{2^k (2^{2u}-1) - 3 (3^k - 2^k)}{3^{k+1}}$
   $= \frac{2^{2u+k} - 2^k - 3^{k+1} + 3 \cdot 2^k}{3^{k+1}}$
   $= \frac{2^{k+2u} + 2^{k+1}}{3^{k+1}} - 1$
   $\Rightarrow 2a+1 = \frac{2^{k+1} (2^{2u-1} + 1)}{3^{k+1}} - 1$
   $\Rightarrow a = \frac{2^k (2^{2u-1}+1)}{3^{k+1}}$

> **[Note]** The "− 1" is lost: from the line before, $a = \frac{2^k (2^{2u-1}+1)}{3^{k+1}} - 1$ (for $3 \to 5 \to 1$: a = 1, and this line gives 2). The two formulas after it carry the same slip.

   Now, if $3^{k+1} = F(2^{2u-1}+1)$, it implies
   $2(2u-1) = F(C_{3^{k+1}}) = F(3^k \cdot 2)$
   $\Rightarrow 2u-1 = F(3^k)$

> **[Note]** The divisibility is the other way round: $3^k$ is a factor of $2u-1$ (9 is a factor of $2^{15} + 1$, and 15 is not a factor of 3). It follows from $C_{3^{k+1}} = 3^k \cdot 2$ only if the least power of 2 leaving the remainder 1 on division by $3^{k+1}$ is the whole of $C_{3^{k+1}}$, which is true and is not shown here.

   So replacing $2u-1$ by $3^a$, we get
   $a = \frac{2^k (2^{3^a} + 1)}{3^{k+1}} \Rightarrow a = \frac{2^k (2^{3^k} + 1)}{3^{k+1}}$

Now we will prove that there is only one series
   of constants ($u, k, m, m_1, m_2, \dots, m_{k-1}$) for a
   certain odd no. (a). Here we resort to the

> **[Note]** As stated this is false: 5 has $k = 0$, $u = 2$ ($5 = \frac{2^4 - 1}{3}$) and also $k = 1$, $m = 4$, $u = 1$ ($5 = \frac{2^4 (2^2 - 1) - 3}{9}$), because $3 \cdot 1 + 1 = 2^2$ leads from 1 to 1 again. The argument below fixes each exponent in turn but not where the series stops; with "stopping the first time 1 comes" it holds.

   constants as defined in eq$^n$ (ii).
   Going backwards, we get
   $a = \frac{2^{m_{k-1}} ( \dots (\frac{2^{m_2} (\frac{2^{m_1} (\frac{2^{2u}-1}{3}) - 1}{3}) - 1}{3}) \dots ) - 1}{3}$

   Since a is a whole no., it follows that
   $3 = F(2^{2u}-1)$
   $\Rightarrow 3 = F(2^{m_1} (\frac{2^{2u}-1}{3}) - 1)$
   ~~… accept the contrary. Let say $m_2$ is another constant such that $3 = F(\dots)$~~ [struck out on the page]

   $\Rightarrow$ Still backwards, we get
   $3 \cdot (\frac{3 (\frac{3a+1}{2^{m_{k-1}}} + 1)}{2^{m_{k-2}}} + 1) \dots = 2^{2u}-1$

   Hence, from here we get $2^{m_{k-2}} = F(\frac{3a+1}{2^{m_{k-1}}} + 1)$

> **[Note]** The argument needs $3 (\frac{3a+1}{2^{m_{k-1}}}) + 1$ here, as in the line before and in the lines after; on the page a 3 before the fraction is not clearly there.

---

   Which is possible only when $\frac{3a+1}{2^{m_{k-1}}}$ is odd. i.e.
   $2^{m_{k-1}}$ is the largest even factor of $3a+1$. i.e. constant.
   Similarly, $2^{m_{k-2}}$ is the largest even factor of
   $3 (\frac{3a+1}{2^{m_{k-1}}}) + 1$
   i.e. a constant for certain 'a'
   and so on.
   In this way, ($u, k, m, m_1, m_2, \dots, m_{k-1}$) are
   constants for a certain odd no. 'a', even when
   they are defined as in eq$^n$ (iii).

**Fibonacci series (Contd.)**
   $\therefore \sum_{m = m+r}^{n = n+r} F_k = F_m + F_{m+r} + \dots + F_n$
   $= \frac{F_r (F_{n+r-1} - F_{m-1}) - (F_{r-1}-1) (F_{n+r} - F_m)}{F_r + 2 F_{r-1} - (1 + (-1)^r)}$

**Note:**
   For any specific r, we can find
   $S_1, S_2, S_3$ etc by simply putting m=1, 2, 3
   etc.
   in the above formula
   Removing the brackets in the formula numerator, we get
   $F_r F_{n+r-1} - F_r F_{m-1} - F_{r-1} F_{n+r} + F_{n+r}$
   $+ F_{r-1} F_m - F_m$
   $= (F_r F_{n+r-1} - F_{r-1} F_{n+r}) - (F_r F_{m-1} - F_{r-1} F_m)$
   $+ F_{n+r} - F_m$
   Now, we can prove $F_r F_{n+r-1} - F_{r-1} F_{n+r} = (-1)^{r+1} F_n$

Proof : $F_r F_{n+r-1} - F_{r-1} F_{n+r}$
   $= F_r F_{n+r-1} - F_{r-1} (F_{n+r-1} + F_{n+r-2})$
   $= -F_{r-1} F_{n+r-2} + F_{r-2} F_{n+r-1}$
   $= -F_{r-1} F_{n+r-2} + F_{r-2} (F_{n+r-2} + F_{n+r-3})$
   $= F_{r-2} F_{n+r-3} - F_{r-3} F_{n+r-2}$
   In this way, we get

---

   $(-1)^r F_{r-r} F_{n+1} + (-1)^{r-1} F_{r-(r-1)} F_{n+r-r}$
   $= (-1)^{r-1} F_n$.
   Hence, proved.

   $\therefore \sum_{m = m+r}^{n = n+r} = \frac{(-1)^{r-1} (F_n - F_{m-r}) + (F_{n+r} - F_m)}{F_r + 2 F_{r-1} - (1 + (-1)^r)}$

   Putting $m=r$, we get
   $S_r = F_r + F_{2r} + \dots + F_{rk} = \frac{(-1)^{r-1} F_{rk} + F_{r(k+1)} - F_r}{F_r + 2 F_{r-1} - (1 + (-1)^r)}$

   Finding sum of series $S = F_m - F_{m+r} + F_{m+2r} - \dots F_n$
   Case I when r is odd,
   We know, $F_1 = 1, F_0 = 0$.
   $\therefore F_{-1} = F_1 - F_0 = 1$, $F_{-2} = F_0 - F_{-1} = 0 - 1 = -1$
   $F_{-3} = F_{-1} - F_{-2} = 1 - (-1) = 2$ and so on.
   $\therefore F_{-r} = (-1)^{r-1} F_r$

   $\therefore$ If r is odd, $F_{-(m+r)}$ and $F_{-m}$
   will have opposite signs.
   Hence, if m is odd,
   $S = F_{-m} + F_{-m-r} + F_{-m-2r} + \dots F_{-n}$
   It is similar to the above formula. So in the
   formula if we put $n=-m$, $m=-n$, we get
   $S = \frac{(-1)^{r+1} (F_{-m} - F_{-n-r}) + (F_{-m+r} - F_{-n})}{F_r + 2 F_{r-1} - (1 + (-1)^r)}$

   (1) In all the above formulas, $r \neq 0$
   If $r=0$, $S = F_m + \dots + F_m$ (n terms) $= n F_m$

Putting $F_{-k} = (-1)^{k-1} F_k$ in each place
   and simplifying, we finally get
   $S = \frac{(F_m - F_{m-r}) + (-1)^{m-n} (F_{n+r} - F_n)}{F_r + 2 F_{r-1}}$

Case II : when r is even.
   In this case, above method cannot be
   applied.
   Let $r=2a$.
   $S = F_m - F_{m+2a} + F_{m+4a} - \dots + (-1)^n F_{m+2na}$
Let n be odd.
   $\therefore S = F_m + F_{m+2r} + \dots + F_{m+r(n-1)}$
   $- (F_{m+r} + F_{m+3r} + \dots + F_{m+nr})$
   [the start of a line is struck out on the page here] let $k = F_{2r} + 2F_{2r-1} - (1+(-1)^{2r})$ [the indices in this line are small and hard to read]
   $= (-1)^{2r-1} \frac{(F_{m+r(n-1)} - F_{m-2r}) + (F_{m+r(n+1)} - F_m)}{k}$
   $- (-1)^{2r-1} \frac{(F_{m+rn} - F_{m-r}) + (F_{m+r(n+2)} - F_{m+r})}{k}$
   ~~$= \frac{F_{m-r} - F_{m+r(n-1)} + F_{m+r} - F_{m+r(n+1)}}{\dots}$~~ [struck out on the page]
   $= \frac{F_{m-2r} - F_{m+r(n-1)} + F_{m+r(n+1)} - F_m + F_{m+rn} - F_{m-r} + F_{m+r} - F_{m+r(n+2)}}{k}$
   Putting $n = m+rn$, so that n of the R.H.S $= \frac{n-m}{r}$,

> **[Note]** The letter n is used for two things in this line: on the right it is the number of steps (as above), on the left and from here on it is the index of the last term.

   $S = \frac{F_{m-2r} - F_{n-r} + F_{n+r} - F_m + F_n - F_{m-r} + F_{m+r} - F_{n+2r}}{k}$
   $= \frac{(F_{m-2r} - F_{m-r} + F_{m+r} - F_m) - (F_{n-r} - F_n - F_{n+r} + F_{n+2r})}{k}$ ...(i)

   When $\frac{n-m}{r}$ is even,
   $S = F_m + F_{m+2r} + \dots + F_n$
   $- (F_{m+r} + F_{m+3r} + \dots + F_{n-r})$
   $= (-1)^{2r-1} \frac{(F_n - F_{m-2r}) + (F_{n+2r} - F_m)}{k}$
   $- (-1)^{3r-1} \frac{(F_{n-r} - F_{m-r}) + (F_{n+r} - F_{m+r})}{k}$

> **[Note]** The exponent should be $2r-1$ as in the line before (on the page it can be read either way). As r is even here, the value is the same.

   $= \frac{F_{m-2r} - F_n + F_{n+2r} - F_m + F_{n-r} - F_{m-r} + F_{m+r} - F_{n+r}}{k}$
   $= \frac{(F_{m-2r} - F_{m-r} - F_m + F_{m+r}) + (F_{n-r} - F_n - F_{n+r} + F_{n+2r})}{k}$
   ... (ii)

Combining (i) and (ii), we get
   $S = \frac{(F_{m-2r} - F_{m-r} - F_m + F_{m+r}) + (-1)^{\frac{n-m}{r}} (F_{n-r} - F_n - F_{n+r} + F_{n+2r})}{F_r + 2 F_{r-1} - (1+(-1)^r)}$

> **[Note]** The denominator is the one for the common difference r; (i) and (ii) have k, the one for 2r: $F_{2r} + 2F_{2r-1} - (1+(-1)^{2r})$. With the denominator written here the formula fails: m = 1, r = 2, n = 5 gives S = 4, numerator 20, denominator 1.

   This eq$^n$ is also satisfied whether r is even
   or odd ($r \neq 0$)
   If $r=0, S = F_m - F_m + F_m - \dots$ to n terms
   If n is even, $S=0$,
   else, n is odd, $S=F_m$

**An important theorem:**
   $T.P.$
   $F_m = F_r F_{m-r+1} + F_{r-1} F_{m-r}$
   L.H.S
   $F_m = F_{m-1} + F_{m-2}$
   $= F_{m-2} + F_{m-2} + F_{m-3} = 2 F_{m-2} + F_{m-3}$
   $= F_{m-3} + 2 F_{m-3} + 2 F_{m-4} = 3 F_{m-3} + 2 F_{m-4}$
   In this way, we get
   $F_m = F_r F_{m-r+1} + F_{r-1} F_{m-r} \dots (i)$

   In the similar way, we can prove,
   $F_m = (-1)^{r-1} (F_r F_{m+r+1} - F_{r+1} F_{m+r}) \dots (ii)$

In (i) if we put $r = \frac{m+1}{2}$, we get
   $F_m = (F_{\frac{m+1}{2}})^2 + (F_{\frac{m-1}{2}})^2$ if m is odd.

   and if $r = \frac{m}{2}$, we get
   $F_m = F_{\frac{m}{2}} (F_{\frac{m}{2}+1} + F_{\frac{m}{2}-1})$ if m is even.
   $= F_{\frac{m}{2}} (F_{\frac{m}{2}} + 2 F_{\frac{m}{2}-1})$
   $= (F_{\frac{m}{2}})^2 + 2 F_{\frac{m}{2}} F_{\frac{m}{2}-1} + (F_{\frac{m}{2}-1})^2 - (F_{\frac{m}{2}-1})^2$
   $= (F_{\frac{m}{2}} + F_{\frac{m}{2}-1})^2 - (F_{\frac{m}{2}-1})^2$
   $= (F_{\frac{m}{2}+1})^2 - (F_{\frac{m}{2}-1})^2$

Corr (1) $S = (F_1)^2 + (F_2)^2 + (F_3)^2 + \dots + (F_{2n})^2$ can be
   found out by applying (1).
   $\because F_1^2 + F_2^2 = F_3$, $F_3^2 + F_4^2 = F_7$ and so on.
   $\therefore S = F_3 + F_7 + F_{11} + \dots + F_{4n-1}$
   $= \frac{F_{4n+2} + F_{4n} - 1}{5}$ ...(iii) [the "− 1" is written low, level with the subscript, and can also be read $F_{4n-1}$; only $F_{4n} - 1$ is right]

   By adding $(F_{2n+1})^2$, we get $S = F_1^2 + \dots + (F_{2n+1})^2$
   $= \frac{F_{4n+2} + F_{4n} - 1 + (F_{2n+1})^2 \cdot 5}{5}$
   [a line is struck out on the page here]

(2) If we put $r=a, m-r+1=b$ in (i), we get
   $F_{a+b-1} = F_a F_b + F_{a-1} F_{b-1}$

**Proof:**
   If P is prime and $P \neq 5$
   $F_{P-1} R_P = 1 \text{ or } 0$
   Let $F_{P-1} R_P = R$ $\therefore F_{P+1} R_P = 1 - R$ ($\because P = F(F_{P+1} + F_{P-1} - 1)$)

   Now, by eq$^n$ (i),
   $F_1 = F_r F_{2-r} + F_{r-1} F_{1-r}$
   $\Rightarrow 1 = (-1)^{r-1} F_r F_{r-2} - (-1)^{r-1} (F_{r-1})^2$
   $\Rightarrow (-1)^{r-1} = F_r F_{r-2} - (F_{r-1})^2$
   $\Rightarrow (F_{r-1})^2 = F_r F_{r-2} + (-1)^r$

   Putting $r = P+1$, we get
   $F_{P-1} F_{P+1} + 1 = (F_P)^2$
   $\therefore (F_{P-1} F_{P+1} + 1) R_P = (F_{P+1} - F_{P-1})^2 R_P$
   $\Rightarrow (R(1-R) + 1) R_P = (1-2R)^2 R_P$
   $\Rightarrow (R-R^2+1) R_P = (1 + 4R^2 - 4R) R_P$
   $\Rightarrow (5R - 5R^2) R_P = 0$
   $\Rightarrow R - R^2 = 0$ or $P=5$
   $\Rightarrow R(1-R) = 0$
   $\therefore R=0, \text{ or } R=1$ when $P \neq 5$
   Hence, proved.

   $\dots$ Now, $F_{m+2P} R_P = \dots$
   Now,
   $F_{2P} = (F_{P+1})^2 - (F_{P-1})^2$
   $\Rightarrow F_{2P} R_P = R^2 - (1-R)^2$

> **[Note]** Two signs: with $R = F_{P-1} R_P$ and $F_{P+1} R_P = 1-R$ this is $(1-R)^2 - R^2 = 1 - 2R$, and $F_P R_P = 1 - 2R$ too. The slips cancel; the conclusion $F_{2P} R_P = F_P R_P$ is right.

   $= 2R-1$
   $= F_P R_P$

   $P = F(F_{P-1}) \Rightarrow$ If $F_P R_P = 1 = F_1 R_P$ then $F_m R_P = F_{m+P-1} R_P = F_{m+n(P-1)} R_P$
   If $P = F(F_{P+1}) \Rightarrow F_P R_P = -1 = -F_1 R_P$, $F_{P+2} R_P = -F_1 R_P$
   then $F_m R_P = F_{m+n(2P+2)} R_P = F_{m+2n(P+1)} R_P$
   where n is any integer.
   Now, $F_m + F_{m+P} = \frac{(-1)^{P+1} (F_{m+P} - F_{m-P}) + (F_{m+2P} - F_m)}{F_{P+1} + F_{P-1} - (1+(-1)^P)}$
   $\Rightarrow (F_m + F_{m+P}) R_P = \frac{(F_{m+2P} + F_{m+P} - F_m - F_{m-P}) R_P}{(F_{P+1} + F_{P-1}) R_P}$
   $= (F_{m+2P} + F_{m+P} - F_m - F_{m-P}) R_P$ ($\because (F_{P+1} + F_{P-1}) R_P = 1$)

   $\Rightarrow 2 F_m R_P = (F_{m+2P} - F_{m-P}) R_P$
   Let $m < P$, $\because$ If $m > P$, $F_m R_P = F_{m-k} R_P$
   where k is one of the above.
   $\Rightarrow 2 F_{m} R_P = (F_{m+2P} + (-1)^{P-m} F_{P-m}) R_P$
   $= (F_{m+2P} + (-1)^{m-1} F_{P-m}) R_P$

   Now $F_{m+2P} R_P = F_{m+2P-2(P \pm 1)} R_P$ (Acc. as $P=F(F_{P \pm 1})$)
   $= F_{m \mp 2} R_P$
   $\therefore (2 F_m - F_{m \mp 2}) R_P = (-1)^{m-1} F_{P-m} R_P$
   which on simplification gives,
   $\pm F_{m \pm 1} R_P = (-1)^{m-1} F_{P-m} R_P$
   Putting $m = P-m$, we get
   P.T.O

$(-1)^m F_m R_P = \pm F_{P-m \pm 1} R_P$, according as
   $P = F(F_{P \pm 1})$
   When $P = F(F_{P+1})$ and $P \le m \le 2P$ then
   ~~$F_m R_P = - F_{m-P \pm 1} R_P$. If $m = P+k$, $0 < k < P$, then $F_{P+k} R_P = -F_{k+1} R_P$~~ [struck out on the page]
   $F_m R_P = -F_{m-P-1} R_P$ (can be obtained by not changing $F_{m-P}$ to $(-1)^{m-1} F_{P-m}$)
   If $m = P+k, 0 < k < P$, then
   $F_{P+k} R_P = -F_{k-1} R_P$

**General condition for a no. to be a term of General Fibonacci series.**
   We know, if a and b are consecutive terms
   of the series, $a(a+b) - b^2 = \pm 1$
   $\Rightarrow a^2 + ab - b^2 \mp 1 = 0$
   $\Rightarrow a = \frac{-b + \sqrt{b^2 + 4b^2 \pm 4}}{2}$ (only + since a and b are positive)
   $\Rightarrow a = \frac{\sqrt{5b^2 \pm 4} - b}{2}$

   Since a and b $\in W$, $\sqrt{5b^2 \pm 4} \in W$.
   This is the required condition.
   Hence, if a is any no. such that $5a^2 \pm 4$ is a
   perfect square, a is a term of General fibonacci
   series.

Now, $(-1)^m F_m R_P = \pm F_{P \pm 1 - m} R_P$
Putting $m = \frac{P \pm 1}{2}$, we get
$(-1)^{\frac{P \pm 1}{2}} F_{\frac{P \pm 1}{2}} R_P = \pm F_{\frac{P \pm 1}{2}} R_P$
Hence, Either, $F_{\frac{P \pm 1}{2}} R_P = 0 \Rightarrow P = F(F_{\frac{P \pm 1}{2}})$
or $(-1)^{\frac{P \pm 1}{2}} = \pm 1$
i.e. either, $(-1)^{\frac{P+1}{2}} = 1$
or, $(-1)^{\frac{P-1}{2}} = -1 \Rightarrow (-1)^{\frac{P+1}{2}} = 1 \Rightarrow 4 = F(P+1)$
$\therefore$ If $4 \neq F(P+1)$, [$\Rightarrow 4 = F(P-1)$, written below the line] $P = F(F_{\frac{P \pm 1}{2}})$ as obtained earlier.
$\therefore$ If $4 = F(P-1)$, and $P = F(F_k)$ then
$k = F(\frac{P \pm 1}{2})$
Conversely, If $4 = F(P-1)$, then $P = F(k)$ only if

> **[Note]** "$P = F(k)$" stands for $P = F(F_k)$. As stated for any k the last two sentences are false: $13 = F(F_{14})$ and $4 = F(12)$, yet 14 is a factor of neither 6 nor 7. They hold for the least k with $P = F(F_k)$.

$k = F(\frac{P \pm 1}{2})$

   Now, we know If P is a prime no. then
   $P = F(F_P \pm 1)$ [the "± 1" is written level with the subscript and can also be read $F_{P \pm 1}$]
   Now, if $P_1 = F(F_P)$, $P_1 \in Prime$ then
   $P = F(P_1 \pm 1)$ (Here $\pm$ does not depend on $F_P R_P$)

> **[Note]** An exception is not stated: $5 = F(F_5)$, and 5 is a factor of neither 4 nor 6. For $P_1 \neq 5$ the statement is true.

   [two lines are struck out on the page here]
   Now, $P_1 = F(F_{Pq})$ ($\because P_1 = F_P$)
   $\because P = F(P_1 \pm 1) \Rightarrow P = F(\frac{P_1 \pm 1}{2})$ ($\because P_1 \pm 1$ is even)

$\therefore P_1 = F(F_{\frac{P_1 \pm 1}{2}})$
   $\therefore 4 = F(P_1 - 1)$

> **[Note]** This step uses the converse of what was shown above ("either $P = F(F_{\frac{P \pm 1}{2}})$ or $4 = F(P+1)$"). The converse is true, but its proof is not on the page.

   If $P_1, P_2$ etc. are the prime factors of $F_P$,
   $4 = F(P_1-1) = F(P_2-1) \dots$
   $\therefore 4 = F(F_P - 1)$, if P is prime.
   We know R-series of 4 in Fibonacci nos is
   1, 1, 2, 3, 1, 0, 1, 1
   $\therefore F_k R_4 = F_{k+6} R_4$
   where $F_1, F_2$ and $F_5$ gives remainder 1 and where
   $F_{1+6k}$ and $F_{5+6k}$ are odd terms. $\therefore$ Any
   prime no. must be of the form $1+6k$ or $5+6k$.
   exception : 3

> **[Note]** 2 is also a prime not of the form $6k \pm 1$; the argument is about odd terms.

**Proposition:** If a be any no. prime or non-prime
   then there must be a no. k such that
   $a = F(F_k)$ and there will be another no. $k_1$ such
   that $F_m R_a = F_{m+nk_1} R_a$ and $k = F(k_1)$

Proof of the $2^{nd}$ half :-
   i.e. T.P if $a = F(F_k)$, there's another no. $k_1$
   such that $k = F(k_1)$ and $F_m R_a = F_{m+nk_1} R_a$

Proof - $a = F(F_k) \therefore F_k R_a = 0$
   Now, let $F_{k-1} R_a = b_1 \therefore F_{k+1} R_a = b_1$, $F_{k+2} R_a = b_1$
   and hence $F_{k+m} R_a = b_1 F_m R_a$
   $\Rightarrow F_{2k-1} R_a = b_1 F_{k-1} R_a = b_1^2 R_a$
   Let $b_1^2 R_a = b_2$.

   If $b_2 = 1$, then $F_{2k+1} R_a = 1$, $F_{2k+2} R_a = 1 = F_2 R_a$
   $\therefore k_1 = 2k$ and $F_m R_a = F_{m+2kn} R_a$
   If $b_2 \neq 1$, $b_1 \neq b_2$ ($\because$ If $b_1 = b_2 = b_1^2 R_a$
   $\Rightarrow b_1 (b_1 - 1) R_a = 0$
   or $b_1=0$ as $b_1 \neq 1$)

> **[Note]** For a composite a, a product can leave the remainder 0 when neither factor does ($3^2 R_6 = 3$). Here the step is saved by $b_1^2 R_a = \pm 1$ (from $F_{k-1} F_{k+1} - F_k^2 = \pm 1$), which the notebook does not state. The same fact is what makes the remainders in the next lines all different.

   $\therefore$ The same process will continue till
   $b^n R_a = 1$
   $\because 1 \le b_1 < a$, and every time a different
   remainder occurs, a time must come when
   $F_{nk-1} R_a = 1$. In that case $k_1 = nk$
   and $F_m R_a = F_{m+nkt} R_a$, where t is any integer.
   Hence, proved.

Proof of the $1^{st}$ half :
   i.e. There must be a no. k corresponding to the
   given no. 'a' such that $a = F(F_k)$
   Three cases may arise.
   Case I : If a is prime,
   We already know, $a = F(F_{P \pm 1})$. Hence, proved.

> **[Note]** The result cited is for $P \neq 5$: $5 = F(F_5)$, and 5 is a factor of neither $F_4$ nor $F_6$. Cases II to IV inherit the gap (the same as in Volume 1, §6.6).

   Case II : If $a = p_1 p_2 p_3 \dots p_n$, where $p_1, p_2, p_3$ etc. are
   different prime nos. with no repetitions.
   Here, $p_1 = F(F_{p_1 \pm 1})$, $p_2 = F(F_{p_2 \pm 1})$ etc.
   $\therefore a = F(F_{(p_1 \pm 1)(p_2 \pm 1)(p_3 \pm 1) \dots (p_n \pm 1)})$
   Hence, proved.


**Case III :- If $a = P^n$, $n$ is any whole no. $P \in Prime$**
Let $P = F(F_k)$, $k = P+1 \text{ or } P-1$.
and $n=2$. $\therefore a=P^2$
We can prove $P^2 = F(F_{Pk})$ as follows.
we have $F_{Pk} = F_k ( c^{P-1} - (-1)^k c^{P-3} \cdot {}^{P-2}C_1 + \dots )$
$\because$ k is even, $-(-1)^k = -1$
$c = F_{k-1} + F_{k+1}$.
$\Rightarrow c R_P = F_{k-1} R_P + F_{k+1} R_P$
If $k=P-1$, $c R_P = 1+1=2$,
$k=P+1$, $c R_P = -1-1=-2$.
$\therefore \frac{F_{Pk}}{F_k} R_P = ((\pm 2)^{P-1} - {}^{P-2}C_1 (\pm 2)^{P-3} + \dots ) R_P$
$= (2^{P-1} - {}^{P-2}C_1 \cdot 2^{P-3} + {}^{P-3}C_2 \cdot 2^{P-5} - \dots)$
($\because P-1, P-3, \dots$ are even)

We can prove that m being any no.,
$(2^{m-1} - {}^{m-2}C_1 2^{m-3} + \dots = m)$
$\therefore \frac{F_{Pk}}{F_k} R_P = P R_P = 0$
$\therefore P = F(\frac{F_{Pk}}{F_k}) \Rightarrow P^2 = F(F_{Pk})$ ($\because P = F(F_k)$)
$\because F_{k-1} R_P = \pm 1$, $F_{nk-1} R_P = (\pm 1)^n$ as proved earlier -
$\therefore F_{P^2k} = F_{Pk} ( c^{P-1} - c^{P-3} \cdot {}^{P-2}C_1 + \dots )$
where $c R_P = F_{Pk-1} R_P + F_{Pk+1} R_P$
$= \pm 2$

The rest proof is similar.
$\therefore P^3 = F(F_{P^2k})$
Let us prove now that if $P^n = F(F_{P^{n-1}k})$
then $P^{n+1} = F(F_{P^nk})$
We have $\frac{F_{P^n k}}{F_{P^{n-1}k}} R_P = (c^{P-1} - {}^{P-2}C_1 c^{P-3} + \dots) R_P$
where $c = F_{nk-1} R_P + F_{nk+1} R_P$
$= (\pm 1)^n \cdot 2$
The rest proof being similar.
$\therefore P = F(\frac{F_{P^nk}}{F_{P^{n-1}k}})$
$\Rightarrow P^{n+1} = F(F_{P^nk})$
Hence, proved.

**Case IV : If $a = P_1^{e_1} \cdot P_2^{e_2} \dots P_n^{e_n}$**
The proof is similar to that of Case II.
Hence for all numbers, the proposition is proved.

**Note (1)** In Case III, if P=2, the proof is slightly different.
$\because c R_2 = \pm 2 R_2 = 0$,
$\Rightarrow 2^n = F(F_{2^{n-1}k})$, the rest proof being similar.

(2) In proving the first half we saw if $a = F(F_k)$
there's another no. say $k_1$ such that $k=F(k_1)$
and $F_{k_1+1} R_a = 1$.
i.e. if $F_{k-1} R_a = b$, $F_{k_1-1} R_a = F_{nk-1} R_a = b^n R_a$
We can however prove if $b^n R_a = 1$,
$1 \le n \le 2$. i.e. $b^2 R_a = 1$
or $a = F(b^2-1)$
Proof: Let $a = p_1^{e_1} \cdot p_2^{e_2} \dots p_m^{e_m}$, ($p_1, p_2 \dots p_m$) $\in$ Prime.
Hence we can write, $a = P_1 c_1 = P_2 c_2 = P_3 c_3 = \dots P_m c_m$
$\therefore$ If $a = F(F_k)$, $P_1 = F(F_{k_1})$, $P_2 = F(F_{k_2}) \dots$ etc.
then $k_1, k_2, \dots k_m = F(k)$
Now, $\because P_1, P_2 \dots P_m$ are prime,
$F_{k_1-1} R_{P_1} = \pm 1$, $F_{k_2-1} R_{P_2} = \pm 1$ and so on.
$\therefore F_{k-1} R_{P_1} = \pm 1$, $F_{k-1} R_{P_2} = \pm 1$ and so on ($\because k_1, k_2 \dots = F(k)$ $\therefore F_{k-1} R_{P_r} = (\pm 1)^n = \pm 1$)
Let $F_{k-1} R_a = b$
$\Rightarrow F_{k-1} = aq+b$
But We have, $(P_1, P_2 \dots P_m) = F(aq + b \pm 1)$
$\Rightarrow (P_1, P_2 \dots P_m) = F(b \pm 1)$
where + or - may be different for each P.
But together, $(P_1 P_2 \dots P_m) = F(b^2-1)$
or $a = F(b^2-1)$
$\Rightarrow a = F(F_{2k-1} - 1)$ ($\because F_{2k-1} R_a = b^2$)
$\Rightarrow F_{2k-1} R_a = 1$
Hence, proved.
$\therefore F_m R_a = F_{m+2kn} R_a$, where $a=F(F_k)$.

> **[Note]** False for odd k: $13 = F(F_7)$, $F_6 = 8$ and $8^2 R_{13} = 12$. In general $b^2 R_a$ is the remainder of $(-1)^k$. In the proof, "together" passes from each prime factor dividing $b^2 - 1$ to a dividing it, which does not follow when a prime factor is repeated; and $F_{k_i - 1} R_{P_i} = \pm 1$ fails for $P_i = 5$ (the Exception below).

[written in the top margin of the next page: $\therefore F_{2k_1-1} R_5 \neq 1$]
**Exception :-** If $P_1 = 5$, we get $F_{k_1-1} R_{P_1} = 3$. But
since for other prime factors say $P_2$, $k_2$ is even
$\therefore F_{k-1} R_5 = \pm 1$ as $3^{2a} R_5 = \pm 1$
Rest proof is similar.
But since $2 = F(F_3)$ and 3 is odd only
$F_{k-1} R_{10} \neq 1$ $\therefore$. But for all other nos. the result is true.

> **[Note]** Not for all others: for $a = 25$ the rule of the Corr. below gives $k = 25$; $25 = F(F_{25})$ and $F_{51} R_{25} = 24$. The exceptions are all $a = 5^f$ and $a = 2 \cdot 5^f$.

$\star$ **Hence the modified statement of the proposition is that** for 'a' being any no. prime or non-prime, there exists another no. k such that $a = F(F_k)^*$ and $F_m R_a = F_{m+2nk} R_a^*$ where m and n are any whole no. or integer. (Exception - 5, 10)

**Corr.** If $a = p_1^{e_1} p_2^{e_2} \dots p_m^{e_m}$, $(p_1, p_2 \dots p_m)$ $\in$ Prime and different
then $k = p_1^{e_1-1} p_2^{e_2-1} \dots p_m^{e_m-1} \cdot \text{LCM} (k_1, k_2 \dots k_m)$
$= a \cdot \frac{\text{LCM}(k_1, k_2 \dots k_m)}{p_1 p_2 \dots p_m}$
where $p_r = F(F_{k_r})$
**Corr (2) :** $\because C_a = \frac{a (P_1-1)(P_2-1) \dots (P_m-1)}{P_1 P_2 \dots P_m}$
Hence if $k_1 = P_1-1, k_2 = P_2-1$ and so on, then
$k = F(C_a)$

* $\star$ If a is prime, $k = a \pm 1$ even if
$a = F_{\frac{a \pm 1}{n}}$, otherwise $F_m R_a \neq F_{m+2nk} R_a$

**Theorem:** We know that $P = F(F_{P \pm 1})$. We can show that only if ${}^P R_{10} = \pm 1$, $P = F(F_{P-1})$. Otherwise $P=F(F_{P+1})$. The converse is also true, i.e. if ${}^P R_{10} = \pm 1$, $P = F(F_{P-1})$.

~~$F_a F_{a+2k} - (F_{a+k})^2 = (-1)^{a+k} F_k$~~ [struck out on the page]
$F_1^2 + F_2^2 + F_3^2 + \dots + F_k^2 = F_k F_{k+1}$

**Proof :-** We have $F_1^2 + F_2^2 = 1+1=2 = F_2 F_3$.
Thus it is true for $k=2$.
Let's assume it is true for k.
$\therefore F_1^2 + F_2^2 + \dots + F_k^2 = F_k F_{k+1}$
$\therefore F_1^2 + F_2^2 + \dots + F_k^2 + F_{k+1}^2$
$= F_k F_{k+1} + F_{k+1}^2$
$= F_{k+1} (F_k + F_{k+1})$
$= F_{k+1} F_{k+2}$
Thus if for k it's true, it's true for k+1.
Again $F_1^2 + \dots + F_{k-1}^2 = F_k F_{k+1} - F_k^2$
$= F_k (F_{k+1} - F_k)$
$= F_{k-1} F_k$
and it's also true for k-1.
Since for k=2, it is true, it is true for all integers. Hence proved.

**Alternative proof.**
Let $S = F_1^2 + \dots + F_k^2$
$\therefore 2S = F_1^2 + (F_1^2 + F_2^2) + (F_2^2 + F_3^2) + \dots + (F_{k-1}^2 + F_k^2) + F_k^2$
$= 1 + F_3 + F_5 + \dots + F_{2k-1} + F_k^2$
$= F_1 + F_3 + \dots + F_{2k-1} + F_k^2$
$= F_{2k} + F_k^2$
$= F_k (F_k + F_{k-1} + F_{k+1})$
$= 2 F_k F_{k+1}$
$\therefore S = F_k F_{k+1}$.
Hence proved.

To prove that if a is any no. such that $5a^2 \pm 4$ (one) is a perfect square then a is a term of General fibonacci series.
**Proof:** We already saw the converse to be true.
i.e. If a is a fibonacci element, $5a^2 \pm 4$ is perfect square. In that case, for the next term of the series say b,
$5b^2 \mp 4$ (not $\pm$) is a perfect square.
of course that's because, $a(a+b) - b^2 = \pm 1$
$\therefore b = \frac{a + \sqrt{5a^2 \pm 4}}{2}$ ... (i)
and $a = \frac{-b + \sqrt{5b^2 \mp 4}}{2}$ ... (ii)
$\therefore$ If a being a whole no., $5a^2 \pm 4$ is a perfect square, then a can be expressed as in (ii)

where b is (i) $\therefore$ let $5a^2 \pm 4 = k^2$
$\therefore b = \frac{a+k}{2}$
and $5b^2 \mp 4$ is a perfect square
again say $k_1^2 \therefore a = \frac{k_1-b}{2}$
Now let c be a no. such that
$b(b+c) - c^2 = \mp 1$
$\therefore c = \frac{b + \sqrt{5b^2 \mp 4}}{2}$
$= \frac{b+k_1}{2}$
Clearly, $a+b = \frac{k_1-b}{2} + b = \frac{k_1+b}{2} = c$
$\therefore a, b, c$ constitute a fibonacci series.
Hence we see if for a no. b, $5b^2 \pm 4 = k_1^2, k_1 \in W$, then for $a = \frac{k_1-b}{2}$, $5a^2 \mp 4 = k^2, k \in W$, and b, a, b-a etc. are terms of fibonacci series.
Since $1, 1, 2, \dots$ satisfy $5a^2 \pm 4 = k^2$, so a, b must be in that series only.

> **[Note]** This last step is asserted. It needs that b, a, b − a, … stay whole and decrease, and that the descent can end only at the start of the Fibonacci series (the same gap as in Volume 1, §6.11).

Hence proved.

**Generalisation of Fibonacci series**
We know in the fibonacci series, for $F_0=0, F_1=1$ and $F_m = F_{m-1} + F_{m-2}, m > 1$.
Now we define a new series such that $F_0=0, F_1=1$, and $F_m = a F_{m-1} + F_{m-2}$, for $m > 1$
Obviously, for a=1, the series becomes the General Fibonacci series. lets denote this series by $F^a$-series and its elements by $F^a_n$ where $F^a_n$ is the $n^{th}$ element.*
Now, we see
$F^a_0 = 0, F^a_1 = 1 \Rightarrow F^a_2 = a, F^a_3 = a^2+1$, $\dots$
a is called the generator of the series.
Again, $F^a_1 = a \cdot F^a_0 + F^a_{-1}$
or $F^a_{-1} = 1$
Similar $F^a_{-2} = -a, F^a_{-3} = a^2+1 \dots$
We can easily say that
$F^a_{-n} = (-1)^{n-1} F^a_n$

Here $G_a = Lt_{n \to \infty} \frac{F_n}{F_{n-1}} = \frac{a + \sqrt{a^2+4}}{2}$

> **[Note]** True for a > 0. For a negative generator the ratio tends to the other root: for a = −1 it tends to $-\frac{1+\sqrt{5}}{2}$.

Proof: When $n \to \infty$, $\frac{F_n}{F_{n-1}} \to \frac{F_{n+1}}{F_n}$
Let $\frac{F_{n+1}}{F_n} = x$
* When a doesn't change in a theorem, $F^a_n$ can be simply written as $F_n$.

$\Rightarrow \frac{a F_n + F_{n-1}}{F_n} = x$
$\Rightarrow a + \frac{F_{n-1}}{F_n} = x$
when $n \to \infty$, $a + \frac{1}{x} = x$
or $x^2 - ax - 1 = 0$
or, $x = G = \frac{a + \sqrt{a^2+4}}{2}$
$\therefore G^2 = aG + 1$
We can prove that
$G^n = F_n G + F_{n-1}$, $n \in Z$
Proof: We know, $G^1 = F_1 G + F_0$ ($\because F_1=1, F_0=0$)
and $G^2 = aG + 1$
$= F_2 G + F_1$ ($\because F_2=a, F_1=1$)
$\therefore$ For $n=1, 2$, it is true.
Let's assume for $n=m$, it is true
$\therefore G^m = F_m G + F_{m-1}$
or $G^{m+1} = F_m G^2 + F_{m-1} G$
$= F_m (aG+1) + F_{m-1} G$
$= G (a F_m + F_{m-1}) + F_m$
$= G \cdot F_{m+1} + F_m$ ($\because F_{m+1} = a F_m + F_{m-1}$)
$\therefore$ If $P(m)$ is true, $P(m+1)$ is true.
Again $G^{m-1} = F_m + \frac{F_{m-1}}{G}$
Now, $\frac{1}{G} = G-a$ ($\because G^2 = aG+1 \Rightarrow G-a = 1/G$)

$\therefore G^{m-1} = F_m + F_{m-1} (G-a)$
$= F_m + F_{m-1} G - F_{m-1} a$
$= F_{m-1} G + F_{m-2}$ ($\because F_m = a F_{m-1} + F_{m-2}$)
$\therefore P(m-1)$ is also true.
$\therefore P(n)$ is true for all $n \in Z$

Now, $F_n = \frac{1}{\sqrt{a^2+4}} (G^n + (-1)^{n+1} G^{-n})$
Proof: R.H.S
$= \frac{1}{\sqrt{a^2+4}} (F_n G + F_{n-1} + (-1)^{n+1} (F_{-n} G + F_{-n-1}))$
$= \frac{1}{\sqrt{a^2+4}} (F_n G + F_{n-1} + (-1)^{n-1} (-1)^{n-1} (F_n G - F_{n+1}))$
$= \frac{1}{\sqrt{a^2+4}} (F_n G + F_{n-1} + F_n G - F_{n+1})$
$= \frac{1}{\sqrt{a^2+4}} (2 F_n G - (F_{n+1} - F_{n-1}))$
$= \frac{1}{\sqrt{a^2+4}} (2 F_n G - a F_n)$
$= \frac{F_n (2G-a)}{\sqrt{a^2+4}}$
$= \frac{F_n}{\sqrt{a^2+4}} (a + \sqrt{a^2+4} - a)$ ($\because 2G - a = a + \sqrt{a^2+4} - a = \sqrt{a^2+4}$)
$= F_n = L.H.S$
Hence proved.

$$
\therefore G = \frac{a + \sqrt{a^2+4}}{2}, \quad \frac{1}{G} = G-a = \frac{\sqrt{a^2+4}-a}{2}
$$

$$
\therefore -\frac{1}{G} = \frac{a-\sqrt{a^2+4}}{2}
$$

$$
\therefore F_n = \frac{1}{\sqrt{a^2+4}} \left( \left( \frac{a+\sqrt{a^2+4}}{2} \right)^n - \left( \frac{a-\sqrt{a^2+4}}{2} \right)^n \right)
$$

let $k = b^2 = a^2+4$

$$
F_n = \frac{1}{b} \left[ \left( \frac{a+b}{2} \right)^n - \left( \frac{a-b}{2} \right)^n \right]
$$

By simplifying separately for $n=2m$ and $n=2m+1$ and substituting value of $b$ in terms of $k$, we get

$$
F_{2m} = \frac{1}{2^{2m-1}} \left[ ^{2m}C_1 a^{2m-1} + ^{2m}C_3 a^{2m-3} k + ^{2m}C_5 a^{2m-5} k^2 + \dots + ^{2m}C_1 a k^{m-1} \right] \dots (i)
$$

and $F_{2m+1}$
$$
= \frac{^{2m+1}C_1 a^{2m} + ^{2m+1}C_3 a^{2m-2} k + \dots + k^m}{2^{2m}} \dots (ii)
$$
where $k=a^2+4$

---

## Analogy

Analogy is an English word which means to place the meaning of a certain thing onto another thing which are mutually comparable.

**Analogy between sets and number system.**
Here I shall define analogies between sets and number system.
The important terms of sets and their analogies are as follows:-

| Term in Set (cardinal nos.) | Analogy in no. sys. |
| :--- | :--- |
| 1) Union ($\cup$) <br> e.g. $n(A \cup B)$ | LCM <br> e.g. $LCM(a,b)$ |
| 2) Intersection ($\cap$) <br> e.g. $n(A \cap B)$ | HCF <br> e.g. $HCF(a,b)$ |
| 3) '+' for cardinal nos. <br> e.g. $n(A)+n(B)$ | '$\times$' multiply <br> e.g. $ab$ |
| 4) '-' <br> e.g. $n(A)-n(B)$ | '/' divide <br> e.g. $a/b$ |
| 5) Subtraction ($A-B$) <br> $= n(A-B)$ | $a / HCF(a,b)$ |
| 6) Subset <br> $A \subseteq B$ | Factor <br> $a = F(b)$ |

| Term in Set | Analogy in no. sys. |
| :--- | :--- |
| 7) Universal Set ($U$) <br> $A, B \subseteq U$ | A no. $M$ such that <br> $LCM(a,b) = F(M)$ |
| 8) Null set ($\phi$) | 1 |
| 9) Complement ($A^c$) | $M/A$ |
| 10) Elements of set | Prime factor of nos. |

[On the page item 7 is ringed, with a note written above it: "needs modification … In a later page".]

Based on the above analogies, these are some of the following results:-

1) $n(A \cup B) = n(A) + n(B) - n(A \cap B)$
   $\propto LCM(a,b) = \frac{a \cdot b}{HCF(a,b)}$

2) $n(A \cup B \cup C) = n(A) + n(B) + n(C) - n(A \cap B) - n(B \cap C) - n(C \cap A) + n(A \cap B \cap C)$
   $\propto LCM(a,b,c) = \frac{abc \cdot HCF(a,b,c)}{HCF(a,b) \cdot HCF(b,c) \cdot HCF(a,c)}$

In general,
$n(A_1 \cup A_2 \cup A_3 \cup \dots \cup A_n)$
$\propto 1 - (1-b_1)(1-b_2)\dots(1-b_n)$
where, $b_r \propto n(A_r)$,
$b_{r_1} b_{r_2} \propto n(A_{r_1} \cap A_{r_2})$,
$b_{r_1} b_{r_2} b_{r_3} \propto n(A_{r_1} \cap A_{r_2} \cap A_{r_3})$
and so on.
* Symbol for analogically equal is '$\propto$'

---

For e.g. $n(A_1 \cup A_2 \cup A_3)$
$\propto 1 - (1-b_1)(1-b_2)(1-b_3)$
$= b_1 + b_2 + b_3 - (b_1b_2 + b_2b_3 + b_1b_3) + b_1b_2b_3$
$\propto n(A_1) + n(A_2) + n(A_3) - (n(A_1 \cap A_2) + n(A_2 \cap A_3) + n(A_1 \cap A_3)) + n(A_1 \cap A_2 \cap A_3)$
which is same as above.

By analogically comparing we can derive same results for LCM also.

3) $n(A-B) = n(A) - n(A \cap B) = n(A \cup B) - n(B)$
   $\propto \frac{a}{HCF(a,b)} = \frac{LCM(a,b)}{b}$

4) ~~De Morgan's Laws~~ [struck out on the page]
   $(A \cup B) \cap C = (A \cap C) \cup (B \cap C)$
   $\propto HCF(LCM(a,b), c) = LCM(HCF(a,c), HCF(b,c))$

5) $(A \cap B) \cup C = (A \cup C) \cap (B \cup C)$
   $\propto LCM(HCF(a,b), c) = HCF(LCM(a,c), LCM(b,c))$

(4) and (5) are the distributive laws.

6) De Morgan's laws
(i) $(A \cup B)^c = A^c \cap B^c$
    $\propto \frac{M}{LCM(a,b)} = HCF(\frac{M}{a}, \frac{M}{b})$

(ii) $(A \cap B)^c = A^c \cup B^c$
    $\propto \frac{M}{HCF(a,b)} = LCM(\frac{M}{a}, \frac{M}{b})$

7) $A-B = A \cap B'$
   $\propto \frac{a}{HCF(a,b)} = HCF(a, \frac{M}{b})$

> **[Note]** With M only as in item 7 of the table ($LCM(a,b) = F(M)$) this is false: a = 4, b = 2, M = 8 gives 2 on the left and $HCF(4, 4) = 4$ on the right. It is true with the "Definition of M" just below ($HCF(M, ab) = LCM(a,b)$), which is the "modification" the note at item 7 points to.

**Definition of 'M' $\propto$ U**

$M$ is a no. bigger or equal to the nos. $a,b$ and others in context such that
$LCM(a,b, \dots) = F(M)$ and
$\frac{M}{LCM(a,b, \dots)} \to (a,b, \dots) \in P$ [one word is struck out before $(a,b,\dots)$, and the next line is struck out whole]
i.e.
$HCF(M, ab\dots) = LCM(a,b, \dots)$

---

**Difference bet. sets and no. system**
The major difference is that where a set can't contain one element more than once, a no. can contain one prime factor more than once. e.g. $A = \{a,b,a,c,d\}$ is same as $A=\{a,b,c,d\}$.
But $2 \times 3 = 6$ is not same as $2 \times 2 \times 3 = 12$.
Due to this very ambiguity, some of the operations on set are not satisfied analogically in no. system. For e.g. In sets, $(A-B) \cap (A \cap B) = \phi$, but in nos. $HCF(\frac{a}{HCF(a,b)}, HCF(a,b)) \neq 1$ always when $(HCF(a,b))^2 = F(a)$.

> **[Note]** A condition is missing: when $HCF(a,b) = 1$ the square is a factor of every a and the HCF in question is 1 (a = 2, b = 3). With $HCF(a,b) \neq 1$ added it is true.

But if $a, b$ are nos. such that all the prime factors are present only once in each, all the set operations will be valid in no. system.

$(A_1 \cup A_2 \cup \dots A_n) = U - (A_1 \cup A_2 \cup \dots \cup A_n)^c$
$= U - (A_1^c \cap A_2^c \cap \dots \cap A_n^c)$
$= U - (U-A_1) \cap (U-A_2) \cap \dots \cap (U-A_n)$
Now, $U \cap A = A$
$\therefore n(R.H.S) = n(A_1) + n(A_2) + \dots n(A_n) - (n(A_1 \cap A_2) + n(A_2 \cap A_3) + \dots) + \dots$

Which is equivalent to
$1 - (1-f_1)(1-f_2)\dots(1-f_n)$
where $f_{a_1} \cdot f_{a_2} \dots f_{a_m} = n(A_{a_1} \cap A_{a_2} \cap \dots A_{a_m})$

## Vectors

There are let two vectors in a plane, $A(a\hat{i}+b\hat{j})$ and $B(x\hat{i}+y\hat{j})$ such that $\vec{A}$ is fixed and $\vec{B}$ is variable such that $\vec{A} \cdot \vec{B} = k$ is constant.
$ax + by = k \dots (i)$
Now, further more, let $a, b, x$ and $y$ all be whole nos. Hence, $x$ and $y$ cannot assume all values, $a$ and $b$ being fixed.
From (i) we get
$y = \frac{k-ax}{b}$, $x = \frac{k-by}{a}$
$\Rightarrow b=F(k-ax)$, $a=F(k-by)$

let $(x_1, y_1)$ be other pair of components such that $ax_1 + by_1 = k$ and $(x_1, y_1) \in W$
$\therefore$ Subtracting the eq from (i) we get
$a(x-x_1) + b(y-y_1) = 0$
$\Rightarrow \frac{x-x_1}{b} = \frac{y_1-y}{a} \dots (ii)$

$\Rightarrow b = F(x-x_1)$, $a = F(y_1-y)$

> **[Note]** This needs $HCF(a,b) = 1$, which the section does not state: for a = b = 2, k = 4 both (2, 0) and (1, 1) are solutions, and 2 is not a factor of 2 − 1. The same condition is needed below for ${}^bN_a$.

$\therefore$ If we have a value of $x_1$, the other values can be expressed as $x+bq$, and corr. to this value of $x_1$, $y_1 = y-aq$, since as $x$ increases, $y$ must decrease or vice-versa.
We shall assume, $y$ is the minimum value possible and $x$ maximum -: other values are $(x-bq, y+aq)$.

Since for $(a,b)$ there may be more than one value of $B(x,y)$, here we shall find the value of $B(x,y)$ such that $|\vec{A}+\vec{B}|$ is minimum.
$\vec{R} = \vec{A} + \vec{B} = (a+x)\hat{i} + (b+y)\hat{j}$
and $R = \sqrt{(a+x)^2 + (b+y)^2}$

$\Rightarrow R^2 = (a+x)^2 + (b+y)^2 = a^2+b^2+x^2+y^2 + 2(ax+by)$
Since R is minimum, so is $R^2$.
But $a^2+b^2+2(ax+by) = a^2+b^2+2k$ is constant.
so R is minimum if $x^2+y^2$ is minimum.
let $f=x^2+y^2$ is minimum for the value $x_1, y_1$ such that $y_1 = y+aq$, $x_1 = x-bq$ when $y$ is the minimum possible value
$\therefore f = (x-bq)^2 + (y+aq)^2$ is minimum.

$\Rightarrow f = x^2+y^2 + q^2(a^2+b^2) - 2q(bx-ay)$
Here, since $a,b$ and $k$ is constant $x,y$ is constant. $\therefore x^2+y^2$ is constant.
Hence $f$ is minimum when $q^2(a^2+b^2) - 2q(bx-ay)$ is minimum let this be $g$. Applying calculus, $g$ is minimum if $\frac{dg}{dq} = 0 \Rightarrow 2q(a^2+b^2) = 2(bx-ay)$

$$
\Rightarrow q = \frac{bx-ay}{a^2+b^2}
$$
But since, $q \in W$,* $q = {}^{bx-ay}Q_{a^2+b^2}$

Now lets find the minimum value of $y$. We know, $a = F(k-by) = F(\frac{kt}{b} - y)$
such that $b = F(t)$ and ${}^tR_a = 1$
let ${}^bN_a = n \therefore {}^{b^n}R_a = 1 \Rightarrow t = b^n$
$\therefore a = F(k \cdot b^{n-1} - y)$
$\Rightarrow y = {}^{k \cdot b^{n-1}}R_a$

$\therefore$ The values of $(x,y)$ so that the resultant is minimum is $(x-bq, y+aq)$ where $y = {}^{k \cdot b^{n-1}}R_a$, $x = \frac{k-by}{a}$, $q = {}^{bx-ay}Q_{a^2+b^2} + {}^RQ_{\frac{a^2+b^2}{2}}$, $R = {}^{bx-ay}R_{a^2+b^2}$

> **[Note]** The pair found can have a negative component, although a, b, x, y were taken to be whole numbers: a = 2, b = 7, k = 12 has only (6, 0) in whole numbers, and the rule gives q = 1 and the pair (−1, 2). The rule gives the least resultant among vectors with integer components (given $HCF(a,b) = 1$).

The magnitude of the minimum resultant is $R = \sqrt{a^2+b^2+(x-bq)^2+(y+aq)^2+2k}$

* We can see there are two whole nos. near to $\frac{bx-ay}{a^2+b^2} = q$. They are ${}^{bx-ay}Q_{a^2+b^2} = q_1$ (say) and $q_1+1$. Whichever is nearer to $\frac{bx-ay}{a^2+b^2}$ will correspond to lesser $g$. Now if $q$ is nearer to $q_1$, $q-q_1 < \frac{1}{2}$ and if it is nearer to $q_1+1$, $q_1+1-q < \frac{1}{2}$

---

Now let ${}^{bx-ay}R_{a^2+b^2} = R$.
$\therefore q_1 = \frac{bx-ay-R}{a^2+b^2}$
Hence if $q-q_1 < \frac{1}{2} \Rightarrow \frac{R}{a^2+b^2} < \frac{1}{2}$
$\Rightarrow \frac{2R}{a^2+b^2} < 1 \Rightarrow {}^RQ_{\frac{a^2+b^2}{2}} = 0$
Similarly if $q-q_1 > \frac{1}{2}$, we can see ${}^RQ_{\frac{a^2+b^2}{2}} = 1$
Hence, we can add ${}^RQ_{\frac{a^2+b^2}{2}}$ to ${}^{bx-ay}Q_{a^2+b^2}$ to get the $q$.
$\therefore q = {}^{bx-ay}Q_{a^2+b^2} + {}^{[{}^{bx-ay}R_{a^2+b^2}]}Q_{\frac{a^2+b^2}{2}}$

Now let ${}^{bx-ay}R_{a^2+b^2} = R$
$\therefore q = \frac{bx-ay-R}{a^2+b^2} + {}^{2R}Q_{a^2+b^2}$
$= \frac{bx-ay+R-R_1}{a^2+b^2}$, $R_1 = {}^{2R}R_{a^2+b^2}$
let $R-R_1 = r$
$\therefore q = \frac{bx-ay+r}{a^2+b^2}$
$\therefore x-bq = x - \frac{b(bx-ay+r)}{a^2+b^2}$
$= \frac{a^2x+aby-br}{a^2+b^2} = \frac{ak-br}{a^2+b^2}$ [the sign before $br$ is written over on the page in both places; minus is right, and the next lines use it]

Similarly, $y+aq = y + \frac{a(bx-ay+r)}{a^2+b^2}$
$= \frac{bk+ar}{a^2+b^2}$
$\therefore R = \sqrt{a^2+b^2 + \left(\frac{bk+ar}{a^2+b^2}\right)^2 + \left(\frac{ak-br}{a^2+b^2}\right)^2 + 2k}$

where $r = R-R_1$, $R = {}^{bx-ay}R_{a^2+b^2}$,
$R_1 = {}^{2R}R_{a^2+b^2} = {}^{2(bx-ay)}R_{a^2+b^2}$
On further simplification,
$R = \sqrt{a^2+b^2 + \frac{k^2+r^2}{a^2+b^2} + 2k}$
$= \sqrt{(c+\frac{k}{c})^2 + (\frac{r}{c})^2}$
Where $c = \sqrt{a^2+b^2}$

Note:- If $(x,y)$ corresponds to the minimum resultant, then $r = \pm(bx-ay)$.
Proof: we have $\frac{k^2+r^2}{a^2+b^2} = x^2+y^2$
$\Rightarrow (ax+by)^2 + r^2 = (ax+by)^2 + (bx-ay)^2$
$\Rightarrow r = \pm(bx-ay)$.

---

## Relational Functions

Often we come across equations like
$k=a$, if $c>d$
$=b$, if $c \not> d$
These are known as conditional equations whose value, as in the case of above eg. depends whether $C \gtrless D$ or not. We see, we cannot directly write this eq^n in one line for no other than defining our own symbol. So for e.g., it can be written using ternary operation ?: such as $k = (C>D) ? a : b$
But this can't be a mathematically correct eq^n as mathematics don't support ternary operator.
When in different eq^ns, conditions get changed we need to write the eq^n or define the f^ns in two steps, which is inappropriate.
Hence in this chapter we shall see how a conditional eq^n can be written in one line. Let us first define an important f^n called signum function ($g(x)$)
$g(x) = \{ \frac{|x|}{x}, \text{when } x \neq 0 \}$
$= \{ 0, \text{when } x = 0 \}$
Thus $g$ is a conditional function.

## Relations / Conditions

There are two types of Relations -
1) Simple, 2) Compound.
1) Simple relations are basically 7 in nos. They are -
(i) ==, (ii) !=, (iii) >, (iv) <, (v) >=, (vi) <=, (vii) divides.
Basically, $a$ divides $b$ is another form of relation $(b\%a) == 0$.

2) Compound relations are formed when more than 1 simple or compound relations are joined by 'and' (&&) or 'or' (||).

**Conditional eq^n in one line**
Let $k = a R_b ? c : d$, where $a R_b$ is a certain relation.
Then in one line, $k$ can be written as
$k = c + (d-c) \cdot f$, where $f^*$ is a function involving $a$ and $b$.
This $f$ depends on the type of relation bet. $a$ and $b$ and is known as the determinant function of $R$. Denoted as $R_f$.
$R_f$ of all the relations are given as follows:

* It is evident that $f=0$ or $1$ so that $k=c$ or $d$.

---

**$R$** | **$R_f$**
1) $a==b$ | $|g(a-b)|$
Proof: When $a=b$, $a-b=0 \Rightarrow g(a-b)=0$
We know if $k = (a==b) ? c : d$
$K = c + (d-c) \cdot R_f$
if $a=b$, $k=c$ $\therefore R_f=0 = |g(a-b)|$
When $a != b \Rightarrow g(a-b) = \pm 1$, $\Rightarrow |g(a-b)|=1$
Again, $k=d$ $\therefore R_f=1 = |g(a-b)|$
$\therefore R_f = |g(a-b)| \dots (i)$

2) $a < b$ | $|(g(g(a-b)+1))|$
Proof: $K = c + (d-c) \cdot R_f$
If $a < b$, $R_f=0$,
$a \not< b$, $R_f=1$.
Again, when $a<b$, $a-b < 0 \Rightarrow g(a-b)=-1$
~~$\therefore g(a-b)+1 = 0$~~ [struck out on the page]
~~$\therefore g(g(a-b)+1) = 0$~~ [struck out on the page]
$\therefore R_f = (g(a-b) == -1) \; ? \; 0 : 1$
$= 0 + (1-0) \cdot |g(g(a-b)+1)|$          From (i)
$\therefore R_f = |g(g(a-b)+1)| \dots (ii)$

3) $a > b$ | $|g(g(a-b)-1)|$
Similar proof.

4) $a\%b == 0$ | $|g(a\%b)|$
Proof:
let $k = (a\%b==0) ? c : d$
$= c + (d-c) \cdot R_f$
From (i) $R_f = |g((a\%b)-0)| = |g(a\%b)|$

We can see that $R_f$ in all 4 above are modulus of a signum function. The reason is that $g()$ gives 3 values -1, 1, 0 while $R_f$ can only attain 2 values - 1, 0. $\therefore |g()|$ is used.
For the other three f^n, viz. <=, >= and != $R_f$ can be determined as follows:-
Complement Relation ($R^c$): - If $R$ is a relation between $a$ and $b$, then the opposite of $aR_b$ is the complement of $R$. If $aR^c_b$, $a \not R_b$ i.e. If $a$ is not related to $b$, $a$ is complemently related to $b$.
for e.g. let $aR_b \Rightarrow a>b$. Then if $a \not> b$
$\Rightarrow a <= b$. $\therefore R^c \Rightarrow <=$.
Similarly $(==)^c \Rightarrow !=$, $(<)^c \Rightarrow >=$.
One important statement -
If $R_f = f$, then $R^c_f = 1-f$

---

Proof: let $k = a R_b ? c : d$
$= c + (d-c) R_f \dots (i)$
Here if $a \not R_b$, $k=d$
$\Rightarrow$ if $a R^c_b$, $k=d$
Otherwise, $k=c$.
$\therefore k = a R^c_b ? d : c$
$= d + (c-d) R^c_f$
$= d - (d-c) R^c_f \dots (ii)$
Subtracting (ii) from (i), we get
$0 = c-d + (d-c)(R_f + R^c_f)$
$\Rightarrow R^c_f = 1 - R_f$ [boxed]       (iii)
Hence proved.

$\therefore$ We get, for $R=$ | $R_f$
5) $a >= b$ | $1 - |g(g(a-b)+1)|$
Since, $(>=) = (<)^c$, use (2) and (iii)

6) $a <= b$ | $1 - |g(g(a-b)-1)|$
$\because (<=) = (>)^c$

7) $a != b$ | $1 - |g(a-b)|$
$\because (!=) = (==)^c$

**$R_f$ of compound relations**

When, say $R_1, R_2, \dots R_n$ are finite no. of different relations so that
$k = (R_1 || R_2 || \dots || R_n) ? c : d$
or $k = (R_1 \&\& R_2 \&\& \dots \&\& R_n) ? c : d$
to find the value of $k$ in one line
let in this case too, $k = c + (d-c) \cdot f$
To find $f$, following theorem is useful.

**Theorem:** If $R$ is the compound relation
1) $R_1 || R_2 || \dots || R_n$
$R_f = R_{1f} \cdot R_{2f} \dots R_{nf}$

**Proof:**
We know $R_f=0$ corresponds to truth value and $R_f=1$ corr. to false value.
In $||$ (or) case, if any of the relation is true, $R_f=0$. Hence if anyone of $R_{kf}=0$, $R_f=0$. It is possible only if all the $(R_f)$s are multiplied together. If none of them is 0, $R_f = 1 \cdot 1 \dots 1 = 1$.

> **[Note]** "Only if" is too strong: the product is one formula with the required values, not the only one (the least of the $R_{kf}$ has the same values). Nothing later depends on it.

Hence proved.

2) $R_1 \&\& R_2 \&\& \dots \&\& R_n$
$R_f = g(R_{1f} + R_{2f} + \dots + R_{nf})^*$

**Proof:** Here if all the relations are true, i.e. all $(R_f)s = 0$, then $R_f = 0$, otherwise $R_f=1$. Hence if $(R_{1f} + R_{2f} + \dots + R_{nf}) > 0$, $g()=1$, $\because R_{kf}$ is positive. If all of them are separately 0, $g(0) = 0 \therefore R_f=0$.
Hence proved.

* When a relation contains a combination of $||$ and $\&\&$, $(R_f)s$ are separately calculated using above theorems until only one ($||$) or ($\&\&$) is left. Then it is calculated finally.
for e.g. If $R = (R_1 || R_2) \&\& (R_3 || (R_4 \&\& R_5))$

$(R_1 || R_2)_f = R_{1f} \cdot R_{2f}$
$(R_4 \&\& R_5)_f = g(R_{4f} + R_{5f})$
$\therefore (R_3 || (R_4 \&\& R_5))_f = R_{3f} \cdot g(R_{4f} + R_{5f})$
$\therefore R_f = g(R_{1f} \cdot R_{2f} + R_{3f} \cdot g(R_{4f} + R_{5f}))$

* See July 14 Note

**if elseif format**
Until now, we have been working with format if a else b, i.e. there are 2 conditions.
But if there are more than 2 conditions like if a : else if b : else c, then using ternary operator it becomes

1) $K = R_1 ? a : (R_2 ? b : c)$
Here if $R_1$ is true, $K=a$.
else it goes to next ternary operator if $R_2$ is true, then $K=b$
else, $K=c$.

If there are two else-if, such as
2) $K = R_1 ? a : (R_2 ? b : (R_3 ? c : d))$
To find value of $K$ in one line, we have to proceed as follows:-
for (1), let $k_1 = R_2 ? b : c$
$= b + (c-b) \cdot R_{2f}$

$\therefore K = R_1 ? a : k_1$
$= a + (k_1 - a) \cdot R_{1f}$
$= a + (b + R_{2f}(c-b) - a) \cdot R_{1f}$.

Similarly, for (2),
$k = a + \{ R_{1f} (b + (c + R_{3f}(d-c) - b) \cdot R_{2f} - a) \}$

In this way, we can find $K$, when there are more than two conditions.

**Illustration:-**
1) A function is defined as
$f(x) = \begin{cases} 2x+1, & x < -3 \\ x+2, & (x >= -3) \&\& (x < 0) \\ 3x+2, & (x >= 0) \end{cases}$

Write $f(x)$ in one line.

**In ternary operators,**
$f(x) = (x < -3) ? 2x+1 : ((x >= -3 \&\& x < 0) ? x+2 : 3x+2)$
let $k = (x >= -3 \&\& x < 0) ? x+2 : 3x+2$
$= x+2 + (3x+2-x-2) \cdot f$
$= x+2 + 2x \cdot f \dots (i)$
Now, $f = (x >= -3 \&\& x < 0)_f$
$(x >= -3)_f = 1 - |g(g(x+3)+1)|$
$(x < 0)_f = |g(g(x)+1)|$
$\therefore f = g(1+|g(g(x)+1)| - |g(g(x+3)+1)|)$
$K = x+2+2x \cdot f$, where $f$ is the above value.
$\therefore f(x) = (x < -3) ? 2x+1 : k$
$= 2x+1 + (K-2x-1) \cdot |g(g(x+3)+1)|$

$\therefore f(x) = 2x+1 + (2f x-x+1)|g(g(x+3)+1)|$
where, $f = g(1+|g(g(x)+1)| - |g(g(x+3)+1)|)$

In such type of equations, we do not have to check the conditions and calculate the value. The eq^n itself checks the conditions and gives the correct value.

**Nested ifs :-**
If inside an if condition, there are another if i.e. nested if present, using ternary operators it is written as
$K = (R_1) ? (R_2 ? a : b) : \text{else part}$
Likewise, $K$ is solved.

**Note:** (1) We saw $(R_1 \&\& R_2 \&\& R_3 \&\& \dots R_n)_f$
$= g(R_{1f} + R_{2f} + \dots + R_{nf})$
We can also prove that
$f = 1 - (1-f_1)(1-f_2) \dots (1-f_n)$
where $f_n = R_{nf}$

**Proof:** - We know, for $R$ to be true, all of $R_1, R_2, \dots R_n$ are true.
i.e. $f_1 = f_2 = \dots f_n = 0$
$\Rightarrow 1-f_1 = 1-f_2 = \dots = 1-f_n = 1$.
$\Rightarrow (1-f_1)(1-f_2) \dots (1-f_n) = 1$

But if $f_k = 1$, L.H.S = 0 $\Rightarrow R_f = 1$
$\therefore R_f = 1 - L.H.S$
$= 1 - (1-f_1)(1-f_2)\dots(1-f_n)$
We know $R^c_f = 1 - R_f$
$\therefore R^c_{1f} = 1 - f_1$, $R^c_{2f} = 1 - f_2$ $\dots$ etc.
$\therefore R_f = 1 - R^c_{1f} \cdot R^c_{2f} \dots R^c_{nf} = 1 - R^c_f$
But $R^c_{1f} \dots R^c_{nf} = (R_1^c || R_2^c || \dots || R_n^c)_f$
$\therefore$ We get $R_c = R_1^c || R_2^c || \dots || R_n^c$
Hence, if $R = R_1 \&\& R_2 \&\& \dots \&\& R_n$, then
$R^c = R_1^c || R_2^c || \dots || R_n^c$

(2) We can get another $R_f$ for $R \Rightarrow <=, >=$ by using $or$
We know $R = (a<=b) \Rightarrow R = (a<b) || (a==b)$
$\therefore R_f = (a<b)_f \cdot (a==b)_f$

**Summary:-**
1) A function defined on two or more conditions, are called conditional functions.
They're of the form:
$f(x) = R ? a : b$
where $R$ is a relation simple or compound.
$f(x) = a$, if $R$ is true, else $f(x)=b$

2) $a$ and $b$ can again be some conditional function, giving rise to nested ifs and if else format.
3) Each conditional f^n can be written in mathematical notation as
$f(x) = a + (b-a) \cdot f$
where $f=0$ or $1$ and called Determinant f^n
$\therefore a + (b-a) \cdot 0 = a$. If $R$ is true, $f=0 \Rightarrow f(x)=a$
else, $f=1 \Rightarrow f(x)=b$
4) If $R$ denotes a relation, $f$ depends upon $R$ and written as $R_f$.
5) There are two types of relations - simple and compound. Simple relations are between two nos or variables etc. and are basically 7 in nos. $\rightarrow$ 1) $==$ 2) $>$ 3) $<$ 4) $>=$ 5) $<=$ 6) $!=$ 7) divides
6) Compound relations connect two or more relations using 'or' or 'and'. If $R_1$ and $R_2$ are two relations, $R=R_1 || R_2$ and $R = R_1 \&\& R_2$ are compound relations.
7) Complement relations - If $R$ is a relation from $a$ to $b$, and $r$ be another relation, such that for all values of $a$ and $b$, $a R_b \Rightarrow a \not r b$, then $r$ is called the complement relation from $a$ to $b$. It is denoted as $R^c$.

> **[Note]** With "⇒" in one direction only, a relation r that never holds would be a complement of every R. What is meant, and used everywhere, is that $aR_b$ holds exactly when $a \, r \, b$ does not.

8) If $R_f=f$, then $R^c_f = 1-f$.
9) Let $R = R_1 || R_2 || \dots || R_n$, and $(R_k)_f = f_k$ (say)
then,
$R_f = f_1 \cdot f_2 \dots f_n$
Again if $R = R_1 \&\& R_2 \&\& \dots \&\& R_n$,
then
$R_f = 1 - (1-f_1)(1-f_2)\dots(1-f_n)$
10) If $R = R_1 || R_2 || \dots || R_n$, then
$R^c = R_1^c \&\& R_2^c \&\& \dots \&\& R_n^c$
and vice versa.
11) $(R^c)^c = R$
12) Since $f = 1$ or $0$, $f^n = f$, $n \in N$
13) $\&\&$ is distributive over '||' and vice versa
i.e. $(R_1 || R_2) \&\& R_3 = (R_1 \&\& R_3) || (R_2 \&\& R_3)$
**Proof:** Let $R = (R_1 || R_2) \&\& R_3$.
We know, $(R_1 || R_2)_f = f_1 f_2$
$\therefore R_f = 1 - (1-f_1 f_2)(1-f_3)$
$= f_1 f_2 + f_3 - f_1 f_2 f_3$

Again let $r = (R_1 \&\& R_3) || (R_2 \&\& R_3)$
$\therefore r_f = [1-(1-f_1)(1-f_3)][1-(1-f_2)(1-f_3)]$
$= (f_1+f_3-f_1 f_3)(f_2+f_3-f_2 f_3)$
$= f_1 f_2 + f_3 f_1 - f_1 f_2 f_3 + f_2 f_3 + f_3^2 - f_2 f_3^2 - f_1 f_2 f_3 - f_1 f_3^2 + f_1 f_2 f_3^2$
But we know, $f^2=f$
Hence cancelling like terms with opp signs, we get, $r_f = f_1 f_2 + f_3 - f_1 f_2 f_3$
$\therefore R_f = r_f \Rightarrow R=r$

Similarly, we can prove '||' is distributive over '&&'.

14) We can write $R_f$ in this ways too -
1) $R \downarrow a==b$
Since $|g(a-b)| = g(|a-b|)$
$f \downarrow g(|a-b|)$
2) $a<=b$
Proof: We know $(a<=b) = (a<b) || (a==b)$
$\therefore R_f = (a<b)_f \cdot (a==b)_f$
$= |g(a-b)| \cdot |g(g(a-b)+1)|$
[one expression is struck out on the page here]
$= g(|a-b|) \cdot g(|g(a-b)+1|)$
$= g(|a-b| \cdot |g(a-b)+1|) = g(|(a-b) \cdot g(a-b)+a-b|)$
$= g(| |a-b| + a-b |)$
Now, $|x| >= -x$, or $|x|+x >= 0$
$\therefore R_f = g(a-b+|a-b|)$

3) $a >= b$
Proof: $(a>=b)_f = (a>b)_f \cdot (a==b)_f$
$= g(|a-b|) \cdot g(|g(a-b)-1|)$
$= g(| |a-b| - (a-b) |)$
Now $|x| >= x$ or $|x|-x >= 0$
$\therefore R_f = g(|a-b|-a+b)$

4) $a > b$ | $1 - g(a-b+|a-b|)$
$\therefore (a>b) = (a<=b)^c$

5) $a < b$ | $1 - g(|a-b|-a+b)$
$\therefore (a<b) = (a>=b)^c$

6) $a != b$ | $1 - g(|a-b|)$
$\therefore (a!=b) = (a==b)^c$

## LOOP

The idea of loop implies that a particular function does not return a value just after one execution but carries on its work till a given as long as a given condition is satisfied. In this present article we shall discuss about one of the major loops, the While loop and its implications in mathematics.

**While loop** executes the function after checking a given condition or relation. If the relation is satisfied, the execution takes place otherwise its terminated. After each execution, the condition is checked. Thus general form of while loop is $(While)_a R_b$? Continue : end.

Thus we can see $a R_b$ is checked after each execution. Where $R$ is a specific relation. Now its obvious that if $a$ and $b$ remain constant after every execution, $a R_b$ will be satisfied everytime if not never. In that case, the execution will go on forever and such loops are known as infinite loops. Seems analogical with infinite series? Well it is and we shall find it later. For now lets consider either $a$ or $b$ or both are changing after each execution so that the loop isn't infinite.

This process of changing variables is known as updating variables. The change of that variable depends on a proper function called update function.
Now loop is used for continuous execution and hence it should return a value or modify a value. Let $f$ be a function.
~~Therefore, $f = (\text{While}) \; pRq \; ? \; \phi(a) \text{ continue} : a$;~~ [struck out on the page]

let $a$ be some initial value of the function and $pRq$ be the original relation.
Again let after $n$ execution, values of $a, p, q$ has changed to $a_n, p_n, q_n$ where successive changes are determined by the update functions $\phi()$, $\Phi()$ and $\delta()$ respectively.
Then at $(n+1)^{th}$ execution, the relation will be $p_n R q_n$ and if it is satisfied $f = \phi(a_n)$ else $f = a_n$ and the loop terminates.
Hence $f$ can be written as after $n$ execution,
$f = p_n R q_n ? \phi(a_n) : a_n$
$= a_n + (\phi(a_n) - a_n) \cdot f_n$, where $f_n = 1 - (p_n R q_n)_f \dots (i)$
$f_n = 0$, if $R$ is false else $f_n=1$

## Mathematical expression for While loop

According to (i) in prev. article
At the first execution, $f = a + f_0 (\phi(a)-a)$
Now, we know if once the relation becomes false, the loop terminates. Hence if after $n$th execution, $p_n R q_n$ is false, $p$ and $q$ must not be further updated.
$\therefore p_{n+1} = p_n + f_n (\Phi(p_n) - p_n) \dots (i)$
$q_{n+1} = q_n + f_n (\delta(q_n) - q_n) \dots (ii)$

Again after $n$th execution, value of $a$ is $a_n$ and so is the value of $f$. If the relation becomes false, $a$ should also not be updated.
$\therefore a_{n+1} = a_n + f_n (\phi(a_n) - a_n) \dots (iii)$
Now after each execution, value of $f$ changes to updated $a$ and the previous ones are constantly deleted.
This continues until the relation becomes false.
$\therefore f = a + f_0(a_1-a) + f_1(a_2-a_1) + \dots$
Until $f_n$ becomes 0, i.e. Relation becomes false, $f=a_n$ after $n$ executions.
But if $f_n=0$, so is $f_{n+1}, f_{n+2}, \dots$ and $f$ gets a constant value, $a_{n-1}$ i.e. the loop is said to be terminated.

> **[Note]** The constant value is $a_n$, not $a_{n-1}$: if $f_n = 0$ then by (iii) $a_{n+1} = a_n$, and so on; the line before says the same.

Now, $a_n - a_{n-1} = f_{n-1}(\phi(a_{n-1}) - a_{n-1})$
$\therefore f = a + f_0^2(\phi(a)-a) + f_1^2(\phi(a_1)-a_1) + \dots$
($\because f_n^2=f_n$)
$= a + \sum_{n=0}^{\infty} f_n(\phi(a_n)-a_n) \dots (iv)$
where $f_n = 1 - (p_n R q_n)_f$, (i), (ii), (iii)

This is the generalised eq^n of while loop.
If $\Phi()$ and $\delta()$ are constant functions, then $f_n=1$ for all values of $n$ if $f_0=1$.
$\therefore f = \phi(a_\infty)$ where $a_n = \phi(a_{n-1})$
This is the generalised eq^n of infinite series.

**Example :-** (1) $HCF(a,b)$ is a function and one method to find its value is to divide $b$ by $a$. Then if the remainder is non-zero, $a$ is substituted by $r$ and $b$ by $a$. The division process is continued until remainder becomes zero. In that instant, the value of $a$ is the HCF of initial $a, b$. Since the execution is carried on more than once, it can be written using while loop. The ternary form statement will be
$f = (\text{while}) ({}^bR_a != 0) ? (\phi(a), \Phi(b)) : a$
Here the condition is ${}^bR_a != 0$
$\therefore f_n = g(|{}^{b_n}R_{a_n}|)$

The update functions are
$\phi(a_n) = {}^{b_n}R_{a_n}$, $\Phi(b_n) = a_n$
Since after each execution, $a$ is substituted by $b\%a$ and $b$ by $a$.
$\therefore$ The mathematical expression will be
$HCF(a,b) = a + \sum_{n=0}^{\infty} g(|{}^{b_n}R_{a_n}|) \cdot ({}^{b_n}R_{a_n} - a_n)$ (from (iv))
* See August 5

(2) $f(x) = e$.
We know, $e = 1 + \frac{1}{1!} + \frac{1}{2!} + \dots \infty$
Hence $e$ can be considered as a value returned by an infinite loop. Hence the condition must remain same throughout and be true. For that $f_n$ will be always 1 for all values of $n$.
$\phi(a_n) = a_n + \frac{1}{n!}$, where $a=0$.
$\therefore$ Mathematical exp. is
$e = \sum_{n=0}^{\infty} \frac{1}{n!}$

---

Some illustrations (without proof) of relational functions :-

1) Sign of quadratic exp in $x$.
let the exp^n be $(x-x_1)(x-x_2)$
where $x_1$ and $x_2$ are constants.

> **[Note]** In the program that follows the two inner conditions are exchanged. When $x_1 > x_2$ every x satisfies $x > x_2 \; || \; x < x_1$, so the first branch always gives 1 ($x_1 = 3$, $x_2 = 1$, $x = 2$: the sign is −1, the program gives 1). It should be $x > x_1 \; || \; x < x_2$ when $x_1 > x_2$, and $x > x_2 \; || \; x < x_1$ otherwise. The formula found "by calculation" below is right.

$\therefore g[(x-x_1)(x-x_2)]$
$= \text{if } (x_1 > x_2)$
     $\text{if } (x > x_2 || x < x_1)$
      $1$
     $\text{else if } (x == x_2 || x == x_1)$
      $0$
     $\text{else}$
      $-1$
     $\text{else if } (x > x_1 || x < x_2)$
      $1$
     $\text{else if } (x == x_2 || x == x_1)$
      $0$
     $\text{else}$
      $-1$

By calculation we can find
$g[(x-x_1)(x-x_2)]$
$= 1 - (1+f_3 f_4) [f_1 f_2 (1-f_5) + f_5 (1-f_1 f_3) (1-f_2 f_4)]$
where $f_1 = (x > x_1)_f$
      $f_2 = (x < x_2)_f$
      $f_3 = (x == x_1)_f$
      $f_4 = (x == x_2)_f$
      $f_5 = (x_1 > x_2)_f$

2) $i^n = (1+f_1 f_2 f_3 - f_2 f_3 - f_3) - i f_3 (f_1 f_2 + f_2 - 1)$
   where $f_1 = (^n R_4 == 2)_f$
         $f_2 = (^n R_4 == 1)_f$
         $f_3 = (^n R_4 == 0)_f$

3) $\omega^n$, where $\omega^3=1$

> **[Note]** The formula needs ω to be a cube root of unity other than 1 ($\omega^2 + \omega + 1 = 0$), as ω means by custom; for ω = 1 it gives −2 at n = 2.

   $= (1-f_2-f_1 f_2) + \omega f_2 (1-2f_1)$
   where $f_1 = (^n R_3 == 1)_f$
         $f_2 = (^n R_3 == 0)_f$

Now, we illustrate some calculations involving while loop.

4) ${}^P E_{\lfloor x} = \sum_{n=0}^{\infty} (P^{k_n} > x)_f \cdot [\frac{x}{P^{n+1}}]$
   Here $\phi(a_n) = a_n + [\frac{x}{P^{n+1}}]$, $a_0 = 0$
   $\Phi(k_n) = k_n + f_n$, $k_0 = 1$

> **[Note]** In the scheme of the article this is $k_{n+1}$, not the update function: $\Phi(k) = k + 1$ and $k_{n+1} = k_n + f_n (\Phi(k_n) - k_n) = k_n + f_n$. Illustrations 5, 6 and 8 write it as $q_{n+1} = q_n + f_n$.

   $f_n = (P^{k_n} > x)_f$

5) To check whether $x$ is prime or not. Return 1 as truth value and 0 as false value.
   $f(x) = 1 - f_1$
   where, $f_1 = \left( (\sum_{n=0}^{\infty} (x \% q_n == 0)_f) == (x-2) \right)_f$
   $q_{n+1} = q_n + (x \% q_n == 0)_f$, $q=2$

> **[Note]** For $x \ge 2$. For x = 1 no $q \ge 2$ divides x, every term of the sum is 1 and the loop never stops. (Likewise the test of illustration 6 returns 1 for x = 0.)

6) To check whether $x$ is perfect no. or not.
   $f(x) = 1 - (f==x)_f$
   where $f = \sum_{n=0}^{\infty} (q_n >= x)_f (x \% q_n != 0)_f \cdot q_n$
   $q_{n+1} = q_n + (q_n >= x)_f$, $q=1$

The example (5) and (6) illustrates the combination of while loop and if-else statement. After calc is done in loop it is checked for a value.

7) $\arg(x+iy) = \alpha + 2(\pi-\alpha) f_2 + f_1 (1-2f_2)(\pi-2\alpha)$
   where, $\alpha = \tan^{-1} |\frac{y}{x}|$

> **[Note]** For $x \neq 0$ (on the imaginary axis α is not defined). The values lie in $(0, 2\pi]$: for a positive real number the formula gives $2\pi$, not 0.

   $f_1 = (x > 0)_f$
   $f_2 = (y > 0)_f$

8) $\lfloor x = 1 + \sum_{n=0}^{\infty} f_n \cdot a_n (q_n - 1)$
   where $f_n = (q_n > x)_f$
         $q_{n+1} = q_n + f_n$, $q=1$
         $a_{n+1} = a_n + f_n \cdot a_n(q_n - 1)$, $a=1$

9) To check whether a no. is pallindrome or not.
   $f(x) = 1 - (f==x)_f$
   where,
   $f = \sum_{n=0}^{\infty} (p_n <= 0)_f \cdot (9 a_n + {}^{p_n}R_{10})$
   $\Phi(p_n) = [\frac{p_n}{10}]$, $p=x$, $a=0$
   $f_n = (p_n <= 0)_f$

10) If $F_n$ denotes the $n$th term of General Fibonacci Series,
    $\frac{F_{mk}}{F_k} = c^{m-1} - (-1)^k \cdot {}^{m-2}C_1 \cdot c^{m-3} + {}^{m-3}C_2 \cdot c^{m-5} - \dots + x$

    where $c = F_{k-1} + F_{k+1}$ and
    $x = f_1 [1 - f_3 (1+(-1)^k) ] - c(-1)^k (1-f_1) (1-f_2(1+(-1)^k))$ [the factor $(1-f_1)$ is written in above the line]
    ~~$- c(-1)^k (1-f_2(1+(-1)^k))$~~ [struck out on the page]

> **[Note]** For even m the last term lacks a coefficient: it is $\frac{m}{2} \cdot c \cdot (-(-1)^k)^{\frac{m-2}{2}}$, and this x gives it without the $\frac{m}{2}$ (m = 4, k = 1: $\frac{F_4}{F_1} = 3$, c = 1, and $c^3 + 2c = 3$, while $c^3 + x = 2$). For odd m, x is right.

    where, $f_1 = (m \% 2 == 0)_f$
           $f_2 = (m \% 4 == 0)_f$
           $f_3 = ((m-1) \% 4 == 0)_f$

Note: In illustration 1, we see that the if else format due to two conditions inside each of them there are many nested ifs. We also see that the type of relations are same in both if and else part along with the values. Just one diff. is due to ignorance of the fact which one of $x_1$ and $x_2$ is greater. Now if we first deduce which is the greater no. then only one condition is enough to get sign of $f(x)$.
Now, let $k_1 = (x_1 > x_2) ? x_1 : x_2$
$= x_1 + f_1 (x_2 - x_1)$, $f_1 = (x_1 > x_2)_f$
Then, $g(f(x)) = 1 - f_2 f_3 (1+f_4 f_5)$
where,
$f_2 = (x > k_1)_f$, $f_3 = (x < k_2)_f$
$f_4 = (x == k_1)_f$, $f_5 = (x == k_2)_f$
$k_1 = x_1 + f_1 (x_2 - x_1)$
$k_2 = x_2 + f_1 (x_1 - x_2)$
$f_1 = (x_1 > x_2)_f$

Sometimes, it may be that it is known for how many times, the loop will iterate. For that case, the loop may not be an infinite loop with no conditional function. In that case, $f(n)$ is such that
$f(n) = a + \sum_{n=0}^{m} \phi(a_n) - a_n$

For e.g. Sum of first $n$ natural nos.
$= \sum_{n=1}^{m} n$
Here $a=0$, $\phi(a_n) = a_n + n$

**A very important illustration of for loop.**

If $a_1, a_2, \dots, a_n$ be $n$ nos., and $k_1, k_2, \dots k_n$ be those nos. arranged in decending order then,

> **[Note]** The n numbers must all be different: for the numbers 1, 1 the formula gives $k_1 = 0$, $k_2 = 2$. The same holds for the Note on ascending order and for the Corollary on the next page.

$k_m = \sum_{x=1}^{n} a_x \cdot [(\sum_{i=1}^{n} (a_x > a_i)_f) != m]_f$

Explanation: Obviously, if $(a_x > a_i)$, $f=1$
$\therefore$ If no. of '$i$'s for which $a_x > a_i$ be $m$, $\sum f = m$. Again this no. will be equal to the position of $a_x$ when arranged in descending order. If $\sum f != m$, $(\sum f != m)_f = 0$ and nothing will be added in outer for loop, otherwise $a_x$ will be added. $\therefore k_m = a_x$.

> **[Note]** In the first two sentences of this Explanation "$a_x > a_i$" should be "$a_x \not> a_i$": by the notebook's convention $(a_x > a_i)_f$ is 0 when $a_x > a_i$ and 1 when it is not, so the sum counts the i with $a_i \ge a_x$, and that number is the position of $a_x$ in descending order.

Corollary: If $f(x) = (x-a_1)^{\pm 1} \cdot (x-a_2)^{\pm 1} \dots (x-a_n)^{\pm 1}$
Then
Domain of $x$ ($D_f$) when
(i) $f(x) > 0 = (k_1, \infty) \cup (k_3, k_2) \cup \dots \cup (k_{2m+1}, k_{2m}) \cup \dots$
    where,
    $k_i = \sum_{y=1}^{n} a_y [ (\sum_{j=1}^{n} (a_y > a_j)_f) != i ]_f$

(ii) $f(x) < 0 = (k_2, k_1) \cup (k_4, k_3) \cup \dots \cup (k_{2m}, k_{2m-1}) \cup \dots$
     where $k_i$ is same as above.
     The interval $(-\infty, k_n)$ comes in the domain of (i) or (ii) depending whether $n$ is even or odd respectively,
     $\therefore [(-\infty, k_n) \in D_{(f(x)>0)}]_f = (n \% 2 == 0)_f$

It can also be written as
$(-\infty, k_n) \in D_{(f(x)(1-2f_1) > 0)} \in D_{((-1)^n f(x) > 0)}$
where $f_1 = (n \% 2 == 0)_f$
$\therefore$ When $f_1=0$, $1-2f_1=1 \Rightarrow f(x)>0$
$f_1=1$, $1-2f_1=-1 \Rightarrow -f(x)>0 \Rightarrow f(x)<0$
~~$\therefore f(x) > 0$ or~~ [struck out on the page]

Note: - If $a_1 \dots a_n$ be arranged in ascending order, $k_m = \sum_{x=1}^{n} a_x \cdot [(\sum_{i=1}^{n} (a_x < a_i)_f) != m]_f$

**Relations involving complex nos ($z$)**
Of all the 7 simple relations, only $==$ and $!=$ relations are valid in case of complex nos. As such $z > z_1$, $z < z_1$ are not valid relations if $z, z_1 \in C$.
To check whether a no. $z$ is complex or not we use the following logic -
$z$ is complex iff $z \neq |z|$ and $z \neq -|z|$
Proof: let $z = a+ib$, $\therefore z$ is complex if $b \neq 0$
$|z| = \sqrt{a^2+b^2}$
if $a+ib = \pm \sqrt{a^2+b^2}$
$\Rightarrow (a+ib)^2 = a^2+b^2$
$\Rightarrow a^2-b^2+2abi = a^2+b^2$
But R.H.S is real $\therefore 2ab = 0$ or $ab=0$
$a^2-b^2 = a^2+b^2$
$\Rightarrow 2b^2 = 0$ or $b=0$.
or $z$ is real.

Thus, $f(z)$ which will return 0 if $z$ is complex and 1 if $z$ is real can be represented as
$f(z) = (z==|z|) || (z==- |z|) ? 1 : 0$
$= 1-f$ where $f=R_f$
Now, we know $(a==b)_f = g|a-b|$

Similarly, $f = g|z-|z|| \cdot g|z+|z||$
$= g|z^2-|z|^2|$
$\therefore f(z) = 1 - g|z^2-|z|^2|$
Since, $|z^2-|z|^2|$ is real $g()=1$ or $0$.

Corollary: $(z_1 == z_2)_f = g|z_1-z_2|$ whether $(z_1, z_2) \in R$ or $(z_1, z_2) \in C$.

* $HCF(a_1, \dots, a_n)$
$= a_1 + \sum_{m=1}^{n-1} [ x_m + \sum_{i=0}^{\infty} g | {}^{y_{mn}}R_{x_{mn}} | ({}^{y_{mn}}R_{x_{mn}} - x_{mn}) - S_{m-1} ]$
$= a_1 + \sum_{m=1}^{n-1} S_m - S_{m-1}$
where $\phi(x_m) = S_m$, $x_1 = a_1, S_0 = a_1$
$\phi(y_m) = a_{m+1}$
$\psi(x_{mn}) = {}^{y_{mn}}R_{x_{mn}}$
$\sigma(y_{mn}) = x_{mn}$

> **[Note]** In $x_{mn}$, $y_{mn}$ the second suffix is the pass number of the inner (while) loop, which the summation sign calls i; n is also the number of the numbers $a_1, \dots, a_n$. Read $x_{m,i}$, $y_{m,i}$.

$S_m = x_m + \sum_{i=0}^{\infty} g | {}^{y_{mn}}R_{x_{mn}} | ({}^{y_{mn}}R_{x_{mn}} - x_{mn})$

This example illustrates the combination of for and while loops.

2) $LCM(a_1, \dots a_n) = \frac{m}{HCF(\frac{m}{a_1}, \frac{m}{a_2}, \dots \frac{m}{a_n})}$ [in the numerator "$a_1 a_2 \dots a_n$" is struck out before the m]
   where $m = a_1 a_2 \dots a_n$
   $= \frac{m}{\frac{m}{a_1} + \sum_{k=1}^{n-1} S_k - S_{k-1}}$
   where all variables are as in above (i)

Note: - 1) If $R = R_1 || R_1^c$,
$R_f = 0$, i.e. $R$ is true always
Proof: Let $(R_1)_f = f_1$
$(R_1^c)_f = 1-f_1$
$\therefore R_f = f_1 (1-f_1) = f_1 - f_1^2 = f_1 - f_1 = 0$
Also since if $R_1$ is false, $R_1^c$ is true, and vice-versa, $R_1$ or $R_2$ is always true, i.e. both can't be false.

> **[Note]** $R_2$ is written here for $R_1^c$.

2) If $R = R_1 \&\& R_1^c$, $R_f=1$, i.e. $R$ is false
Proof: Let $(R_1)_f = f \Rightarrow (R_1^c)_f = 1-f$
$\therefore R_f = 1 - (1-f) \cdot f$
$= 1 - 0$
$= 1$

**Subrelation:** - If $R$ is a relation and $R_1$ be another relation such that whenever $R_1$ is true $R$ is also true then $R_1$ is called the subrelation of $R$. Denoted as $R_1 \subseteq R$. Every relation is a subrelation of itself e.g. $(<) \subseteq (\le)$, $(==) \subseteq (\ge)$ etc.

**Intersection, union and diff of relations**
Let $R_1$ and $R_2$ be two relations. Then $R_1 \cup R_2$ is called their union relation and is equivalent to $R_1 || R_2$.
Similarly, $R_1 \cap R_2$ is called their intersection relation and is equivalent to $R_1 \&\& R_2$.
If $R_1 \cap R_2 = \phi$, it means Both $R_1$ and $R_2$ can't be true simultaneously. This is when $R_2 \subseteq R_1^c$.

$R_1 - R_2$ is difference bet. two sets and denotes the relation $R$ which is a subrelation of $R_1$ but $R_2 \cap R = \phi$
$\therefore R \subseteq R_2^c$
Hence $R = R_1 \cap R_2^c$ and equivalent to $R_1 \&\& R_2^c$.
for e.g. $(\ge) - (>) = (==) \equiv (\ge) \&\& (\le)$

$R \cup R^c = R_u$, where $R_u$ is the universal relation satisfied by everyone. $(R_u)_f = 0$, $(\phi)_f = 1$.
If $a R_b$ is true, $(a,b)$ is an element of $R$. $(a,b) \in R$.

Thus we see that whether an element (or ordered pair) belongs to a set is determined by its determinant function $f$. If $f=0$, $(a,b) \in R$, else $(a,b) \notin R$ if $f=1$.
It is the same with the case of other mathematical set other than relations. for e.g. in a set $N$ of natural nos, if $x \in N$, $N_f=0$. If $x \notin N$, $N_f=1$.
Now, if $x$ is a natural no. it must satisfy the following conditions:-
1) $x > 0$
2) $x - [x] = 0$
Thus,
$N_f = 1 - (1-f_1)(1-f_2)$, where $f_1 = (x > 0)_f$
      $f_2 = (x-[x] == 0)_f$

Hence we see every mathematical set can be transformed into a relation set in standard form. Other examples are -
1) $W_f = 1 - (1-f_1)(1-f_2)(1-R_f)$ where $f_1 = (x >= 0)_f$
   (set of whole nos) $f_2 = (x-[x] == 0)_f$
2) $Z_f = (x-[x] == 0)_f$, set of integers
3) $R_f = (z^2 == |z|^2)_f$ set of real nos.
4) $C^c_f = (z != \bar{z})_f$
   set of pure complex nos. etc.
* $f$-function for prime nos, perfect nos. are given already.

For an element to be in a set, it must satisfy some given conditions. That's why a determinant function can be associated to each set.

Note: Set of Complex nos. also contain the real nos. when coefficient of $i$ is 0. Thus Complex set $C$ can be treated as an universal set in the context of No. system. Thus $C_f = 0$ always.

If a set $C$ is a result of some operations bet. $A$ and $B$, then $C_f$ can be obtained in terms of $A_f$ and $B_f$. Some illustrations are given below.
1) $C = A \cup B$
   $A_f \cdot B_f$
   Proof: If $(x \in A \cup B)_f$
   $\Rightarrow (x \in A \text{ or } x \in B)_f$
   $\therefore (x \in A)_f \cdot (x \in B)_f$
   $= A_f \cdot B_f$

2) $A \cap B$
   $\because x \in A \cap B \Rightarrow x \in A \text{ and } x \in B$
   $1 - (1-A_f)(1-B_f)$

3) $A-B$
   $\because x \in A-B \Rightarrow x \in A \text{ and } x \notin B \Rightarrow x \in A \text{ and } x \in B^c$
   $1 - B_f(1-A_f)$

4) $B-A$
   $1 - A_f(1-B_f)$

5) Prove that if $C = A \Delta B = (A-B) \cup (B-A)$ then
   $C_f = 1 - (A_f - B_f)^2$
   Proof: $C = A \Delta B = (A-B) \cup (B-A) = (A \cup B) - (A \cap B)$
   Now $(A \cup B)_f = A_f \cdot B_f$
   $= f_1 f_2$ (say)
   where $f_1 = A_f$, $f_2 = B_f$

   $(A \cap B)_f = 1 - (1-f_1)(1-f_2)$
   $C_f = ((A \cup B)-(A \cap B))_f = 1 - (1-f_1 f_2)(1-(1-f_1)(1-f_2))$
   $= 1 - \{ 1-f_1 f_2 - (1-f_1)(1-f_2) \}$
   $(\because f_1(1-f_1) = 0 \Rightarrow f_1 f_2 (1-f_1)(1-f_2) = 0)$

   $= f_1 f_2 + (1-f_1)(1-f_2)$
   $= 1 - (f_1+f_2-2f_1 f_2)$
   $= 1 - (f_1^2+f_2^2-2f_1 f_2)$ $(\because f_1=f_1^2)$
   $= 1 - (f_1-f_2)^2$
   $= 1 - (A_f - B_f)^2$
   = R.H.S

Thus, we see if $A_f=B_f$, $C_f=1$, else $C_f=0$.
Similarly, we can find '$f$' for all sets in terms of component sets.
Now if $A \subseteq B$, it implies $x \in A \Rightarrow x \in B$
but $x \in B \not\Rightarrow x \in A$
Thus $A$ has some more conditions to satisfy in addition to $B$.
$\therefore$ If $B_f = f_1$ then $A_f = 1 - (1-f_1)f$
where $f$ is the determinant $f^n$ of the additional conditions.
e.g. $N \subseteq Z$. If $Z_f = f_1$, then $N_f = 1 - f(1-f_1)$
Now, the additional condition here is $x > 0$.
$\therefore f = (x > 0)_f$
$\therefore N_f = 1 - (x > 0)_f (1 - Z_f)$

> **[Note]** The form used three times here, $1 - (1-f_1) f$, is not the AND rule. For an x that is in B and meets the additional condition, $f_1 = 0$ and $f = 0$, and it gives $A_f = 1$ (x = 1 gives $N_f = 1$: "1 is not a natural number"). The rule gives $A_f = 1 - (1-f_1)(1-f)$, which is what the notebook itself writes for N two pages earlier ($N_f = 1 - (1-f_1)(1-f_2)$).

more examples :-
1) $C_x$ (Coprime Tendency)
   $= x + \sum_{n=2}^{x} - \frac{a_n f_n}{n}$
   where $f_n = 1 - ((x \% n == 0) \; \&\& \; (n \in P))_f$
   and $a_{n+1} = a_n (1 - \frac{f_n}{n})$, $a_2 = x$

2) $(x \in F)_f$ where $F$ is the set of Fibonacci elements is

$(x \in F)_f = [ (x \in Z) \&\& ( \sqrt{5x^2+4} \in W || \sqrt{5x^2-4} \in W ) ]_f$
$\downarrow f_1$ (say) $\downarrow f_2$ (say) $\downarrow f_3$ (say)
$= 1 - (1-f_1)(1-f_2 f_3)$

For further discussion regarding determinant function, it is more useful when the truth value is considered 1 and false value as 0. In that case, the definitions change as follows.

1) $K = (R) ? a : b$
   $= b + R_f (a-b)$

2) $(R_1 || R_2 || \dots R_n)_f = 1 - (1-f_1)(1-f_2) \dots (1-f_n)$

3) $(R_1 \&\& \dots \&\& R_n)_f = f_1 f_2 \dots f_n$
   Other changes as required.

New definition and discussion later in this diary.

---

**Theorem**
1) If $\triangle DPC$ is a right angled triangle with $\angle P = 90^{\circ}$ and $\angle C = \theta^{\circ}$, then if $A$ and $B$ are two points on line $DC$ such that
   $\frac{AC}{BC} = \frac{AD}{BD} = k$ then $\frac{AP}{BP} = k$.

[Figure: the right-angled triangle DPC with the right angle at P; A on DC between D and C, B on DC produced beyond C; dashed lines complete a rectangle PEBQ, with Q on PC produced and E below P; θ is marked at C.]

Let $DC$ be $l$ and $AC$ be $a$.
$\therefore DA = l-a$ and $DB = l+BC$
According to condition,
$\frac{AC}{BC} = \frac{AD}{BD} \Rightarrow \frac{a}{BC} = \frac{l-a}{l+BC}$
and hence, $BC = \frac{al}{l-2a} \therefore \frac{AC}{BC} = \frac{l-2a}{l} = k$

From $\triangle DPA$, we get $AP^2 = AD^2 + DP^2 - 2 AD \cdot DP \sin \theta$
$\Rightarrow AP^2 = (l-a)^2 + (l \sin \theta)^2 - 2(l-a)(l \sin^2 \theta)$
$= (l-a)^2 + l^2 \sin^2 \theta - 2l(l-a) \sin^2 \theta$
$= (l-a)^2 + (l^2 - 2l(l-a)) \sin^2 \theta$
$= (l-a)^2 + (l^2-2l^2+2al) (1-\cos^2 \theta)$
$= l^2-2al+a^2 - l^2+2al$
   $- l(l-2a) (\cos^2 \theta)$
$= a^2 - l(l-2a) \cos^2 \theta$

> **[Note]** A sign: $(l^2 - 2l^2 + 2al)(1 - \cos^2 \theta) = -l(l-2a) + l(l-2a) \cos^2 \theta$, so the last two lines should have $+ l(l-2a) \cos^2 \theta$, and $AP^2 = a^2 + l(l-2a) \cos^2 \theta$. The end of the proof uses it with the plus sign.

Again $BP^2 = PQ^2 + PE^2$
$= (PC+CQ)^2 + PE^2$
Now, $PC = l \cos \theta$, $CQ = BC \cos \theta$
$= (\frac{al}{l-2a}) \cos \theta$
and $PE = (\frac{al}{l-2a}) \sin \theta$
$\therefore BP^2 = (l+\frac{al}{l-2a})^2 \cos^2 \theta + (\frac{al}{l-2a})^2 \sin^2 \theta$
$= \frac{l^2(l-a)^2 \cos^2 \theta + a^2 l^2 \sin^2 \theta}{(l-2a)^2}$
$= (\frac{l}{l-2a})^2 ((l-a)^2 \cos^2 \theta + a^2 \sin^2 \theta)$
$= \frac{1}{k^2} (l^2 \cos^2 \theta - 2al \cos^2 \theta + a^2 (\cos^2 \theta + \sin^2 \theta))$
$= \frac{1}{k^2} (l(l-2a) \cos^2 \theta + a^2)$
$\therefore \frac{AP^2}{BP^2} = \frac{k^2(l(l-2a) \cos^2 \theta + a^2)}{l(l-2a) \cos^2 \theta + a^2}$
$= k^2$
$\Rightarrow \frac{AP}{BP} = k$.
Hence, proved.

---

Thus we conclude if $A, B, C$ and $D$ are fixed points such that $\frac{AC}{BC} = \frac{AD}{BD} = k$ and $P$ be a point
Such that $\angle DPC = 90^\circ$ Then $\frac{AP}{BP} = k$

Locus of the point $P$ is the circle with diameter $CD$. Hence, the distance of every point on the circumference of that circle from $A$ and $B$ are proportional.
If we take $AB=l$, and the common ratio be $k$ then we get $\frac{AC}{l-AC} = k \Rightarrow AC = \frac{kl}{1+k}$
and $\frac{AD}{l+AD} = k \Rightarrow AD = \frac{kl}{1-k}$
$\therefore$ Diameter of the circle (d) = $\frac{kl}{1+k} + \frac{kl}{1-k}$
$= \frac{2kl}{1-k^2}$
and the radius ($r_c$) = $\frac{kl}{1-k^2}$

Note: When $k=1$, $r=\infty$, i.e. the circle is a straight line $\because$ a straight line is a circle with $\infty$ radius. Clearly so, since $C$ is the midpoint of $AB$. The line is $\perp$ bisector of $AB$. It can be verified that every point on the line is equidistant from $A$ and $B$, i.e. $k=1$.

## Power Factors

If $P$ is a prime no. and $m$ is any other no. greater than or equal to $P$ then
if $P^n = F(m)$ and $P \neq F(\frac{m}{P^n})$ then $n$ is called the exponent of factor $P$ for $m$ and is denoted $^m E_p$. If $P=2$, it is simply denoted as $E_m$. It is evident that $0 \le E_m$.
If $2 \neq F(m)$, $n=E_m=0$

Now $E_m$ for some common functions of $x$.

(i) Let $f(n) = n! = 1 \cdot 2 \dots n$. To find $E_x$ of $x!$.
We know, $x! = x(x-1)(x-2) \dots 2 \cdot 1$
Here we can see Among $x, x-1, \dots, 1$, 2 is present $^xQ_2$ times, $2^2$ is present $^xQ_4$ times $2^3$ is present $^xQ_8$ times and so on. But when 4 = F(q) then 2 = F(q) also. $\therefore$ 2 is already counted. An extra 2 ($\because 4=2 \times 2$) is counted similarly $^xQ_8$, $^xQ_{16} \dots$ etc are counted once. Hence $E_m = ^xQ_2 + ^xQ_4 + \dots$

(ii) Let $f(x) = ^x C_r$.
$^x C_r = \frac{x!}{r!(x-r)!}$
$\therefore E_{^xC_r} = E_{\lfloor x} - (E_{\lfloor r} + E_{\lfloor x-r})$

---

$E_{f(x)} = (^xQ_2 + ^xQ_4 + \dots) - (^rQ_2 + ^rQ_4 + \dots + ^{x-r}Q_2 + ^{x-r}Q_4 + \dots)$
$= (^xQ_2 - (^rQ_2 + ^{x-r}Q_2)) + (^xQ_4 - (^rQ_4 + ^{x-r}Q_4)) + \dots$

Now ${}^xQ_2 - ({}^rQ_2 + {}^{x-r}Q_2)$
$= {}^xQ_2 - (\frac{r - {}^rR_2}{2} + \frac{x - r - {}^{x-r}R_2}{2})$
$= {}^xQ_2 - \frac{x - ({}^rR_2 + {}^{x-r}R_2)}{2}$
$= \frac{x - {}^xR_2}{2} - \frac{x - ({}^rR_2 + {}^{x-r}R_2)}{2}$
$= \frac{{}^rR_2 + {}^{x-r}R_2 - {}^xR_2}{2}$
$= {}^{({}^rR_2 + {}^{x-r}R_2)}Q_2$ ($\because {}^xR_2 < 2$)
$\therefore E_{f(x)} = {}^{({}^rR_2 + {}^{x-r}R_2)}Q_2 + {}^{({}^rR_4 + {}^{x-r}R_4)}Q_4 + \dots$
Now $({}^{({}^rR_{2^n} + {}^{x-r}R_{2^n})}Q_{2^n})$ can maximum be 1 or else 0.
If $x \ge 2^n$ but $(r, x-r) < 2^n$ then it's 1,
but if $x < 2^n$, or $(r / x-r) \ge 2^n$, it is 0.

> **[Note]** The last clause is false: x = 6, r = 3, $2^n = 2$ has $r \ge 2$ and the term is $\frac{1+1}{2} = 1$. It is the remainders of r and x − r, not r and x − r themselves, that decide the term. Nothing later depends on the remark.

Note: 1. $E_{xy} = E_x + E_y$. Let $E_x = m$ and $E_y = n$
$x = 2^m k_1$, $y = 2^n k_2$ where $k_1, k_2$ odd
$xy = 2^{m+n} k_1 k_2 = 2^{m+n} k_3$ where $k_3$ is odd.
$\therefore E_{xy} = m+n = E_x + E_y$. Similarly $E_{x/y} = E_x - E_y$

2. If $E_x > E_y$ then $E_{x+y} = E_y$. Let $E_x=m, E_y=n$ such that $m>n$. $\therefore x = 2^m k_1, y = 2^n k_2$, $(k_1, k_2)$ odd
$\therefore x \pm y = 2^m k_1 \pm 2^n k_2$
$= 2^n (2^{m-n} k_1 \pm k_2)$ ($\because m>n$)
$= 2^n (2a \pm b)$ where $b$ is odd
$= 2^n \cdot \text{odd}$
$\therefore E_{x \pm y} = n = E_y$

3. If $E_x = E_y$, $E_{x \pm y} > E_y$. Let $E_x = E_y = m$
$x \pm y = 2^m (k_1 \pm k_2)$, $(k_1, k_2) \in$ odd
$\therefore k_1 \pm k_2$ is even
Hence $E_{x \pm y} > (m = E_y = E_x)$. If $k_1 = k_2$ then $E_{x-y} = \infty$. $\because$ if $k_1 = k_2$ and $E_x = E_y$ then $x=y$. $\therefore x-y=0$. $\therefore E_0=\infty$.

Now, we introduce another term $q$ such that
$P^q \le x < P^{q+1}$ or $0 < {}^xQ_{P^q} < P$
For $P=2$, $0 < {}^xQ_{2^q} < 2$ or ${}^xQ_{2^q} = 1$
$\therefore E_{\lfloor x} = {}^xQ_2 + {}^xQ_4 + \dots + {}^xQ_{2^q}$
$= {}^{x \cdot 2^{q-1}}Q_{2^q} + {}^{x \cdot 2^{q-2}}Q_{2^q} + \dots + {}^xQ_{2^q}$
$= {}^{x(2^{q-1} + 2^{q-2} + \dots + 1)}Q_{2^q} - r$, where $r$ is a small no.
$= {}^{x(2^q-1)}Q_{2^q} - r$
$= x - {}^xQ_{2^q} - r$
$\because {}^xQ_{2^q} = 1$, $\therefore$ if $x = 2^q$
$x - {}^xQ_{2^q} = x-1$
But if $x > 2^q$ then $x - {}^xQ_{2^q} = x-2$

> **[Note]** As written this disagrees with ${}^xQ_{2^q} = 1$ two lines above. The value x − 2 is right for ${}^{x(2^q-1)}Q_{2^q}$ when $2^q < x < 2^{q+1}$: that quotient is x less $\frac{x}{2^q}$ rounded up, which is 2.

$\therefore E_{\lfloor x} = x-2-r$

Now ${}^{3x}Q_4 - ({}^xQ_2 + {}^xQ_4)$ can max be 1 and hence
${}^{7x}Q_8 - ({}^xQ_2 + {}^xQ_4 + {}^xQ_8)$
$= {}^{3x}Q_8 + {}^xQ_2 - ({}^xQ_2 + {}^xQ_4 + {}^xQ_8) + 1$ or 0
$= {}^{3x}Q_8 - ({}^xQ_4 + {}^xQ_8)$ can max be 2.
and so on.
$\therefore r$ can maximum be $n-1$.
~~$\therefore x-2-r \le E_{\lfloor x} \le x-2$~~ [struck out on the page]
$\therefore x-2-(n-1) \le E_{\lfloor x} \le x-2$
$\Rightarrow x-(n+1) \le E_{\lfloor x} \le x-2$
$\therefore$ The approximacy of $E_{\lfloor x} = x - 2 - (x-(n+1)) = n-1$
Hence, as $x$ increases, approximacy of $E_{\lfloor x}$ also increases according to this formula. For small 'n' however, this is almost accurate.
If $x = 2^q$ or $2^q+1$, $E_{\lfloor x}$ is accurate.
When $x=2^q$
$E_{\lfloor x} = {}^xQ_2 + {}^xQ_4 + \dots + {}^xQ_{2^q}$
$= {}^{2^q}Q_2 + {}^{2^q}Q_4 + \dots + {}^{2^q}Q_{2^q}$
$= 2^{q-1} + 2^{q-2} + \dots + 1$
$= 2^q - 1$ ...(i)
$= x-1$
When $x = 2^q+1$,

> **[Note]** For $q \ge 1$. For q = 0, x = 2 and $E_{\lfloor 2} = 1$, not x − 2 = 0.

$E_{\lfloor x} = {}^{2^q+1}Q_2 + {}^{2^q+1}Q_4 + \dots + {}^{2^q+1}Q_{2^q}$
$= {}^{2^q}Q_2 + {}^{2^q}Q_4 + \dots + {}^{2^q}Q_{2^q} + {}^1Q_2 + {}^1Q_4 + \dots + {}^1Q_{2^q}$
($\because {}^{({}^{2^q}R_{2^n} + {}^1R_{2^n})}Q_{2^n} = 0$)
$= 2^q - 1 = x-2$

## General case

When $x = 2^{q_1} + 2^{q_2} + \dots + 2^{q_n}$, such that $q_1 > q_2 > \dots > q_n \ge 0$.
(Remembering every no. can be expressed as such)
$E_{\lfloor x} = ^xQ_2 + ^xQ_4 + \dots + ^xQ_{2^{q_1}}$
$= ^{2^{q_1} + \dots 2^{q_n}}Q_2 + \dots + ^{2^{q_1} + \dots 2^{q_n}}Q_{2^{q_1}}$
$= (^{2^{q_1}}Q_2 + \dots + ^{2^{q_1}}Q_{2^{q_1}}) + (^{2^{q_2}}Q_2 + \dots + ^{2^{q_2}}Q_{2^{q_2}})$
$+ \dots + (^{2^{q_n}}Q_2 + \dots + ^{2^{q_n}}Q_{2^{q_n}})$
($\because ^{2^{q_n}}Q_{2^{q_n+m}} = 0$, hence the other terms vanish)
$= 2^{q_1}-1 + 2^{q_2}-1 + \dots + 2^{q_n}-1$
(From (i))
$= (2^{q_1} + 2^{q_2} + \dots + 2^{q_n}) - n$ ($\because$ the total no. of terms = $n$)
$= x-n$
$\therefore E_{\lfloor x} = x-n$ where $n$ is the no. of '1's in $x$ being represented in binary form.

This is an accurate formula.
$\therefore E_{^xC_r} = E_{\lfloor x} - (E_{\lfloor r} + E_{\lfloor x-r})$
$= x-n_1 - (r-n_2 + x-r-n_3)$ where $n_1, n_2, n_3$ are no. of '1's in $x, r$ and $(x-r)$ resp. being represented in binary form.

$\Rightarrow E_{^xC_r} = n_2 + n_3 - n_1$
Now if $x = 2^q - 1$
$= 2^{q-1} + \dots + 2^0$
$\therefore n_1 = q$
Now $r$ and $(x-r)$ must together contain all of the terms of $x$'s formation and nothing more; $(n_2+n_3)$ will always be equal to $n_1 \therefore E_{^xC_r} = 0$
$\therefore ^xC_r$ will be odd, where $r$ is any no. $\le x$.
In general let,
$x = 2^{q_1} + 2^{q_2} + \dots + 2^{q_n}$, $q_1 > q_2 > \dots > q_n \ge 0$
and $(q_1, q_2, \dots q_n)$ belongs to Set $A$.
Again let $r = 2^{p_1} + 2^{p_2} + \dots + 2^{p_m}$, $p_1 > p_2 > \dots > p_m \ge 0$
and $(p_1, p_2, \dots p_m)$ belongs to set $B$.
Then if $B \subseteq A$, $E_{^xC_r} = 0$ ($\because$ if $B \subseteq A$)
$C \subseteq A$ where $x-r = 2^{r_1} + \dots 2^{r_a}$, $r_1 > \dots > r_a \ge 0$
and $(r_1, r_2, \dots r_a) \in C$
But if some of the members of set $B$ are not members of set $A$, then $E_{^xC_r} \neq 0$.

No. of 'r's $\le x$ for which $^xC_r$ is odd or $E_{^xC_r}=0$.
This is surely equal to all the $r$, where $r = 2^{p_1} + \dots + 2^{p_m}$, $p_1 > p_2 > \dots > p_m \ge 0$ and $B \subseteq A$
where $B = \{ p_1, \dots p_m \}$.
No. of $r = ^nC_0 + ^nC_1 + ^nC_2 + ^nC_3 + \dots + ^nC_n = 2^n$
But $^xC_r = ^xC_{x-r}$ So for $^xC_r$ to be unique, no. of $r = 2^{n-1}$.

If $x = 2^q$, then $n=1$. $\therefore$ No. of $r$ for which $^xC_r$ is unique and odd $= 2^0 = 1$ which is when $r=0$. $\therefore$ Thus, when $x=2^q$, $^xC_r$ is even if $0 < r < x$.
When $x$ is even then $E_{^xC_{x/2}} = 2n_2 - n_1$.
But $x = 2 \times \frac{x}{2}$
$= 2 \times (2^{p_1} + \dots + 2^{p_n})$ (say)
$= 2^{p_1+1} + \dots + 2^{p_n+1}$
$\therefore n_1 = n_2$
$\therefore E_{^xC_{x/2}} = 2n_1 - n_1 = n_1 = n$

Now Let $n$ for $x$ be denoted as $n_x$.
$n_1 = n_x$, $n_2 = n_r$, $n_3 = n_{x-r}$ and so on.
$n_{x+1}$ in terms of $n_x$.
If $x = 2^m-1$, $n_{x+1} = n_{2^m} = 1$, $n_x = m$
If $x = 2^{p_1} + 2^{p_2} + \dots + 2^{p_{m-1}} + 2^{p_m}$, i.e. $n_x = m$
then if $p_m = 0, p_{m-1} = 1, \dots p_{m-n} = n$ but $p_{m-n-1} > n+1$
then $n_{x+1} = n_x - n$

> **[Note]** On this page and the next the place counted in these conditions is written with the same letter n as the count $n_x$. It is a separate number: the exponents 0, 1, …, n are all present and the next one is larger than n + 1, that is, the binary form of x ends in exactly n + 1 ones. The statement is right: the count falls by n.

Proof: If $p_m > 0$, then $x+1 = 2^{p_1} + 2^{p_2} + \dots + 2^{p_m} + 2^0$
$\because p_1 > p_2 > \dots > p_m > 0$
Hence $n_{x+1} = m+1 = n_x + 1$
If $p_m = 0$, $p_{m-1} > 1$,
then $x+1 = 2^{p_1} + \dots + 2^{p_{m-1}} + 2^1$
$\therefore p_1 > \dots > p_{m-1} > 1 > 0$
$n_{x+1} = n_x$
Similarly if $p_m=0, p_{m-1}=1, p_{m-2} > 2$, then $n_{x+1} = n_x - 1$ and so on.

---

To find $n_{x+2}$, we get two cond.
(i) if $p_m = 0, p_{m-1} = 1, \dots p_{m-n} = n, p_{m-n-1} > n+1$
then $n_{x+2} = n_x + 1 - n$ (Can be easily proved as before so not shown)
(ii) if $p_m=1, p_{m-1}=2, \dots p_{m-n}=n+1, p_{m-n-1} > n+2$
then $n_{x+2} = n_x + 2 - n$

> **[Note]** Under the condition of (ii) the value is $n_x - n$: the places 1, …, n + 1 hold n + 1 ones, and adding 2 clears them and sets the place n + 2. x = 2, n = 0: $n_4 = 1$, and the formula gives 3.

To find $n_{x+3}$, we again get two cond.
(i) If $p_m = 0, p_{m-1} = 2, \dots p_{m-n} = n+1, p_{m-n-1} > n+2$
then $n_{x+2} = n_x - n$
(ii) If $p_m = 1, p_{m-1} = 2, \dots p_{m-n} = n+1, p_{m-n-1} > n+2$
then $n_{x+2} = n_x + 1 - n$

> **[Note]** Both formulas under "To find $n_{x+3}$" are written with $n_{x+2}$ on the page; they are the values of $n_{x+3}$, and as such both are right.

No. of conditions for $n_{x+k}$ are therefore $q$ where $^kQ_{2^q} = 1$ [written small at the edge of the page; the subscript may be $2^{q-1}$]

> **[Note]** With the subscript $2^{q-1}$ (k has q binary places) the count agrees with the cases above: one condition for k = 1, two for k = 2 and for k = 3. With $2^q$ it would be one less. The general statement is not proved here.

**Cor.** $E_{\lfloor 2^q+n} = ^{2^q+n}Q_2 + ^{2^q+n}Q_4 + \dots$
$= 2^{q-1} + 2^{q-2} + \dots + 1 + ^nQ_2 + ^nQ_4 + \dots$
$= 2^q - 1 + E_{\lfloor n}$
$= E_{\lfloor 2^q} + E_{\lfloor n}$ (If $n < 2^q$)
$= E_{\lfloor n \lfloor 2^q}$
$\therefore E_{\lfloor 2^q+n} = E_{\lfloor 2^q \lfloor n}$
or $E_{\frac{\lfloor 2^q+n}{\lfloor 2^q \lfloor n}} = 0$
$\therefore ^{2^q+n}C_n$ is odd for any whole no. value of $q$ and $n < 2^q$

General case: $^P E_{f(x)}$. ($P < x$) and $P$ is prime.
1) $f(x) = \lfloor x$
Let $x = a_0 P^n + a_1 P^{n-1} + \dots + a_{n-1} P + a_n$
where, $0 \le a_n < P$
$\therefore ^P E_{\lfloor x} = ^xQ_P + ^xQ_{P^2} + ^xQ_{P^3} + \dots + ^xQ_{P^n}$
$= ^{a_0 P^n + \dots a_n}Q_P + ^{a_0 P^n + \dots + a_n}Q_{P^2} + \dots$
$= (^{a_0 P^n}Q_P + ^{a_0 P^n}Q_{P^2} + \dots) + (^{a_1 P^{n-1}}Q_P + \dots) + \dots$
$= a_0 (P^{n-1} + \dots + 1) + a_1 (P^{n-2} + \dots + 1) + \dots + a_{n-1}$
$= \frac{a_0(P^n-1)}{P-1} + \frac{a_1(P^{n-1}-1)}{P-1} + \dots + \frac{a_{n-1}(P-1) + a_n(1-1)}{P-1}$
$= \frac{a_0 P^n + a_1 P^{n-1} + \dots + a_n}{P-1} - \frac{a_0 + a_1 + \dots + a_n}{P-1}$
$= \frac{x}{P-1} - \frac{\sum a_n}{P-1}$
$= \frac{x - \sum a_n}{P-1} \dots (i)$
Putting $P=2$, we get $E_{\lfloor x} = x - n$, $n$ the no. of '1's as obtained earlier. ($\because$ For $P=2, a_n = 1$ or $0$)

2) $f(x) = ^x C_r$. Let $\sum a_n$ for $x = S_1$, $r = S_2$, $x-r = S_3$
$\therefore ^P E_{^xC_r} = \frac{x-S_1}{P-1} - (\frac{r-S_2}{P-1} + \frac{x-r-S_3}{P-1})$
$= \frac{S_2 + S_3 - S_1}{P-1}$

---

Now by definition, we have $\sum a_n =$ Sum of all the digits of $x$ being represented in base $P$. Instead of $\sum a_n$ lets denote this sum by $S_P$, for instance.
$\therefore$ From (i),
$S_P = x - E_{\lfloor x} (P-1)$
Now $E_{\lfloor x} = ^xQ_P + ^xQ_{P^2} + \dots + ^xQ_{P^n}$
$\therefore S_P = x - (P-1) \sum ^xQ_{P^n}$ *

Condition for $^xC_r$ to be Coprime to $P$. (i.e. $^P E_{^xC_r} = 0$)
Let $x = a_0 P^n + a_1 P^{n-1} + \dots + a_q P^{n-q} + \dots + a_{n-1} P + a_n$
and $r = b_0 P^{n-q} + b_1 P^{n-q-1} + \dots + b_{q-1} P + b_q$
$\therefore x-r = a_0 P^n + a_1 P^{n-1} + \dots + P^{n-q} (a_q - b_0) + P^{n-q-1} (a_{q+1} - b_1) + \dots + (a_n - b_q)$
Now if any of the terms $a_q - b_0, a_{q+1} - b_1, \dots a_n - b_q$ is negative, $x-r = a_0 P^n + \dots + a_{q-1} P^{n-q-1} - c_1 P^{n-q} \dots - c_q$
where, $c_1, c_2, \dots c_q$ are positive whole nos.
$\therefore$ The constants will need change to retain positive values and hence $S_2 + S_3 > S_1$ as was proved in case of $P=2$.
$\therefore$ For $^xC_r$ to be coprime to $P$, Condition is: -
$a_q > b_0, a_{q+1} > b_1, \dots a_n > b_q$

> **[Note]** Two points. (1) "As was proved in case of P = 2" refers to the sentence "But if some of the members of set B are not members of set A, then $E_{^xC_r} \neq 0$", which is asserted there without proof; the step (a borrow raises the digit sum of x − r) is true, and is not argued anywhere. (2) With strict $>$ the condition fails for r = x ($^xC_x = 1$ is coprime to P, and every digit is equal). It must be $\ge$: no digit of r exceeds the digit of x in its place.

* Though $E_{\lfloor x} = \sum ^xQ_{P^n}$ only when $P$ is prime, the above eq^n is true.

The laws of $E_x$ applies for any value of $P$. These are
1) $^P E_{xy} = ^P E_x + ^P E_y$
2) $^P E_{x/y} = ^P E_x - ^P E_y$
3) $^P E_{x \pm y} = ^P E_y$, if $^P E_y < ^P E_x$
4) If $^P E_x = ^P E_y$, $^P E_{x \pm y} \ge (^P E_y = ^P E_x)$
5) $^P E_0 = \infty$
6) $^1 E_x = \infty$

> **[Note]** Laws 1 and 2 need P prime: for P = 4, $^4E_2 = 0$ and $^4E_{2 \cdot 2} = 1$. Laws 3 to 6 hold for every P. (That other values of P are meant is shown by law 6 and by "P is a prime no." being added only to the next sentence.)

These laws are true whether $x$ and $y$ are independent or not. But $x$ is dependent of $P$ i.e, $x = f(P) = Pq$, where $E_q = E_x - 1$, unless $E_x = 0$ ($P$ is a prime no.)
Now let $y = f(x)$. Then even if $E_x=0$, it does not imply $E_y=0$. for e.g. if $y = F_x$, i.e. the $x^{th}$ term of the General Fibonacci Series, then $y = f(x)$. But even when $^P E_x=0$, $^P E_{F_x}$ may not be 0. If $x=3$, $^2 E_3 = 0$, But $^2 E_{F_3} = ^2 E_2 = 1$.
Again if $x > P$, then $E_{\lfloor x} \neq 0$, even if $E_x=0$.
In fact in some cases, $E_{f(x)}$ is always $>0$ if $E_x = 0$. For e.g., if $f(x) = x^{P-1}-1$ and $E_x=0$ then $^P E_{f(x)} \ge 1$.
Again if $f(x) = \lfloor x-2 \; - 1$ then $^x E_{f(x)} = 1$. This is surely the case when $x$ is prime.

> **[Note]** Here $f(x)$ is $(x-2)! - 1$, the number of the test of Volume 1 §5.3. For a prime x the exponent is at least 1, not always 1: $9! - 1 = 362879 = 11^2 \times 2999$, so $^{11}E = 2$. For x = 2 and 3 the number is 0. The example before it has $\ge 1$.

In this respect, it is relevant to mention that $^x E_{\lfloor x-2}$ cannot be calculated as was given earlier since $x > x-2$. (Except when $x$ is prime).

---

In that case, let $x = P_1^{e_1} P_2^{e_2} \dots P_n^{e_n}$ where $(P_1, P_2, \dots P_n)$ are primes and $1 < (P_1, P_2 \dots P_n) < x$. $0 < (e_1, e_2 \dots e_n) < x$.
i.e. $x$ is not prime.
$\therefore$ Now $P_1, P_2, \dots P_n < x$, we can assume they're $\le x-2$. No prime factor of $x$ can be equal to $x-1$.
$\therefore ^{P_r} E_{\lfloor x-2} > 0$
Let $\lfloor x-2 = P_1^{^{P_1} E_{\lfloor x-2}} \dots P_n^{^{P_n} E_{\lfloor x-2}} k$ where $k$ is some no. coprime to $P_1, P_2 \dots P_n$.
$\therefore \frac{\lfloor x-2}{x} = P_1^{^{P_1} E_{\lfloor x-2} - e_1} P_2^{^{P_2} E_{\lfloor x-2} - e_2} \dots P_n^{^{P_n} E_{\lfloor x-2} - e_n} k$.
which is a whole positive no.
$\therefore ^x E_{\lfloor x-2} \neq 0$.

> **[Note]** What has been shown is only that each prime factor of x divides $\lfloor x-2$; "which is a whole positive no." is the claim itself. It is false for x = 4 ($\lfloor 2 = 2$ is not a multiple of 4) and true for every other composite x. Volume 1 §5.3 has the same statement with the same exception missing.

It is also evident $^x E_{\lfloor x-2} = m$, where $^{P_1} E_{\lfloor x-2} \ge m e_1, ^{P_2} E_{\lfloor x-2} \ge m e_2, \dots ^{P_n} E_{\lfloor x-2} \ge m e_n$ and there is at least one Prime factor of $x$ say $P_r$ such that $^{P_r} E_{\lfloor x-2} < e_r (m+1)$.
If $x = \frac{P^{n+1}-1}{P-1} = P^n + P^{n-1} + \dots + 1$
$\therefore \sum ^P a_n = n+1$
$\therefore ^P E_{\lfloor x} = \frac{x-n-1}{P-1}$

Properties regarding $S_P$.

At first we generalize and modify $S_P$ more.
Let $^x S_P = \sum a_n$. Then since $^x S_P$ is an integer denote it by $y$. Then $^y S_P$ can also be found out. Again if $^y S_P = z$, $^z S_P$ can be found out. Lets denote the no. of times $S_P$ is carried out on $x$ by $n$, and the resulting $S_P$ by $^x_n S_P$. $^x_n S_P$ can be called the relative value of $x$ to $P$ of $n^{th}$ order.
It can be easily seen $^x_n S_P$ can be found out upto a certain range. Since $^x_n S_P$ decreases with increase in $n$, after a certain $n$, $^x_n S_P$ will be less than $P$. Obviously with subsequent increase of $n$, $^x_n S_P$ will be the same since $^x S_P$ when $x < P$ is $x$. Thus there is a minimum value of $^x_n S_P$ for a certain $x$ and $P$, which is in the range $1$ and $P-1$. We shall call this value the absolute relative value of $P$ or in brief $^x A_P$.
Prop 1: - $^x A_P = ^{x+q(P-1)} A_P$. ($q \in W$)

> **[Note]** Two points. (1) x = 0: the repeated digit sum of 0 is 0, outside "the range 1 and P − 1", while $^{P-1}A_P = P-1$. Two pages on the notebook sets $^0A_P = P-1$ ("$\because P-1 = F(0)$"); with that the proposition holds for x = 0 as well. (2) The proof by cases is not complete: Case 2 with a further carry is left to "otherwise we have to resort to $^x_3 S_P$ and so on", and the passage from "$S_P$ differs by P − 1" to "$A_P$ is equal" is the proposition itself for a smaller number. The statement is true; it follows at once from $S_P = x - E_{\lfloor x}(P-1)$ on the page before, which says that x and $^xS_P$ differ by a multiple of P − 1.

Proof: -
Let $x = a_0 P^n + a_1 P^{n-1} + \dots + a_n$.
$\therefore x+P-1 = a_0 P^n + \dots + P(a_{n-1}+1) + a_n - 1$ $(a_0 \dots a_n < P)$
Case 1: If $a_{n-1} + 1 < P$.
We have $^x S_P = \sum a_n$
and $^{x+P-1} S_P = a_0 + \dots + a_{n-1} + 1 + a_n - 1$
$= \sum a_n$
$\therefore ^x S_P = ^{x+P-1} S_P \Rightarrow ^x A_P = ^{x+P-1} A_P$.

---

Similarly, $^x A_P = ^{x+P-1} A_P = ^{x+2(P-1)} A_P = ^{x+3(P-1)} A_P = \dots ^{x+q(P-1)} A_P$
Hence, proved.
Case 2 :- If $a_{n-1}+1 = P$,
$x+P-1 = a_0 P^n + \dots + P^2(a_{n-2}+1) + a_n - 1$
$\therefore ^{x+P-1} S_P = a_0 + a_1 + \dots + a_{n-2} + 1 + a_n - 1$
$= \sum a_n - a_{n-1}$
$= ^x S_P - (P-1)$ $(\because a_{n-1} = P-1)$
$\Rightarrow ^x S_P = ^{x+P-1} S_P + P-1 \dots (i)$
Again if $^{x+P-1}_2 S_P = b_0 P^m + \dots + P(b_{m-1}) + b_m$
where $b_{m-1} < P-1$, then eq^n (i) is true. Otherwise we have to resort to $^x_3 S_P$ and so on. Since for $^x A_P$, Coefficient of $P$ is $0$, i.e. $< P-1$, we have $^x A_P = ^{x+P-1} A_P$ from eq^n (i). Hence, proved. ($\because ^x A_P = ^{x+P-1} A_P \Rightarrow ^x A_P = ^{x+q(P-1)} A_P$)

Note 1: If $P=2$, $^x A_P = 1$ $\because$ the range 1 and $P-1$, i.e. 1 coincide in this case.
~~Note 2: For $^x_n S_P$ to be equal to $^{x+(P-1)}_n S_P$, the general condition is in the formation of $^x_{n-1} S_P$, coefficient of $P$ must be less than $P-1$.~~ [struck out on the page]

> **[Note]** This note is crossed out with slanting strokes. It comes back on the next page as the "Note: General condition …", with "and the constant must be greater than 0" added.

Case 3: If $a_n = 0$, we have
$x+P-1 = a_0 P^n + \dots + P(a_{n-1}+1) - 1$
$= a_0 P^n + \dots + P a_{n-1} + P-1$
$\therefore ^{x+P-1} S_P = ^x S_P + P-1$.
Similar proof as in case 2, follows.
Hence, $^x A_P = ^{x+P-1} A_P = \dots ^{x+q(P-1)} A_P$ for all cases. Proved.

**Note:** - General condition for $^x_nS_p = ^{x+P-1}_nS_p$.
In the formation of $^x_{n-1}S_p$, coefficient of $P$ must be less than $P-1$ and the constant must be greater than 0. For $^xS_p$ to be $= ^{x+P-1}S_p$, formation of $x$ is to be considered. $\because x = ^x_0S_p$ in real sense.

> **[Note]** For n = 1 this is right (it is the crossed-out Note 2 with the condition on the constant added: Case 1 of the proof). For n = 2 it is false: base 3, x = 17 = $122_3$: $^xS_3 = 5 = 12_3$, where the coefficient of 3 is 1 < 2 and the constant is 2 > 0, but $^x_2S_3 = 3$ and $^{x+2}_2S_3 = 1$.

**Corr:** If $x$ is a low multiple of $P-1$, $^xS_p = ^{2x}S_p = ^{3x}S_p = \dots = ^{qx}S_p$, for $q \le \frac{(P-1)^2}{x}$
It is clear, that $x \le (P-1)^2$.
**Proof:** Let $x = k(P-1)$, $1 \le k < P-1$
$\therefore x < P^2 - 2P + 1 < P(P-2) + 1$
i.e. coefficient of $P < P-1$ and constant $> 0$
$x = Pk - k$
$= P(k-1) + P-k$
$\because (k < P-1)$, we have $k-1 < P-1$ and $P-k > 0$
$\therefore ^xS_p = ^{x+P-1}S_p$.
Again, we have $qx = qk(P-1)$
$= P(qk-1) + P-qk \dots (i)$
For, $q \le \frac{(P-1)^2}{x}$, we have
**From (i)**,
$qx \le P(qk-1) + P - (\frac{P-1}{x})^2 \times \frac{x}{P-1}$

> **[Note]** The bracket on this line is drawn round the whole fraction; $\frac{(P-1)^2}{x}$ is meant, as on the next line. With it the subtracted term is P − 1, and the line says $qx \le P(qk-1) + 1$. Since $qx = P(qk-1) + P - qk$ and $qk \le P-1$, that is true with $\ge$, not $\le$ (P = 5, x = 4, q = 1: 4 and 1). The next lines are right, and the last is the hypothesis itself, $qx \le (P-1)^2$. What the conclusion needs is that the coefficient qk − 1 is at most P − 2 and the constant P − qk at least 1, and both follow from $qk \le P-1$.

$\Rightarrow qx \le P(\frac{(P-1)^2}{x} \cdot \frac{x}{P-1} - 1) + P - (P-1)$
$\Rightarrow qx \le P(P-2) + 1$
$\Rightarrow qx \le P(P-2) + 1$, i.e.
coefficient of $P < P-1$ and constant $\ge 1 > 0$.
Hence, proved.

---

For e.g. $12 = F(24) \therefore$ For $q$ in the range $1, 6$
$^{24q}S_{13} = 12$.
We also have $^{qx}S_p = qk-1 + P-qk = P-1$

**If $x = q(P-1)$, finding $^xS_p$ and $^xA_p$.**
Let $x = q(P-1)$
$= Pq - q$
$= P(q-k) + kP - q$ (To make the coefficients positive and $< P$)
$\therefore 0 \le kP - q < P$
$\Rightarrow P(k-1) < q \le Pk$
$\therefore k-1 = ^qQ_P \Rightarrow k = ^qQ_P + 1$

> **[Note]** $P(k-1) < q \le Pk$ gives $k-1 = ^qQ_P$ only when P is not a factor of q; when it is, $k = ^qQ_P$. In general k is $\frac{q}{P}$ rounded up, that is $^{q+P-1}Q_P$. The same form comes back as $k = ^{q-a_n}Q_P + 1$, $k = ^{(q - ^xA_p)}Q_P + 1$ and $k_1 = ^{q_1-a}Q_P + 1$ on the next three pages, and is one too many exactly when P is a factor of q − a. With the page's k the formulas fail in those cases: P = 3, q = 3, x = 6 = $20_3$ gives $(P-1)(k - ^{q-k}Q_P - \dots) = 4$, and $^xS_3 = 2$. With k read from its inequality, $k = ^{q-a+P-1}Q_P$, every formula that contains k is true as written, and the end result (i) does not contain k.

Now let $^{q-k}Q_P = k'$
$\therefore P(q-k) + kP-q$
$= P^2 k' + P(q-k-k'P) + kP-q$
Again, say $^{k'}Q_P = ^{q-k}Q_{P^2} = k''$
then $x = P^3 k'' + P^2(k'-k''P) + P(q-k-k'P) + kP-q$
and so on upto $P^n k^{(n-1)}$ such that $k^{(n-1)} < P$
$\therefore ^xS_p = \text{Sum of coefficients}$
$= kP - q + q - k - k'P + k' - k''P + k'' \dots$
$= k(P-1) - k'(P-1) - k''(P-1) - \dots$
$= (P-1)(k-k'-k''-\dots)$
$= (P-1)(k - ^{q-k}Q_P - ^{q-k}Q_{P^2} - \dots)$
where $k = ^qQ_P + 1$
$\therefore$ If $P-1 = F(x)$, $P-1 = F(^xS_p) = F(^x_2S_p) = \dots = F(^xA_p)$
But $1 \le ^xA_p < P$. In this range only $P-1$ is a multiple of $P-1$. $\therefore$ If $P-1 = F(x)$
$^xA_p = P-1$

**Finding $^xA_p$ for any $x$.**
We know, $^xA_p = ^{x-(P-1)}A_p = \dots = ^{x-q(P-1)}A_p$
But when $x - q(P-1) < P$, $^{x-q(P-1)}A_p = x - q(P-1)$
which is equal to $^xR_{P-1}$. But when $^xR_{P-1} = 0$
i.e., $P-1 = F(x)$, $\because ^xA_p$ cannot be $0$, it is equal to $(P-1)$, which is as obtained earlier.
i.e., when $P-1 \neq F(x)$, $^xA_p = ^xR_{P-1}$
and $P-1 = F(x)$, $^xA_p = P-1$. As such $^0A_p = P-1$ $\because P-1 = F(0)$

> **[Note]** This fixes the value at 0, which the definition leaves out (the repeated digit sum of 0 is 0, not in "the range 1 and P − 1"). It is what makes the rule for $x - y$ below hold when the two numbers have the same $A_p$, and Prop 1 hold for x = 0.

**Important:** If $x$ and $y$ are two nos., then
1) $^{x \pm y}A_p = (^xA_p \pm ^yA_p)A_p$
**Proof:** $^{x \pm y}A_p = ^{x \pm y}R_{P-1} = (^xR_{P-1} \pm ^yR_{P-1})R_{P-1}$
$= (^xA_p \pm ^yA_p)A_p$
Hence, Proved.

2) $^{xy}A_p = (^xA_p \cdot ^yA_p)A_p$
Proof: $^{xy}A_p = ^{xy}R_{P-1} = (^xR_{P-1} \cdot ^yR_{P-1})R_{P-1}$
$= (^xA_p \cdot ^yA_p)A_p$

**Note:** If $x_1, x_2, \dots x_n$ are $n$ nos. then
$^{x_1 \pm x_2 \pm \dots \pm x_n}A_p = (^{x_1}A_p \pm ^{x_2}A_p \pm \dots \pm ^{x_n}A_p)A_p$
and $^{x_1 \cdot x_2 \dots x_n}A_p = (^{x_1}A_p \cdot ^{x_2}A_p \dots ^{x_n}A_p)A_p$

**Find $^{x+q(P-1)}S_p$ when $^xS_p$ is given.**
Let $x = a_0 P^n + a_1 P^{n-1} + \dots + a_{n-2}P^2 + a_{n-1}P + a_n$
$\therefore x + q(P-1) = a_0 P^n + \dots + a_{n-2}P^2 + P(a_{n-1}+q) + a_n - q$
Now if $a_n - q$ is negative, then we have
$0 \le kP + a_n - q < P$, whence $k = ^{q-a_n}Q_P + 1$
let $x+q(P-1) = y$

---

$\therefore y = a_0 P^n + \dots + a_{n-2}P^2 + P(a_{n-1}+q-k) + kP + a_n - q$
Now let $^{a_{n-1}+q-k}Q_P = k'$. Then we have
$y = a_0 P^n + \dots + P^2(a_{n-2}+k') + P(a_{n-1}+q-k-k'P)$
$+ kP + a_n - q$
Similarly if $^{a_{n-2}+k'}Q_P = k''$, we have
$y = a_0 P^n + \dots + P^3(a_{n-3}+k'') + P^2(a_{n-2}+k'-k''P)$
$+ P(a_{n-1}+q-k-k'P) + kP + a_n - q$
and so on until, $a_{n-m} + k^{(m-1)} < P$
$\therefore ^yS_p = kP + a_n - q + a_{n-1} + q - k - k'P + a_{n-2} + k' - k''P +$
$k'' - k'''P + k''' - \dots$
$= k(P-1) - k'(P-1) - k''(P-1) - \dots$
$+ a_n + a_{n-1} + \dots$
$= (P-1)(k - k' - k'' - \dots) + ^xS_p$
where $k = ^{q-a_n}Q_P + 1$, $k' = ^{a_{n-1}+q-k}Q_P$, $k'' = ^{a_{n-2}+k'}Q_P$,
$k''' = ^{a_{n-3}+k''}Q_P$ and so on

Now if $x < P$, $a_n = x$, $a_{n-1} = a_{n-2} = \dots = a_0 = 0$
$\therefore ^{x+q(P-1)}S_p = ^xS_p + (P-1)(k-k'-k''-\dots)$
where $k = ^{q-x}Q_P + 1$, $k' = ^{q-k}Q_P$, $k'' = ^{q-k}Q_{P^2}$ and so on
$\therefore ^{x+q(P-1)}S_p = x + (P-1)(k - ^{q-k}Q_P - ^{q-k}Q_{P^2} - \dots)$
$(\because ^xS_p = x, \text{when } x < P)$

**Condition for $^xS_p$ to be equal to $^xA_p$.**
Let $^xA_p = y$. $\therefore$ Then $q = \frac{x-y}{P-1}$
Then $^xS_p = y + (P-1)(k - ^{q-k}Q_P - ^{q-k}Q_{P^2} - \dots)$

If $^xS_p = ^xA_p = y$, we have
$(P-1)(k - ^{q-k}Q_P - ^{q-k}Q_{P^2} - \dots) = 0$
$\Rightarrow k = ^{q-k}Q_P + ^{q-k}Q_{P^2} + \dots$
$= ^PE_{\lfloor q-k}$
where $q = ^xQ_{P-1}$
and $k = ^{(q - ^xA_p)}Q_P + 1$
**Note:** If $q < ^xA_p$, $\because ^xA_p < P$ we have
$q < P$ and $^xA_p - q < P$ $\therefore ^{q-^xA_p}Q_P = -1$
$\therefore k=0$
Again since, $^PE_{\lfloor q-k} = ^PE_{\lfloor q}$, where $q < P$
$\therefore ^PE_{\lfloor q-k} = 0$ ($\because P$ is prime)
$\therefore k = ^PE_{\lfloor q-k} = 0$
This implies that if $^xQ_{P-1} < ^xR_{P-1}$ then $^xS_p = ^xA_p$, always.
If $P-1 = F(x-y)$, then let $q_1 = ^xQ_{P-1}$, $q_2 = ^yQ_{P-1}$
and $^xA_p = ^yA_p = a$. Then we have $^xS_p = a + (P-1)(k_1 - ^{q_1-k_1}Q_P - \dots)$
$= a + (P-1)(k_1 - ^PE_{\lfloor q_1-k_1})$
and $^yS_p = a + (P-1)(k_2 - ^PE_{\lfloor q_2-k_2})$
$\therefore ^xS_p - ^yS_p = (P-1)(k_1 - k_2 - (^PE_{\lfloor q_1-k_1} - ^PE_{\lfloor q_2-k_2}))$
$\Rightarrow ^xS_p = ^yS_p + (P-1)(k_1 - k_2 - ^PE_{\frac{\lfloor q_1-k_1}{\lfloor q_2-k_2}})$
where $q_1 = ^xQ_{P-1}$, $k_1 = ^{q_1-a}Q_P + 1$
$q_2 = ^yQ_{P-1}$, $k_2 = ^{q_2-a}Q_P + 1$
and $P-1 = F(x-y)$
So if $^xS_p = ^yS_p$, it implies $k_1 - k_2 = ^PE_{\frac{\lfloor q_1-k_1}{\lfloor q_2-k_2}}$

---

When $^xA_p = P-1$, we get $^xS_p = P-1 + (P-1)(k - ^PE_{\lfloor q-k})$
$\Rightarrow ^xS_p = (P-1)(1 + k - ^PE_{\lfloor q-k})$
where $q = \frac{x-(P-1)}{P-1}$ and $k = ^{q-(P-1)}Q_P + 1$
$\Rightarrow q = ^xQ_{P-1} - 1$, $k = ^{^xQ_{P-1}-P}Q_P + 1$
$= ^xQ_{P(P-1)}$
$\Rightarrow q = \frac{x}{P-1}-1$, $k = ^{\frac{x}{P-1}}Q_P$
$\Rightarrow q = t-1$, $k = ^tQ_P$, say
where $x = t(P-1)$
$\therefore ^xS_p = (P-1)(1 + ^tQ_P - ^PE_{\lfloor q - ^tQ_P})$
Now let $x = t(P-1)$, $y = nt(P-1)$
$\therefore ^xS_p = (P-1)(1 + ^tQ_P - ^PE_{\lfloor t-1-^tQ_P})$
$^yS_p = (P-1)(1 + ^{nt}Q_P - ^PE_{\lfloor nt-1-^{nt}Q_P})$
$\therefore$ For $^yS_p = ^xS_p$,
$^tQ_P - ^PE_{\lfloor t-^tQ_P-1} = ^{nt}Q_P - ^PE_{\lfloor nt-^{nt}Q_P-1}$
$\Rightarrow ^PE_{\frac{\lfloor nt-^{nt}Q_P-1}{\lfloor t-^tQ_P-1}} = ^{nt}Q_P - ^tQ_P$
Now, $q-k = \frac{x-a}{P-1} - ^{q-a}Q_P - 1$
$= \frac{x-a}{P-1} - \frac{\frac{x-a}{P-1} - a - R}{P} - 1$ ($R = ^{q-a}R_P$)
$= \frac{x-a}{P-1} - \frac{\frac{x-a-a(P-1)-R(P-1)}{P-1}}{P} - 1$
$= \frac{x-a}{P-1} - \frac{x-aP-R(P-1)}{P(P-1)} - 1$
$= \frac{xP - aP - x + aP + R(P-1) - P(P-1)}{P(P-1)}$
$= \frac{(x-P+R)(P-1)}{P(P-1)} = \frac{x-(P-R)}{P} = ^xQ_P$ ($\because r < P \Rightarrow P-r < P$)

$\Rightarrow q-k = ^xQ_P$
$\Rightarrow ^xQ_{P-1} - k = ^xQ_P$
$\Rightarrow k = ^xQ_{P-1} - ^xQ_P$
$\therefore ^xS_p = a + (P-1)(^xQ_{P-1} - ^xQ_P - ^PE_{\lfloor ^xQ_P})$
$= a + (P-1)(^xQ_{P-1} - ^PE_{\lfloor x})$
We can obtain it thus too:
We know $^PE_{\lfloor x} = \frac{x - ^xS_p}{P-1}$
$\Rightarrow ^xS_p = x - (P-1)(^PE_{\lfloor x})$
$\Rightarrow ^xS_p = a + x - a - (P-1)(^PE_{\lfloor x})$
$= a + (P-1)(\frac{x-a}{P-1} - ^PE_{\lfloor x})$
$= a + (P-1)(^xQ_{P-1} - ^PE_{\lfloor x}) \dots (i)$

> **[Note]** $\frac{x-a}{P-1} = ^xQ_{P-1}$ only when $a < P-1$. When P − 1 is a factor of x, a = P − 1 and the quotient is $^xQ_{P-1} - 1$ (the notebook's own line "$q = ^xQ_{P-1} - 1$" on the page before). P = 3, x = 2: $^xS_3 = 2$, and (i) gives 2 + 2(1 − 0) = 4. The same reading applies to the lines that follow from (i).

Let $x > y$; Then, Again, if $P-1 = F(x-y)$, $^yA_p = ^xA_p = a$
$^yS_p = a + (P-1)(^yQ_{P-1} - ^PE_{\lfloor y}) \dots (ii)$
Sub. (ii) from (i), $\therefore ^xS_p - ^yS_p = (P-1)(^xQ_{P-1} - ^yQ_{P-1} - (^PE_{\frac{\lfloor x}{\lfloor y}}))$
If $^xS_p = ^yS_p$, it implies that
$^xQ_{P-1} - ^yQ_{P-1} = ^PE_{\frac{\lfloor x}{\lfloor y}}$
$\Rightarrow ^{x-y}Q_{P-1} = ^PE_{\frac{\lfloor x}{\lfloor y}}$ ($\because P-1 = F(x-y)$)
$\Rightarrow \frac{x-y}{P-1} = ^PE_{\frac{\lfloor x}{\lfloor y}}$

Now, $^xS_p = a + (P-1)(^xQ_{P-1} - ^PE_{\lfloor x})$
$\therefore ^x_2S_p = a + (P-1)(^{^xS_p}Q_{P-1} - ^PE_{\lfloor ^xS_p})$
$= a + (P-1)(^xQ_{P-1} - ^PE_{\lfloor x} - ^PE_{\lfloor ^xS_p})$ ($\because ^{^xS_p}Q_{P-1} = ^xQ_{P-1} - ^PE_{\lfloor x}$)
$= a + (P-1)(^xQ_{P-1} - ^PE_{\lfloor x \lfloor ^xS_p})$
Similarly, $^x_nS_p = a + (P-1)(^xQ_{P-1} - ^PE_{\lfloor x \lfloor ^xS_p \dots \lfloor ^x_{n-1}S_p})$ (from (i))

---

Now after certain $n$, $^x_nS_p = a$.
$\therefore ^xQ_{P-1} = ^PE_{\lfloor x \lfloor ^xS_p \lfloor ^x_2S_p \dots \lfloor ^x_{n-1}S_p}$
when $^x_nS_p = a$.
$= \sum ^xQ_{P^n} + \sum ^{^xS_p}Q_{P^n} + \dots + \sum ^{^x_{n-1}S_p}Q_{P^n}$
When $^xS_p = a$, $^xQ_{P-1} = ^PE_{\lfloor x} = \sum ^xQ_{P^n}$

**Sum of all factors of a no.**
Let $a = P_1^{e_1} \cdot P_2^{e_2} \cdot \dots P_n^{e_n}$, $(P_1, P_2 \dots P_n) \in P$
let $S$ be the sum of all factors.
All factors of $P_1^{e_1}$ = $1, P_1, P_1^2 \dots P_1^{e_1}$
$\therefore$ let $S_1 = 1 + P_1 + P_1^2 + \dots + P_1^{e_1}$
$= \frac{P_1^{e_1+1} - 1}{P_1 - 1}$
Now when $a = P_1^{e_1} \cdot P_2^{e_2}$
all factors of $a$ are formed by joining all factors of $P_1^{e_1}$ with all factors of $P_2^{e_2}$. Hence they're $S_2 = \sum_{m=1, n=1}^{e_1, e_2} P_1^m P_2^n$

> **[Note]** Starting the sum at 1 leaves out every factor in which one of the primes is missing (1, $P_1$, $P_2$, …). The next line is right, and corresponds to m = 0, n = 0.

$= (1+P_1+\dots+P_1^{e_1})(1+P_2+\dots+P_2^{e_2})$
$= (\frac{P_1^{e_1+1}-1}{P_1-1}) (\frac{P_2^{e_2+1}-1}{P_2-1})$
In the same way, it can be proved that
$S = (\frac{P_1^{e_1+1}-1}{P_1-1})(\frac{P_2^{e_2+1}-1}{P_2-1}) \dots (\frac{P_n^{e_n+1}-1}{P_n-1})$

**Lets recall on the basic properties of the nos. that can be expressed as sum of two squares,** i.e. $n = a^2+b^2$.

1) If $m = a^2+b^2$, $n = c^2+d^2$ then
$mn = k_1^2 + k_2^2$
$= k_3^2 + k_4^2$
where $k_1 = ac+bd$, $k_2 = ad-bc$
$k_3 = ad+bc$, $k_4 = ac-bd$
i.e. if $m$ and $n$ are two nos. which can be represented as the sum of two squares, $mn$ can also be rep. as the sum of two squares in 2 ways.
In general, if $a_1, a_2, a_3, \dots, a_n$ are $n$ nos. being rep. by sum of two squares, $a_1 a_2 a_3 \dots a_n$ can also be rep. as that in $2^{n-1}$ ways. This is because, $a_1 a_2$ gives rise to 2 ways each of which combines to $a_3$ giving rise to $4=2^2$ ways. Similarly, $a_1 \dots a_n$ gives rise to $2^{n-1}$ ways.

> **[Note]** The two expressions of 1) can be the same pair of squares: $2 = 1^2+1^2$ and $5 = 1^2+2^2$ both give $3^2+1^2$, and 10 has no other representation. They are different when a, b, c, d are positive, $a \neq b$ and $c \neq d$. In general $2^{n-1}$ counts expressions, not representations.

2) Converse of (1).
If $m = a^2+b^2$, and $P$ is a prime factor of $m$. Then
$P = c^2+d^2$, $(c,d \in W)$
i.e. all prime factors of a sq. sum nos. are also sq. sum nos.
* $^PE_m$ has to be odd.

**Proof of this property will be given later.**

3) If $m = a^2+b^2$, $(a,b) \in W$
then $2^n m = a_1^2+b_1^2$, $(a_1, b_1) \in W$
Proof: We know, $2 = 1^2+1^2$
$\therefore 2m = (a^2+b^2)(1^2+1^2)$
$= (a+b)^2 + (a-b)^2$ (from (i))
$= a_1^2+b_1^2$
Similarly, $2^2m = 2 \cdot 2m = 2(a_1^2+b_1^2)$
$= (a_1+b_1)^2 + (a_1-b_1)^2$
and so on. $\therefore 2^n m = a_1^2+b_1^2$, $(a_1, b_1) \in W$
In general,
$2^n m = [2^{\frac{n-1}{2}} (a+b)]^2 + [2^{\frac{n-1}{2}} (a-b)]^2$
if $n$ is odd.
$= (2^{\frac{n}{2}} a)^2 + (2^{\frac{n}{2}} b)^2$, if $n$ is even.

4) If $m = a^2+b^2$, and $m$ is odd.
then $m = 4k+1$, $k \in W$
Proof: If $m$ is odd, either of $a$ or $b$ must be odd but not both.
$\therefore$ let $a = 2c$, $b = 2d+1$
$\therefore m = a^2+b^2$
$= (2c)^2 + (2d+1)^2 = 4(c^2+d^2+d)+1$
$= 4K+1$, $K \in W$

5) If $m = a^2+b^2 \Rightarrow c^2 m = (ac)^2 + (bc)^2$
$= a_1^2 + b_1^2$
Similarly, If $c^2 = F(m)$, $\frac{m}{c^2} = (\frac{a}{c})^2 + (\frac{b}{c})^2 = a_1^2 + b_1^2$

> **[Note]** $c^2 = F(m)$ does not make c a factor of a and of b: $25 = 3^2+4^2$ with c = 5. The conclusion ($\frac{m}{c^2}$ is a sum of two squares of whole numbers) is true, but it needs the full description of such numbers by their prime factors, which is what Prop (2) is meant to give. The proof of Prop (2) uses this line.

6) If $m$ is an odd prime no. of the form $m=4k+1$, $k \in N$, then $m$ is a sq. sum no.
i.e. $m = a^2+b^2$, $(a,b) \in W$
Proof: $m = 4k+1$
$\Rightarrow 4 = F(m-1)$
$\therefore$ There are two nos. $a, b$ less than $m$ such that
$m = F(\frac{a^4-b^4}{a^2-b^2}) = F(a^2+b^2)$
$\therefore m = c^2+d^2$, $(c,d) \in W$ (from Prop(2))

> **[Note]** Three gaps. (1) No reason is given for the two numbers a, b. They exist (a number whose n-function is 4), but that needs numbers with a prescribed n-function, which neither volume has at this point. (2) Prop (2) carries the condition "$^PE_m$ has to be odd"; for two numbers below m the exponent of m in $a^2+b^2$ can be 2 ($5 = F(3^2+4^2)$ with exponent 2). With b = 1 it is 1. (3) Prop (2) itself is not proved (see the notes below).

Hence proved.

**Proof of Prop(2)**
Let $m = a^2+b^2$
and $m = P^n q$
where $P$ is a prime no., $n$ is odd and $P \neq F(q)$
$\Rightarrow m = P(P^{n-1} q)$
$\Rightarrow \frac{m}{P^{n-1}} = Pq \Rightarrow Pq = \frac{a^2+b^2}{P^{2k}}$, where $n=2k+1$
$\Rightarrow Pq = c^2+d^2$ (from Prop(5))
$\Rightarrow P = F(c^2+d^2)$

Now, let $n = c^2+d^2$
$\therefore$ There'll be a no. $k$ such that
$n = F(k^2+1)$ As proved earlier in this diary

> **[Note]** The earlier passage is for two numbers with no common factor. Without that it is false: $9 = 0^2+3^2$ is a factor of no $k^2+1$. Here c and d come from a division (Prop 5) and nothing is known about a common factor.

$\Rightarrow P = F(k^2+1) = F(\frac{k^4-1}{k^2-1})$

---

$(kRp) N_p = 4$
But it can only happen if $4 = F(P-1)$
or, $P = 4k+1$, $k \in W$

> **[Note]** For an odd P. For P = 2: $2 = F(1^2+1)$, and the n-function of 1 is 1, not 4.

Now $Pq = c^2+d^2$
If $q = r^2+s^2$
then we can easily find $P = a_1^2+b_1^2$
such that $a_1r + b_1s = c \dots (i)$
$a_1s - b_1r = d \dots (ii)$
Solving (i) and (ii), we can get $a_1$ and $b_1$.
So If $P$ is not a sq-sum no, $\frac{c^2+d^2}{P}$ is not too.

> **[Note]** Solving (i) and (ii) gives $a_1 = \frac{cr+ds}{r^2+s^2}$, $b_1 = \frac{cs-dr}{r^2+s^2}$: fractions in general (P = q = 5, $25 = 3^2+4^2$, $5 = 1^2+2^2$: $a_1 = \frac{11}{5}$). The conclusion drawn two lines below (the product of two numbers only one of which is a sq-sum is not a sq-sum) is true, by the full theorem.

But both of them are of the form $4K+1$.
$\therefore$ So, we conclude, product of two nos. only one of which is a sq. sum is not a sq-sum no.
Again if Product of two nos. $P$ and $q$ is a sq. sum no. rep. in 2 ways, i.e.
$Pq = a^2+b^2$
$= c^2+d^2$, $a \neq c$, and $a \neq d$.
then $P$ is also a sq. sum no.
$\because$ If we assume, $a = mx+ny$, $b = my-nx$
$c = mx-ny$, $d = my+nx$
we get, $\frac{a+c}{d-b} = \frac{m}{n}$ and $\frac{a+c}{b+d} = \frac{x}{y}$
$\therefore (\frac{a+c}{d-b})^2+1 = \frac{m^2+n^2}{n^2}$ and $(\frac{a+c}{b+d})^2+1 = \frac{x^2+y^2}{y^2}$
i.e. we find $P = m^2+n^2 = \text{sq-sum no.}$
$q = x^2+y^2 = \text{sq sum no.}$

Thus if $P$ and $q$ are not sq. sum no., but $Pq$ is so, $Pq$ can only be rep. in one way.

> **[Note]** False: $3 \times 195 = 585 = 3^2+24^2 = 12^2+21^2$, and neither 3 nor 195 is a sum of two squares. The formulas above give a factorization into two sums of two squares (here $45 \times 13$), not the given one: m, n, x, y are assumed to be whole numbers with $P = m^2+n^2$.

(Note: From now on, sq. sum nos. shall be symbolically written as $[S]_n$ where $n$ is the no. of ways).
$\therefore Pq = [S]_1$
Now let $r$ be an arbitrary no. such that
$r$ is a $[S]_1$.
$\therefore Pqr = [S]_2 \dots (i)$ ($\because$ Product of two $[S]_1$ is a $[S]_2$)

> **[Note]** "Product of two $[S]_1$ is a $[S]_2$" is false: 2, 5 and $10 = 2 \cdot 5$ are each a sum of two squares in exactly one way. With the note above this removes both premises of the contradiction that follows, so Prop (2) is not proved here. (It is true: it is part of Fermat's theorem on sums of two squares.)

But $Pqr = P(qr)$ where $P \neq [S]$ and $q \neq [S]$.
$\therefore qr \neq [S]$ ($\because$ Product of one $[S]$ and a non $[S]$ is a non $[S]$)
$\therefore Pqr$ can't be $[S]_2 \dots (ii)$ but can be either $[S]_0$ or $[S]_1$
Thus the two results (i) and (ii) contradicts each other. Hence $P$ must be $[S]_1$.
Thus every prime factor with an odd exponent in a $[S]$ is a $[S]_1$. Q.E.D.

**Corr:** ~~No composite no. can be a $[S]_1$.~~ [struck out on the page, with the first words of a proof] No composite no. with two or more prime factors having odd exp. can be $[S]_1$.
**Proof:** We know every P.F having odd exp. in $[S]$ is a $[S]_1$.
$\therefore$ Two or more P.F. when multiplied, gives $[S]_n$ where $n > 1$, $\therefore n \neq 1$.

> **[Note]** False as it stands: $10 = 2 \times 5 = 1^2+3^2$ in one way only, and so for 2p with any prime p = 4k + 1. The prime 2 is the cause ($2 = 1^2+1^2$ makes the two products of 1) the same). When the prime factors with odd exponent are all odd it is a classical fact (not checked in Lean); checked there for the product of two odd primes that are sums of two squares, where the two ways of 1) are different.

---

~~$\therefore$ Two or more multiplied gives $[S]_n$.~~ [struck out on the page]

## Probability Function
(Sequel of cond. f^n)

Lets consider a Relation set $R$
where $R = \{ (x,y) : x R_y, x \in A, x \in B \}$

> **[Note]** The last condition is written $x \in B$ on the page; $y \in B$ is meant.

Now consider two more single member sets $A$ and $B$ having $n_1$ and $n_2$ members respectively.
Now, we shall define the probability function $(R_f)_{A \times B}$ such that this f^n is the probability of the members of set $A$ to be related in $R$ with the members of set $B$.
Obviously, if a member, say $x \in A$ is related to $y \in B$ in $R$, then $(x,y) \in R$.
Again, $(x,y) \in A \times B \Rightarrow (x,y) \in (A \times B) \cap R$.
$\therefore$ Mathematically, $(R_f)_{A \times B} = \frac{n((A \times B) \cap R)}{n(A \times B)}$
$= \frac{n((A \times B) \cap R)}{n(A) \cdot n(B)}$

**Special case:**
If $n(A) = n(B) = 1$, $\therefore A$ and $B$ has only one element each, say $x$ and $y$ respectively.
$\therefore A \times B = \{ (x,y) \}$
$\therefore (A \times B) \cap R = \{ (x,y) \}$ if $x R_y$, else $(A \times B) \cap R = \phi$.

$\therefore n((A \times B) \cap R) = 0$ or $1$
$\therefore (R_f)_{(x,y)} = 0$ if $x \not R_y$
$= 1$, if $x R_y$.
This is when the probability function is called determinant function $f$.

> **[Note]** Here a related pair has the value 1. In the chapter on relational functions it was the other way round ("$R_f = 0$ corresponds to truth value and $R_f = 1$ corr. to false value"). The formula above, the number of related pairs divided by the number of pairs, needs the new convention, and so does "A very important formula" below. The change is not announced.

**Note:** $(R_f)_{A \times B}$ is also written in short as $R_f, f_R$ etc.
for simplicity.
* It is obvious that $0 \le f_n \le 1$.
$f=0$ when no element of $A$ can be related in $R$ with any element of $B$.
$f=1$, when all elements of $A$ can be related in $R$ with all elements of $B$.
In all other cases, $0 < f < 1$.
Sometimes when set $B$ is absent, $R$ is not a relation set but a single member set then $(R_f)_A$ is defined as the probability of the members of set $A$ to be a member of $R$.
Obviously,
$(R_f)_A = \frac{n(A \cap R)}{n(A)}$
$R_f$ is defined especially when $A, B$ contains finite no. of elements. For $n(A) = \infty$, $R_f=0$ for most of the times*. But in some
[in the box at the foot of the page:] * if $n(R)$ is finite but $n(A)n(B) = \infty$ then $P(R)=0$

---

cases, $R_f \neq 0$ and can be determined by taking the limit of $\frac{n(A \cap R)}{n(A)}$ when $n(A) \to \infty$.
Mathematically, $(R_f)_A = \text{lt}_{n(A) \to \infty} \frac{n(A \cap R)}{n(A)}$
for e.g. if $R = \{ x : x \in W, x \text{ is even} \}$
and $A = \{ x : x \in W \}$
Obviously $n(A) = \infty$
$(R_f)_A$ can be obtained by letting $n(A) = x$
$\Rightarrow$ Obviously, in $x$ elements, no. of even nos. $= \frac{x}{2}$

> **[Note]** For an odd x the first x whole numbers (0 to x − 1) contain $\frac{x+1}{2}$ even numbers. The limit is not affected.

$\therefore n(A \cap R) = \frac{x}{2}$ when $n(A) = x$.
$\therefore (R_f)_A = \text{lt}_{x \to \infty} \frac{x/2}{x} = \text{lt}_{x \to \infty} \frac{1}{2} = \frac{1}{2}$
$= 0.5$

**Properties of $(R_f)_{A \times B}$**
let $A \times B = C$. Then $(R_f)_C$ has the following prop.

1) If $R = R_1 \cup R_2$,
   $(R_f)_C = \frac{n(C \cap (R_1 \cup R_2))}{n(C)}$
   $= \frac{n(C \cap R_1) + n(C \cap R_2) - n(C \cap R_1 \cap R_2)}{n(C)}$


2) If $R = R_1 \cup R_2 \cup \dots \cup R_n$
   and $R_1, R_2, \dots, R_n$ are mutually exclusive,
   then
   $(R_f)_C = \frac{n(C \cap R_1) + n(C \cap R_2) + \dots + n(C \cap R_n)}{n(C)} = (R_{1f})_C + (R_{2f})_C + \dots + (R_{nf})_C$

   Corr: If $R_1 \cup R_2 \dots \cup R_n = R_u$
   then $((R_u)_f)_C = 1$
   or $n(C \cap R_1) + n(C \cap R_2) + \dots + n(C \cap R_n) = n(C)$

   for e.g. let $R_1 = \{ (x,y) : x == y \}$
   $R_2 = \{ (x,y) : x > y \}$
   $R_3 = \{ (x,y) : x < y \}$
   $R_1 \cup R_2 \cup R_3 = R_u$

   let $A = \{ 1, 2, 3, 4, 5 \}$
   $B = \{ 2, 4, 6, 8, 10 \}$
   $\therefore (R_{1f})_C = \frac{2}{25} = 0.08$
   $(R_{2f})_C = \frac{4}{25} = 0.16$
   $(R_{3f})_C = \frac{19}{25} = 0.76$
   Obviously $(R_{1f})_C + (R_{2f})_C + (R_{3f})_C = 1 = (R_u)_C$

---

$(R_f)_{A \times B}$ can be obtained using determinant function considering one element each from the sets.
Mathematically, $(R_f)_{A \times B} = \frac{n((A \times B) \cap R)}{n(A) \cdot n(B)} = \frac{\sum_{i=1}^{n(A)} \sum_{j=1}^{n(B)} (A_i R B_j)_f}{n(A) \cdot n(B)}$

**Note:** $\bar{R} \subseteq A \times B$
$\therefore P(R) = \frac{n(R)}{n(A) \cdot n(B)}$

1) $P(R_1 \&\& R_2 \&\& \dots \&\& R_n)$ where $R_1, \dots, R_n$ are mutually independent
   $= P(R_1) \cdot \dots \cdot P(R_n)$

2) $P(R_1 || R_2 || \dots || R_n) = 1 - (1-P(R_1))(1-P(R_2))\dots(1-P(R_n))$

> **[Note]** "Mutually independent" is written only at rule 1); it is needed here too. For $R_1 = R_2$ with $P = \frac{1}{2}$ the left side is $\frac{1}{2}$ and the right side $\frac{3}{4}$.

3) $P(R_1^c) = 1 - P(R_1)$

4) $P(R_1 || \dots || R_n)^c = P(R_1^c \&\& \dots \&\& R_n^c)$

Now consider the equation:
$k = a + P(R) \cdot (b-a)$
where $R$ is a relation from set $A$ to $B$
$\therefore P(R) = \frac{n(R)}{n(A) \cdot n(B)}$
Now, the value of $k$ evidently depends on $P(R)$.
If $P(R)$ is 0, i.e. $R = \phi$, $k = a$.

and if $P(R)=1$, i.e. $R \supseteq A \times B$, $k=b$.
In values of $P(R)$ in $(0,1)$, $k \in (a,b)$ if $a<b$ and $k \in (b,a)$ if $a>b$.
Thus $a$ and $b$ are the extreme possible values of $k$ and the interval $[a,b]$ or $[b,a]$ is called the general interval of $k$.
If $P(R)=0$ or $P(R)=1$ is not possible for a certain relation, the interval of $k$ is $(a,b]$ or $[a,b)$ or $(a,b)$.
**Note:** $P(x \in Q) = \sum_{n=0}^{\infty} P(x \cdot (10^n-1) \in Z)$ [under the $Q$ is written "rational no set"; after the first "=" a "$P(x \in R) =$" is struck out]

> **[Note]** The idea is that a number is rational when its decimal repeats, that is, when $x(10^n - 1)$ is a whole number for some n. As a formula it does not hold: that test finds only the decimals that repeat from the first place ($\frac{1}{2}$ and $\frac{1}{6}$ are left out), and the events for different n overlap (n and its multiples), so their probabilities cannot be added.

We know according to the theory of probability, $P(A)$, where $A$ is an event is given by, $P(A) = \frac{n(A)}{n(S)}$
where $S$ is the sample space, and $A \subseteq S$.
Now let $S$ contain only 1 element but the element is not a constant but a variable.
$\therefore n(S) = 1$.
Now, $S = \{x\}$
$\because n(A) = 0$ or $1$. $A$ is an event relating to $x$. Let the $A$ be defined as "$x$ belongs to $B$" or $x \in B$, where $B$ is a set.
$\because A \subseteq B$ and $A \subseteq S$.
$\therefore A = B \cap S$ and $P(A) = \frac{n(B \cap S)}{n(S)}$

---

If $S$ is a variable set such that $n(S)=1$,
$P(A) = n(B \cap S)$
$= n(B \cap \{x\})$
$= (x \in B)_f$
$= 0$ or $1$
Thus for an elementary variable sample space $P(A)$ is same as the determinant function of $B$ where event $A = "S \subseteq B"$
But $P(A) = \frac{n(B \cap S)}{n(S)}$ is true for all $S$.
When $S$ is a variable sample space $P(A)$ and $A$ is also a variable
$\therefore f(A) = m + P(A) \cdot (n-m) \dots (i)$ (is called a probability eq^n)
$= m(1-P(A)) + n P(A)$
$= m P(A^c) + n P(A)$
$= m P(\bar{A}) + n P(A)$

**Variable Set -**
Thus a variable set $A$ is a set such that all of its members are not constants, i.e. at least one of the members is a variable.
If $n(A)$ is the no. of elements in a set out of which $n$ elements are variable, then $n$ is called the degree of variety of the set* and $\frac{n}{n(A)}$ is called the Variancy. Evidently for an elementary variable, degree of variety = Variancy = 1
[in the box at the foot of the page:] * denoted by $d_A$

If variancy of $A$ (denoted by $V_A$)* = 1, $A$ is called a pure variable set, if $0 < V_A < 1$, $A$ is called impure variable set and if $V_A=0$, $A$ is called a constant set.
If $A$ is an infinite set, $n(A) = \infty$ $\therefore V_A = 0$, or $A$ is not a variable set.
Note: 1) Although an element of a variable set is a variable, it does not imply it can attain any value. In fact it can attain values only which satisfy the condition of the set.
2) In this chapter we will consider a variable set to be pure variable unless otherwise mentioned.
3) If $n(A)$ is a variable, $A$ is also a variable set.
If $S$ is a variable sample space, all the events connected to $S$ are also variable events.

**Illustration of a probability eq^n :-**
We know coprime tendency of $n$ is no. of relatively prime nos. of $n$ less than $n$.
Now if $S$ is a set of all natural nos. from $1$ to $n$ and $A$ is an event such that "HCF of $x$ and $n$ is 1", $x \in S$, then obviously, $C_n = n(A)$.
$= \frac{n(A)}{n(S)} \cdot n(S)$
$= P(A) \cdot n$ ($\because n(S)=n$)
[in the box at the foot of the page:] $* d_A = V_A \cdot n(A)$

---

This is of the form $k = m P(A) + n P(A^c)$ where $k=C_n$, $m=n$ and $n=0$.
Again since we know, $1$ and $n-1$ are always coprime to $n$, hence if we define $S$ as the set of natural nos. from $2$ to $n-2$, then
$C_n = 2 + P(A)(n-3)$
or $C_n + 1 = 3 P(A^c) + n \cdot P(A)$
Here $k = C_n + 1$, $m=n$, $n=3$

> **[Note]** Right as it stands: from $C_n = 2 + P(A)(n-3)$, $C_n + 1 = 3(1 - P(A)) + nP(A)$.

Similarly Prime tendency of $n$ can be given by
$P_n = P(P \cap S) \cdot n$
where $P$ is the set of prime nos. and $S$ is the set of natural nos. from $1$ to $n$.
$A = P \cap S$

**Dependence of a member variable on the other**
Let $A$ be a variable set such that $d_A > 1$.
Then let $A_1, A_2, \dots, A_k$, where $k=d_A$ are the member variables written according to the order of preference of attributing values.
(This means that while giving values to the variables $A_1$ will be given first followed by $A_2, A_3$ and so on). Then obviously the value of $A_1$ depends only on the condition of set $A$ (called a set condition and denoted as $C_A$) and nothing

else. But once a value is attributed to $A_1$, $A_2$ can't be have that same value since a set cannot distinguish bet. two member elements having same value. Thus, we impose an extra condition on the value of $A_2$ in addition to the normal $C_A$. Similarly, $A_3$ can't attain values attained by $A_1$ and $A_2$ and so on. In some sets, however according to the definitions, the extra conditions for $A_2, A_3 \dots$ etc are not merely due to unattainability of already attained values. It may also depend on a function related to previous member variables (known as dependency function).
For e.g. in a set of natural nos from $x$ to $x+n-1$ where $x$ is a variable, $A_1 = x$
and $A_m = A_{m-1}+1 \dots (i)$
Here eq^n (i) is the dependency f^n of member variables, when $A_1$ is given.
When the extra condition is only due to unattainability of already attained values (this condition is called the standard condition; denoted as $C_s$) then dependency f^n can be represented as
$A_m = A_k+a$, $1 \le k \le n$, $k \neq m$ and $a \neq 0$
In case of an extra condition present say $C_e$
total condition for $A_m$ to be in the set is $C_e \cap C_s \cap C_A$

---

**Illustration:**
1) Consider the set $A$ such that
   $A = \{ 0, A_1, A_2, \dots, A_n \}$
   Obviously,
   $d_A = n(A)-1$
   Here dependency f^n ($D_f$) of $A_m$, $m > 2$ is
   $A_m = A_{m-2} \% A_{m-1} \dots (i)$
   and dependency condition $C = C_s \cap C_A \cap C_e$
   where $C_e = (A_m == A_{m-2} \% A_{m-1})$
   $A_1$ is independent variable and
   $D_f$ of $A_2 = A_1 - k$, $k > 0$, $C = C_s \cap C_A \cap D_f$

   Now let's take a particular case $A_1 = 21, A_2 = 12$
   we see $A_2$ satisfy $C$
   $\therefore A_3 = A_1 \% A_2 = 9$
   $A_4 = A_2 \% A_3 = 3$
   $A_5 = A_3 \% A_4 = 0$
   But 0 is already been included in A.
   $\therefore A_5$ doesn't satisfy $C$. Also, $A_6 = A_8 = \dots = A_{2m} = 3$ and $A_5 = A_7 = \dots = A_{2m+1} = 0$
   which are already present.
   $\therefore A = \{ 0, 21, 12, 9, 3 \}$
   We can easily see that every time $A_{d_A}$ is the HCF of $A_1$ and $A_2$


A probability eq^n can also be generated in respect to this set.
$HCF(A_1, A_2) = P(B) \cdot n(A) \cdot A_n - (i)$, where $n = n(A)-1$ and $B = \{ 0 \}$
Obviously, $B \subseteq A$
and $P(B) = \frac{n(B)}{n(A)} = \frac{1}{n(A)}$.
$\therefore P(B) \cdot n(A) = 1$
$\therefore HCF(A_1, A_2) = A_n$ which we saw earlier.
eq^n (i) is of the form $k = m P(B) + n P(B^c)$
Here $k = HCF(A_1, A_2)$
$n=0$
and $m = n(A) \cdot A_n$

**A very important formula**
1) $n(A \cap B) = \sum_{i=1}^{n(A)} (A_i \in B)_f$
$\therefore P(A) = \frac{n(B \cap S)}{n(S)} = \frac{\sum_{i=1}^{n(S)} (S_i \in B)_f}{n(S)}$

> **[Note]** **The forward part of the notebook ends here** (left-hand page of `page96.jpg`). From the next line to the end of this transcript the notebook was written from the back of the book towards the front, while the photographs, and so the transcript, run from front to back. From here on the text therefore runs **against the order of writing**: inside a photograph the right-hand page was written before the left-hand page, and a passage that breaks off at the foot of a page is continued at the head of the page that comes *before* it here. To read in the order of writing, begin at the end of the transcript and take the pages backwards; the next lines ("If we know …", half a page) are the last thing written in that part. The transcript is left in the order of the photographs.

---

If we know, $q^{\frac{P-1}{2}} R_p$ when $q$ is odd prime,
and knowing, $2^{\frac{P-1}{2}} R_p = (-1)^{\frac{(P-1)(P+1)}{8}}$, we can easily find $m^{\frac{P-1}{2}} R_p$ where $m$ is composite.
If $m = P_1^{e_1} \cdot P_2^{e_2} \dots P_n^{e_n}$ and $P_r^{\frac{P-1}{2}} R_p = R_r$ then, we have
$m^{\frac{P-1}{2}} R_p = R_1^{e_1} R_2^{e_2} \dots R_n^{e_n}$

By the above formula, we can find that
$5^{\frac{P-1}{2}} R_p = 1$ only when $^PR_{10} = 1$ or $-1$. $\therefore$
In the F-series, $P = F(F_{P-1})$ when $^PR_{10} = 1$ or $-1$ i.e. $^PR_{10} = \pm 1$
$= F(F_{P+1})$, when $^PR_{10} \neq \pm 1$


$t = [(-1)^{[n(q-1) \pm \frac{8P \sum_{r=1}^{\frac{q-1}{2}} a_r + (q-1)(3q-1)}{8q}]}]$, if $q$ is odd
$= [\frac{(-1)^{n(q-1) \pm \frac{8P \sum_{r=1}^{\frac{q}{2}-1} a_r - 5q(q-2)}{8q}}}{\lfloor \frac{P-1}{2}}]$, if $q$ is even

i) If $q = F(P-1)$, $a_r = r$.
   So as a special case,
   $t = (-1)^{n(q-1) \pm (\frac{q-1}{2}) [(\frac{P-1}{2q}) (\frac{q+1}{2}) + 1]}$, if $q$ is odd
   $= \frac{(-1)^{n(q-1) \pm \frac{(q-2)(P-5)}{8}}}{\lfloor \frac{P-1}{2}}$, if $q$ is even.

ii) If $q = F(P+1)$, $a_r = q-r$
    $\therefore t = \frac{(-1)^{n(q-1) \pm \frac{(q-2)(3P-5)}{8}}}{\lfloor \frac{P-1}{2}}$, if $q$ is even
    $= (-1)^{n(q-1) \pm \frac{(P+1)(q-1)(3q-1)}{8q}}$, if $q$ is odd.

☆ **Ultimate formula for $q^{\frac{P-1}{2}} R_p$ where $q$ is odd prime**
If $^P R_q = r$ and $a$ be a no. $< q$ such that $q = F(ar-1)$
then let $a_1, a_2, a_3, \dots, a_{q-1}$ be the multiple $r$-series of $a$ w.r.t $q$.
then, $q^{\frac{P-1}{2}} R_p = (-1)^{\frac{(q-1)(P-1)}{2} + \frac{(q-1)(q+1)}{8} + S-1}$
where, $S = \sum_{i=1}^{\frac{q-1}{2}} a_i$

> **[Note]** **The formula is false as written.** q = 3, P = 13: $^PR_q = 1$, a = 1, S = 1, the exponent is 12 + 1 + 1 − 1 = 13 and the formula gives −1; but $3^6 = 729 = 13 \cdot 56 + 1$. Since $\frac{(q-1)(P-1)}{2}$ is always even, the formula says $q^{\frac{P-1}{2}}R_P = -(-1)^{\frac{(q-1)(q+1)}{8} + S}$ for every P, which is right exactly when P and q both leave 3 on division by 4. It disagrees with the notebook's own result for q = 3 on the pages written before this one ($3^{\frac{P-1}{2}}R_P = (-1)^{\frac{P \pm 1}{6}}$), and with the line written next, about 5. With the exponent $\frac{(q-1)(P-1)}{4} + \frac{(q-1)(q+1)}{8} + S$ it is the law of quadratic reciprocity together with Gauss's lemma. The page says "Without proof".

[in the box at the foot of the page:] **Without proof.**

---

We notice that, $q = F(a_1 P - 1)$
$= F(a_1 r P - r)$
But $q = F(a_r P - r)$
$\therefore a_r = ^{a_1 r}R_q$
$\therefore a_1, a_2, \dots, a_{q-1}$ is the multiple $R$ series of $a_1$ w.r.t $q$.
Again $a_r + a_{q-r} = q$
$\therefore$ ~~If $q$ is odd~~ $\frac{a_r P-r}{q} + \frac{a_{q-r} P - (q-r)}{q}$
$= P-1$
$\therefore$ Denom. of R.H.S becomes,
$\prod_{r=1}^{\frac{q-1}{2}} \lfloor \frac{a_r P-r}{q} \; \lfloor \frac{a_{q-r} P - (q-r)}{q}$ (If $q$ is odd)
and, $(\prod_{r=1}^{\frac{q}{2}-1} \lfloor \frac{a_r P-r}{q} \; \lfloor \frac{a_{q-r} P - (q-r)}{q}) \lfloor \frac{P-1}{2}$ (If $q$ is even)
$\therefore$ In $[]_R$*, RHS denom $= (-1)^{\sum_{r=1}^{\frac{q-1}{2}} \frac{a_r P - r}{q} - 1}$ (If $q$ is odd)
$= (-1)^{\sum_{r=1}^{\frac{q}{2}-1} \frac{a_r P-r}{q} - 1} \lfloor \frac{P-1}{2}$ If $q$ is even.

On further simplifications and combining with (i), we'll get
$[q^{qn}]_P = \frac{t \lfloor qn}{\lfloor n} \; \lfloor (\frac{a_1 P-1}{q} - n) \; \lfloor (\frac{a_2 P-2}{q} - n) \dots \lfloor (\frac{a_{q-1} P-(q-1)}{q} - n) \dots (ii)$
where,
[in the box at the foot of the page:] * $[a]_R$ signifies $^aR_P$

☆☆
Let $0 < q \le P$ and let $q = F(a_1 P-1)$ where $1 \le a_1 < q$
Now let $0 \le n \le \frac{a_1 P-1}{q}$

> **[Note]** Two conditions. $q = P$ is not possible (q is a factor of $a_1P - 1$), so $q < P$. And the argument divides by $\lfloor (\frac{a_rP-r}{q} - n)$ for every r, so it needs $n \le \frac{a_rP-r}{q}$ for every r, not only for r = 1.

$\therefore \lfloor (\frac{a_1 P-1}{q} - n) = \frac{\lfloor \frac{a_1 P-1}{q}}{(\frac{a_1 P-1}{q}) (\frac{a_1 P - (1+q)}{q}) \dots (\frac{a_1 P - (q(n-1)+1)}{q})}$
Within remainder []s w.r.t $P$, we have
$\frac{\lfloor (\frac{a_1 P-1}{q} - n)}{\lfloor \frac{a_1 P-1}{q}} = \frac{(-1)^n q^n}{[1 \cdot (1+q)(1+2q) \dots (1+q(n-1))]}$
Similarly, if $q = F(a_2 P-2) = F(a_3 P-3) \dots = F(a_{q-1} P-(q-1))$,
We can similarly get for $(a_r P-r)$, $1 \le r < q$
$\frac{\lfloor (\frac{a_r P-r}{q} - n)}{\lfloor \frac{a_r P-r}{q}} = \frac{(-1)^n q^n}{[r(r+q)\dots(r+q(n-1))]}$
Multiplying all of them, we get after simplifying
$\frac{(-q)^{n(q-1)}}{(1 \cdot 2 \dots q-1) (q+1)(q+2) \dots (qn-1)} = \frac{\lfloor (\frac{a_1 P-1}{q} - n) \dots \lfloor (\frac{a_{q-1} P-(q-1)}{q} - n)}{\lfloor \frac{a_1 P-1}{q} \dots \lfloor \frac{a_{q-1} P-(q-1)}{q}}$
$\Rightarrow q^{qn} = (-1)^{n(q-1)} \frac{\lfloor qn}{\lfloor n} \cdot \frac{\lfloor (\frac{a_1 P-1}{q} - n) \dots \lfloor (\frac{a_{q-1} P-(q-1)}{q} - n)}{\lfloor \frac{a_1 P-1}{q} \dots \lfloor \frac{a_{q-1} P-(q-1)}{q}} \dots (i)$

---

If $y$ is maxima or minima
$\frac{dy}{dk} = 0$
$\therefore k^{m-1} = a^{m-1}$ or $k = a$
$\therefore c = (r+1)k$
Again $\frac{d^2 y}{dk^2} = (rm)(r+1)^{m-1} (m-1) (k^{m-2} + r a^{m-2})$ * $> 0$.
$\therefore y$ is minimum at $a=k$
Now, Minimum value of $y = (kr+a)^m$ or $c = k(r+1) = kr+a$
$\therefore y \ge (kr+a)^m$
or, $(r+1)^{m-1} (rk^m+a^m) \ge (kr+a)^m$
Now, $\because k^m \le k_1$ and $k = k_2^{1/m}$
$\therefore (r k_2^{1/m} + a)^m \le (r+1)^{m-1} (r k_2 + a^m) \le (r+1)^{m-1} (r k_1 + a^m)$
Hence $P(r+1)$ is true.
[in a box:] * or $\frac{d^2y}{dk^2} = r(r+1)^{m-1} (k^{m-2} + r a^{m-2}) m(m-1)$
$RHS > 0$ if $m(m-1) > 0$
i.e. $m < 0$ or $m > 1$
i.e. $m \notin (0,1)$
Now, $P(0)$: $LHS = \frac{\sum a_k^0}{n} = \frac{n}{n} = 1$
$RHS = (\frac{\sum a_k}{n})^0 = 1 \therefore LHS \ge RHS$
$\therefore P(0)$ is true. Hence $P(n)$ is true for all $n \in N$

> **[Note]** The induction runs on the number of terms (from P(r) to P(r + 1)); what is checked here is the exponent m = 0. The base that is needed is one number, where both sides are $a_1^m$. The theorem is not affected.

We can easily verify that in this case
$\frac{T_n}{T_{n-1}} = \frac{\sum b_m k^n}{\sum b_m k^{n-1}} = k$
$\therefore <T_n>$ is a Geometric progression with common ratio $k$ and first term $\sum b_m$

☆ To prove $P(n): \frac{\sum_{k=1}^{n} a_k^m}{n} \ge (\frac{\sum_{k=1}^{n} a_k}{n})^m$ to be true if $m \notin (0,1)$
Let $P(r)$ be true $\therefore \frac{\sum_{k=1}^{r} a_k^m}{r} \ge (\frac{\sum_{k=1}^{r} a_k}{r})^m$
Let $L.H.S = k_1$; $R.H.S = k_2$ $\therefore k_1 \ge k_2$
$\therefore P(r+1): \frac{r k_1 + a^m}{r+1} \ge (\frac{r k_2^{1/m} + a}{r+1})^m$ where $a = a_{r+1}$
$\Rightarrow (r+1)^{m-1} (r k_1 + a^m) \ge (r k_2^{1/m} + a)^m$
Let $k_2^{1/m} = k \therefore k^m \le k_1$ if
let $y = (r+1)^{m-1} (r k^m + a^m)$ and $c = rk+a$ is constant as $y$ varies
$\therefore a = c-rk$
$\therefore \frac{dy}{dk} = (r+1)^{m-1} (m r k^{m-1} - r m a^{m-1})$
$= r m (r+1)^{m-1} (k^{m-1} - a^{m-1})$

---

Now $(\sum_{a=1}^{r} p) (\sum_{b=1}^{k} q)$
$= \sum_{a=1}^{r} (p \sum_{b=1}^{k} q)$
where $a$ is independent of $b$ and $q$ is independent of $a$.
$\therefore$ The eq^n becomes
$\sum_{m=1}^{r} (b_m k_m^{n-1} \sum_{a=1}^{r} b_a k_a^n \ln k_a) - \sum_{m=1}^{r} (b_m k_m^n \sum_{a=1}^{r} b_a k_a^{n-1} \ln k_a)$
$= 0$
(where $a \rightarrow m$ is indep.)
From now on symbol for independence is $a = I(b)$. let $b_a \ln k_a = c_a$
$\Rightarrow \sum_{m=1}^{r} (b_m k_m^{n-1} (\sum_{a=1}^{r} c_a k_a^n - k_m \sum_{a=1}^{r} c_a k_a^{n-1})) = 0$
$\Rightarrow \sum_{m=1}^{r} (b_m k_m^{n-1} (\sum_{a=1}^{r} c_a k_a^{n-1} (k_a - k_m))) = 0$
For this to be true it must be that $k_a = k_m$

> **[Note]** A gap. A sum $\sum c_m k_m^n$ that vanishes for every n has all its $c_m = 0$ only when the $k_m$ are different from one another; that is not argued, and here it is the conclusion itself. The same step is taken at "Since (i) is an identity and independent of n" on the page written before.

Since $a = I(m)$, it follows that $k_1 = k_2 = k_3 = \dots = k_r = k$ (say)

If $<T_n>$ is an A.P., $RHS$ must be constant $\neq 0$.
$\therefore k_m = 1$ or $0$ (all $k_s$ shouldn't be 0)
then $T_n - T_{n-1} = \sum b_m k_m a = d$ (a constant)
Thus, $T_n = T_0 + n d$
$= \sum b_m + n a \sum b_m k_m$
$= C + n d$
where $c = T_0$ (First term) and $d$ is the common diff.

To find condition for G.P.
Here, let $T_n = \sum_{m=1}^{r} b_m k_m^n$
$T_{n-1} = \sum_{m=1}^{r} b_m k_m^{n-1}$
$\therefore \frac{T_n}{T_{n-1}} = \frac{\sum b_m k_m^n}{\sum b_m k_m^{n-1}} = c (\text{constant})$
$\therefore \frac{d}{dn} (\frac{\sum b_m k_m^n}{\sum b_m k_m^{n-1}}) = 0$
$\Rightarrow (\sum b_m k_m^{n-1}) (\sum b_m k_m^n \ln k_m) - (\sum b_m k_m^n) (\sum b_m k_m^{n-1} \ln k_m)$
$= 0$

---

If in the series an additional $f(n)$ is added to each term, i.e.
$T_n = \sum_{m=1}^{r} a_m T_{n-m} + f(n)$
Then $T_n = \sum b_m k_m^n + R_n$
where $R_n = f(n) T_1 + f(n-1) T_2 + \dots + f(1) T_n$

> **[Note]** False as it stands. $T_n = 2T_{n-1} + 1$, $T_0 = 3$ ($bk^n = 3 \cdot 2^n$): $T_1 = 7$, and the formula gives 12. The series that multiplies f must be the solution of the rule that starts 0, …, 0, 1, not the series itself. Volume 1 (§7.4.4) has the right form for two terms, $R_n = \frac{1}{b} \sum f(r) F_{n+1-r}$.

$= \sum_{m=1}^{n} T_m f(n+1-m)$
$= \sum_{m=1}^{n} f(n+1-m) \sum_{a=1}^{r} b_a k_a^m$
$\therefore T_n = \sum_{m=1}^{r} b_m k_m^n + \sum_{m=1}^{n} (f(n+1-m) \sum_{a=1}^{r} b_a k_a^m)$
If $f(n) = a = \text{Constant}$
then $T_n = \sum b_m k_m^n + \sum_{m=1}^{n} a \sum_{p=1}^{r} b_p k_p^m$
$\therefore T_n - T_{n-1} = \sum b_m k_m^n + a \sum_{m=1}^{n} \sum_{p=1}^{r} b_p k_p^m$
$- \sum b_m k_m^{n-1} - a \sum_{m=1}^{n-1} \sum_{p=1}^{r} b_p k_p^m$
$= \sum b_m k_m^{n-1} (k_m - 1) + a \sum_{p=1}^{r} b_p k_p^n$
$= \sum b_m k_m^{n-1} (k_m(1+a) - 1)$

$$
\therefore x = \lim_{n \to \infty} \frac{b_1 k_1^n + b_2 k_2^n + \dots + b_r k_r^n}{b_1 k_1^{n-1} + b_2 k_2^{n-1} + \dots + b_r k_r^{n-1}}
$$

$$
= k_1 \cdot \lim_{n \to \infty} \frac{b_1 + b_2 (\frac{k_2}{k_1})^n + \dots + b_r (\frac{k_r}{k_1})^n}{b_1 + b_2 (\frac{k_2}{k_1})^{n-1} + \dots + b_r (\frac{k_r}{k_1})^{n-1}}
$$

App. L'Hospitals theorem, we get
$$
x = k_1 \lim_{n \to \infty} \frac{C_1 (\frac{k_2}{k_1})^n + \dots + C_{r-1} (\frac{k_r}{k_1})^n}{C_1 (\frac{k_2}{k_1})^{n-1} + \dots + C_{r-1} (\frac{k_r}{k_1})^{n-1}}
$$
where, $C_r = b_{r+1} \ln(\frac{k_{r+1}}{k_1})$

Or,
$$
x = k_1 \cdot \frac{k_2}{k_1} \lim_{n \to \infty} \frac{C_1 + C_2 (\frac{k_3}{k_2})^n + \dots + C_{r-1} (\frac{k_r}{k_2})^n}{C_1 + C_2 (\frac{k_3}{k_2})^{n-1} + \dots + C_{r-1} (\frac{k_r}{k_2})^{n-1}}
$$

Again applying L'Hosp. theorem and continuing the same process, we'll get finally
$$
x = k_r
$$

> **[Note]** L'Hospital's rule does not apply: after the division by $k_1^n$ the numerator and the denominator both tend to $b_1$ (when $k_1$ is the greatest in absolute value), so the quotient is not of the form $\frac{0}{0}$ or $\frac{\infty}{\infty}$. Applied all the same, it removes $b_1$, the term that decides the limit. For $T_n = 2^n + 1$ the limit is 2, not the last k. The limit is the k of greatest absolute value, the others dying out in comparison.
$$
\therefore \lim_{n \to \infty} \frac{T_n}{T_{n-1}} = k_m \quad \text{where } 1 \le m \le r
$$
since $m$ has no preference.

---

This is a polynomial in $k_m$ of degree $r$. and has $r$ solutions as $k_1, k_2, \dots, k_r$.
$\therefore$ We have,
$$
a_1 = k_1 + k_2 + \dots + k_r = \sum k_m
$$
$$
-a_2 = k_1 k_2 + k_2 k_3 + \dots = \sum k_{m_1} k_{m_2}
$$
$$
a_3 = \sum k_{m_1} k_{m_2} k_{m_3}
$$
and so on.

In general,
$$
a_m = (-1)^{m-1} \sum k_{m_1} k_{m_2} \dots k_{m_m}
$$

The values $b_1, b_2, \dots b_r$ determines the first $r$ terms of the series. Since $b$'s are $r$ in no. $r$ terms are required to know the whole series definite values of $b$'s and hence the whole series. Thus we can say that the series depends on the values of $r$ terms and hence it is a series with $r$ being the degree of dependency.
It may be noted that $k$ may not be always real. For e.g. if $a_1, a_2, \dots a_r$ are given, $k_1, \dots, k_r$ are the soln's of eq^n
$$
k^r - a_1 k^{r-1} - a_2 k^{r-2} - \dots - a_r = 0
$$
and may not be real.

$\lim_{n \to \infty} \frac{T_n}{T_{n-1}}$ exists - let us find it
let it be $x$.

If $T_n$ a series, $T_n$ is the $n^{th}$ term and
$$
T_n = a_1 T_{n-1} + a_2 T_{n-2} + \dots + a_r T_{n-r}
$$
for all $n > r$ ($a_r$ is constant)
then $T_n$ can be expressed in a general way as,
$$
T_n = b_1 k_1^n + b_2 k_2^n + b_3 k_3^n + \dots + b_r k_r^n
$$
where $(b_1, b_2, \dots b_r, k_1, k_2, \dots k_r)$ all are constants for the series.

> **[Note]** This needs the k's to be different from one another. $T_n = n$ obeys $T_n = 2T_{n-1} - T_{n-2}$, where both k's are 1, and it is not $b_1 \cdot 1^n + b_2 \cdot 1^n$.

and $a_m = f(k_1, k_2, \dots k_r)$ for $1 \le m \le r$

To find $a_m$ in terms of $k_1, \dots k_r$.

Now $T_n = \sum_{m=1}^{r} b_m k_m^n$
Again,
$$
T_n = \sum_{m=1}^{r} a_m T_{n-m}
$$
$$
\therefore \sum_{r} b_m k_m^n = a_1 \sum b_m k_m^{n-1} + a_2 \sum b_m k_m^{n-2} + \dots + a_r \sum b_m k_m^{n-r}
$$

$$
\therefore \sum_{m=1}^{r} b_m k_m^{n-r} (a_r + a_{r-1} k_m + \dots a_1 k_m^{r-1} - k_m^r) = 0 \dots (i)
$$

Since (i) is an identity and independent of $n$, we must have
$$
a_r + a_{r-1} k_m + \dots + a_1 k_m^{r-1} - k_m^r = 0
$$

> **[Note]** The same gap as in the condition for a G.P. (written after this): true when the $k_m$ are different from one another and no $b_m$ is 0, and that is not argued.

---

Obviously $\prod (b_n)$ depend on $n$.
if $n=2$, we got it
for $n=3$, it is as $t \cdot \frac{\lfloor (\frac{a}{P_1} - 1) \; \lfloor (\frac{a}{P_2} - 1) \; \lfloor (\frac{a}{P_3} - 1) \; \lfloor (\frac{a}{P_1 P_2 P_3} - 1)}{\lfloor (\frac{a}{P_1 P_2} - 1) \; \lfloor (\frac{a}{P_2 P_3} - 1) \; \lfloor (\frac{a}{P_1 P_3} - 1)}$ [the fourth factor of the numerator is written above the line, with a caret]
and so on.
Formula for $^bC_a$ (with accuracy (~~potential~~)) [the word in the inner brackets is struck out on the page]
Let $a = P_1^{e_1} P_2^{e_2} \dots P_n^{e_n}$
and $k = ^bC_a$
= union of multiples of $P_1, P_2 \dots P_n$ $\le b$

> **[Note]** As written k is two things. It is $^bC_a$, the number of numbers up to b with no factor in common with a; the union of the multiples is the set B below, and $n(B) = b - k$.

Let $A_r = \text{multiples of } P_r \le b$
where $1 \le r \le n$

and $B = A_1 \cup A_2 \cup \dots A_n$
So $n(B) = b-k$
Now $n(A_r) = [\frac{b}{P_r}]$

$\therefore k = b - n(B)$ = [struck-out working] [in a box:] $\sum_{k=1}^{n} (\sum (-1)^{k-1} [\frac{b}{P_{m_1} P_{m_2} \dots P_{m_k}}])$

> **[Note]** The boxed sum is $n(B)$ (by inclusion and exclusion), not k: "k = b −" is squeezed in before "n(B) =". Read: $n(B)$ = the sum, and $k = b - n(B)$.

If $P_1 P_2 \dots P_n = F(b)$
then,
$$
k = b (1 - \frac{1}{P_1}) (1 - \frac{1}{P_2}) \dots (1 - \frac{1}{P_n})
$$

$\therefore$ If $B = A_1 \cup A_2 \cup \dots \cup A_n$
then $k = \prod (B_r)$, where $r=1$ to $n(B)$
Here $n(B) = a - C_a$

Obviously, $P(B) = 1 - (1-P(A_1))(1-P(A_2))\dots(1-P(A_n))$
$$
\frac{n(B)}{a} = 1 - (1 - \frac{n(A_1)}{a})(1 - \frac{n(A_2)}{a}) \dots (1 - \frac{n(A_n)}{a})
$$
$$
1 - \frac{C_a}{a} = 1 - (1 - \frac{a/P_1}{a})(1 - \frac{a/P_2}{a}) \dots (1 - \frac{a/P_n}{a})
$$
or $\frac{C_a}{a} = (\frac{P_1-1}{P_1})(\frac{P_2-1}{P_2}) \dots (\frac{P_n-1}{P_n})$

Anyway, so $(\frac{\lfloor a-1}{k_1 \cdot \prod(B_r)}) = (a-1)$
or $(\frac{\lfloor a-2}{k_1 \prod(B_r)}) R_a = 1$
$\therefore$ R.H.S = 1, hence L.H.S must not have any multiples of $P_1$ to $P_n$
$\therefore (\frac{\lfloor a-2}{k}) R_a = (\frac{\prod(B_r)}{k_1}) R_a$

> **[Note]** The two lines before the "∵ R.H.S = 1" do not parse as written: with $\prod(B_r)$ the product of the numbers below a that are not coprime to a, the denominator should be $\prod(B_r)$ alone. The last line is the result. Read here as: k is the part of $\lfloor a-2$ made of the primes of a, and $k_1$ the same part of $\prod(B_r)$.

where for any $1 \le r \le n$,
$P_r \neq F(L.H.S)$
$\neq F(R.H.S)$

---

Now $R_{\frac{b}{2}} = a-1$. ($\because ^mN_a = b \Rightarrow R_{\frac{b}{2}} = a-1$)

> **[Note]** For a prime a this follows from $R^2 = 1 \Rightarrow R = 1$ or $a - 1$ (Volume 1, §2.4). For a composite a that step fails ($3^2$ leaves 1 on division by 8). The claim is still true under the assumption noted on the page written before this one (some m has $C_a$ remainders), because a − 1 is then itself one of the remainders.

$\therefore (R_1 R_2 \dots R_b) = (a-1)$
Here $(^n R_a \text{ is written as } (n))$
Now, $R_1$ to $R_b$ contains all nos. from 1 to $a-1$ which are coprime to $a$.
$\therefore \prod (R_r) = \frac{\lfloor a-1}{k}$
where $k$ is the product of all nos. from 1 to $a-1$ which are not coprime to $a$.
Obviously, they'll contain multiples of $P_1, P_2, \dots P_n$ present without repetitions.
Now, we know, if $n=2$, then
$k = \frac{(P_1 \cdot 2P_1 \dots (a-P_1)) (P_2 \cdot 2P_2 \dots (a-P_2))}{(P_1 P_2, 2 P_1 P_2, \dots (a - P_1 P_2))}$
$$
= \frac{P_1^{\frac{a}{P_1}-1} P_2^{\frac{a}{P_2}-1} \lfloor (\frac{a}{P_1}-1) \; \lfloor (\frac{a}{P_2}-1)}{(P_1 P_2)^{\frac{a}{P_1 P_2}-1} \lfloor (\frac{a}{P_1 P_2}-1)}
$$

This is same as in set theory.
Here let $A_1, A_2, \dots, A_n$ be $n$ sets where
$A_r = \text{multiples of } P_r \le a$

$$
= \frac{b}{(-b)^n (2G-a)} [ (\frac{-b}{G})^n - G^n ]
$$
$$
= \frac{F_n (-1)^{n-1}}{b^n}
$$
$$
\therefore G^{-n} = \frac{F_{-n}}{b} G + F_{-n-1}
$$
$$
= \frac{(-1)^{n-1} (F_n G - F_{n+1})}{b^{n+1}}
$$

Very important formula with derivation.
If $a = P_1^{e_1} \cdot P_2^{e_2} \dots P_n^{e_n}$
then to find $\frac{\lfloor a-2}{k} R_a$
where for any $1 \le r \le n$, $P_r \neq F(\frac{\lfloor a-2}{k})$

We know if $m \to a \in P$, then maximum no. of remainders R-series of $m$ can have is $C_a$.

> **[Note]** The maximum is reached only when some m has $^mN_a = C_a$ (a = 4, a power of an odd prime, or twice one). For a = 8 no m has 4 remainders, and what is built on this fails there: the product of 1, 3, 5, 7 leaves 1, not 7. The assumption is not stated.

This $^mS_p$ contains all nos. from 1 to $a-1$ such that all are coprime to $a$. Again, let the remainders be
$R_1, R_2, \dots, R_b$ where $b=C_a$.
$\therefore (R_1 R_2 \dots R_b) R_a = R_{1+2+3+\dots+b}$
$= R_{\frac{b(b+1)}{2}}$
Now $b$ is even. $\therefore \frac{b(b+1)}{2} R_b = \frac{b}{2}$

---

Note :- (1)
If $<T_n>$ is a series, $T_n$ is of the form
$$
T_n = k_1 k_2 (\frac{k_1^n - k_2^n}{k_1 - k_2}) = \frac{k_1^{n} - k_2^{n}}{\frac{1}{k_2} - \frac{1}{k_1}}
$$
then, $<T_n>$ is a bidependent series where
$a = k_1 + k_2$
$b = -k_1 k_2$
and $G = k_1$

2) If $f(x)$ can be expressed in the ascending powers of $x$ and $f(k_1)$ and $f(k_2)$ are real then
$$
\frac{f(k_1) - f(k_2)}{\frac{1}{k_2} - \frac{1}{k_1}} = \sum a_r T_r
$$
where $<T_r>$ is a bidependent series having $a = k_1 + k_2$, $b = -k_1 k_2$

3) For $a$ and $b$ to be rational,
obviously $k_1$ and $k_2$ have to be conjugate surds.
If $k_1 = c + \sqrt{d}$
$k_2 = c - \sqrt{d}$
so that $a = 2c$, $b = d-c^2$

4) $F_{-n} = \frac{b}{2G-a} [ G^{-n} - (\frac{-b}{G})^{-n} ]$
$$
= \frac{b}{2G-a} [ \frac{1}{G^n} - \frac{G^n}{(-b)^n} ]
$$

or, $(\frac{2G-a}{b}) S = e^G - e^{-b/G}$
or, $S = (\frac{b}{2G-a}) (e^G - e^{-b/G})$

**Corollary :-**
1) $(\frac{2G-a}{b}) S = ^nC_0 F_0 + ^nC_1 F_1 + ^nC_2 F_2 + \dots + ^nC_n F_n$
$$
= (^nC_0 + ^nC_1 G + ^nC_2 G^2 + \dots + ^nC_n G^n)
$$
$$
- (^nC_0 + ^nC_1 (\frac{-b}{G}) + ^nC_2 (\frac{-b}{G})^2 + \dots + ^nC_n (\frac{-b}{G})^n)
$$
or, $S = \frac{b}{2G-a} [ (G+1)^n - (1-\frac{b}{G})^n ]$

2) $S = F_0 + \frac{F_1}{\lfloor 1} - \frac{F_2}{\lfloor 2} - \frac{F_3}{\lfloor 3} + \dots \infty$
$$
= (1 - \frac{G^2}{\lfloor 2} + \frac{G^4}{\lfloor 4} - \dots)
$$
$$
+ (\frac{b}{G} - \frac{(b/G)^3}{\lfloor 3} + \frac{(b/G)^5}{\lfloor 5} - \dots)
$$
$$
= \cos G + \sin (\frac{b}{G})
$$

> **[Note]** The value is not right. With the signs + + − − the series is $\frac{b}{2G-a}[(\cos G + \sin G) - (\cos\frac{b}{G} - \sin\frac{b}{G})]$; the page keeps $\cos G$ and $\sin\frac{b}{G}$ and loses $\sin G$, $-\cos\frac{b}{G}$ and the factor. For the Fibonacci series the sum is 0.3202…, and the page's value is 0.532… (The sign before $\frac{F_2}{\lfloor 2}$ is written over another sign.)

$$
\therefore S = \sum a_r F_r
$$
$$
= \frac{b}{2G-a} [ \sum a_r G^r - \sum a_r (\frac{-b}{G})^r ]
$$
$$
= \frac{b}{2G-a} (S_1 - S_2) \quad \text{where } S_1 = f(G)
$$
$S_2 = f(\frac{-b}{G})$

---

Type III $S = F_0 + \frac{F_1}{\lfloor 1} + \frac{F_2}{\lfloor 2} + \frac{F_3}{\lfloor 3} + \dots \text{to } \infty$

[Note for Type I: If we take $r = \frac{1}{k}$
then we have
$$
S = \frac{1}{k^{n-1}} (F_1 + F_2 k + F_3 k^2 + \dots + F_n k^{n-1})
$$
or, $(\frac{b r^{n+1} - F_n b - r F_{n+1}}{r^2 - ar - b}) \frac{1}{r^{n-1}} = F_1 + F_2 k + \dots + F_n k^{n-1}$
$= S_1$ (say)
$$
\therefore S_1 = \frac{b k^2 - b k^{n+1} F_n - k^n F_{n+1}}{1 - ak - b k^2}
$$

If $|k| < 1$, $k^n \to 0$ as $n \to \infty$
$$
\therefore \lim_{n \to \infty} S_1 = S(\text{say}) = \frac{bk^2}{1-ak-bk^2}
$$

> **[Note]** Two slips. (a) Putting $r = \frac{1}{k}$ in (1) gives $b$ as the first term of the numerator, not $bk^2$ (for n = 1 the sum is $F_1 = b$). (b) $|k| < 1$ does not make $k^{n+1}F_n$ tend to 0, because $F_n$ grows like $G^n$: for the Fibonacci series and k = 0.9 the series diverges. The condition is $|kG| < 1$ (and $|k\frac{b}{G}| < 1$), and then $S = \frac{b}{1-ak-bk^2}$.
] [the Note for Type I is enclosed in square brackets on the page]

To find $S$ for type III, we need to use the formula for $F_n = \frac{b}{2G-a} [ G^n - (\frac{-b}{G})^n ]$
Putting the values for $F_0, F_1, \dots$ etc in S and simplifying we get
$$
(\frac{2G-a}{b}) S = (1 + \frac{G}{\lfloor 1} + \frac{G^2}{\lfloor 2} + \frac{G^3}{\lfloor 3} + \dots)
$$
$$
- (1 - \frac{b/G}{\lfloor 1} + \frac{(b/G)^2}{\lfloor 2} - \frac{(b/G)^3}{\lfloor 3} + \dots)
$$

Important relation :- We know $\frac{F_n}{F_{n-1}} = G + \Delta n$
where $\Delta n \to 0$ as $n \to \infty$
Let $\frac{F_{n-1}}{F_{n-2}} = G + \Delta n_1$

Then relation bet. $\Delta n_1$ and $\Delta n$ is as follows :-
$F_n = a F_{n-1} + b F_{n-2}$
$\Rightarrow \frac{F_n}{F_{n-1}} = a + \frac{b}{\frac{F_{n-1}}{F_{n-2}}}$

$\Rightarrow G + \Delta n = a + \frac{b}{G+\Delta n_1}$
$\Rightarrow \frac{b}{G+\Delta n_1} = G - a + \Delta n$
$\Rightarrow G + \Delta n_1 = \frac{b}{G-a+\Delta n}$

$\Rightarrow G + \Delta n_1 = (\frac{b}{G-a}) \cdot \frac{1}{(1+\frac{\Delta n}{G-a})}$
Now $\frac{b}{G-a} = G$
$\therefore G + \Delta n_1 = \frac{G}{1+\frac{\Delta n}{G-a}} \approx G(1 - \frac{\Delta n}{G-a})$
($\because \Delta n \ll G-a$)

$\therefore \Delta n_1 \approx - \frac{G \Delta n}{G-a} \Rightarrow \Delta n \approx -\Delta n_1 (1 - \frac{a}{G})$

$\because G-a \ge 0$, $\Delta n_1$ and $\Delta n$ are different in signs. If $G=a$, $\Delta n = 0 = \Delta n_1$

---

Simplifying, we get
$$
S_n = \frac{d}{a+b-1} [ b^2(F_{n-1}-1) + 2 b F_n + F_{n+1} - b(n+1) ]
$$
--- (4) [in a box]

> **[Note]** Formula (4) is right only when a + b = 2. a = 2, b = 1, n = 2: $S_2 = F_1 = 1$, and the formula gives 3. The slip is in the line "Adding, we get" (the foot of the page written before this one): the two sums are put in by (3) without their denominator a + b − 1. For the Fibonacci series a + b − 1 = 1 and it does not show. Right: $S_n = \frac{d}{(a+b-1)^2}[b^2(F_{n-1}-1) + 2bF_n + F_{n+1} - b] - \frac{dbn}{a+b-1}$.

In (2) if $r=G$, $S_n = \lim_{r \to G} (R.H.S)$
Now, $R.H.S = \frac{b r^{n+1} - F_n b - r F_{n+1}}{(r+G-a)(r-G)}$
Now, $G^{n+1} = \frac{F_{n+1} G}{b} + F_n$
or $F_n b = b G^{n+1} - F_{n+1} G$
Putting the value of $F_n b$ in RHS and simplifying we get
$$
R.H.S = \frac{b(\frac{r^{n+1} - G^{n+1}}{r-G}) - F_{n+1}}{r+G-a}
$$

$\therefore$ When $r=G$,
$S_n = \lim_{r \to G} RHS$
$$
= \lim_{r \to G} \frac{b(r^n + r^{n-1} G + \dots + G^n) - F_{n+1}}{r+G-a}
$$
$$
= \frac{b(n+1)G^n - F_{n+1}}{2G-a}
$$

Type II: $S_n = d F_{n-1} + 2d F_{n-2} + \dots + (n-1) d F_1$
$S_{n-1} = d F_{n-2} + \dots + (n-2) d F_1$
Subtracting,
$S_n - S_{n-1} = d(F_{n-1} + F_{n-2} + \dots + F_1)$
or $\frac{S_n - S_{n-1}}{d} = F_{n-1} + F_{n-2} + \dots + F_1$

To find R.H.S
Let $S = F_{n-1} + F_{n-2} + \dots + F_1$
$\therefore bS = b F_{n-1} + b F_{n-2} + \dots + b F_1$
$aS = a F_{n-1} + \dots + a F_2 + a F_1$

or $(a+b) S = a F_1 + b F_{n-1} + (F_n + F_{n-1} + \dots + F_3)$
$= ab + b F_{n-1} + F_n + S - F_2 - F_1$
or, $(a+b-1) S = b(F_{n-1}-1) + F_n$
or $S = \frac{b(F_{n-1}-1) + F_n}{a+b-1}$ --- (3)

$\therefore S_n - S_{n-1} = \frac{d}{a+b-1} [ b F_{n-1} - b + F_n ]$
$S_{n-1} - S_{n-2} = \frac{d}{a+b-1} [ b F_{n-2} - b + F_{n-1} ]$
$\dots$
$S_1 - S_0 = \frac{d}{a+b-1} [ b F_0 - b + F_1 ]$

Adding, we get
$S_n - S_0 = \frac{d}{a+b-1} [ b \{ b(F_{n-1}-1)+F_n \} - bn + b(F_n-1) + F_{n+1} ]$

---

Again,
$b S_n = b F_n + b r F_{n-1} + b r^2 F_{n-2} + \dots + b r^{n-1} F_1$
$r^2 S_n = r^2 F_n + \dots + r^{n-1} F_3 + r^n F_2 + r^{n+1} F_1$

Subtracting,
$(r^2-b) S_n = r^n F_2 + r^{n+1} F_1 + a r^2 (F_{n-1} + r F_{n-2} + \dots r^{n-3} F_2) - b F_n - b r F_{n-1}$
$= r^n ab + r^{n+1} b - b F_n - b r F_{n-1} + a r^2 (S_{n-1} - r^{n-2} F_1)$
$= b(r^{n+1} - F_n - r F_{n-1}) + a r^2 S_{n-1}$

or, $(r^2-b) S_n - a r^2 S_{n-1} = b(r^{n+1} - F_n - r F_{n-1})$ --- (ii)
Solving eq^n (i) and (ii), and simplifying
We shall get
$$
S_n = \frac{b r^{n+1} - F_n b - r F_{n+1}}{r^2 - ar - b} \dots (1)
$$
Now, $r^2-ar-b = (r-\frac{a}{2})^2 - (a^2+4b)/4$
$= (r-\frac{a}{2})^2 - (G-\frac{a}{2})^2$
$= (r+G-a)(r-G)$

$$
S_n = \frac{b r^{n+1} - F_n b - r F_{n+1}}{(r+G-a)(r-G)} \dots (2)
$$
$\therefore$ If $r=G$, $S_n = \lim_{r \to G} (RHS)$

~~Note: if $|r|<1$, $b r^{n+1} \to 0$ as $n \to \infty$~~ [struck out on the page]
$\therefore S = $

$100 k_1 k_2 + 100(k_1+k_2) + 21 = 30k+1$

> **[Note]** The product is wrong: $(10k_1+3)(10k_2+7) = 100k_1k_2 + 70k_1 + 30k_2 + 21$ (13 × 7 = 91, not 121). With it the equation becomes $80k_1k_2 + 56k_1 + 24k_2 + 17 = 5^{2n}$, which division by 5 does not exclude. So this proof does not hold. The statement is true (5 is a square for such a P).

$\Rightarrow 10(k_1 k_2 + k_1+k_2) + 2 = 3k = 3(\frac{5^{2n}-1}{24})$

or, $80(k_1 k_2 + k_1+k_2) + 16 = 5^{2n}-1$
or, $80(k_1 k_2 + k_1+k_2) + 17 = 5^{2n}$
which is not possible since $17 \neq m(5)$ but $80 = m(5)$
$\therefore P = 10k_1 \pm 1$ Hence proved.

Sum to series of $F_n$ :-
1) Type 1: $S_n = F_n + r F_{n-1} + r^2 F_{n-2} + \dots + r^{n-1} F_1$
$\therefore a S_n = a F_n + a r F_{n-1} + a r^2 F_{n-2} + \dots + a r^{n-1} F_1$
$r S_n = r F_n + r^2 F_{n-1} + \dots + r^{n-1} F_2 + r^n F_1$
Subtracting,
$\therefore (r-a) S_n = r^n F_1 - a F_n + (r (F_n - a F_{n-1}) + r^2 (F_{n-1} - a F_{n-2}) + \dots + r^{n-1} (F_2 - a F_1))$
$= r^n F_1 - a F_n + b \{ r F_{n-2} + r^2 F_{n-3} + \dots + r^{n-2} F_1 \}$
$= r^n F_1 - a F_n + b \{ S_{n-1} - F_{n-1} \}$

$\therefore (r-a) S_n - b S_{n-1} = r^n b - F_{n+1}$ --- (i)

---

or $3^{\frac{P-1}{2}} R_p = (-1)^{\frac{P+1}{2}}$
$\therefore 3^{\frac{P-1}{2}} R_p = (-1)^{\frac{P \pm 1}{6}} R_p$
where $6 = F(P \pm 1)$

To prove if $P = F(\frac{5^{2n+1}-1}{4})$
then $^P R_{10} = \pm 1$ i.e. $P = 10k \pm 1$
Proof:
$\frac{5^{2n+1}-1}{4} = 1 + 5 + 5^2 + \dots + 5^{2n}$
$= 1 + 5(1 + 5 + \dots + 5^{2n-1})$
$= 1 + 5(1+5)(\frac{5^{2n}-1}{5^2-1})$
$= 1 + 30 (\frac{5^{2n}-1}{24})$
$= 1 + 30 k$
Lets assume $P = F(1+30k)$ and $P \neq 10k_1 \pm 1$
$\because P \neq 10k_1 + 5$
$\therefore P = 10k_1 + 3$ or $P = 10k_2 + 7$

$\therefore \frac{1+30k}{10k_1+3} = 10k_2+7$
So that $(10k_1+3)(10k_2+7) = 30k+1$

$$
\frac{(-1)^{n-1} 3^n \lfloor \frac{P+1}{3}}{[2 \cdot 5 \dots (3n-4)]}
$$

$$
= \frac{(-1)(-1)^{n-1} 3^n}{\lfloor \frac{2P-4}{3} \; [2 \cdot 5 \dots (3n-4)]}
$$

$$
\frac{(-1)^n 3^n}{(\frac{2P-4}{3}) (\frac{2P-7}{3}) \dots (\frac{2P-(3n-5)}{3}) \; \lfloor (\frac{2(P+1)}{3} - n) \; [2 \cdot 5 \dots (3n-4)]}
$$

$$
= \frac{(-1)^{2n-2} 3^{2n-2}}{1 \cdot 2 \cdot 4 \cdot 5 \dots (3n-5)(3n-4) \; \lfloor (\frac{2(P+1)}{3} - n)}
$$

$$
= \frac{3^{3n-3} \lfloor (n-1)}{\lfloor (\frac{2(P+1)}{3} - n) \; \lfloor (3(n-1))}
$$

Special case :- $n = \frac{P+1}{3} - n$
or $n = \frac{P+1}{6}$
$$
\therefore \lfloor \frac{P+1}{6} = \frac{3^{\frac{P-1}{2}-2} \lfloor (\frac{P+1}{6}-1)}{\lfloor \frac{P+1}{2} \; \lfloor (\frac{P-1}{2}-2)}
$$

$$
\Rightarrow \frac{P+1}{6} = \frac{3^{\frac{P-1}{2}-2}}{(\lfloor \frac{P-1}{2})^2 (\frac{P+1}{2}) (\frac{2}{P-1}) (\frac{2}{P-3})}
$$

$$
\Rightarrow \frac{1}{2} = \frac{3^{\frac{P-1}{2}-1}}{(\lfloor \frac{P-1}{2})^2 \cdot \frac{2}{3}}
$$

$$
= \frac{-3^{3n}}{\lfloor (\frac{2(P-1)}{3} - n) \cdot \frac{[1 \cdot 2 \cdot 3 \dots 3n]}{[1 \cdot 2 \dots n]}}
$$
$$
\therefore \lfloor (\frac{P-1}{3} - n) R_P = (\frac{-3^{3n} \lfloor n}{\lfloor (\frac{2(P-1)}{3} - n) \; \lfloor 3n}) R_P
$$

Special case: $n = \frac{P-1}{3} - n$
or $n = \frac{P-1}{6}$
$$
\therefore \lfloor \frac{P-1}{6} = \frac{-3^{\frac{P-1}{2}} \lfloor \frac{P-1}{6}}{(\lfloor \frac{P-1}{2})^2}
$$

or, $3^{\frac{P-1}{2}} R_P = (-1)^{\frac{P+1}{2}} \cdot (-1)$
$= (-1)^{\frac{P-1}{2}}$

Thus, If $3 = F(P-1)$ and $4 = F(P-1)$
i.e., $12 = F(P-1)$, then $^3N_P = F(\frac{P-1}{2})$

If $6 = F(P-1)$ but $12 \neq F(P-1)$, $^3N_P \neq F(\frac{P-1}{2})$

Similarly,
$$
\lfloor (\frac{P+1}{3} - n) = \frac{\lfloor (\frac{P+1}{3} - n) \; \lfloor \frac{P+1}{3}}{\lfloor \frac{P+1}{3}}
$$

$$
= \frac{\lfloor \frac{P+1}{3}}{(\frac{P+1}{3})(\frac{P-2}{3})(\frac{P-5}{3}) \dots (\frac{P-(3n-4)}{3})}
$$

Hence $^2N_P = F(\frac{P-1}{2})$, if and only if $8 = F(P+1)$ or $F(P-1)$ ["and only if" is written above the line]
$\therefore 2^{\frac{P-1}{2}} R_P = (-1)^{\frac{P \pm 1}{4}}$
where $4 = F(P \pm 1)$

To find
$\lfloor (\frac{P-1}{3} - n)$, when $3 = F(P-1)$

$R = \lfloor (\frac{P-1}{3} - n) = \frac{\lfloor (\frac{P-1}{3} - n)}{\lfloor \frac{P-1}{3}} \cdot \lfloor \frac{P-1}{3}$

$$
= \frac{\lfloor \frac{P-1}{3}}{(\frac{P-1}{3})(\frac{P-4}{3}) \dots (\frac{P-(3n-2)}{3})}
$$
$$
= \frac{\lfloor \frac{P-1}{3}}{\frac{(-1)^n}{3^n} [1 \cdot 4 \dots (3n-2)]}
$$

Now, $\lfloor \frac{P-1}{3} \; \lfloor \frac{2(P-1)}{3} = (-1)^{P - \frac{P-1}{3}} = -1$
($\because \lfloor (P-n) \; \lfloor (n-1) = (-1)^n$ and $P - \frac{P-1}{3}$ is odd)

$$
\therefore R = \frac{(-1)^{n-1} 3^n}{\lfloor \frac{2(P-1)}{3} \; [1 \cdot 4 \dots (3n-2)]}
$$

$$
= \frac{(-1)^{n-1} 3^n}{[(\frac{2P-2}{3}) (\frac{2P-5}{3}) \dots (\frac{2P-(3n-1)}{3})] \; \lfloor (\frac{2(P-1)}{3} - n) \; [1 \cdot 4 \dots (3n-2)]}
$$
$$
= \frac{(-1)^{2n-1} 3^{2n}}{\lfloor (\frac{2(P-1)}{3} - n) \; [1 \cdot 2 \cdot 4 \cdot 5 \dots (3n-2)(3n-1)]}
$$
[the exponent of $-1$ in the last line is blotted on the page; $2n-1$ is read, which the next step needs]

Special cases :-
i) Let $\frac{P-1}{2} - n = n-1$
or $n = \frac{P+1}{4}$ when $4 = F(P+1)$

$$
\therefore \lfloor \frac{P+1}{4} = \frac{(-1)^{\frac{P+1}{4}} \cdot 2^{\frac{P-1}{2}} \cdot r \; \lfloor \frac{P+1}{4}}{\lfloor \frac{P-1}{2}}
$$
or, $2^{\frac{P-1}{2}} R_P = (-1)^{\frac{P+1}{4}}$ ($\because r = \lfloor \frac{P-1}{2} R_P$)

> **[Note]** In the formula of case i) the general formula gives $\lfloor (\frac{P+1}{4} - 1)$ on both sides, where the page has $\lfloor \frac{P+1}{4}$. The two cancel either way, so the result stands.

Thus if $8 = F(P+1)$, $^2N_P = F(\frac{P-1}{2})$
~~if~~ [struck out on the page] else, $^2N_P \neq F(\frac{P-1}{2})$

ii) Let $\frac{P-1}{2} - n = n$
, or $n = \frac{P-1}{4}$, when $4 = F(P-1)$

$$
\therefore \lfloor \frac{P-1}{4} = \frac{(-1)^{\frac{P-1}{4}} \cdot 2^{\frac{P-3}{2}} \cdot \lfloor \frac{P-1}{2} \; \lfloor \frac{P-5}{4}}{\lfloor \frac{P-3}{2}}
$$
or, $\frac{P-1}{4} = (-1)^{\frac{P-1}{4}} \cdot 2^{\frac{P-3}{2}} (\frac{P-1}{2})$
$$
(\because \frac{\lfloor n}{\lfloor (n-1)} = n)
$$
or, $2^{\frac{P-1}{2}} R_P = (-1)^{\frac{P-1}{4}}$

Thus, if $8 = F(P-1)$, $^2N_P = F(\frac{P-1}{2})$
else, $^2N_P \neq F(\frac{P-1}{2})$

**Important property**
If $a^m R_P = b$ then $b^{\frac{(P-1)q+1}{m}} R_P = a$ [a line is struck out on the page under this one]
where $m = F((P-1)q+1)$
Or, $a = b^{\frac{nq+1}{m}} R_P$
where $n = ^aN_P$ and $m = F(nq+1)$

It is obvious that it is possible to find $q$ only if $m \to n \in P$. Hence only if $m$ is coprime to $n$, then $b^x R_P = a$, $x \le n$. Otherwise there's no such $x$ and hence $a \notin S_b$.

☆ **Very very imp.**
To find $\lfloor \frac{P-1}{2}-n R_P$

For simplicity, we won't use $R_P$ symbol in the derivation but it'll be understood as such.

Let $R = \lfloor (\frac{P-1}{2}-n) R_P = \lfloor \frac{P-1}{2} \cdot \frac{\lfloor (\frac{P-1}{2}-n)}{\lfloor \frac{P-1}{2}}$
Let $\lfloor \frac{P-1}{2} R_P = r$
$$
\therefore R = \frac{r}{(\frac{P-1}{2}) (\frac{P-3}{2}) \dots (\frac{P-2n+1}{2})}
$$
$$
= \frac{r}{(-1)^n \frac{1 \cdot 3 \cdot 5 \dots (2n-1)}{2^n}}
$$
$$
= \frac{(-1)^n r \cdot 2^n}{\frac{\lfloor (2n-1)}{2^{n-1} \lfloor (n-1)}} = \frac{(-1)^n \cdot 2^{2n-1} \cdot r \; \lfloor (n-1)}{\lfloor (2n-1)}
$$

**Proof:** Since $m = a^x R_P$,
$^mN_P = \frac{n_1}{HCF(x, n_1)}$
Now, $^mN_P = F(^bN_P)$ if $m \in S_b$.
$\Rightarrow \frac{n_1}{HCF(x, n_1)} = F(n_2)$

$$
= F(HCF(n_1, n_2)) \quad [\because L.H.S = F(n_1) = F(n_2)]
$$
$$
\Rightarrow \frac{n_1}{HCF(n_1, n_2)} = F(HCF(x, n_1))
$$
$$
= F(x) \quad (\because L.H.S = F(n_1) = F(HCF(x, n_1)))
$$
$$
\therefore x = \frac{k n_1}{HCF(n_1, n_2)}
$$
But $\because 1 \le x \le n_1$
$\therefore 1 \le k \le HCF(n_1, n_2)$
Hence proved.

Special cases :-
i) If $n_1 \to n_2 \in P$, then $HCF(n_1, n_2)=1 \therefore k=1$
and $x = n_1$
Thus in this case only $m = a^{n_1} R_P = 1 \in S_b$
ii) If $n_1 = F(n_2) \Rightarrow HCF(n_1, n_2) = n_1$
$\therefore x = k$, $1 \le k \le n_1$
Thus all nos. belonging to $S_a \in S_b$.
When $n_2=P-1$, $n_1=F(n_2)$ always.
Thus when $^bN_P=P-1$, all nos. ($m < P$) $\in S_b$

To prove $q$ exists we assume $P = F(aq-b)$
where $(1 \le q \le P-1)$

Then $b = ^{aq}R_P$ and $a,b \in S_q$ [a letter is blotted out before $S_q$]

> **[Note]** This does not follow. For P = 7, a = 3, q = 2: b = 6, and the R-series of 2 is {2, 4, 1}, which holds neither 3 nor 6. The proof of "Theorem (Very imp.)", which begins further down in this transcript and ends here, rests on this step, so the theorem is not proved by it. The theorem itself, that every prime has a number r with $^rN_P = P-1$, is true.

Here, $q$ varies from 1 to $P-1$. ~~$b$ must~~ [struck out on the page] $^{aq}R_P$ must also be different for diff. values of $q$ and hence it also varies from 1 to $P-1$. Hence for a particular value of $q$, $^{aq}R_P = b$, for all values of $(a,b) < P$.
Thus $q$ exists. And hence $^qN_P > \frac{P-1}{m}$
since $b \notin S_a$ but $(a,b) \in S_q$.
For all values of $m > 1$, we can similarly argue that there is a no. $r$ where $^rN_P > \frac{P-1}{m}$
Thus there exists a no. $r$
such that $^rN_P = P-1$ (greatest)
Hence proved.

**Corr:** Since there exists a no $r$ such that $^rN_P=P-1$, hence for a given no. $n$ where $n=F(P-1)$, there exists a no. $m < P$ such that $^mN_P = n$. Since $r$ being known, $m$ can be easily found out.

**Condition for a to belong to $S_b$ is $^aN_P = F(^bN_P)$**
Now let $(a,b) < P$ and $^aN_P = n_1$, $^bN_P = n_2$
and let $m < P$ and $m \in S_a$. Then let $m = a^x R_P$
Then condition for $m \in S_b$ also, is
$x = \frac{k n_1}{HCF(n_1, n_2)}$, where $1 \le k \le HCF(n_1, n_2)$

or, $HCF(m^n-1, m^{p_1}-1) = m^n-1$
which is obviously true.
Thus, it is proved.
$\therefore HCF(\frac{m^{p_1}-1}{m^n-1}, \frac{m^{p_2}-1}{m^n-1}) = 1$

**Theorem: (Very imp.)**
For every prime no. $P$, there's at least one no., say $r < P$, such that $^rN_P = P-1$.

**Proof:** Let suppose that the above statement is not true, i.e. for a prime no. $P$, there's no no. $r < P$, such that $^rN_P = P-1$. Also suppose that the highest $N_P$ possible is $\frac{P-1}{m}$, where $m > 1$.
Now, we total no. of numbers $n$'s such that $^nN_P = \frac{P-1}{m}$, is $C_{\frac{P-1}{m}}$. But here since $N_P = P-1$ isn't present, that total no. will be more than $C_{\frac{P-1}{m}}$.

Let one such no be $a$ such that $^aN_P = \frac{P-1}{m}$. Obviously all the nos. $< P$ will not be present in the R-series of $a$. Let $b \notin S_a$. But $b$ will also have a R-series where $a \notin S_b$*. Thus $b$ and $a$ don't simultaneously belong to any of the R-series of no. $< P$.
But, if we can prove that there exists a no. $q$ such that both $(a,b) \in S_q$ then the above proposition will be false and hence $^qN_P > \frac{P-1}{m}$
~~Since we for every $m$.~~ [struck out on the page]
[in the box at the foot of the page:] * Since $^aN_P \ge ^bN_P$

**Theorem:** If $n = HCF(p_1, p_2)$ and $P = F(m^{p_1}-1)$, where $m$ is coprime to $P$
$= F(m^{p_2}-1)$
then $P = F(m^n-1)$

**Proof:** $m^{p_1}-1 = (m^n-1) (1+m^n+m^{2n}+\dots+m^{n(\frac{p_1}{n}-1)})$
$m^{p_2}-1 = (m^n-1) (1+m^n+m^{2n}+\dots+m^{n(\frac{p_2}{n}-1)})$
let $P \neq F(m^n-1)$ and $p_1 \le p_2$
~~we have to prove $P \neq F(\frac{m^{p_1}-1}{m^n-1})$~~ [struck out on the page]
Then we need to prove if $P = F(m^{p_1}-1)$, $P \neq F(m^{p_2}-1)$
[Note: This is equivalent to the main statement since if $P = F(m^{p_2}-1)$, the main statement becomes false]
Thus, we need to prove $HCF(\frac{m^{p_1}-1}{m^n-1}, \frac{m^{p_2}-1}{m^n-1}) = 1$
$\Rightarrow HCF(m^{p_1}-1, m^{p_2}-1) = m^n-1$ [a "Now," before the arrow is struck out on the page]
$\Rightarrow HCF(m^{p_2}-m^{p_1}, m^{p_1}-1) = m^n-1$
($\because HCF(a,b) = HCF(a-b, b)$)
$\Rightarrow HCF(m^{p_2-p_1}-1, m^{p_1}-1) = m^n-1$
($\because m^{p_1} \to (m^{p_1}-1) \in P$)
Similarly, we can prove that it implies
$HCF(m^{^{p_2}R_{p_1}}-1, m^{p_1}-1) = m^n-1$
Denoting $^{p_2}R_{p_1} = p_3$ and proceeding in the same manner, we can show that it implies
$HCF(m^{HCF(p_1, p_2)}-1, m^{p_1}-1) = m^n-1$

**Theorem:** $\frac{\sum x_n}{n} \le \sqrt{\frac{\sum x_n^2}{n}}$
i.e. average of $n$ terms is less than or equal to their root mean square

i.e. t.p., $\frac{x_1+x_2+\dots+x_n}{n} \le \sqrt{\frac{x_1^2+x_2^2+\dots+x_n^2}{n}}$

**Proof:** Squaring both sides,
$\frac{(x_1+x_2+\dots+x_n)^2}{n^2} \le \frac{x_1^2+x_2^2+\dots+x_n^2}{n}$
or, $x_1^2+x_2^2+\dots+x_n^2 + 2 \sum x_i x_r \le n(x_1^2+x_2^2+\dots+x_n^2)$
or, $(n-1)x_1^2+(n-1)x_2^2+\dots+(n-1)x_n^2 - 2 \sum x_i x_r \ge 0$
Now, we know $x_i x_r$ has $\frac{n(n-1)}{2}$ terms out of which $x_i$ is contained in $n-1$ terms each. Since $x_i$ can combine with $(n-1)$ terms.
Now since coefficients of $x_i^2$ is $(n-1)$ we can easily write L.H.S
$= (x_1^2 - 2x_1x_2 + x_2^2) + \dots$
$= \sum (x_i-x_r)^2$
which is $\ge 0$, if $x_i$'s are real.
Hence proved.

Thus, $n \sum x_n^2 - (\sum x_n)^2$
$= \sum_{i=1, j \ge i}^{n} (x_i-x_j)^2$

$\therefore b_1-b_2 = \pm (a_2-a_1)$
hence eq^n (x) can be written as
$\frac{P-1}{2} = (\frac{\pm (C-y_0)(a_1-a_2) \pm x_0(a_1-a_2)}{b_1 a_2 - a_1 b_2}) R_P$
$= [\frac{\pm (a_1-a_2) (C \mp y_0 + x_0)}{b_1 a_2 - a_1 b_2}] R_P$ ... (xii)

Moreover, $b_1 \neq \pm a_1 \neq 0$
$b_1 \pm a_1$ must be 3.
Thus $^{b_1}R_P = \pm ^{a_1}R_P$ which violates the third condition. Hence, $\sum Q_r \neq \frac{P(P-1)}{2}$. To make it so, (for one diagonal) we've

$Q_r = [\frac{b_1(x-x_0) \mp a_1(c-x) + a_1 y_0}{b_1 a_2 - a_1 b_2}] R_P$
$= [\frac{a_1(y_0 \mp c) - b_1 x_0}{b_1 a_2 - a_1 b_2}] R_P$
Now $b_1 = \mp a_1$,
$\therefore Q_r = (\frac{a_1(y_0 \mp (c-x_0))}{a_1(\mp a_2-b_2)}) R_P$
$=$ constant.
$= Q$ (say)
$\therefore PQ = \frac{P(P-1)}{2}$
or $[\frac{y_0 \mp (c-x_0)}{\mp a_2-b_2}] R_P = \frac{P-1}{2}$ ... (xiii)

Solving (xii) and (xiii) we'll get reqd. value of $x_0$ and $y_0$.

$^{b_1-b_2}R_P$, $^{a_1-a_2}R_P = 1$ or $2$. In any case
$^{b_1-b_2}R_P = \pm ^{(a_1-a_2)}R_P \Rightarrow P = F(b_1-b_2 \pm (a_1-a_2))$.
Hence to form a magic square $3 \times 3$,
we've to manipulate $\sum C_r$ in case of diagonals.
Here ~~$x \pm y$~~ [struck out on the page] $y = \pm(c-x)$
$\therefore R_r = [\frac{x(b_1-b_2) - x_0(b_1-b_2) \pm (c-x)(a_2-a_1) \pm y_0(a_1-a_2)}{b_1 a_2 - a_1 b_2}] R_P$ ["$- x_0(b_1-b_2)$" is written above the line with a caret; the sign before $y_0$ is written over another]
$= [\frac{x(b_1-b_2 \pm (a_1-a_2)) \pm (C \mp y_0)(a_1-a_2) - x_0(b_1-b_2)}{b_1 a_2 - a_1 b_2}] R_P$
$= (\frac{\pm (C \mp y_0)(a_1-a_2) - x_0(b_1-b_2)}{b_1 a_2 - a_1 b_2}) R_P = \text{constant} = R(\text{say})$ ... (x)

Now $\because \sum C_r = P(\sum Q_r + R + 1)$
and $\sum Q_r = \frac{P(P-1)}{2}$
$\therefore$ For $\sum C_r$ to be $= \frac{P(P^2+1)}{2}$, we have
$\frac{P(P-1)}{2} + R+1 = \frac{P^2+1}{2}$
or $R = \frac{P-1}{2}$ ... (xi)

Solving for $x_0$ and $y_0$ from (x) and (xi), we get $x_0$ and $y_0$ such that $\sum C_r = \frac{P(P^2+1)}{2}$.
Hence, we can form the magic square.

Hence we see $\sum C_r = \frac{P(P^2+1)}{2} = \text{a constant}$
for all rows, columns and diagonals,
if $a_1, b_1, a_2, b_2$ satisfies the following condition
1) $a_1 \neq a_2$ or $^{a_1}R_P \neq ^{a_2}R_P$
2) $b_1 \neq b_2$ or $^{b_1}R_P \neq ^{b_2}R_P$
3) $(a_1, b_1) \neq 0$ and $b_1 \neq \pm a_1$
4) $P \neq F(b_1-b_2 \pm (a_1-a_2))$

> **[Note]** The list leaves out a fifth condition, $P \neq F(b_1 a_2 - a_1 b_2)$, which the notebook states where it derives the formula for the position of a number (further down here). The four conditions do not give it: P = 7, $(a_1, b_1) = (1, 2)$, $(a_2, b_2) = (2, 4)$ satisfy 1) to 4), and the number 8 lands on the box of 2.

If all the conditions are simultaneously satisfied the sum of all rows, columns and diagonals are equal i.e. $\frac{P(P^2+1)}{2}$ and such a square is called a magic square. Thus condition and hence algorithm of creating a magic square are as above.
1) Choose $a_1, b_1, a_2, b_2$ satisfying all the above conditions.
2) Write 1 in any box.
3) Fill the square foll- the pattern.
Note: 1) We can similarly prove that when there's any algebraic relation bet. $x$ and $y$ $(C_r)R_P$ is either constant or they vary from 0 to $P-1$ attaining all the values.

> **[Note]** This holds for a linear relation. For $y = x^2$ the remainder is a quadratic in x, which takes only about half of the values ($x^2$ modulo 7 takes 0, 1, 2, 4).

2) Above algorithm is truly valid when $p > 3$. When $p = 3$, condition 4 can't be obtained. Since $^{b_1-b_2}R_P \neq 0$, and $^{a_1-a_2}R_P \neq 0$, it follows that [the sentence runs on at the head of the right-hand page of `page114.jpg`, printed above: "$^{b_1-b_2}R_P$, $^{a_1-a_2}R_P = 1$ or $2$. In any case …"]
[in the box at the foot of the page, under a drawn line; these three lines continue the starred line "Now, $Q_r$ = … *" at the foot of the right-hand page, printed below:]
$* = [\frac{x(b_1 \pm a_1) + k_1}{b_1 a_2 - a_1 b_2}] R_P$
$\therefore$ If $b_1 \neq \pm a_1$, $\sum Q_r = \frac{P(P-1)}{2}$
$\therefore \sum C_r = \frac{P(P^2+1)}{2}$

2) Columns - Since, here $x$ is constant
We can similarly prove that
$\sum C_r = \frac{P(P^2+1)}{2}$, if $a_1 \neq a_2$
$= P(\frac{P(P-1)}{2} + R+1)$, $R = (\frac{x-x_0}{a_1}) R_P$
if $a_1 = a_2$

3) Diagonals - We know for right diagonals $x+y = P+1$ and for left ones $x=y$.
$\therefore$ eq^n of diag. may be $x \pm y = c$ where $c = P+1$ or 0.
$\therefore y = \pm (c-x)$ [a "$c \pm x$ or" before it is struck out on the page]
$\therefore R_r = [\frac{x(b_1-b_2) \pm (c-x)(a_2-a_1) + k}{b_1 a_2 - a_1 b_2}] R_P$
$= [\frac{x(b_1-b_2 \pm (a_1-a_2)) + k_1}{b_1 a_2 - a_1 b_2}] R_P$
$\therefore$ If $P \neq F(b_1-b_2 \pm (a_1-a_2))$,
$R_r$ varies from 0 to $P-1$.
In that case,
$\sum C_r = P \sum Q_r + \frac{P(P-1)}{2} + P$
Now, $Q_r$
$= [\frac{x b_1 \pm a_1(c-x) + k}{b_1 a_2 - a_1 b_2}] R_P$ * [a $\sum$ before $Q_r$ is struck out on the page; the star leads to the three lines in the box at the foot of the left-hand page, printed above]

$\because$ Both $0 < x_1, x_2 \le P$, only possibility is $x_1=x_2$
Again since $0 \le R_r \le P-1$, hence $R_r$ varies from 0 to $P-1$ and attains all of them.
$\therefore \sum R_r = 0 + 1 + \dots + P-1 = \frac{P(P-1)}{2}$ if $b_1 \neq b_2$.

In the same way, since
$Q_r = [\frac{x b_1+k_2}{b_1 a_2 - a_1 b_2}] R_P$
hence, if $b_1 \neq 0$, $Q_r$ varies from 0 to $P-1$.
$\therefore \sum Q_r = \frac{P(P-1)}{2}$
$\therefore \sum C_r = P \sum Q_r + \sum R_r + P$
$= P(\frac{P(P-1)}{2} + \frac{P-1}{2} + 1)$
$= \frac{P(P^2+1)}{2}$

If $b_1=b_2$, then $R_r = [\frac{(y-y_0)(a_2-a_1)}{b_1(a_2-a_1)}] R_P$ [an item number before the "If" is scribbled out on the page]
$= (\frac{y-y_0}{b_1}) R_P = R(\text{say})$ which is constant
$\therefore \sum C_r = P \sum Q_r + P R + P$
$= P(\frac{P(P-1)}{2} + R+1)$

Now $\sum x^a$, is obviously an algebraic multiple of $P$. For $P$ to be a numerical factor of $\sum x^a$, $P$ shouldn't be a factor of the denominator in the formula for $\sum x^a$.
For e.g. If $P=3$, $\sum x = \frac{P(P+1)}{2} = 6$
and $3 \neq F(2)$
$\therefore 3 = F(\sum x)$
But $\sum x^2 = \frac{P(P+1)(2P+1)}{6} = 14$
$\because 3 = F(6)$, $3 \neq F(\sum x^2)$
☆ Thus, if $y = [a_0 x^n + a_1 x^{n_1} + \dots a_m x^{n_m}] R_P$
and $P \neq F(\text{denom.}(\sum x^{n_r}))^*$ for all $r$, [the star has no footnote on this page]
then,
$P = F(\sum C(x,y))$

**Sum of rows, columns and diagonals : Magic Square**
1) Rows -
We know for all nos. in a row, $y$ is constant.
$\therefore ^{C-1}R_P = R_r = [\frac{x(b_1-b_2)+k}{b_1 a_2 - a_1 b_2}] R_P$
Now, if $x$ can vary from 1 to $P$ and if $b_1-b_2 \neq 0$, $R_r$ will be different in each case. This can be easily seen. $R_r$ is of the form $(x k_1+k_2) R_P$. If $R_r$ is same for $x_1$ and $x_2$, $P = F(k_1(x_1-x_2)) = F(x_1-x_2)$ if $k_1 \neq 0$.

**Subcase (ii) Right diagonal**
Here $x$ and $y$ are related as
$x+y = P+1$
$\Rightarrow y = P+1-x$
$\therefore R_r = [\frac{(x_r-x_0)(b_1-b_2) + (P+1-x_r-y_0)(a_2-a_1)}{b_1 a_2 - a_1 b_2}] R_P$
Again separating constant and variable part, we can write
$R_r = (k_1 x_r + k_2) R_P$
The rest proof is similar.
Hence proved.

Thus the property is true for all of them. We can similarly prove that $\Sigma C_r$ where $x_r$ and $y_r$ possess a specific linear relation, is a multiple of $P$.
Infact, we can find a condition for which if $y$ is the remainder of a polynomial algebric $f^n$ of $x$, $\Sigma C(x,y)$ will be a multiple of $P$.
Let $y = [a_0 x^n + a_1 x^{n_1} + a_2 x^{n_2} + \dots + a_m x^{n_m}] R_P$
such that $n > n_1 > n_2 \dots > n_m \ge 0$
and $P > a_r \neq 0$
Then it can be easily seen that
$R_r$ can be written as
$R_r = (k_0 x^n + k_1 x^{n_1} + \dots k x + k') R_P$
where $k_0, k_1, \dots$ are constants.
Obviously, $\Sigma R_r = k_0 \Sigma x^n + k_1 \Sigma x^{n_1} + \dots k \Sigma x + P k'$

---

$\therefore \Sigma R_r = (\Sigma k_1 x_r + \Sigma k_2) R_P$
$= (k_1 \Sigma x_r + P k_2) R_P$
$= k_1 \Sigma x_r R_P$
Now $\Sigma x_r = 1 + 2 + \dots + P$
$= \frac{P(P+1)}{2}$
$\therefore \Sigma x_r R_P = 0$
$\therefore \Sigma R_r$ is a multiple of $P$
$\therefore P = F(\Sigma R_r) = F(\Sigma C_r)$
Hence proved.
Similarly for columns this can be proved by varying $y$ only instead of $x$.

**Case II: Diagonal elements**
**Subcase (i) left diagonal**
Here both $x$ and $y$ varies with the relation $x=y$.
$\therefore R_r = [\frac{(x_r-x_0)(b_1-b_2) + (y_r-y_0)(a_2-a_1)}{b_1 a_2 - a_1 b_2}] R_P$
Separating constant and variable part and putting $y_r = x_r$, we can write
$R_r = (k_1 x_r + k_2) R_P$
The rest proof is similar.

**Note:** 1) If in place of $1-P^2$, the filled nos. were $a_1, a_2, \dots, a_{p^2}$ such that $\{a_n\}$ is in A.P. then $C$ would give the term no. of the element in sequence instead of the element itself. If $c$ is the obtained term no., $a_c = a_1 + (c-1)d$, where $d = a_n - a_{n-1}$

2) In any row, column or diagonal (left and right) sum of all the numbers is always a multiple of $P$.

**Proof:** There are always $P$ nos. in a complete row, column or diagonal. Lets denote them by $C_1, C_2, \dots, C_P$.
and $\sum C_r = C_1 + C_2 + \dots + C_P$
Further let $Q_r = ^{C_r-1} Q_P$, $R_r = ^{C_r-1} R_P$
$\therefore C_r = P Q_r + R_r + 1$
$\therefore \sum C_r = P \sum Q_r + \sum R_r + P$
Obviously $P = F(\sum C_r)$, only if $P = F(\sum R_r)$ [a "$\sum C_r =$" before the $P$ is struck out on the page]

**Case I: Row elements.**
When a row is fixed, $y$ is fixed and $x$ varies from 1 to $P$.
$R_r = [\frac{(x-x_0)(b_1-b_2) + (y-y_0)(a_2-a_1)}{b_1 a_2 - a_1 b_2}] R_P$
Here since only $x$ is variable we can write
$R_r = (k_1 x + k_2) R_P$
where $k_1, k_2$ are constants.

---

**Thus,**
For each successive increase in $^{c-1}Q_P$,
the value of $b_1 x - a_1 y$ increases by $b_1 a_2 - a_1 b_2$
$\therefore b_1 x - a_1 y = b_1 x_0 - a_1 y_0 + ^{c-1} Q_P (b_1 a_2 - a_1 b_2)$
or, $^{c-1}Q_P = \frac{b_1(x-x_0) - a_1(y-y_0)}{b_1 a_2 - a_1 b_2}$
Since $0 \le ^{c-1}Q_P \le P$ ($\because 1 \le c \le P^2$)

> **[Note]** The quotient is less than P: for $1 \le c \le P^2$, $0 \le ^{c-1}Q_P \le P-1$.

$^{c-1}Q_P = [\frac{b_1(x-x_0) - a_1(y-y_0)}{b_1 a_2 - a_1 b_2}] R_P \dots (vii)$

Putting the value of $^{c-1}Q_P$ in (v) or (vi) and simplifying for the value of $^{c-1}R_P$ we'll end up finding that
$^{c-1}R_P = [\frac{(x-x_0)(b_1-b_2) + (y-y_0)(a_2-a_1)}{b_1 a_2 - a_1 b_2}] R_P \dots (viii)$

If $x$ and $y$ are given, we'll find $^{c-1}Q_P$ and $^{c-1}R_P$ from (vii) and (viii) and find $c$ as
$c = c-1+1 = P \cdot ^{c-1}Q_P + ^{c-1}R_P + 1 \dots (ix)$
* The formula fails when $b_1 a_2 - a_1 b_2 = 0$, or $\frac{a_1}{a_2} = \frac{b_1}{b_2}$
Hence as stated earlier,
$\frac{a_1}{a_2} \neq \frac{b_1}{b_2}$. Also if $P = F(b_1 a_2 - a_1 b_2)$, the formula fails.
If $P$ is not prime, breaker step may be encountered after ~~other~~ [struck out on the page] nos. other than its multiples depending on $a_1$ and $b_1$.

**To find $c_2$**
Breaker step is encountered only when a multiple of $P$ comes. But the multiple is not affected by the breaker step and is filled according to its previous no.
No. of breaker steps will obviously be $^{c-1}Q_P$. $C-1$
and not $C$ because of the above reason as a multiple say $kP$ is treated as $kP-1$ whose quotient is 1 less than $k$. $\therefore c_2 = ^{c-1}Q_P$.
Hence from (iii) and (iv)
$x = [x_0 + (a_2-a_1)^{c-1}Q_P + a_1 (^{c-1}R_P)] R_P \dots (v)$
$y = [y_0 + (b_2-b_1)^{c-1}Q_P + b_1 (^{c-1}R_P)] R_P \dots (vi)$

For $c \le P$, obviously, $x = x_0 + a_1 (c-1) R_P$
$y = y_0 + b_1 (c-1) R_P$
$\therefore b_1 x - a_1 y$
$= b_1(x_0 + a_1(c-1)) - a_1(y_0 + b_1(c-1))$
$= b_1 x_0 - a_1 y_0$
$= \text{independent of } C$
$= \text{Constant}$

But when $c = P+1$,
$x = [x_0 + a_1(c-1) + a_2-a_1] R_P$
$y = [y_0 + b_1(c-1) + b_2-b_1] R_P$
$\therefore b_1 x - a_1 y$
$= b_1 x_0 - a_1 y_0 + b_1(a_2-a_1) - a_1(b_2-b_1)$
$= b_1 x_0 - a_1 y_0 + b_1 a_2 - a_1 b_2$

---

and change it $S(x_0+a_2, y_0+b_2)$ where $S(x,y) = P$. and $\frac{a_2}{a_1} \neq \frac{b_2}{b_1}$
Thus position of $P+1$ and again $2P+1, 3P+1$, soon will be shifted to a new position other than the normal sequence position. In this way, overlapping is avoided and the whole square is filled.

**Formula for predicting position of a no.**
Let $1 \le C \le P^2$ and $S(x,y) = C$.
We have to find $x$ and $y$.
Now out of $C$ fillings, 1 is already filled in a position we know $(x_0, y_0)$.
Out of $C-1$ fillings, we'll have certain no. of ~~elements~~ [struck out on the page] times, say $c_1$ for which the normal sequence is maintained and $c_2$ no. of times for which the breaker step is done.
Thus $c_1 + c_2 = c-1 \dots (i)$
and, $x = x_0 + a_1 c_1 + a_2 c_2 R_P \dots (ii)$
From (i) $c_1 = c-1-c_2$
From (ii), $x = x_0 + a_1(c-1-c_2) + a_2 c_2 R_P$
$= x_0 + c_2(a_2-a_1) + a_1(c-1) R_P \dots (iii)$
Similarly, $y = y_0 + c_2(b_2-b_1) + b_1(c-1) R_P \dots (iv)$

Let 1 be put anywhere in the matrix $S$ and let its designation be $S(x_0, y_0)$.
$\therefore S(x_0, y_0) = 1$
Since 2 can also be filled in random, let $S(x_0+a_1, y_0+b_1) = 2$
where $a_1, b_1$ are constants for the filling.
In the similar way, $S(x_0+2a_1, y_0+2b_1) = 3$
[two lines are struck out on the page here: "Is it always true? / If $x_0 + a_1$ or $y_0 +$ …"]
and $S(x_0+(n-1)a_1, y_0+(n-1)b_1) = n$
Is it always true?
If $x_0+(n-1)a_1$ or $y_0+(n-1)b_1 > P$ then the boxes doesn't belong to the square at all. Thus the correct eq^n must be
$S((x_0+(n-1)a_1)R_P, (y_0+(n-1)b_1)R_P) = n$

Again, there is a problem.
When $n-1=P$, $x_0+(n-1)a_1 R_P = x_0+P a_1 R_P$
We have, $= x_0$
and $y_0+(n-1)b_1 R_P = y_0$
But $S(x_0, y_0) = 1$
and $n = P+1$, will fall upon 1, which we can't let happen. This sort of situation when a multiple of $p$ is encountered is called sequence-breaker. To deal with this breaker, we need to modify the position of '$P+1$' further [the sentence runs on at the head of the right-hand page of `page119.jpg`, printed above: "and change it $S(x_0+a_2, y_0+b_2)$ …"]

---

**Filling a square matrix**
Let $S$ be a square matrix of size $P \times P$ such that $P$ is an odd prime no. Hence there're $P$ columns and $P$ rows. We will denote $x$ as the column and $y$ as the rows and the box as $S(x,y)$ where $x$ is the column no. and $y$ is the row no.
There are ~~innumerable no. of~~ [struck out on the page] many many ways of filling a square matrix. But for filling in a pattern, no. of ways can be calculated.
Here filling in a pattern means a general sequence will be maintained for filling every no. Obviously, total no. of elements that can be filled is $P^2$. Hence if we put first element anywhere in the matrix, no. of ways of doing so is $P^2$. Out of remaining $P^2-1$ boxes, only 1 box is filled with the second element. Now the filling of the other elements are not independent but dependent of the relation between the first two filling. Thus, total no. of ways of filling a matrix in a pattern is $P^2(P^2-1)$. For filling in random, total no. of ways is $P^2!$. Obviously this is too big almost uncountable when P is somewhat large.
Here we'll confine ourselves to filling of a matrix with nos $1-P^2$ in a pattern.

**General term of a magic (partial or full) square**
of size $2n-1$.
$a(x,y) = \sum_{c=1}^{(2n-1)^2} 1 - f$ [after the $f$ a long expression is struck out on the page]
where, $f = ((x_c == x) \&\& (y_c == y))_f$
$x_0, y_0 - \text{choice.}$
$x_c = \phi(x_{c-1}) + f \cdot (x_{c-1} - \phi(x_{c-1}))$
$y_c = g(y_{c-1}) + f \cdot (y_{c-1} - g(y_{c-1}))$
and, $\phi(x_c) = (c \% 2n-1 == 0) \; ? \; x_c \pm m : ((x_c >= 2n-1) \; ? \; 1 : x_c \pm n)$
$g(y_c) = (c \% 2n-1 == 0) \; ? \; y_c \mp m : ((y_c <= 1) \; ? \; 2n-1 : y_c \mp n)$

> **[Note]** A reading of the formula: with $f = 1$ when the walk is at the box $(x, y)$, the walk stays there (then $x_c = x_{c-1}$), and the sum of $1 - f$ counts the steps taken before the box is reached. That is the number written in the box, up to where the count starts.

Let a magic square be of $(a \times a)$ size, $a$ is odd.
Let the columns represent $x$-coordinates and rows - the $y$-coordinates. Then $(x,y)$ is as in the figure.
[Figure: a 3 × 3 grid of boxes, with "$x \to$ 1 2 3" written above it and "$y \downarrow$ 1 2 3" down its left side; the boxes hold]
$(1,1) \; (2,1) \; (3,1)$
$(1,2) \; (2,2) \; (3,2)$
$(1,3) \; (2,3) \; (3,3)$

---

If $y = \frac{x^m-1}{x-1}$ [$(x^{m-1} + x^{m-2} + \dots 1)$ is written in the top margin, with a caret after the fraction], ~~$m$ is odd~~ [struck out on the page]
and $z = x^{ma_1} + x^{ma_2+1} + \dots + x^{m a_m + m - 1}$
then $y = F(z)$

**Proof:** Dividing $z$ by $y$, we'll get the remainder as
$R = x^{m a_2+1} + x^{m a_3+2} + \dots + x^{m a_m+m-1} - (x^{m a_1-1} + x^{m a_1-2} + x^{m a_1-3} + \dots x^{m a_1-m+1})$
$= (x^{m a_2+1} - x^{m a_1-m+1}) + (x^{m a_3+2} - x^{m a_1-m+2}) + \dots + (x^{m a_m+m-1} - x^{m a_1-1})$
$= x^{m a_1-m+1} (x^{m(a_2-a_1+1)}-1) + x^{m a_1-m+2} (x^{m(a_3-a_1+1)}-1) + \dots + x^{m a_1-1} (x^{m(a_m+1-a_1)}-1)$
Now each term is a multiple of $y$,
hence $y = F(R)$
$= F(z)$

**Note:** $z-y$
$= (x^{m a_1}-1) + x(x^{m a_2}-1) + x^2(x^{m a_3}-1) + \dots + x^{m-1}(x^{m a_m}-1)$
$= \text{div. by } y$

or $V = 2\pi (\frac{r^2[x]_0^r}{1} - \frac{[x^3]_0^r}{3})$
$= 2\pi (r^3 - \frac{r^3}{3})$
$= \frac{4}{3} \pi r^3$

**Cone**
[Figure beside the heading: a cone with its apex $O$ at the top and semi-vertical angle $\alpha$, a thin disc $DC$ across it, and the base with centre $P$ and a point $A$ on its rim]
1) **Volume** -
Let this be a cone of height $h$, radius $r$ and semi-vertical $\angle \alpha, \therefore r = h \tan \alpha$
Let $OB=x$ and $CD$ be a circular disc with centre $O$ and thickness $dx$.
$\therefore CO = x \tan \alpha$
Vol. of disc = $dv = \pi (x \tan \alpha)^2 dx$
$= \pi \tan^2 \alpha \, x^2 dx$
$\therefore$ Vol. of cone $V = \int_0^h dv = \int_0^h \pi \tan^2 \alpha \, x^2 dx$
$= \pi \tan^2 \alpha \frac{h^3}{3}$
$= \frac{1}{3} \pi (h \tan \alpha)^2 \cdot h$
$= \frac{1}{3} \pi r^2 h$

---

As $ds$ is very small, $(ds)^2$ can be neglected.
$\therefore da = \frac{ds}{4} \cdot 2r = \frac{r \, ds}{2}$
$\therefore \text{Area of circle } (a) = \int_0^{a} da = \int_0^{2\pi r} \frac{r \, ds}{2}$
$\Rightarrow a = \frac{r}{2} \cdot 2\pi r = \pi r^2$

**Sphere**
[Figure beside the heading: a circle with centre $O$ and a radius $r$ drawn to a point $A$; a thin vertical strip $ABCD$ at distance $x$ from $O$, of thickness $dx$]
1) **Volume** - Let this be a sphere of radius $r$ and centre $O$.
Let $ABCD$ be a section of the sphere whose thickness is $dx$ and $AB$ is situated $x$ units distance from $O$.
$\therefore$ ~~Area of~~ [struck out on the page] The section is shown below separately.
[Figure: the section, a disc with centre $P$, the point $A$ at its top and $B$ at its bottom; $O$ at the left, joined to the disc by lines marked $x$ and $r$; the thickness is marked $dx$]
The section is a circular disc of radius $AP = \sqrt{r^2-x^2}$ and thickness $dx$.
$\therefore dv = \text{Volume of the section}$
$= \pi (r^2-x^2) dx$
$\therefore \text{Volume of sphere } (v) = \int_0^{v} dv = \int_{-r}^{r} \pi(r^2-x^2) dx$
or $V = 2\pi \int_{0}^{r} (r^2-x^2) dx$
$= 2\pi (\int_0^r r^2 dx - \int_0^r x^2 dx)$ [continued at the head of the left-hand page, printed above: "or $V = 2\pi(\dots)$"]

**To find perimeter, area of a circle, vol. of sphere etc.**

**Circle**
[Figure: a circle with centre $O$ and two radii to the points $A$ and $B$ on the circumference; the small angle between them is marked $d\theta$]

1) **Circumference** -
Let this be a circle with centre $O$ and radius $r$.
$\therefore OA=r$
Now let $\angle AOB = d\theta$, an ~~very~~ [struck out on the page] infinitesimal small angle. $\therefore$ arc $AB$ is almost equal to $AB = ds$ (say).
In $\triangle AOB$,
$AB = \sqrt{OA^2+OB^2 - 2 OA \cdot OB \cos d\theta}$
$= \sqrt{2r^2 - 2r^2 \cos d\theta}$
$= r \sqrt{2(1-\cos d\theta)}$
$= r \sqrt{2 \cdot 2 \sin^2 \frac{d\theta}{2}}$
or, $ds = 2r \sin \frac{d\theta}{2}$
Now, as $d\theta \to 0$, $\sin \frac{d\theta}{2} \to \frac{d\theta}{2}$
$\therefore ds = 2r \cdot \frac{d\theta}{2} = r d\theta$
$\therefore Circ (S) = \int_0^{S} ds = \int_0^{2\pi} r d\theta$
$\Rightarrow S = 2\pi r$

2) **Area** - Area of isoceles $\triangle AOB$ ($da$)
$= \frac{AB}{4} \sqrt{4r^2-AB^2}$
$= \frac{ds}{4} \sqrt{4r^2-(ds)^2}$

---

Now, let $z = c^2-v^2$
$\therefore dz = -2v dv$
or $v dv = -\frac{dz}{2}$
$\therefore -\frac{1}{2} \int_{0}^{v} \frac{dz}{z} = \int_{m_0}^{m} \frac{dm}{m}$
$\Rightarrow -\frac{1}{2} [\ln(c^2-v^2)]_0^v = [\ln m]_{m_0}^m$
$\Rightarrow -\frac{1}{2} \ln(1-\frac{v^2}{c^2}) = \ln(\frac{m}{m_0})$
$\Rightarrow \ln(\frac{1}{\sqrt{1-\frac{v^2}{c^2}}}) = \ln(\frac{m}{m_0})$
or, $m = \frac{m_0}{\sqrt{1-\frac{v^2}{c^2}}} \dots (ii)$
$\therefore$ (from (i)) Actual kinetic energy is given by ["(from (i))" is written below the line, with a caret]
$\int_0^W dW = \int_{m_0}^{m} c^2 dm$
$\Rightarrow W = E = c^2 (m-m_0)$
$\Rightarrow E = m_0 c^2 (\frac{1}{\sqrt{1-\frac{v^2}{c^2}}} - 1) \dots (iii)$

**To find mass at velocity $v$.**
Increase in mass $m$ with increase in velocity $v$ is due to increase in K.E. which is equivalent to a certain mass which adds to the rest mass.
Let at a given instant, mass of the body be $m$. Let it moves through a distance $ds$. Then the change in K.E. or the work done $dw = F ds$
Now, $F = \frac{d(mv)}{dt}$
$\therefore dw = \frac{d(mv)}{dt} \cdot ds = d(mv) \cdot \frac{ds}{dt} = v d(mv)$
$= v (m dv + v dm)$
$= mv dv + v^2 dm$
Now This $dw$ gives rise to the relativistic mass $dm$ such that
$dw = c^2 dm \dots (i) (\because E=mc^2)$
$\therefore mv dv + v^2 dm = c^2 dm$
or, $mv dv = (c^2-v^2) dm$
or, $\frac{v}{(c^2-v^2)} dv = \frac{dm}{m}$
Integrating L.H.S within limits $0$ to $v$ and R.H.S from $m_0$ (rest mass) to $m$, we get
$\int_0^v \frac{v}{c^2-v^2} dv = \int_{m_0}^{m} \frac{dm}{m}$

---

$*$ If $a+ib = -c$, $c \in R^+$ then
$\ln(-c) = \ln a + i \pi$

> **[Note]** The letter after ln is an a on the page; $\ln c$ is meant: $\ln(-c) = \ln c + i\pi$ for $c > 0$.

$\because \arg(-c) = \pi$

**Summary**
To express the following f^n involving complex nos. in the form $c+id$; $c,d \in R$.
1) $e^{a+ib} = e^a \cos b + i \cdot e^a \sin b$
2) $(a+ib)^{c+id} = e^{(a_1 c - b_1 d)} (\cos (a_1 d + b_1 c) + i \sin (a_1 d + b_1 c))$
where $a_1 = \ln |a+ib|$, $b_1 = \arg(a+ib)$
3) $\ln(a+ib) = \ln|a+ib| + i \cdot \arg(a+ib)^*$
4) $\sin(a+ib) = \frac{\sin a (e^{2b}+1)}{2e^b} + i \frac{\cos a (1-e^{2b})}{2e^b}$
5) $\cos(a+ib) = \frac{\cos a (e^{2b}+1)}{2e^b} + i \frac{\sin a (e^{2b}-1)}{2e^b}$

> **[Note]** In 4) and 5) the sign of the imaginary part is the wrong way round: $\sin(a+ib) = \frac{\sin a (e^{2b}+1)}{2e^b} + i \frac{\cos a (e^{2b}-1)}{2e^b}$ and $\cos(a+ib) = \frac{\cos a (e^{2b}+1)}{2e^b} + i \frac{\sin a (1-e^{2b})}{2e^b}$. 4) as written fails at a = 0, b = 1. The slip is made in item 6 ("To find $\sin i\theta$", further down here), where $d = \frac{b^2-1}{2b}$ is written for $\frac{1-b^2}{2b}$, and it is carried through items 8, 9 and 10 into this summary.

6) $\cos^{-1} c$, where $c > 1 = i \ln(c \pm \sqrt{c^2-1})$
7) $\sin^{-1} c \quad = \frac{\pi}{2} + i \ln(c \pm \sqrt{c^2-1})$
8) $\log_1 m$, $m > 1$ $= a+ib$, $a \in Z$
where $b = \frac{-1}{2\pi} (\log_e m)$
Since $1^{\frac{-i}{2\pi} \ln m} = e^{2\pi i (\frac{-i}{2\pi} \log_e m)}$ $(\because e^{2\pi i} = 1)$
$= e^{\log_e m} = m$
Also $(1)^a = 1 \therefore 1^{a+ib} = 1^a \cdot 1^{ib} = 1 \cdot m = m$

[Five lines at the head of the left-hand page, crossed out with a large X. They continue the crossed-out passage at the foot of the right-hand page, which is given below, after item 10.]
~~$= 2[\sin a \cos^2 b + \sin b \cos a \cos b + i(\sin a \sin b \cos b + \cos a \sin^2 b)]$~~
~~$= 2[\cos b \sin(a+b) + i \sin b \sin(a+b)]$~~
~~$= 2 \sin(a+b) \cdot e^{bi}$~~
~~$\therefore 2e^b \cdot \sin(a+ib) = 2 \sin(a+b) \cdot e^{bi}$~~
~~$\Rightarrow \sin(a+ib) = \sin(a+b) \cdot e$~~
[the last line is left unfinished]

**11) If $|c|>1$, to find $\cos^{-1} c, \sin^{-1} c$**
We know, $\cos i\theta = \frac{b^2+1}{2b}$, $b=e^{-\theta}$
Now, $\frac{b^2+1}{2b}$ is always $\ge 1$ if $b$ is real.

> **[Note]** True for $b > 0$; for $b < 0$ it is $\le -1$. No harm here: $b = e^{-\theta}$ is positive. (On the page a "Let c" before the "Now" is struck out.)

Let $c = \frac{b^2+1}{2b} \Rightarrow b^2-2bc+1=0$
or, $b = c \pm \sqrt{c^2-1}$
$\Rightarrow e^{-\theta} = c \pm \sqrt{c^2-1}$
$\Rightarrow \theta = \ln(\frac{1}{c \pm \sqrt{c^2-1}})$
$= \ln(c \pm \sqrt{c^2-1})$
$\therefore \cos^{-1} c = i \ln(c \pm \sqrt{c^2-1})$, if $c>1$

Similarly,
$\sin^{-1} c = \frac{\pi}{2} - \cos^{-1} c$
$= \frac{\pi}{2} - i \ln(c \pm \sqrt{c^2-1})$

---

**7) Similarly $\cos i\theta = \sqrt{1-\sin^2 i\theta} = \sqrt{1 - i^2 (\frac{b^2-1}{2b})^2}$** [the item number is written over another]
$= \frac{b^2+1}{2b} = \frac{e^{2\theta}+1}{2e^\theta}$

**8) $\tan i\theta = \frac{\sin i\theta}{\cos i\theta} = i (\frac{b^2-1}{b^2+1}) = \frac{i(1-e^{2\theta})}{(1+e^{2\theta})}$**

**9) $\sin(a+ib) = \sin a \cos ib + \cos a \sin ib$**
$= \frac{\sin a (e^{2b}+1)}{2e^b} + i \frac{\cos a (1-e^{2b})}{2e^b}$

**10) $\cos(a+ib) = \cos a \cos ib - \sin a \sin ib$**
$= \frac{\cos a (e^{2b}+1)}{2e^b} + i \frac{\sin a (e^{2b}-1)}{2e^b}$

> **[Note]** Items 8, 9 and 10 carry the sign slip of item 6 ($d = \frac{b^2-1}{2b}$ for $\frac{1-b^2}{2b}$; see the note there). The true values are $\tan i\theta = \frac{i(e^{2\theta}-1)}{e^{2\theta}+1}$, $\sin(a+ib) = \frac{\sin a (e^{2b}+1)}{2e^b} + i \frac{\cos a (e^{2b}-1)}{2e^b}$ and $\cos(a+ib) = \frac{\cos a (e^{2b}+1)}{2e^b} + i \frac{\sin a (1-e^{2b})}{2e^b}$. Item 7 is not affected, because the term is squared.

[Six lines at the foot of the right-hand page, crossed out with a large X. They take $e^{2b}$ for $e^{2bi}$; the working goes on, still crossed out, at the head of the left-hand page (given above, before item 11).]
~~Now $\frac{e^{2b}+1}{2e^b} = \frac{\cos 2b + i \sin 2b + 1}{2(\cos b + i \sin b)}$~~
~~And, $\frac{1-e^{2b}}{2e^b} = \frac{1 - \cos 2b - i \sin 2b}{2(\cos b + i \sin b)}$~~
~~Let $\frac{1}{2e^b} = k$ for simplicity.~~
~~$\therefore k \sin(a+ib) = \sin a (\cos 2b + 1 + i \sin 2b) + i \cos a (1 - \cos 2b - i \sin 2b)$~~
~~R.H.S $= \sin a (2\cos^2 b + i \sin 2b) + i \cos a (2 \sin^2 b - i \sin 2b)$~~
~~$= 2 \sin a \cos^2 b + \cos a \sin 2b + i(\sin a \sin 2b + 2 \cos a \sin^2 b)$~~


[The ten lines that follow are crossed out on the page, with loops and slanting strokes. They are the end of the first attempt at $\sin i\theta$, which begins on the right-hand page (given below, under "6) To find $\sin i\theta$") and was dropped.]
~~If $d = \frac{b}{2}$, from (i), we get~~
~~$2c^2 + \frac{3b^2-2}{2} = 0$~~
~~$\Rightarrow c = \pm \frac{1}{2} \sqrt{2-3b^2} \dots (iv)$~~
~~Now, $c$ and $d$ are real, only one set of soln. is possible for a particular $b$, depending whether, $3b^2-2 \ge 0$ or not.~~
~~If $3b^2-2 \ge 0 \Rightarrow 3e^{-2\theta} \ge 2$~~
~~$\Rightarrow e^{2\theta} \le \frac{3}{2}$~~
~~$\Rightarrow 2\theta \le \ln \frac{3}{2} \Rightarrow \theta \le \ln \sqrt{\frac{3}{2}}$~~
~~Then, $\sin i\theta = i \frac{(1 \pm \sqrt{3-2e^{2\theta}})}{2e^\theta}$ putting $b=e^{-\theta}$ in (iii)~~
~~else, if $\theta > \ln \sqrt{\frac{3}{2}}$,~~
~~$\sin i\theta = \pm \frac{\sqrt{2e^{2\theta}-3}}{2e^\theta} + \frac{i}{2e^\theta}$, putting $b=e^{-\theta}$ in (iv)~~
[end of the crossed-out lines; the last two results are inside a drawn box. The working starts again:]

$b^2-1-2bia = 0$
Now, let $a = c+id$. $\therefore b^2-1-2bci+2bd=0$
$\Rightarrow b^2-1+2bd-2bc i = 0+i0$
Comparing, real and complex part
we get $c=0$, $d = \frac{b^2-1}{2b}$
$\therefore \sin i\theta = (\frac{1-e^{2\theta}}{2e^\theta}) i$

> **[Note]** A slip of sign two lines above: from $b^2 - 1 + 2bd = 0$, $d = \frac{1-b^2}{2b}$, not $\frac{b^2-1}{2b}$. With $b = e^{-\theta}$ the right value is $\sin i\theta = i \frac{e^{2\theta}-1}{2e^\theta}$; this line has the opposite sign, and so have items 8, 9 and 10 and 4) and 5) of the Summary, which are built on it.

---

**6) To find $\sin i\theta$**
We know, $\cos x + i \sin x = e^{xi}$
Let $x=i\theta$.
$\cos i\theta + i \sin i\theta = e^{i^2\theta} = e^{-\theta}$
let $\sin i\theta = a$, $\Rightarrow \cos i\theta = \sqrt{1-a^2}$
let $e^{-\theta} = b$
$\therefore \sqrt{1-a^2} + ia = b$
$\Rightarrow \sqrt{1-a^2} = b-ia$
$\Rightarrow 1-a^2 = b^2-a^2-2bia$
[From here to the foot of the page everything is crossed out, with loops and slanting strokes: a first attempt, which was dropped. Its last lines are at the head of the left-hand page, given above, where the working then starts again from "$b^2-1-2bia = 0$".]
~~$\Rightarrow 2a^2 - 2bia + b^2-1 = 0$~~

> **[Note]** This line does not follow from the one before it: the $a^2$ cancel and leave $b^2 - 1 - 2bia = 0$. The notebook saw it, crossed the attempt out, and started again from the right equation.

~~Now let $a = c+id$.~~
~~Then, $2(c+id)^2 - 2bi(c+id) + b^2-1 = 0$~~
~~$\Rightarrow 2(c^2-d^2+2cid) - 2bci + 2bd + b^2-1 = 0$~~
~~$\Rightarrow 2(c^2-d^2+bd) + b^2-1 + 2ci(2d-b) = 0+i0$~~
~~Comparing, real and complex part, we get~~
~~$2(c^2-d^2+bd) + b^2-1 = 0 \dots (i)$~~
~~$c(2d-b) = 0 \dots (ii)$~~
~~from (ii), we get either $c=0$, or $d=\frac{b}{2}$~~
~~If $c=0$, from (i), $2d^2-2bd-(b^2-1)=0$~~
~~Solving, we get~~
~~$d = \frac{b \pm \sqrt{3b^2-2}}{2} \dots (iii)$~~
[end of the page]

$$
f(x) = f(0) + x f'(0) + \frac{x^2}{\lfloor 2} f''(0) + \frac{x^3}{\lfloor 3} f'''(0) + \dots
$$
$$
f(x+h) = f(x) + h f'(x) + \frac{h^2}{\lfloor 2} f''(0) + \dots
$$

> **[Note]** The last term is written with $f''(0)$ on the page; $f''(x)$ is meant.

**A very important theorem**
**To prove $e^{xi} = \cos x + i \sin x$**
**Proof :-**
$$
e^{xi} = 1 + xi + \frac{x^2 i^2}{\lfloor 2} + \frac{x^3 i^3}{\lfloor 3} + \dots
$$
Now, $i^2=-1, i^4=1, i^3=-i$
$$
\therefore e^{xi} = 1 + xi - \frac{x^2}{\lfloor 2} - \frac{x^3 i}{\lfloor 3} + \frac{x^4}{\lfloor 4} + \dots
$$
$$
= (1 - \frac{x^2}{\lfloor 2} + \frac{x^4}{\lfloor 4} - \dots) + i(x - \frac{x^3}{\lfloor 3} + \frac{x^5}{\lfloor 5} - \dots)
$$
$$
= \cos x + i \sin x
$$
Hence proved.

**Corollary :-** 1) $e^{\pi i} + 1 = 0$
Proof: Putting $x=\pi$, we get
$e^{\pi i} = \cos \pi + i \sin \pi$
$= -1 + 0 \cdot i$
$\Rightarrow e^{\pi i} + 1 = 0$
Hence proved.

---

**2) $a^i = e^{i \log_e a}$**
$= \cos \log_e a + i \sin \log_e a$
$= \cos (\ln a) + i \sin (\ln a)$

**3) $m^{a+ib} = e^{(a+ib) \ln m}$**
$= e^{a \ln m} \cdot e^{ib \ln m}$
$= e^{a \ln m} (\cos(b \ln m) + i \sin(b \ln m))$
If $n = \ln m$, we get
$m^{a+ib} = (e^{an} \cos bn) + i (e^{an} \sin bn)$
$= [e^a (\cos b + i \sin b)]^{\ln m}$

**4) $r(\cos \theta + i \sin \theta) = e^{\ln r + i\theta}$**

**5) $(a+ib)^{c+id}$. Let $a+ib = z_1, c+id = z_2$**
$\therefore z_1^{z_2} = e^{\ln(z_1) \cdot z_2}$
Now $\ln(r(\cos \theta + i \sin \theta)) = \ln r + i\theta$
$= \ln |z_1| + i \arg(z_1)$
let $\ln |z_1| = a_1, \arg(z_1) = b_1$
$\therefore z_1^{z_2} = e^{(a_1+ib_1)(c+id)} = e^{(a_1 c - b_1 d)} \cdot e^{i(a_1 d + b_1 c)}$
$$
(a+ib)^{c+id} = e^{(a_1 c - b_1 d)} (\cos(a_1 d + b_1 c) + i \sin(a_1 d + b_1 c))
$$
where, $a_1 = \ln |a+ib|$, $b_1 = \arg(a+ib)$

**Proof of prop (1)**
**By reduction of absurdum :-**
Let $Pq = a^2+b^2$. If we assume, none of $P$ and $q$ are of form $m^2+n^2$, then $Pq = {}_2T_1^2$.
Since if $Pq = a^2+b^2$ [written under it: $= c^2+d^2$], we can easily find
that $P = (\frac{a \pm c}{b \mp d})^2 + (\frac{a \mp c}{b \pm d})^2$. [the signs in the two denominators cannot be read with certainty]
$\therefore Pq = {}_2T_1^2$. Now let $r$ be ${}_2T_1^2 = x^2+y^2$ [the first sign of this line is blotted]
$\therefore Pqr = (ax+by)^2 + (ay-bx)^2$
$= (ay+bx)^2 + (ax-by)^2$
$= {}_2T_2^2$
But $Pqr = P(qr)$, where $P$ and $qr$ are not of form $m^2+n^2$, $m,n \in W$.
$\therefore P(qr) = {}_2T_1^2$ and not ${}_2T_2^2$. But this contradicts the above proposition. Hence, $P$ and $q$ are of form ${}_2T_1^2$.

> **[Note]** The proof does not hold. Its claim, that when neither factor is a sum of two squares the product is a sum of two squares in one way only, fails when the second factor is composite: $3 \cdot 195 = 585 = 24^2 + 3^2 = 21^2 + 12^2$, and neither 3 nor 195 is a sum of two squares. The proof applies the claim to the composite $qr$. Also the two forms of $Pqr$ are the same when $b = 0$. The statement proved, in the next sentence, is true: it is the classical theorem on the prime factors of a sum of two squares.

This proves that if a is of the form $m^2+n^2$, $m, n \in W$ then every prime factor of a with odd exponent is of the form $m^2+n^2$, $m, n \in W$.

---

Now,
If $P = F(m^2+1)$, $\Rightarrow P = F((P-m)^2+1)$
$\therefore \frac{m^2+1}{P}$ and $\frac{(P-m)^2+1}{P}$ are ~~of the~~ [struck out on the page] equal to $M_m + 1$ and $M_{P-m} + 1$, where $M_m$ and $M_{P-m}$ are perfect squares.

> **[Note]** That $M_m$ is a perfect square is taken from the last line of the notebook's page before this one (the last line of this transcript). It is false in general: P = 41, m = 32 gives $M_m = 24$.

Now, acc. to formula $M_{P-m} = P-2m + M_m$, if $M_m$ is a square, $P-2m + M_m$ is also a square.
If we consider $M_m = a^2$, $M_{P-m} = b^2$ then
$P-2m + a^2 = b^2$
$\Rightarrow a^2-b^2 = 2m-P$
$\Rightarrow (a+b)(a-b) = 2m-P$, (when $^mQ_P = 1$, $2m-P$ is positive and $= ^{2m}R_P$)

> **[Note]** $^{2m}Q_P = 1$ is meant; the page has $^mQ_P$. For $m < P$ it is $2m$ that lies between P and 2P when $2m - P$ is positive.

If $pq = m^2+n^2$ and $q = a^2+b^2$, then
$p$ is a ${}_2T^2$.
Proof :- $pq = m^2+n^2 \Rightarrow p(a^2+b^2) = m^2+n^2$
$\Rightarrow m = ax+by$ [at the side: where $p = x^2+y^2$]
$n = ay-bx$
$\therefore p(a^2+b^2) = (ax+by)^2 + (ay-bx)^2$
Simplifying, we will get $x = \frac{am+bn}{a^2+b^2}$, $y = \frac{an-bm}{a^2+b^2}$

> **[Note]** With $m = ax + by$, $n = ay - bx$ the values are $x = \frac{am - bn}{a^2+b^2}$, $y = \frac{an + bm}{a^2+b^2}$; the page has the two signs the other way round. And these are fractions: that they are whole numbers is not shown, so the next line does not follow yet. The statement itself is true.

Since, values of $x$ and $y$ can be found out $p$ is a ${}_2T^2$.
Conversely if $q$ is ${}_2T^2$ and $P$ is not ${}_2T^2$ then $Pq$ is not ${}_2T^2$ ["not" is inserted above the line with a caret; some words before and after "then" are struck out]

[In this photograph, the last, the left-hand page was written first: the "indirect proof" announced at its foot is on the right-hand page. From the foot of the right-hand page the writing goes on at the head of the right-hand page of `page128.jpg`, given just above ("Now, If $P = F(m^2+1)$ …"), and the proof of property (1) follows on its left-hand page.]

[left-hand page]
If $n = x^2+y^2$, $x, y \in W$
then there are two important prop. of $n$.
(1) If $a^2 = F(n)$, $a \in N$ and $\frac{n}{a^2}$ isn't a perfect square, then if $P = F(\frac{n}{a^2})$, $P = p^2+q^2$, $p,q \in W$ [after "isn't a" there is a caret with nothing legible above it]

> **[Note]** As worded this is false: $n = 18 = 3^2 + 3^2$, $a = 1$: 18 is not a perfect square, $3 = F(18)$, and 3 is not a sum of two squares. What is meant is that $\frac{n}{a^2}$ has no square factor; the last sentence of the notebook's own proof says it rightly ("every prime factor of a with odd exponent"). (2) and "Combining (1) and (2)" below have the same defect.

(2) If $2^m = F(n)$, $m \in W$ and $\frac{n}{2^m}$ is odd, then if $P = F(\frac{n}{2^m})$, $P = p^2+q^2$, $p,q \in W$ and $P$ is of the form, $4k+1$ where $k \in W$.
In short, we can say if $P = p^2+q^2$, and $P$ is odd, then $P = 4k+1$, $k \in W$. It can be seen from the fact that either $p$ or $q$ is even and the other is odd, hence
$P = (2a)^2 + (2b+1)^2 = 4a^2+4b^2+4b+1$
$= 4(a^2+b^2+b)+1$
$= 4k+1$
~~Another important hypothesis~~ [struck out on the page]
Combining (1) and (2), we can say that if $a^2 = F(n)$, $a \in N$, and $\frac{n}{a^2}$ isn't a perfect square then every odd factor of $(\frac{n}{a^2})$ is of the form ($4k+1$, $k \in W$) and equal to $p^2+q^2$, $p,q \in W$.
**Another important hypothesis:** If ($4k+1$, $k \in W$) is a prime no. $P$, then $P = p^2+q^2$, $p,q \in W$. It is the converse of property (2).
An indirect proof:

[right-hand page]
If $P = 4k+1$, it follows that $4 = F(P-1)$
But that also follows from the divisibility theorem that $P = F(\frac{a^4-b^4}{a^2-b^2})$, where $a$ and $b$ are particular natural nos.
$\therefore P = F(\frac{a^4-b^4}{a^2-b^2}) = F(a^2+b^2)$
Thus if $P = 4k+1$, there are always two natural nos. $a$ and $b$ such that $P = F(a^2+b^2)$.
Hence, $P$ is of the form $p^2+q^2$, $p,q \in W$, as follows from property (1).
We know,
If $a = F(P-1)$, there are $C_a$ nos. $n$'s $\le P-1$ such that $P = F(n^a-1)$ ["$n$'s" is written small above the line]
Putting $a = 4$, we get there $C_4 = 2$ nos. $n_1$ and $n_2$, such that $P = F(\frac{n_1^4-1}{n_1^2-1}) = F(\frac{n_2^4-1}{n_2^2-1})$
$\Rightarrow P = (n_1^2+1) = F(n_2^2+1)$ [the first bracket has no $F$ before it on the page]
~~Now, putting~~ [struck out on the page] We can see that $\frac{m^2+1}{P}$ [squeezed in at the margin: if $P = F(m^2+1)$] is $= M_m + 1$.
Proof: We know $M_{R_n} = \frac{R_n m - R_{n+1}}{P}$ [the sign in the numerator is written over another]
Now $R_2 = m$. $\therefore M_m = \frac{m^2 - R_3}{P}$
Now, when $^mN_P = 4$, $R_1 + R_3 = P$, $\Rightarrow 1 + R_3 = P$ [the sign $^mN_P$ is written small]
$\Rightarrow R_3 = P-1$.
$\therefore M_m = \frac{m^2-(P-1)}{P} = \frac{m^2+1}{P} - 1$
$\therefore \frac{m^2+1}{P} = M_m + 1$.
$\therefore$ Inevitably $M_m$ is a perfect square (acc. to prop (1))

> **[Note]** False in general: $41 = F(32^2+1)$ ($1025 = 25 \cdot 41$) and $M_{32} = 24$, which is not a square. It holds for every prime $4k+1$ below 41 (5, 13, 17, 29, 37). Property (1) only makes $\frac{m^2+1}{P} = M_m + 1$ a sum of two squares.
