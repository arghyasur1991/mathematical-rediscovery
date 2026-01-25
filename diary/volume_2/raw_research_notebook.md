# Volume 2: Raw Research Notebook (2004-2009)

⚠️ **IMPORTANT DISCLAIMER** ⚠️

This is a **raw working notebook** transcribed from handwritten pages, not a polished mathematical document. It represents the messy reality of mathematical exploration.

**Known Issues:**
- Some formulas may contain **transcription errors** due to handwriting difficulty
- Some derivations are **incomplete or exploratory** - dead ends left in place
- Later sections (especially after line 4500) may be **less reliable**
- Notation inconsistencies and occasional unclear steps
- This was transcribed by AI (Gemini 3.0 Pro) from handwritten pages

**What Makes This Valuable:**
- Shows the **actual process** of mathematical discovery, not just results
- Documents transition from **pure mathematics** → **computational thinking**
- Contains unique work on **boolean algebra for programming** (ages 15-17, 2006-2008)
- Proves major theorems independently (Euler's formula, De Moivre, primitive roots)

**Reading Recommendation:**
- Start with [Volume 1](/diary/volume_1/math_research_diary.md) for cleaner, more organized work
- Use the [Analysis Document](/analysis/MATHEMATICAL_ANALYSIS_VOLUME2.md) as a guide
- Focus on highlighted sections rather than reading linearly

**For Researchers:** This shows how a teenage mind actually works through problems - valuable for **pedagogy** and **methodology**, not just results.

---

**Equiangular (Logarithmic) spiral**

$\angle OPQ = \alpha$ is constant
Let $OP = r$, $\angle POX = \theta$
$\tan \angle POX = [\frac{dv}{dx}]_P = \frac{r d\theta}{dr}$ ? (Formula usually $\tan \phi = r \frac{d\theta}{dr}$)
$= r \frac{d\theta}{dr}$

$\therefore \frac{dr}{d\theta} \tan \alpha = r$
$\frac{dr}{r} = \frac{d\theta}{\tan \alpha} = \cot \alpha d\theta$

Now $\angle POX = \theta + \alpha$
or $\frac{dr}{d\theta} \tan \alpha + r = (\frac{dr}{d\theta} - r \tan \alpha) \tan (\theta + \alpha)$ ? (Derivation unclear, skipping to simplification)

Simplifying, $\frac{dr}{r \tan \alpha} = d\theta$
or $\frac{dr}{r} = \cot \alpha d\theta$
or $\int \frac{dr}{r} = \int \cot \alpha d\theta$
$\Rightarrow \ln r = \theta \cot \alpha + C$
$\Rightarrow r = A e^{\theta \cot \alpha}$

---

Now, if on a body of mass m, four forces are applied with two in a pair acting face to face along a straight line. Let the magnitude of the forces be P, Q, R and S where P and Q, R and S acts along a straight line. And let in each pair, P and R be the greater force. The angle between P and R, i.e. the greater forces be $\theta$.

Then in time (t) the displacement (S) in the body =
$S = \frac{t^2}{2m} \sqrt{(P-Q)^2 + (R-S)^2 + 2(P-Q)(R-S) \cos \theta}$

The body moves in the direction equal to the combined direction of the greater forces.
If the line joining the initial and the final position of the body makes an angle $\xi$ with the horizontal P, then, $\tan \xi = \frac{(P-Q) + (R-S) \cos \theta}{(R-S) \sin \theta}$
If diff in P and Q is taken as 'a' and difference between R and S is taken as 'b', then
$S = \frac{t^2}{2m} \sqrt{a^2 + b^2 + 2ab \cos \theta}$
and $\tan \xi = \frac{a + b \cos \theta}{b \sin \theta}$

Now, if 3 forces act on a body none acting along a same line, then if the magnitude of the force be a, b and c and b and c makes angles $\theta$ and $\phi$ with a.
then, displacement,
$S = \frac{t^2}{2m} \sqrt{a^2+b^2+c^2 + 2[ab \cos \theta + ac \cos \phi + bc \cos (\theta \sim \phi)]}$

In the figure,
Displacement =
$\frac{t^2}{2m} \sqrt{a^2+b^2+c^2 + 2[ab \cos C + bc \cos A + ac \cos B]}$

Let x forces act on the body with mass m. Let the magnitude of all the forces are $F_1, F_2, F_3 ... F_n$. Let the angle bet. two forces $= F_a - F_b$
Then, displacement (S) in time t, is
$S = \frac{t^2}{2m} \sqrt{(F_1)^2 + (F_2)^2 + ... (F_n)^2 + 2 [F_1 F_2 \cos (F_1-F_2) + F_1 F_3 \cos (F_1-F_3) + ...}$
                                       all the possible combinations]

No. of possible combinations = $\frac{n(n-1)}{2}$

1) An algebraic rational polynomial expression of n degree has n roots having some solutions. If 1 solution is known or taken as an independent variable, other solutions are its functions or can be found out.
(Note: If $n \ge 6$, they may not be found out)

2) How to find square roots of numbers having radicals? (e.g. $3+\sqrt{5}$)
If the expression is of the general form $a \pm \sqrt{b}$ or $a \pm c\sqrt{b}$, where a,b,c,d are constants, let
The square root is of the form $\frac{x+y\sqrt{y}}{t}$
or $\frac{x}{z} + \sqrt{y}$, or $\frac{p \pm \sqrt{y}}{q}$, where $p=x/z, q=t/z$
then, $y = b$ (when prime factors of b are relatively prime)
$p = \frac{a \pm \sqrt{a^2-bc^2}}{c}$, and
$q = \frac{\sqrt{2d(a \pm \sqrt{a^2-bc^2})}}{c}$
then the square root = $\frac{a \pm (\sqrt{a^2-bc^2}) + \sqrt{bc^2}}{\sqrt{2d(a \pm \sqrt{a^2-bc^2})}}$

* This formula gives equal sq. rt. in both $\pm$. $\therefore$ The exact formula is $\pm$ of the whole formula.

To find $\sqrt[2^n]{i}$, when $\sqrt[2^{n-1}]{i}$ is known
Let $\sqrt[2^n]{i} = \frac{a+i}{b}$. Then by formulae,
substituting b for (-1), we get $\sqrt[2^n]{i} =$
It can be proved that $b = \sqrt{a^2+1}$, $\{ \frac{a + \sqrt{a^2+1} + i}{\sqrt{2b(a+\sqrt{a^2+1})}} \}$
in case the number under
radical is (-1). $\therefore \sqrt[2^n]{i} = \frac{a+b+i}{\sqrt{2b(a+b)}}$

case 4: if $4 = F(e)$
$\sqrt[e]{i} = \frac{i+a}{\sqrt[e]{c_1 a^{e-1} - c_3 a^{e-3} ... - c_1 a}}$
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

Note: - $0 \le k \le n-1$, because if $k \ge n$, $2k\pi = 2(k-n)\pi + 2n\pi$
                                       $= 2(k-n)\pi + 2\pi$
   which gives the same result.

3) Putting $\theta = \frac{\pi}{2}$, we get from (ii),
   $i^{1/n} = \cos (\frac{(4k+1)\pi}{2n}) + i \sin (\frac{\pi(4k+1)}{2n})$

---

$\sin(x+y), \cos(x+y)$
[Diagram of a triangle with angles x, y and construction lines]
Given: $\sin x = \frac{r}{q}, \cos x = \frac{h}{q}$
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

**Very important formula**

$\sin(na)$
When n is odd,
$\sin(na) = \sin a [ 2^{n-1} \cos^{n-1} a - {}^nC_2 2^{n-3} \cos^{n-3} a + {}^{n-3}C_2 2^{n-5} \cos^{n-5} a - ... + (-1)^{\frac{n-1}{2}} ]$

When n is even,
$\sin(na) = \sin a [ 2^{n-1} \cos^{n-1} a - {}^{n-2}C_1 2^{n-3} \cos^{n-3} a + ... - (-1)^{\frac{n}{2}} \frac{n}{2} {}^{\frac{n}{2}}C_{\frac{n-2}{2}} 2 \cos a ]$
Terms
${}^{n-1}C_0 \cdot 2^{n-1} \cdot \cos^{n-1} a - {}^{n-2}C_1 \cdot 2^{n-3} \cos^{n-3} a, ... - (-1)^{n-a} \cdot {}^{a}C_{n-a+1} \cdot 2^{2n-2a+1} \cos^{2n-2a+1} a$

If a=1, the above formula,
$\sin n = \sin 1 ( 2^{n-1} (\cos 1)^{n-1} - {}^{n-2}C_1 (2 \cos 1)^{n-3} + ... \pm 1 )$

$F_n = (-1)^{n-a+1} {}^{a}C_{n-a+1} \cdot (2 \cos a)^{2n-2a+1}$

$\cos na$
$\cos na = \frac{1}{2} [ {}^{n}C_0 (2 \cos a)^n - \frac{n}{1} {}^{n-2}C_1 (2 \cos a)^{n-2} + \frac{n}{2} {}^{n-3}C_2 (2 \cos a)^{n-4} - ... ]$
         $- ({}^{n-2}C_{n-3} - {}^{n-4}C_{n-4}) 2^4 \cos^4 a ...$ (Formula terms unclear)
         $( \binom{n-a}{a+1} - \binom{n-a-2}{a-1} ) 2 \cos a$

$t_n = ...$

$L_n - a$
$a_n \perp$

$\sin(ab) = \sin a [ (2 \cos a)^{b-1} - {}^{b-2}C_1 (2 \cos a)^{b-3} + ... ]$
$\sin ab = \sin b [ (2 \cos b)^{a-1} - {}^{a-2}C_1 (2 \cos b)^{a-3} + ... ]$
Equating and transposing (i) and (ii),
$\frac{\sin b}{\sin a} = \frac{(2 \cos a)^{b-1} - {}^{b-2}C_1 (2 \cos a)^{b-3} + ...}{(2 \cos b)^{a-1} - {}^{a-2}C_1 (2 \cos b)^{a-3} + ...}$ ... (iii)
Again, when $(a=F(b))$
$\sin b = \sin a [ (2 \cos a)^{b/a - 1} - {}^{b/a-2}C_1 (2 \cos a)^{b/a - 3} + ... ]$
$\Rightarrow \frac{\sin b}{\sin a} = (2 \cos a)^{k-1} - {}^{k-2}C_1 (2 \cos a)^{k-3} + ...$ ... (iv)

Again equating (iii) and (iv) (when $a=F(b)$),
$\frac{(2 \cos a)^{b-1} - {}^{b-2}C_1 (2 \cos a)^{b-3} + ...}{(2 \cos b)^{a-1} - {}^{a-2}C_1 (2 \cos b)^{a-3} + ...} = (2 \cos b)^{a-1} - ...$ (This derivation seems circular or comparing expressions)

**Summation**
$1^k + 2^k + 3^k + ... + n^k = S_n (\Sigma n^k)$
$S_n = n^{k+1} + C_1 S_{n-1} - C_2 S_{n-2} ... - (-1)^k S_0$ (Wait, formula looks like recursion)
$S_{x+1}$

Theorems
1) If $S_x = \frac{a_0 n^{k+1} + a_1 n^k + ... + a_k n}{a_{k+1}}$
   Then, $a_0 + a_1 + ... + a_k = a_{k+1}$
Proof: Let n=1,
   $S_x = \frac{a_0 + a_1 + ... + a_n}{a_{n+1}}$
   Now $S_x = 1^x = 1$ ($\because n=1$)
   $\therefore \frac{a_0 + a_1 + ... a_n}{a_{n+1}} = 1$
   $\Rightarrow a_0 + a_1 + ... a_n = a_{n+1}$   Proved.

2) $(x+1) = F(n^{x+1} + {}^{x+1}C_2 S_{n-1} - {}^{x+1}C_3 S_{n-2} + \dots {}^{x+1}C_{x+1} S_0)$ ?
Proof: As $S_n$ is a whole no., the above must be true.

3) $n(n+1) = F(S_n)$, $x \neq 0$ (Algebraically)
Proof: We know, $S_1 = \frac{n(n+1)}{2}$, $S_2 = \frac{n(n+1)(2n+1)}{2 \cdot 3}$
   Let's assume $n(n+1) = F(S_{k-1})$...

4) $S_n$ where n is odd and greater than 1 is a
   algebraic multiple of $n^2(n+1)^2$, $\{ S_3, S_5, ... \}$
5) $S_n$ where n is even is a algebraic multiple of $S_2$.

Numerator polynomial - It is the polynomial
numerator of n in $S_n$ when the denominator
is equal to $\lfloor x+1$.
   e.g. Num. Polynomial of $S_3 =$
   $6n^4 + 12n^3 + 6n^2$

It is denoted as $N_n$.
Theorems regarding $N_n$.
1) $N_x$ in terms of $N_0$ to $N_{x-1}$.
   $= \lfloor x n^{x+1} + {}^{x+1}C_2 N_{n-1} - \frac{\lfloor x}{\lfloor x-1} {}^{x+1}C_3 N_{n-2} + \frac{\lfloor x}{\lfloor x-2} {}^{x+1}C_4 N_{n-3}$
   ... $- (-1)^x \lfloor x N_0$.

2) $\lfloor x+1 = F(N_x)$
Proof:
   As $S_x$ is a whole no. it is always true.

3) If $N_x = a_0 n^{x+1} + a_1 n^x + ... + a_x n$,
   then $a_p = 0$, where p is odd.
   (Except $a_1$)

4) If $N_n = a_0 n^{x+1} + a_1 n^x + \dots a_x n$,
   $a_0 = \frac{\lfloor x \lfloor x+1}{1 \cdot \lfloor x+1}$, $a_1 = \frac{\lfloor x \lfloor x+1}{2 \cdot \lfloor x}$, $a_2 = \frac{\lfloor x \lfloor x+1}{12 \lfloor x-1}$,
   $a_3, a_5, \dots a_{2n+1} = 0$, $\dots a_{2n} = \frac{\lfloor x \lfloor x+1}{C_{2n+1} \lfloor x-2n+1}$
   where $C_k = \frac{\lfloor k \lfloor k+1}{\lfloor k+1 - (a_0 + a_1 + \dots a_{k-1})}$, where k is odd.
   [Note]: If $N_n = a_0 n^{x+1} \dots + a_n n$, where n is even
   $a_n$ is not equal to $C_{n+1}$. In that case,
   $a_n$ is given by the formula,
   $a_{2n} = \frac{\lfloor x+1 - (a_0 + \dots + a_{n-1})}{where, a_0, a_1, \dots a_{n-1} \text{ are known}}$
   or can be calculated by the above formula.
   Note (2): $C_2$ cannot be found out by the formula.
   $C_2$ is equal to 2.

5) If x is odd, and $C_1 = F(x-1)$, then $C_x$ is negative
   else it is positive (when $4 = F(x+1)$)
   e.g. $C_5$ is negative, $C_7$ is positive.
   $\therefore N_x = \lfloor x n^{x+1} + \frac{\lfloor x+1}{2} n^x + \frac{\lfloor x \lfloor x+1}{12 \lfloor x-1} n^{x-1} - \frac{\lfloor x \lfloor x+1}{720 \lfloor x-3} n^{x-3}$
   $+ \dots \dots + a_n n$

6) $(n^2+n)$ is a factor of $N_x$, where x is odd and > 1
7) $(2n^3+3n^2+n)$ is a factor of $N_x$, where x is even.
8) $(n^2+n)$ is a factor of $N_x$, for all values of x > 0
9) $C_x$ is always less than or equal to $\lfloor x+1$, and
   greater than 1.
   $1 < C_x \le \lfloor x+1$.

Common Factor :- If $N_x = a_0 n^{x+1} + a_1 n^x + \dots a_x n$
   Then, HCF $(a_0, a_1, a_2, \dots a_n)$ is known
   as the common factor of $N_x$. It is denoted
   as $F_x$. $F_x$ is always a factor of $\lfloor x+1$.
   Another form of $S_n$
   $S_n = (x+1) - (C_2 S_{n-1} + {}^{n+1}C_3 S_{n-2} + \dots + S_0 + 1)$
   (formula cut off) $\dots$
   Now,
   We earlier knew,
   $S_n = x^{n+1} + {}^{x+1}C_2 S_{n-1} - {}^{x+1}C_3 S_{n-2} + \dots - (-1)^x S_0$
   (formula cut off) $\dots$
   Subtracting Adding (i) and (ii), we get
   $2S_n = \frac{x^{n+1} + (x+1)^{n+1} - 2({}^{n+1}C_3 S_{n-2} + {}^{n+1}C_5 S_{n-4} + \dots)}{2(x+1)} - 1$

10) To prove that $a_3, a_5, a_7 \dots a_{2k+1} = 0$
   We know $n(n+1) = F(N_x) \Rightarrow n+1 = F(N_x)$
   if $N_n = f(n)$
   $\therefore$ By factor theorem $f(-1) = 0$
   $\Rightarrow a_0(-1)^{x+1} + a_1(-1)^x + \dots + a_x(-1) = 0$

E) $a_0 - a_1 + a_2 - a_3 + ... + (-1)^x a_x = 0$ ...(i)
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
$(x+1)^{x+1} - x^{x+1} = {}^{x+1}C_1 x^x + {}^{x+1}C_2 x^{x-1} + ... + x^0$
$x^{x+1} - (x-1)^{x+1} = {}^{x+1}C_1 (x-1)^x + {}^{x+1}C_2 (x-1)^{x-1} + ... + (x-1)^0$
...
$2^{x+1} - 1 = {}^{x+1}C_1 1^x + {}^{x+1}C_2 1^{x-1} + ... + 1^0$
Adding,
$(x+1)^{x+1} - 1 = {}^{x+1}C_1 S_x + {}^{x+1}C_2 S_{x-1} + ... + S_0$
or $S_x = \frac{(x+1)^{x+1} - 1 - ({}^{x+1}C_2 S_{x-1} + ... + S_0)}{x+1}$


**Definition:**
If a and b are two integers,
then $a, b, a+b, a+2b, 2a+3b, \dots$ etc. are
known as fibonacci series and each no of this
series is called Fibonacci no. It is denoted as $F_n$.

**General Fibonacci series:** The series with 0 and 1 as the starting nos. is called the general fibonacci series. It is $0, 1, 1, 2, 3, 5, 8, 13, 21 \dots$

**Golden Ratio:** The ratio between $F_{n+1}$ and $F_n$ tends to a definite real no. as n increases. This definite real no. is called the golden ratio.
It is equal to $\frac{1+\sqrt{5}}{2}$.

**Factors of $F_n$**
If for $n$, $n=1$, there $F_{mk}$ has a definite prime factor. for e.g. if $k=3$, $F_{mk+1}$ is a multiple of 2, i.e. it is an even no. m being any whole no.
Again, if $k=4$, $F_{mk}$ is a multiple of 3, m being any whole no.
In general If for a specific k, $F_{mk}$ $P=F(F_{mk+1})$, then $F_{mk+1}$ follows a general pattern. It is equal to
$\frac{F_{mk}}{P} \dots \times c \pm \frac{F_{k(m-2)}}{P}$ ? (Formula unclear)

$F_{k+n} \dots$
$F_{k+n} = C \times F_k \dots \pm F_{k(n-1)}$
where C is another constant which depends on k.
e.g. if $k=3$, $C=4$. Let n be 3.
$F_{10} = 4 \times F_7 + F_4$
$F_{10}=55, F_7=13, F_4=3$
$55 = 4 \times 13 + 3 = 52+3 = 55$ (True)

In the above formula, $\pm$ denotes that for a specific k, either + or - is valid for the formula. It can also be seen that R depends on P and C depends on k. R and C both depends on P.
k doesn't depend on P.
$C = F_{k-1} + F_{k+1}$ ... $F_{3k \pm 1} = F_{3k} \pm F_{k \pm 1}$
$= F_{k+1} + F_{k-1}$

Here $\pm$ depends on this fact, whether $F_k (F_{k+1} + F_{k-1}) = (F_{2k} \pm 1)$ or $(F_{2k}-1)$.
Derivation of $C = F_{k-1} + F_{k+1}$
We know
$Q \times F_k \pm 1 \times F_{k \pm 1} = F_{k+1}$ ? (Text messy)
1) $F_1 F_k + F_2 F_{k-1} = F_{k+1}$
2) $F_2 F_k + F_3 F_{k-1} = F_{k+2}$
...
$k-1 \times k \times k+1$
$F_k F_{k+1} + F_{k+2} F_{k-1} = F_{2k-1}$
$\Rightarrow F_k (F_{k+1} + F_{k-1}) - F_{k-1}^2$
But $F_{k+1} F_{k-1} = F_k^2 + (-1)^k$
$C = F_{k+1} + F_{k-1}$
This way again, it follows that $F_{2k} = (F_k)^2 + (F_{k+1})^2$ ? (Text says $F_{2k}$ relation)
and,
$F_{k+1} F_{k+2} - F_k F_{k+1} = (-1)^k \dots$
These are the very important results in the fibonacci series.
Thus, for every four consecutive fibonacci nos the product of the extremes differ by 1 from the product of the means.
Thus, $F_{1+k} F_{k+m} = (F_k + F_{k+2}) F_{1+k(m-1)} - (-1)^k F_{1+k(m-2)}$
Or, $F_{km \pm 1} \dots (-1)^k F_{k(m-1)} = F_{k+1} F_{k-1}$ ?
$F_{k(m-1)}$
For certain k, $F_{k+1} F_{k+2}$ is a constant.
$\therefore$ for any value of m, $(F_{1+km} + (-1)^k F_{1+k(m-2)}) / F_{1+k(m-1)}$
is a constant when k is constant.

**Ultimate formula**
$F_{nk} = F_k ( c^{m-1} - (-1)^k {}^{m-2}C_1 c^{m-3} + {}^{m-3}C_2 c^{m-5} - \dots + \dots )$
where $c = F_{k-1} + F_{k+1} = 2 F_k + F_{k-1}$
and $x = -(-1)^k$ ? (Text: $n = \dots$)
$\dots$
Substituting k for 1, $c = F_0 + F_2 = 1$ and nth term
we have $F_n = 1 + {}^{n-3}C_1 + {}^{n-4}C_2 + \dots + x$
where $x = 1 + \frac{n-3}{4} (1 - (-1)^n)$

**Universal Fibonacci series**
If a and b are the starting nos, where a and b are any integers, then $a, b, a+b, \dots$ is the fibonacci series.
Here each fibonacci no. is denoted as ${}^a_b F_n$.
${}^a_b F_n = a F_{n-1} + b F_n$ where $F_n$ is the $n^{th}$ fibonacci no. of general fibonacci series.
Thus if a and b are two consecutive general fibonacci nos say $F_m$ and $F_{m+1}$, then $F_m F_{n-1} + F_{m+1} F_n = F_{m+n-1}$.

**Prime no. and Fibonacci series**
1) In the general fibonacci series, if $F_n$ is a prime no. then $n-p$ is also a prime no. ($n>5$)
Proof: Assume n is not a prime no. It is equal to ak, where a and k are natural nos. greater than 1. $\therefore n = ak$.
But we know $F_{ak}$ is a multiple of $F_a$ and $F_k$.
$\therefore$ when $F_{ak} > 1$ or $k > 2$, $F_n$ is not a prime no.
$\therefore$ For $F_n$ to be a prime no., n must be a prime no. (exception $F_4$). Hence proved.

**Leading prime factor**
Let P be a prime no.
If $P = F(F_{n+1})$, but $P \neq F(F_{n}+a)$, where $a=F(n)$?
Then P is called the leading prime factor of $F_{n+1}$. A fibonacci no. may or may not have a leading prime factor. It is denoted as $P_{n+1}$.

**An important hypothesis** - If $P_{n+1}$ is the leading prime factor of $F_{n+1}$, then

$n = F(P_{n+1} \pm 1)$, or $F(P_{n+1})$ (Exceptions)
If $F_1, F_2, \dots F_n$ are the factors of n,
then $P_{n+1} = F(LCM(F_1, F_2, \dots F_n))$.
If $m_1, m_2, \dots, m_r$ are the factors of n,
then $P_{n+1} = F(LCM(F_{m_1}, F_{m_2}, \dots F_{m_r}))$.

**Corollary :-**
If P is a prime no., $P = F(F_{P \pm 1})$.
Proof - We know, when $P$ is a prime no. $F_{P \pm 1}$ may or may not be a prime no. But as P is prime, all the leading prime factors of $F_{P \pm 1}$ is its leading P.F.
$\therefore$ According to the above hypothesis, $P = (P_{1+P} \pm 1)$. Or any case, $F_{P \pm 1}$ being the product of all the remanent leading PFs, $P = F(F_{P \pm 1})$. Hence proved.
But, its converse is not true.

We know,
$F_1 \to F_2, F_{m+1} = F_{m+2}$
$F_2 \to F_3, F_{m+2} = F_{m+3}$
and in the process,
$F_n F_m + F_{n+1} F_{m+1} = F_{n+m+1}$. This is an important formula.
It immediately follows, that
$F_m F_{n-1} + F_{m+1} F_n = F_{m+n}$.

Now, Lt $u \to \infty$, $F_{n+1}/F_n \approx \frac{1+\sqrt{5}}{2} = 1.61803$
$\therefore$ Lt $u \to \infty$, $F_{n+1} \approx F_n (\frac{1+\sqrt{5}}{2}) + F_n \dots$
Thus, if $F_a$ and $F_b$ are two fibonacci nos. where $a-b=c$ is a constant then,
Lt $b \to \infty$, $F_a = F_b (\frac{1+\sqrt{5}}{2})^c + f_c$
or, $F_a \approx F_b (\frac{1+\sqrt{5}}{2})^c + f_c$, when $a, b \to \infty$.
This is the approximate ratio of 2 fibonacci nos.

We know,
$F_{1+km} + (-1)^k F_{1+k(m-2)} = F_k + F_{k+2}$
$F_{1+k(m-1)}$
It follows that
$\frac{F_{1+km}}{F_{1+k(m-1)}} = (F_k + F_{k+2}) - (-1)^k \frac{F_{1+k(m-2)}}{F_{1+k(m-1)}}$
But,
$F_{1+k(m-2)} \approx \frac{1}{F_{1+k}}$ ? (Text messy)
$\therefore$ Lt $m \to \infty$, $F_{1+km} = F_{k+1} (\frac{1+\sqrt{5}}{2}) + F_k \approx \dots$

**Another important result -**
We know, $P = F((F_P)^2 - 1)$ (Here it assumed that $F_1=1$)
But, $F_P = 1 + {}^{P-2}C_1 + {}^{P-3}C_2 + \dots + 1$ (Last element = 1, if P is odd which it is, $P \neq 2$)
$\therefore P = F(1 + {}^{P-2}C_1 + {}^{P-3}C_2 + \dots + 1 \pm 1)$ ($: P = F(F_P \pm 1)$)
But, $1 + {}^{P-2}C_1 + 1 = 1 + (P-2) + 1 = P = F(P)$
$\therefore P = F( {}^{P-3}C_2 + \dots + \dots \pm 1 )$
$= F( \frac{(P-3)(P-4)}{2} + \frac{(P-4)(P-5)(P-6)}{2 \cdot 3} + \dots )$

**Convergent Series**
If $\Sigma$ is an infinity series, and $\Sigma^{-1}$ be the sum of its elements, then if $\Sigma^{-1}$ is finite, $\Sigma$ is convergent.
**Generalised condition for $\Sigma$ to be finite :-**
1) If $\Sigma = a_1 + a_2 + a_3 + \dots$ and there is a no. 'n' present, however large (but not $\infty$), such that
$1 > \frac{a_n}{a_1} \ge \frac{a_{n+1}}{a_2} \ge \frac{a_{n+2}}{a_3} \ge \dots$
then $\Sigma$ is finite.

Proof :-
Let $\Sigma = a + ar_1 + ar_1 r_2 + \dots + ar_1 r_2 \dots r_n + ar_1 \dots r_n r_{n+1} + \dots$
such that $\frac{a \cdot r_n}{a} \ge \frac{a r_1 \dots r_n r_{n+1}}{a r_1 \dots r_n}$ ?
$\frac{a r_1 r_2}{a r_1} \ge \frac{a r_1 \dots r_n r_{n+1}}{a r_1 \dots}$
$\therefore r_1 \ge r_{n+1}, r_2 \ge r_{n+2}$, etc.
$\therefore \Sigma \le a + a r_1 + \dots a r_1 \dots r_n + a r_1 \dots r_n r_1 + a r_1 \dots r_n r_1 r_2 + \dots$
$\Rightarrow \Sigma \le a (1 + r_1 + r_2 r_1 + \dots + r_1 r_2 r_3 \dots r_{n-1})$
                  $/ (1 - r_1 r_2 \dots r_n)$
and $a < \infty$. $\therefore \Sigma$ is finite.
$\frac{a_{n+1}}{a_1} \ge \frac{a_{n+2}}{a_2} \Rightarrow \frac{a_2}{a_1} \ge \frac{a_{n+2}}{a_{n+1}}$
and soon.
Hence, proved.

**Conversely,**
If $\Sigma = a_1 + a_2 + a_3 + \dots$ and $\Sigma^{-1}$ is finite, there must be a number 'k' for which,
$1 > \frac{a_k}{a_1} \ge \frac{a_{k+1}}{a_2} \ge \frac{a_{k+2}}{a_3} \dots$

**The exact condition :-**
If $\Sigma = a_1 + a_2 + a_3 + \dots$
such that $\frac{a_q}{a_{q-1}} = f(q)$
Then $\Sigma$ is finite, if and only if
$Lt_{q \to \infty} \frac{a_1(q-1)f(q) - a_2}{q-2} < a_1$

**More exact condition (final)**
If $\Sigma = a_1 + a_2 + a_3 + \dots$
such that $\frac{a_q}{a_{q-1}} = f(q)$
Then $\Sigma$ is finite, if and only if
$Lt_{q \to \infty} f(q) < 1$

**Proof:** Let $\Sigma = a_1 + a_2 + a_3 + \dots = a_1 (1 + \frac{a_2}{a_1} + \frac{a_3}{a_1} + \dots)$
and Now,
$1 + \frac{a_2}{a_1} + \frac{a_2(a_2+k)}{2a_1^2} + \frac{a_2(a_2+k)(a_2+2k)}{6a_1^3} + \dots$
$= 1 + \frac{a_2}{k} (\frac{k}{a_1}) + \frac{a_2}{k} (\frac{a_2}{k}+1) (\frac{k}{a_1})^2 + \frac{a_2}{k} (\frac{a_2}{k}+1) (\frac{a_2}{k}+2) (\frac{k}{a_1})^3 \dots$
$= (1 - \frac{k}{a_1})^{-\frac{a_2}{k}} = (\frac{a_1}{a_1-k})^{\frac{a_2}{k}}$, when $k < a_1$
$\Sigma \therefore$ If $\Sigma$ is infinite $\le (\frac{a_1}{a_1-k})^{\frac{a_2}{k}}$, it is finite.
In other words, If $\sum a_1 \le Lt_{k \to a_1} (\frac{a_1}{a_1-k})^{\frac{a_2}{k}}$, it is finite.

Now, in the expansion,
$1 + \frac{a_2}{a_1} + \frac{a_2(a_2+k)}{2a_1^2} + \dots$
$= \frac{1}{a_1} (a_1 + a_2 + \frac{a_2(a_2+k)}{2a_1} + \frac{a_2(a_2+k)(a_2+2k)}{6a_1^2} + \dots)$
$\therefore$ if $\Sigma \le a_1 + a_2 + \frac{a_2(a_2+k)}{2a_1} + \dots$
$\Rightarrow \frac{a_3}{a_2} \le \frac{a_2+k}{2a_1}$, $\frac{a_4}{a_3} \le \frac{a_2+2k}{3a_1}$, and soon.
$\therefore \frac{a_2 + k(q-1)}{a_1 (q)} > \frac{a_{q+1}}{a_q}$, when $q \to \infty$ ...(i)
$k > Lt_{q \to \infty} \frac{a_1 q (\frac{a_{q+1}}{a_q}) - a_2}{q-1}$
But $k < a_1$. $\therefore$ if $Lt_{q \to \infty} \frac{a_1 q (\frac{a_{q+1}}{a_q}) - a_2}{q-1} < a_1$
on further simplifications, we get $Lt_{q \to \infty} \frac{a_{q+1}}{a_q} < 1$.

If $Lt_{q \to \infty} \frac{a_{q+1}}{a_q} > 1$, it is non-convergent or divergent.
But, when $Lt_{q \to \infty} \frac{a_{q+1}}{a_q} = 1$, it follows to (i).
$Lt_{q \to \infty} \frac{a_2 + k(q-1)}{a_1 q} = \frac{k}{a_1} = 1 \Rightarrow k=a_1$.
$\Rightarrow Lt_{q \to \infty} \frac{u}{1/q} \Rightarrow \frac{a_2 + kq - k}{a_1 q} - \frac{a_2+k(\frac{1}{q}-1)}{a_1(\frac{1}{q})} = a_1$
$\Rightarrow k=a_1$, which is absurd.
$\therefore$ the test fails.

**A very important theorem :-**
$\Rightarrow$ If $4k+1 = T^2 = m^2+n^2$,
then for every integer p, where $|p| \le 2k$,
there's a distinct integer q, where $|q| \le 2k$.
such that $4k+1 = F(p^2+q^2)$

Proof :- According to the property of totalkos (?),
we know $\frac{2^T - 2}{2T^2}$ is also a... $T^2 \dots$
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

**Alternative Proof of q to be distinct:**
1) Let us assume, if possible for $p_1 \neq p_2$,
$4k+1 = F(p_1^2+q^2)$
$= F(p_2^2+q^2)$, and $p_2 > p_1$
$\therefore$ According to the formula,
$p_1 l - t_1(4k+1) = p_2 l - t_2(4k+1)$
where $t_1$ corresponds to $p_1$ and $t_2$ corr. to $p_2$.
$\Rightarrow l(p_2-p_1) = (4k+1)(t_2-t_1)$
$\Rightarrow \frac{p_2-p_1}{t_2-t_1} = \frac{4k+1}{l}$
Now, let's write $p_2-p_1 = \Delta p$ and $t_2-t_1 = \Delta t$.
$\therefore \Delta t = \Delta p \frac{l}{4k+1} < \frac{4k p}{4k+1}$, since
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
$\Rightarrow p_1+p_2 > 4k+1$.
As such atleast one of them must be
greater than 2k, which is contrary to the
condition. Hence, q is unique.

If $P = F(a^2+b^2+c^2)$ and $P = F(\frac{a^6-b^6}{a^2-b^2})$
$\Rightarrow P = P(a^2b^2+a^2c^2+b^2c^2)$
$P(p_1 p_2 \frac{a^6-b^6}{a^2-b^2}) \Rightarrow P = F(a^4+b^4+a^2b^2)$
Similarly $P = F(\frac{a^6-c^6}{a^2-c^2}) = (a^4+c^4+a^2c^2)$
$= F(\frac{b^6-c^6}{b^2-c^2}) = (b^4+c^4+b^2c^2)$
$= F(2(a^4+b^4+c^4) + a^2b^2+b^2c^2+a^2c^2)$ ... (i)
Now, $P = F(a^2+b^2+c^2)$
$= F(a^2b^2+b^4+b^2c^2)$
$= F(a^2c^2+b^2c^2+c^4)$
$2F(a^4+a^2b^2+a^2c^2)$
$= F(a^4+b^4+c^4 + 2(a^2b^2+b^2c^2+a^2c^2))$ ... (ii)
Multiplying (ii) by 2 and retracting (i)
from that we get
$P = F(3(a^2b^2+b^2c^2+a^2c^2))$
$= F(a^2b^2+b^2c^2+a^2c^2)$, if $P>3$

* If $4k+1 = m^2+n^2$, $(m \to n \in P)$, then
$4k+1 = F(1+l^2)$,
where $l = \frac{mt + n(tn-1)}{n}$
where $t = n^{Cm-1} Rm$

Proof: Let $x(4k+1) = 1+l^2$
$\Rightarrow x(m^2+n^2) = n^2 + (ml)^2$
$\Rightarrow 4k+1 = F(\frac{(m^2+(ml)^2) + n^2-n^2}{(ml+n)(ml-n)})$
Let $ml+n = t(4k+1)$
$= t(m^2+n^2)$
$\Rightarrow l = \frac{t(m^2+n^2)-n}{m} = tm + \frac{n(tn-1)}{m}$
$\therefore t = n^{Cm-1} Rm$. Q.E.D.
or $t = n^{N_m-1} Rm$.
Again, if $N_m$ is even, $ml-n = t(4k+1)$
$\Rightarrow l = tm + \frac{n(tn+1)}{m}$
$\Rightarrow t = n^{(N_m/2)-1} Rm$
Note:- If $4k+1 = F(1+l^2)$ then
$(4k+1) = F(1+(4k+1-l)^2)$

Let $\frac{Pt-u}{m}$, where $P = m^2+u^2$, $t = m^{C_{m-1}} R_m$
   $Pr = 1+l^2$
   $= 1 + (\frac{Pt-u}{m})^2 = 1 + \frac{P^2 t^2 + u^2 - 2Ptu}{m^2}$
   $= \frac{m^2 + u^2 + P^2 t^2 - 2Ptu}{m^2} = \frac{P(1+Pt^2-2tu)}{m^2}$
   $\Rightarrow r = \frac{Pt^2+1-2tu}{m^2} = \frac{t^2(m^2+u^2)-2tu+1}{m^2}$
   $= t^2 + (\frac{tu-1}{m})^2$

If $\frac{Pt-u}{m} > \frac{P-1}{2}$, $l = P - \frac{Pt-u}{m} = \frac{P(m-t)-u}{m}$
   $\therefore r = \frac{1+l^2}{P} = \frac{(m-t)^2 + (\frac{u(m-t)-1}{m})^2}{m}$

I being known, and a, where $|a| \le \frac{P-1}{2}$
$|b| \le \frac{P-1}{2}$ can be easily found out
   where $P = F(a^2+b^2)$, in this way :-
   Let $P = F(1+l^2) \Rightarrow P = F(a^2+a^2l^2) = F(al)^2-b^2)$
   $\Rightarrow P = F(a(l+b)(al-b)$
   $\therefore$ Let $al+b = Pk \Rightarrow b = Pk-al$
   Now $0 \le b \le \frac{P-1}{2} \Rightarrow 0 \le Pk-al \le \frac{P-1}{2}$
   $\Rightarrow \frac{al}{P} \le k \le \frac{al}{P} + \frac{P-1}{2P}$
   Now, $\frac{P-1}{2P} < 1 \therefore k = [\frac{al}{P}] + 1$
   $\therefore b = Pk-al$, where $k = [\frac{al}{P}] + 1$ and $P = F(1+l^2)$
In other words,
   $b = {}^a_P R_P \text{ or } P - {}^a_P R_P$, whichever is lesser

Fermat's Last Theorem:
It says that there can't be three
such natural nos. a, b and c such that
m being another natural no. > 2
   $a^m + b^m = c^m$ or $a^m - b^m = c^m$
My proceedings towards proof :-
Let $a^m - b^m = c^m$ is possible, where m
equals is a prime no. (all other nos. are derived from prime nos.)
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
Then, either for the above proposition to be
true, m must be a factor of $(a-b)$, since

if $b^{m-1}$ is not coprime $(a-b) \Rightarrow a \to b \neq P_r$ which
contradicts an assumption that a, b and c are
relatively prime.
   So rather either $m = F(a-b)$ or
   $(a-b) \to \frac{a^m-b^m}{a-b} = P_r$
Now, since
   the remainder contains only one m, i.e. $m^1$
   and (m is a prime no. $\Rightarrow m \dots m_0 = F(c^m)$)
   $m^{m-1} = F(a-b)$
$\Rightarrow m^m = F(m(a-b))$
Now since all other factors of $(a-b)$ are
rel. coprime to every factor of $(\frac{a^m-b^m}{m(a-b)})$, we
can assume $m(a-b) = p^m$ and $\frac{a^m-b^m}{m(a-b)} = q^m$
   Such that $pq = c$ and $p \to q = P_r$
Now, $m(a-b) = p^m \Rightarrow a-b = \frac{p^m}{m}$
$\therefore a^m - b^m = c^m$
$\Rightarrow a^m - b^m - (a-b) \cdot c^m - \frac{p^m}{m}$
$\Rightarrow a(a^{m-1}) - b(b^{m-1}) = m c^m - \frac{p^m}{m}$
Now, since m is prime, the L.H.S is
divisible by m. $(m = F(a^{m-1}-1) = F(b^{m-1}-1))$

$\therefore m = F(m c^m - \frac{p^m}{m})$
$\Rightarrow m^2 = F(m^2 c^m - p^m)$
$\Rightarrow m^2 = F(m p^m (m q^m - 1))$ ($\because p^m q^m = c^m$)

Now, we know if $m = F(a+b) \Rightarrow m = F(c)$.
   Then $m = F(a+b-c)$
   Now we can easily prove that if the
   other combinations $a^m - c^m = b^m$ and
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
To prove $GM \ge HM$ i.e. $(\Pi a_m)^{1/n} \ge \frac{n}{\sum (1/a_m)}$

Proof: Let $P(r)$ be true.
   $\therefore (\Pi a_m)^{1/r} \ge \frac{r}{\sum (1/a_m)}$
   let $L.H.S = k_1, R.H.S = k_2$
   $\Rightarrow k_1 \ge k_2$
   let T.P $P(r+1)$ is true. $\therefore (k_1^r a)^{\frac{1}{r+1}} \ge \frac{r+1}{\frac{r}{k_2} + \frac{1}{a}}$
   where $a = a_{r+1}$
   let $C = \frac{r}{k_2} + \frac{1}{a}$ and $y = k_1^r a$ and let c is constant
   as y varies. $\therefore a = \frac{1}{c - \frac{r}{k_2}} \Rightarrow \frac{da}{dk_2} = \frac{-r a^2}{k_2^2}$
   $\frac{dy}{dk_2} = r (k_1^{r-1} a - k_1^r a^2) = 0$ for y to be extreme
   or $k_2 = a$
   $\frac{d^2y}{dk_2} > 0$ (can be obtained $\therefore y$ is minimum at $a = k_2$
   $\therefore C = \frac{r+1}{k_2}$ or $k_2 = \frac{r+1}{C} = \frac{r+1}{\frac{r}{k_2} + \frac{1}{a}}$
Also $y = k_2^{r+1} \therefore y^{\frac{1}{r+1}} = k_2 \ge \frac{r+1}{\frac{r}{k_2} + \frac{1}{a}}$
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
the shortest distance with shortest time.
Let AFES and FEGR be the
two mediums, AF a $FR=b$,
are constants. $EF=c$
incident ray i, refracted ray
r.
$\therefore$ time taken (t) = $\frac{AO}{v_1} + \frac{OE}{v_2}$
   $= \frac{a}{v_1 \cos i} + \frac{b}{v_2 \cos r}$
Now, $OF = a \tan i, OE = b \tan r$
   $\therefore OF+OE = EF = c = a \tan i + b \tan r$
   $\Rightarrow r = \tan^{-1} (\frac{c - a \tan i}{b})$
Now for t to be shortest, $\frac{dt}{di} = 0$
   $\therefore \frac{d}{di} (\frac{a}{v_1 \cos i}) + \frac{d}{di} (\frac{b}{v_2 \cos r}) = 0$
   $\Rightarrow \frac{a}{v_1} (\sec i \tan i) + \frac{b}{v_2} \frac{d (\sec r)}{di} = 0$
   [Diagram of refraction]

Taking R.H.S.
   $- \frac{b}{v_2} \frac{d}{di} (\sec r)$
   $= - \frac{b}{v_2} [ \frac{d}{dr} (\sec r) \cdot \frac{d(r)}{d(c-a \tan i)} \cdot \frac{d(c-a \tan i)}{di} ]$
   (Chain rule)
   $= - \frac{b}{v_2} [ \sec r \tan r \cdot \frac{1}{1 + (\frac{c-a \tan i}{b})^2} \cdot \frac{-a}{b} (\sec^2 i) ]$
   $= - \frac{b}{v_2} [ \sec r \frac{(c-a \tan i)}{b} \cdot \frac{b^2}{b^2 + (c-a \tan i)^2} \cdot \frac{-a}{b} \sec^2 i ]$
   $= \frac{ab (\sec r)(c-a \tan i) \sec^2 i}{v_2 (b^2 + (c-a \tan i)^2)}$
   $\therefore L.H.S = R.H.S$
   $\Rightarrow \frac{a}{v_1} (\sec i \tan i) = \frac{ab \sec r \sec^2 i (c-a \tan i)}{v_2 (b^2 + (c-a \tan i)^2)}$
   $\Rightarrow \frac{v_1}{v_2} = \frac{\sin i (b^2 + (c-a \tan i)^2)}{b \sec r (c-a \tan i)}$
   $\Rightarrow \frac{v_1}{v_2} = \frac{\sin i}{b \sec r} \frac{b^2 + (c-a \tan i)^2}{(c-a \tan i)}$
   But, $b^2 + (c-a \tan i)^2 = BE^2 + OE^2 = BO^2$
   $\Rightarrow \sec r = \frac{BO}{BE} = \frac{BO}{b}$
   $\Rightarrow c - a \tan i = OE$
   $\therefore \frac{v_1}{v_2} = \frac{\sin i \cdot BO^2}{b \cdot \frac{BO}{b} \cdot OE} = \frac{\sin i \cdot BO}{OE}$
   $\Rightarrow \frac{v_1}{v_2} = \frac{\sin i}{\sin r}$ ($\because \frac{BO}{OE} = \frac{1}{\sin r}$)
   Hence, proved.

Similarly, if we start from $\mu = \frac{\sin i}{\sin r} = \frac{v_1}{v_2}$, we
would end up proving that light rays
covers the shortest distance while changing the
medium.

**Fibonacci Series (Contd)**
Leading Prime Factor theorem (once again)
We know if $P = F(F_a)$ and $P \neq F(F_b)$ where
$b < F(a)$, then P is called LPF of
$F_a$. But this also means that the lowest multiple
of P which is a general fibonacci no. is $F_a$. And
therefore $P = F(F_R)$, where $a = F(R)$.
Now the theorem states that if P is the LPF
of $F_a$, then $a = F(P^2-1) = F(P+1)$ or $F(P-1)$.
But in that case, $P = F(F_{P-1})$ or $F(F_{P+1})$
$= F(F_{P \pm 1})$
This is the modified version of LPF theorem.
Now, we also know if P is prime, $P = F(F_{P \pm 1})$ or
$= F(F_{P-1})$
Then if $P = F(F_{P-1})$, then $P = F(F_{P-1} + F_{P+1})$
$= F(F_{P \pm 1} \pm 1)$
and if $P = F(F_{P+1})$, then $P = F(F_{P+1} - F_{P-1})$
$= F(F_{P-1} \mp 1)$
Now, we can prove $P = F(F_{P-1} + F_{P+1})$
Proof:
$F_{P-1} + F_{P+1} - 1$
$= 1 + P-3 C_1 + P-4 C_2 + \dots + P-1 C_{P-3} + \dots$
$1 + P-1 C_1 + P-2 C_2 + \dots + \dots + P+1 C_{P-1}$
$= (1 + P-1 C_1) + (P-3 C_1 + P-2 C_2) + \dots + (P-r-2 C_r + P-r-1 C_{r+1})$
$+ \dots + (P-1 C_{P-3} + P+1 C_{P-1})$
$R.H.S.$
   $P-r-2 + (r+1) = P-1$? No.
   $P-r-2 - r + 1 = P-2r-1$
   (Text is messy here with algebra on combinations)
   
   Note: If P is composite, out of 2 to P-1 atleast
   one (r+1) will be a factor of P. Then $P \nmid \binom{P-r-2}{r}$.
   may not be divisible by P. In that case,
   $P \nmid F(F_{P-1} + F_{P+1})$
   Hence the above proposition or theorem is
   true only when P is prime. If P is composite,
   $P \neq F(F_{P-1} + F_{P+1} - 1)$. But L.H.S is a SF of R.H.S.
   If $r+1 = F(P)$, then $P-r-2 C_r$ isn't div by (r+1)
   (can be proved but not needed to show here.)

Now $F_{PS} = H ({}^{P-3}C_1 + {}^{P-4}C_2 + \dots + {}^{P-1}C_{P-3})$
$= 1 + \frac{P-3}{1} + \frac{(P-4)(P-5)}{2} + \dots + \frac{(P-1)!}{(P-3)!2!}$
$P = F(F_{P-1})$ then removing the P from
the expression we get
$P \times F(1 - 3C_1 + 5C_2 - \dots (-1)^{\frac{P-3}{2}} P-2 C_{\frac{P-3}{2}})$
Similarly, If $P = F(F_{P+1})$
2) $P = F(1 + P-1 C_1 + \dots + P+1 C_{\frac{P-1}{2}})$
$= F(1 - C_1 + 3C_2 - 5C_3 \dots + (-1)^{\frac{P-1}{2}} P-2 C_{\frac{P-1}{2}})$
But $c_1 - 1, 3c_2 = 3c_1, 5c_3 = 5c_2$ and so on
$P = F(1 - (1 - 3c_1 + 5c_2 \dots - (-1)^{\frac{P-3}{2}} c_{\frac{P-3}{2}}))$
Now, if we denote $k = 1 - 3C_1 + \dots + (-1)^{\frac{P-3}{2}} C_{\frac{P-3}{2}}$
then if $P = F(F_{P-1}) \Rightarrow P = F(K)$
and if $P = F(F_{P+1}) \Rightarrow P = F(K-1)$
Now, $5C_2 - 3C_1 = 3C_2 - 3C_1 - 4C_1 = 7C_3 - 7C_4$
$4C_1 - 4C_2 - 4C_2 - 4C_2$
We can prove that $4r H C_{2r} - 4r H C_{2r}$
$\frac{6r+1}{6r} ({}^{4r}C_{2r-1})$
$\therefore K = 1 + \frac{7}{4} C_1 + \frac{13}{8} C_3 + \dots + \frac{3P-1}{2(P-1)} C_{\frac{P-3}{2}}$
$\therefore K = 11 - \frac{P-1}{2} C_{\frac{P-3}{2}} + \frac{7}{4} C_1 + \frac{13}{8} C_3 + \dots + \frac{3P-1}{2(P-3)} C_{\frac{P-5}{2}}$

It is dear, that if $\frac{P-1}{2}$ is even, i.e. $4 = F(P-1)$
then
$P = F(F_{P-1})$ or $F(F_{P+1})$ depending upon
whether $P = F(F_{P+1})^2$ or $P = F(F_{PH})^2$
Sum of Series in Fibonacci
Let $S = F_1 + F_2 + F_3 + \dots + F_{n-1} + F_n$
1) Let n be odd
   Now, $F_1 = 1$
   $F_2 = 1$
   $F_3 = 1 + {}^1C_1$
   $F_4 = 1 + {}^2C_1 + {}^1C_1$
   $F_5 = 1 + {}^3C_1 + {}^2C_2$
   ...
   $F_{n-1} = 1 + {}^{n-3}C_1 + {}^{n-4}C_2 + \dots + {}^{\frac{n-1}{2}}C_{\frac{n-3}{2}}$
   $F_n = 1 + {}^{n-2}C_1 + {}^{n-3}C_2 + \dots + 1$
   Adding,
   $S = [1 + (1+1) + \dots (1+ {}^{n-2}C_1 + {}^{n-2}C_2) + \dots]$
   $[1 + \frac{n-1}{2} C_1 + \dots + \frac{n-1}{2} C_{\frac{n-1}{2}}]$
   $+ [1 + (1+{}^{n-2}C_1) + (1+{}^{n-3}C_1+{}^{n-3}C_2)]$
   $+ \dots (1 + \frac{n+1}{2} C_1 + \dots + \frac{n+1}{2} C_{\frac{n-1}{2}})$
   ...
   $= F_{n+2} - 1$
   Now, $F_{n+1} + \dots + F_n$
   $= F_1 + \dots + F_{n-1} + F_n - (F_1 \dots F_{m-1})$
   $= F_{n+2} - 1 - (F_{m+1} - 1)$
   $= F_{n+2} - F_{m+1}$

General $S = F_m + F_{m+r} + \dots + F_n$
For common difference, we have to find
$S_1, S_2, \dots S_r$ separately where,
$S_1 = F_1 + F_{1+r} + \dots + F_{1+r(k-1)}$
$S_2 = F_2 + F_{2+r} + \dots + F_{2+r(k-1)}$
$S_{r-1} = F_{r-1} + F_{2r-1} + \dots + F_{rk-1}$
$S_r = F_r + F_{2r} + \dots + F_{rk}$
$\therefore S_1 + S_2 + \dots + S_r = F_{rk+2} - 1$ (from (1))
$S_{k-1} + S_r = F_{1+r} + \dots + F_{1+r(k-1)} + F_{1+rk}$
$= S_1 - 1 + F_{1+rk}$ (2)
$S_{r-2} + S_{r-1} = S_{r-1} \dots (3)$
$S_{r-3} + S_{r-2} = S_{r-1} \dots (4)$
$S_2 + S_3 = S_4 \dots (r-1)$
$S_1 + S_2 = S_3 \dots (r)$
From (m), $S_2 = S_3 - S_1 \dots (r+1)$
$r \cdot (m-1) \Rightarrow 2 S_3 - S_1 = S_4 \Rightarrow S_3 = \frac{S_4+S_1}{2} \dots (m+2)$
$r \cdot (m-2) \Rightarrow S_4+S_1 + S_4 = 2 S_5 \Rightarrow S_4 = \frac{2S_5 - S_1}{3}$

Adding $S_1, S_2 \dots S_r$ we get from (1)
$F_{rk+2}-1 = S_1 (F_{r+1}-1+(-1)^{r+1}) + (F_1-F_2 \dots + (-1)^r F_r)$
$= F_{rk} + \frac{(F_{rk-1})(F_{rk+1}-1)}{F_{rk}}$
   $+ \frac{F_{rk-1} - 1 (F_{rk+1}-1)}{F_{rk}} \dots (n)$
   $F_1 - F_2 + \dots + (-1)^r F_r$
   $= 1 + (-1)^{r+1} F_{r-1}$ (can be obtained by tenaciously)
   Simplifying (n), we ultimately get
   $S_1 = \frac{F_{rk}(F_{rk+2}-1) - (F_{rk-1}-1)(F_{rk+1}-1)}{F_{rk} + F_{rk-1} - (1+(-1)^{rk})}$
   which on further simplification, gives
   $S_1 = \frac{F_{rk} F_{rk} - (F_{rk}-1)(F_{rk+1}-1)}{F_{rk} + 2 F_{rk-1} - (1+(-1)^{rk})}$
   Putting $n = r(k-1)+1, rk = n+r-1$
   and $m = r k+1, rk = m-1$
   $S = \frac{F_r (F_{n+r} - F_{m-1}) - (F_{r-1}-1)(F_{n+r}-F_m)}{F_r + 2 F_{r-1} - (1+(-1)^r)}$
It can be proved, the above formula is true
not only for $S_1$ but also for $S_2, S_3 \dots$ etc.

**Partition function**
If a no. n can be written as a
sum of certain natural nos. in m different
ways, then m is called the partition
function of n. It is written as $m = P_n$.
for eg. $P_1 = 1, P_2 = 2 (1+1, 2), P_3 = 5$
and so on.
Now, it can be seen that by putting
1 before each natural partition expression
of n-1, we get a partition exp. of n, i.e.
if we add 1 to $5 = 1+3+2$, we get
$6 = 1+1+3+2$.
Now, lets divide all the partition expressions
of n into parts such that the expressions in
the first part contain only 1s, the second
contains only 1 and 2, third contains
1, 2 and 3 and so on. Obviously there will be
n parts 1st and last of which contains only 1
expression. Now lets denote the no. of
exp. in each part by ${}^n f_1, {}^n f_2, \dots {}^n f_n$
$\therefore P_n = {}^n f_1 + {}^n f_2 + \dots + {}^n f_n$
A very important theorem :-
(1) ${}^n f_m = {}^{n-m} f_m + {}^{n-m} f_{m-1} + \dots + {}^{n-m} f_1$
Proof :-

The expressions of this part will contain
only $m, m-1, m-2, \dots, 1$.
Therefore, there will be atleast 1 expression
in that part which contains only 1 'm'.
If we subtract m from that expression we'll
get an expression without m which belongs
to a part of (n-m). Similarly if we subtract
m from each exp. of that part, all the final
exp. will be a part of n-m. Since, all these
parts contain some of these
expressions do not contain m but
all other nos. less than m, we can say it is
equal to ${}^{n-m} f_1 + {}^{n-m} f_2 + \dots + {}^{n-m} f_m$.
Hence proved.
Corollary :- If ${}^n f_m = 1$, or $n=2m$
then ${}^n f_m = P_{n-m}$
Proof: We know ${}^n f_m^2 = {}^{n-m} f_1 + {}^{n-m} f_2 + \dots {}^{n-m} f_m$
Now if ${}^n f_{m-1} = 1$, or $n=2m$,
$n-m < m$ or ${}^{n-m} f_m = 0 \text{ imp}$
$\therefore {}^n f_m = {}^{n-m} f_1 + {}^{n-m} f_2 + \dots + {}^{n-m} f_{n-m}$
$= P_{n-m}$
Now, $P_n = {}^n f_1 + {}^n f_2 + \dots + {}^n f_n$
$= {}^n f_1 + ({}^{n-2} f_2 + {}^{n-2} f_1) + ({}^{n-3} f_3 + \dots {}^{n-3} f_1)$
...
$= P_{n-1} + {}^{n-2} f_2 + \dots + {}^{n-2} f_1$
$= P_{n-1} + P_{n-2} + ({}^{n-3} f_3 + \dots)$
$= P_{n-1} + P_{n-2} + \dots + P_{(n-1)/2} + \dots$
Calculating ${}^n f_m$.
We know ${}^n f_1 = 1$.
Now ${}^n f_2 = {}^{n-2} f_2 + 1$
$= {}^{n-4} f_2 + 2$ ($n-2 f_2 = n-4 f_2 + 1$)
$= {}^{n-2r} f_2 + r \dots$
Now ${}^n f_2 = \text{either } 0 \text{ or } 1$ but in both
cases ${}^{n-2r} f_2 = 0$.
$\therefore {}^n f_2 = {}^n Q_2$
Similarly, ${}^n f_3 = {}^{n-3} f_3 + {}^{n-3} f_2 + 1$
$= {}^{n-6} f_3 + {}^{n-6} f_2 + {}^{n-3} f_2 + 2$
...
$= {}^{n-3r} f_3 + {}^{n-3r} f_2 + \dots + {}^{n-3} f_2 + r$
But ${}^n R_3 f_3 = 0$.
$\therefore {}^n f_3 = {}^n Q_3 + {}^{n R_3} Q_2 + {}^{n R_3+3} Q_2 + \dots + {}^{n-3} Q_2$
On further simplification, we get
${}^n f_3 = {}^n Q_3 + \frac{{}^n R_3 + ({}^n R_3+3) + \dots + (n-3) - ({}^n R_3 Q_3 - {}^n R_3) Q_4}{2}$
...
In similar fashion, we can evaluate
${}^n f_4, {}^n f_5$ and so on. But it'll get
more complex each time.

**Logarithmic spirals (& Golden Ratio)**
**Golden Ratio (R) = $\frac{1+\sqrt{5}}{2}$**

In Fibonacci series, $\frac{F_n}{F_{n-1}}$ tends to this Ratio as discussed before.
**Golden Rectangle** $\to$ Rectangle with length and breath in the golden ratio is called golden rect.
A property of G. Rect - If a square is cut from a golden rect of a side equal to the breadth, then a new golden rect. is formed.
i.e. if $\frac{AB}{AD} = R$,
$\Rightarrow \frac{AD}{AB-AD} = R$
Proof $\Rightarrow \frac{AB}{AB-AD} = R \Rightarrow \frac{AB-AD}{AD} = \frac{1}{R}$
$\Rightarrow \frac{AB}{AD} - 1 = \frac{1}{R}$
$\Rightarrow \frac{AB}{AD} = 1 + \frac{1}{R}$
$\Rightarrow R = 1 + \frac{1}{R}$
Solving we get $R = \frac{1+\sqrt{5}}{2}$. Hence only if $R = \frac{1+\sqrt{5}}{2}$, this is proved.
Now if the diagonals of it is done continuously to infinity of times, it will converge to a point. If all the diagonals of the squares are joined by a curve, it will form a spiral called logarithmic spiral.

**Property of Logarithmic spiral -**
In the spiral - Let All lines joining the central point and a point in the spiral subtends equal angles with the tangents at that point.
$\angle OEA = \angle OPB = \angle OQC = \angle ORF$
But $\because AB || DC$, and $\angle AEO = \angle OQC$
$\therefore EQ$ is the transversal and hence a straight line.
Similarly $PD$ is a straight line.
Now $\angle EPQ = 90^\circ$ ($\because \angle EPQ = 180^\circ - (\angle EPB + \angle BPQ)$)
$= 180^\circ - (45^\circ + 45^\circ) = 90^\circ$)
In $\Delta s$ ENM and $\Delta POM$,
1. $\angle NEM = \angle POM$ ($\because \angle AEO = \angle POPB$ given
$\Rightarrow \angle AEN + \angle NEM = \angle BPO + \angle POM$
$\Rightarrow \angle NEM = \angle POM$, as $\angle AEN = \angle BPN = 90^\circ$)
2. $\angle EMN = \angle PMO$ (Vertically opp. $\angle s$)
$\therefore \Delta ENM \sim \Delta POM$
$\therefore \angle ENM = \angle POM = 90^\circ$
$\therefore \angle POQ = 180^\circ - \angle POM = 90^\circ$

[Diagram description: A rectangular spiral construction labeled with points A, B, C, D, E, F, P, Q, R, O, etc. Triangles and angles are marked.]

Now $\Delta EPQ \sim \Delta EOP \sim \Delta POQ$
$\therefore \frac{EO}{OP} = \frac{OP}{OQ} = \frac{EP}{PQ} = \frac{\sqrt{2} BP}{\sqrt{2} PC} = \frac{BP}{PC} = \frac{PN}{PC} = R$
$\therefore \frac{EO}{OP} \cdot \frac{OP}{PQ} = R \Rightarrow \frac{EO}{OP} \cdot \frac{OP}{PQ} = \frac{EO}{PQ} = R^2$
Similarly $\frac{EO}{ON} = \frac{EO}{OQ} \cdot \frac{OQ}{ON} = R^2 \cdot R^2 = R^4$

$\therefore$ On a logarithmic spiral, the line passing through the central point and joining any two point on the spiral, is divided by the central point in the ratio $R^{4n}$, where R is the golden ratio and $n$ is the turn difference.
and, If a perpendicular is drawn from the central point to the given line AB, then $\frac{AO}{OP} \cdot \frac{OF}{OB} = R$

Conversely if A and P are two points on the spiral, then $\frac{AO}{OP} = K = R^{4n}$
$\Rightarrow n = \frac{1}{4} \log_R K = \frac{1}{4 \log_e R} \log_e K$
But $\frac{1}{4 \log_e R}$ is a constant, say a.
$\therefore n = a \log_e K$.
$\Rightarrow n \propto \log_e K$

Since both R and l are constant, we take $\frac{1}{4 \log_e R} = m$.
$\therefore r = m e^{kt}$, where m is an arbitrary constant whose value can be anything.

**The actual formula is**
$t + 2\pi n = k \log r$, $n \in Z$
because a spiral has different r for same t when the no. of complete turns are different.
This can be also said that for a logarithmic spiral the polar coordinates $(r, t)$ are such that $\frac{dr}{dt}$ is a constant for same no. of complete turns.
$* \frac{dr}{r dt} = \frac{1}{k}$ (from $t = k \log r \Rightarrow \frac{dt}{dr} = \frac{k}{r} \Rightarrow \frac{dr}{dt} = \frac{r}{k}$)
Now $t = k \log r$
$\Rightarrow e^{t/k} = r$
$\Rightarrow r = e^{mt}$
If we take $k = \frac{1}{m}$,
Then $r = e^{kt}$ where $k = \cot \alpha$
If we don't take $C=R$, the formula is $r = l e^{kt}$ where l is arbitrary constant.
Angle that a line joining central point O and any other point on the spiral subtends to the tangent at that point -
We can easily see $\angle AEO$ is such angle
Now $\angle AEO = 90^\circ + \angle FEQ$
$= 90^\circ + \tan^{-1} \frac{FQ}{EF} \dots (i)$
$\frac{FQ}{EF} = \frac{FQ}{EA+FN} = R \Rightarrow \frac{1}{R} = \frac{EN}{FQ} + \frac{FN}{FQ} = \frac{EN}{FQ} + R$
$\therefore \frac{EN}{FQ} = \frac{EN}{MN} \cdot \frac{MN}{PN-PM} = R \cdot \frac{1}{R-1} = \frac{R}{R^2-1} = \frac{PM}{PN} - \frac{PM}{EN}$
$= 1 - \frac{1}{R}$
$\Rightarrow k = \frac{R}{R-1} \dots (ii)$
$\therefore \frac{1}{k} = R + \frac{1}{R-1} \Rightarrow k = \frac{R-1}{R^2} = \sqrt{5}-2$

$\therefore$ Angle subtended $= 90^\circ + \tan^{-1} (\sqrt{5}-2)$
$= 90^\circ + 13^\circ 17'$
$= 103^\circ 17'$

**(4) Proof:**
This proof is in three stages.
1) $1^{st}$ stage - To prove PD passes through R in EF and EQ passes through M in FN.
Let PD passes through X in EF. Then
let $EX = x$
In $\Delta s$ OFX and $\Delta OCP$
$\angle O = \angle O$ (common)
$\angle OFX = \angle OCP = 90^\circ$ (Given)
$\therefore \Delta OFX \sim \Delta OCP$
$\Rightarrow \frac{OC}{OF} = \frac{PC}{FX} = R$
$\Rightarrow \frac{PC}{x} = R$
But $\frac{PC}{FR} = R \Rightarrow x = FR$. Hence PD passes through R.
Similarly we can prove that EQ passes through M.
It implies that the diagonal line EQ and PD cuts the corners of all the subsequent smaller squares.

2) $2^{nd}$ Stage - To prove that EQ and PD intersects at the central point of the spiral.
This implies that both EQ and PD passes through the central point O, or EQ and PD are straight lines.
Proof Since, EQ and PD cuts the corners of all smaller rectangles, no other line can cut all these corners. Then if O does not lie on EQ and PD, it cannot lie within all the smaller golden rectangles, which is a contrary to the definition.
Hence EQ and PD are straight lines and EQ and PO intersects at O.

3) $3^{rd}$ Stage - To prove that $\angle OEA = \angle ODY = \angle OPB = \angle OQC$
In $\Delta s$ POC and $\Delta EFO$,
$\angle OCP = \angle EFO = 90^\circ$ (Given)
$\frac{OC}{EF} = \frac{PC}{FO} = R$ (Given)
$\therefore \Delta POC \sim \Delta EFO$ (SAS)
$\Rightarrow \angle FEO = \angle POC$
$\Rightarrow \angle AEF + \angle FEQ = \angle POC + \angle COY$
($\because \angle AEF = \angle COY = 90^\circ$)
$\Rightarrow \angle AEO = \angle POY$
$\Rightarrow \angle AEO = \angle ODY$ ($\because \overline{EO} \perp \overline{PQ}, \overline{OD} \perp \overline{PD}$)
(Alternate $\angle s$)
Now $\angle ODY = \angle BPO$
and $\angle OEA = \angle OQC$
Hence, proved.

**Infinite numbers**
Nos. like $x = k_1 + 10 k_2 + 10^2 k_3 + \dots$ to $\infty$
such that $x^2 = x$ are called infinite nos.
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
   Now since, $10^{2n} k = F(10^{2n} k^2 + 10^n k (2y_n - 1) + y_n (y_n - 1))$
   $= F(10^{n+1} K (2y_n - 1) + y_n (y_n - 1)$
   $k_1 = 6, 2y_n - 1$ has 1 in its unit place.
   Let $2y_n - 1 = 10q + 1$ and $y_n^2 - y_n = 10^n (10q_1 + a)$
   where a is the $(n+1)^{th}$ digit of $y_n^2$ from
   the right.
   $\therefore 10^n k F(10^n k (10q + 1) + 10^n (10q_1 + a))$
   $\Rightarrow 10^n k (10^n k q + 10^n k + 10^n q_1 + 10^n a)$
   $\Rightarrow 10^n F(10^n (k+a))$
   $\Rightarrow 10 = F(k+a)$
   $\because$ k and a are unit digit,
   $\therefore 10 = k+a$
   $\Rightarrow k = 10-a$
   $\therefore k_{n+1} = 10-a$, where $a = \frac{y_n^2 - y_n}{10^n} R_{10}$
   ... (i)

   When $k_1 = 5$,
   $10^n k_2 = F(10^n k (2y_n - 1) + 10^n (10q_1 + a))$
   Here $2y_n - 1$ has unit digit = 9.
   $\therefore 2y_n - 1 = 10q - 1$
   $\therefore 10^n k_2 = F(10^n k (10q - 1) + 10^n (10q_1 + a))$
   $= F(10^{n+1} k q - 10^n k + 10^{n+1} q_1 + 10^n a)$
   $\Rightarrow 10 = F(a-k) \Rightarrow a-k = 0 \Rightarrow a = k$
   ($\because$ a and k are unit digit)
   $\therefore k_{n+1} = a$, where $a = \frac{y_n^2 - y_n}{10^n} R_{10}$
   ... (2)

**Properties of $\Sigma$ operation**
let $a_r$ is a function of r
(also $b_r$ etc.) r is the indepen-
dent variable varying from c to n etc.
1) $\sum_{r=c}^n (a_r \pm b_r) \rightleftharpoons \sum_{r=c}^n a_r \pm \sum_{r=c}^n b_r$
2) $\sum_{r=c}^n b a_r \rightleftharpoons b \sum_{r=c}^n a_r$, where $b = I(r)$
3) $\sum_{r=c}^n a_r \pm \sum_{r=c}^m b_r \rightleftharpoons \sum_{r=c}^n (a_r \pm b_r) + \sum_{r=m+1}^n a_r$
                               (where $n > m$)
4) $\sum_{r=c}^n a_r \rightleftharpoons \sum_{r=c+d}^{n+d} a_{r-d}$

Proof : L.H.S = $a_c + a_{c+1} + \dots + a_n$
   For R.H.S, first term = $a_{c+d-d} = a_c$.
   2nd term = $a_{c+1}$
   last term = $a_{n+d-d} = a_n$.
   $\therefore R.H.S = a_c + a_{c+1} + \dots + a_n = L.H.S$.
   This is the rule of changing the first range.

5) $(\sum_{r=c}^m a_r) (\sum_{k=d}^n b_k) \rightleftharpoons \sum_{r=c}^m (a_r \sum_{k=d}^n b_k)$
   $\rightleftharpoons \sum_{k=d}^n (b_k \sum_{r=c}^m a_r)$
   where ($k = I(r)$ and $r = I(n)$ and $k = I(m)$)

Proof: Since $r = I(k, n)$, hence $\sum_{k=d}^n b_k$ can be
   supposed to be constant $= I(r)$
   $\therefore$ Acc. to prop. (2),
   $R.H.S = \sum_{r=c}^m (a_r \sum_{k=d}^n b_k) = (\sum_{k=d}^n b_k) (\sum_{r=c}^m a_r) = L.H.S$

6) Similarly, other one is also proved.
   $\frac{d}{dx} (\sum_{r=c}^n a_r) = \sum_{r=c}^n (\frac{d}{dx} (a_r))$
7) $\int \sum_{r=0}^n a_r = \sum_{r=0}^n \int a_r \cdot dx$

---

**An important theorem (improved)**
   If a no. (a) is changed continuously as follows, it
   will ultimately come to 1. Firstly, if a is even, it is
   halved until an odd no. comes. Then this odd no. is
   multiplied by 3 and added to 1. Then it is again
   halved until an odd no comes. After a certain time,
   1 will definitely come.
   i.e. if a is odd, $\frac{3a+1}{2^k}$ is also odd. then $3(\frac{3a+1}{2^k}) + 1$
   is also odd , after a certain time $3 \{ \frac{3(\frac{3a+1}{2^k})+1}{2^h} \} + 1 \dots = 1$
                                      $2^m$

   Multiplying by $2^m$, we get
   $3 \{ 3(\dots)+1 \} + 1 = 2^m$
          $2^{m_2}$
   $\Rightarrow 3 ( \frac{3(\dots)+1}{2^{m_2}} ) + 1 = \frac{2^m-1}{3}$
   $\Rightarrow 3 ( \frac{3(\dots)+1}{2^{m_d}} ) + 1 = \frac{2^{m_2}(2^{m_1}-1)-1}{3}$

   and so on.
   Since, $3 = F(2^m-1)$, if m is even.
   say $m = 2u$.
   $\therefore$ We get,
   $a = \frac{2^{m_k} ( 2^{m_{k-1}} ( \dots 2^{m_1} (\frac{2^{2u}-1}{3} \dots )) \dots ) - 1}{3}$

By simplifying, we get
   $a = \frac{2^{m_1+m_2+\dots+m_k} (2^{2u}-1) - (3 \cdot 2^{m_1} + 3^2 (2^{m_2+\dots+m_k}) \dots + 3^k)}{3^{k+1}}$
   (i)

   If we take $m_1+m_2+\dots+m_k = 2m$,
   $m_2+m_3+\dots+m_k = 2m_1$,
   ...
   $m_k = m_{k-1}$
   then,
   $a = \frac{2^m (2^{2u}-1) - (3 \cdot 2^{m_1} + 3^2 \cdot 2^{m_2} + \dots + 3^k)}{3^{k+1}}$
   where, $(n, k) \in W$, and
   $m > m_1 > m_2 > \dots m_k \ge 1$
   Since a is odd, replace it by $2a+1$.
   After further simplifications we get
   $a = \frac{3^m (2^{2u}-1) - (3 \cdot 2^{m_1} + \dots + 3^k + 3^{k+1})}{2 \cdot 3^{k+1}}$
   $\Rightarrow a = \frac{3^{m-1} (2^{2u}-1) - (3 \cdot 2^{m_1-1} + \dots + 3^{k-1} 2^{m_{k-1}-1} + 3^k 2)}{2 \cdot 3^{k+1}}$
   $(- \because \frac{3k + 3^{k+1}}{2} = \frac{3^k(3+1)}{2} = 2 \cdot 3^k)$

   If we take $m-1=2m, m_1-1=2m_1$, and so on,
   then we get, $a = 2^m (2^{2u}-1) - (3 \cdot 2^{m_1} + 3^2 2^{m_2} + \dots + 3^{k-1} 2^{m_{k-1}} + 2 \cdot 3^k)$
   where, $(n, k) \in W$ and $m > m_1 > \dots > m_{k-1} \ge 0$ (ii)

---

   Thus every no can be expressed as a where a is
   the above no. Either $m_{k-1} = 0$, a is odd otherwise
   a is even.
   Note: if $k=0$, then $a = \frac{2^{2u}-1}{3}$
   In eq$^n$ (i),
   When, $m=k$, then it can be easily seen that
   $m_1 = k-1, m_2 = k-2, \dots m_{k-1} = 1$
   $\therefore 2a+1 = \frac{2^k (2^{2u}-1) - (3 \cdot 2^{k-1} + 3^2 \cdot 2^{k-2} + \dots + 3^{k-1} \cdot 2 + 3^k)}{3^{k+1}}$
   $= \frac{2^k (2^{2u}-1) - 3 (2^{k-1} + 3 \cdot 2^{k-2} + \dots + 3^{k-2} \cdot 2 + 3^{k-1})}{3^{k+1}}$
   $= \frac{6^k (2^{2u}-1) - 3 (3^k - 2^k))}{3^{k+1}}$
   $= \frac{2^{2u+k} - 2^k - 3^{k+1} + 3 \cdot 2^k}{3^{k+1}}$
   $= \frac{2^{k+2u} + 2^{k+1} - 3^{k+1}}{3^{k+1}}$
   $\Rightarrow 2a+1 = \frac{2^{k+1} (2^{2u-1} + 1)}{3^{k+1}} - 1$
   $\Rightarrow a = \frac{2^k (2^{2u-1}+1)}{3^{k+1}}$
   Now, if $3^{k+1} = F(2^{2u-1}+1)$, it implies
   $2(2u-1) = F(C_{3^{k+1}}) = F(3^k \cdot 2)$
   $\Rightarrow 2u-1 = F(3^k)$
   So replacing $2u-1$ by $3^a$, we get
   $a = \frac{2^k (2^{3^a} + 1)}{3^{k+1}} \Rightarrow a = \frac{2^k (2^{3^a} + 1)}{3^{k+1}}$

Now we will prove that there is only one series
   of constants ($n, k, m, m_1, m_2, \dots, m_{k-1}$) for a
   certain odd no. (a). Here we resort to the
   constants as defined in eq$^n$ (iii).
   Going backwards, we get
   $a = \frac{2^{m_{k-1}}}{2} - (\dots (\frac{2^{m_2} (\frac{2^{m_1} (\frac{2^m}{3} - 1)}{3} - 1) \dots ) - 1}{3}$

   Since a is a whole no., it follows that
   $3 = F(2^{2k}-1)$
   $\Rightarrow 3 = F(2^{m_1} (\frac{2^{2u}-1}{3}) - 1)$
   
   ... (text crossed out) ...

   $\Rightarrow$ Still backwards, we get
   $3 \cdot (\frac{3 (\frac{3a+1}{2^{m_{k-1}}} + 1)}{2^{m_{k-2}}} + 1) \dots = 2^{2u}-1$

   Hence, from here we get $2^{m_{k-2}} = F(\frac{3a+1}{2^{m_{k-1}}} + 1)$

---

   Which is possible only when $\frac{3a+1}{2^{m_{k-1}}}$ is odd. i.e.
   $2^{m_{k-1}}$ is the largest even factor of $3a+1$. i.e. constant.
   Similarly, $2^{m_{k-2}}$ is the largest even factor of
   $3 (\frac{3a+1}{2^{m_{k-1}}}) + 1$
   i.e. a constant for certain 'a'
   and so on.
   In this way, ($n, k, m, m_1, m_2, \dots, m_{k-1}$) are
   constants for a certain odd no. 'a', even when
   they are defined as in eq$^n$ (iii).

**Fibonacci series (Contd.)**
   $\sum F_k = F_{m+n+r} + \dots + F_n$
   $m = m+r$
   $= F_r (F_{n+r-1} - F_{m-1}) - (F_{r-1}-1) (F_{n+r} - F_m)$
   $F_r + 2 F_{r-1} - (1 + (-1)^r)$

**Note:**
   For any specific r, we can find
   $S_1, S_2, S_3$ etc by simply putting m=1, 2, 3
   etc.
   in the above formula
   Removing the brackets in the formula, we get
   numerator
   $N_r = F_r F_{n+r-1} - F_r F_{m-1} - F_{r-1} F_{n+r} + F_{n+r}$
   $+ F_{r-1} F_m - F_m$
   $= (F_r F_{n+r-1} - F_{r-1} F_{n+r}) + F_{n+r} - (F_r F_{m-1} - F_{r-1} F_m) - F_m$
   $+ F_{n+r} - F_m$
   Now, we can prove $F_r F_{n+r-1} - F_{r-1} F_{n+r} = (-1)^{r+1} F_n$

Proof : $L.H.S = F_r F_{n+r-1} - F_{r-1} F_{n+r}$
   $= F_r F_{n+r-1} - F_{r-1} (F_{n+r-1} + F_{n+r-2})$
   $= -F_{r-1} F_{n+r-2} + F_{n+r-1} (F_r - F_{r-1})$
   $= -F_{r-1} F_{n+r-2} + F_{r-2} (F_{n+r-2} + F_{n+r-3})$
   $= F_{r-2} F_{n+r-3} - F_{n+r-2} (F_{r-1} - F_{r-2})$
   In this way, we get

---

   $(-1) F_{r-r} F_{n+1} + (-1) F_{r-(r-1)} F_{n+r-r}$
   $= (-1)^{r-1} F_n$.
   Hence, proved.

   $\therefore \sum_{k=m}^{n} = \frac{(-1)^{r+1} (F_n - F_{m-r}) + (F_{n+r} - F_m)}{F_r + 2 F_{r-1} - (1 + (-1)^r)}$

   Putting $m=r$, we get
   $S_r = F_r + F_{2r} + \dots + F_{rk} = \frac{(-1)^{r+1} F_{rk} + F_{r(k+1)} - F_{2r}}{F_r + 2 F_{r-1} - (1 + (-1)^r)}$

   Finding sum of series $S = F_m - F_{m+r} + F_{m+2r} - \dots F_n$
   Case I when r is odd,
   We know, $F_1 = 1, F_0 = 0$.
   $F_4 = 2, F_2 = 1, F_{-2} = F_0 - F_1 = 0 - 1 = -1$
   $F_3 = F_1 - F_{-2} = 1 - (-1) = 2$ and so on.
   $\therefore F_{-r} = (-1)^{r-1} F_r$

   $\therefore$ If r is odd, $F_{-(m+r)}$ and $F_{-m}$
   will have opposite signs.
   Hence, if m is odd,
   $S = F_{-m} + F_{-m-r} + F_{-m-2r} + \dots F_{-n}$
   It is similar to the above formula. So in the
   formula if we put $n=-m$, $m=-n$, we get
   $S = \frac{(-1)^{r+1} (F_{-m} - F_{-n-r}) + (F_{-m+r} - F_{-n})}{F_r + 2 F_{r-1} - (1 + (-1)^r)}$

   (1) In all the above formulas, $r \neq 0$
   If $r=0$, $S = F_m + \dots + F_m = k F_m$
   k terms

Putting $F_{-k} = (-1)^{k-1} F_k$ in each place
   and simplifying, we finally get
   $S = \frac{(F_m - F_{m-2r}) + (-1)^{m-n} (F_{n+r} - F_n)}{F_r + 2 F_{r-1}}$

Case II : when r is even.
   In this case, above method cannot be
   applied.
   Let $r=2a$.
   $S = F_m - F_{m+2a} + F_{m+4a} - \dots + (-1)^k F_{m+2ka}$
Let n be odd.
   $S = F_m + F_{m+2r} + \dots + F_{m+r(k-1)}$
   $= (F_m + F_{m+3r} + \dots ) + (F_{m+r} + \dots + F_{m+rk})$ (Wait, grouping unclear)
   
   ... (text crossed out) ... let $k = F_{n+2} F_{n-1} - (1+(-1)^n)$

   $S = (-1)^{2r-1} \frac{(F_{m+r(n-1)} - F_{m-r}) + (F_{m+r(n+1)} - F_m)}{k}$
   
   $- (-1)^{2r+1} \frac{(F_{m+rn} - F_{m-r}) + (F_{m+r(n+2)} - F_{m+r})}{k}$

   ...
   $R_{m-r} - F_{m+r(n-1)} + F_{m+3r} - F_{m+r(n+1)}$

   $\Rightarrow \frac{F_{m-2r} - F_{m-r(u-1)} + F_{m+r(n+1)} - F_m + F_n - F_{m-r} + F_{m+r} - F_{n+r}}{k}$
   Putting $n = m+rn$, so that $^n R_{H.S} = \frac{n-m}{r}$
   $S = \frac{F_{m-2r} - F_{n-r} + F_{n+r} - F_m + F_n - F_{m-r} + F_{m+r} - F_{n+2r}}{k}$
   $= \frac{(F_{m-3r} + F_{m-r} + F_{m+r} - F_m) - (F_{n-r} - F_n - F_{n+r} + F_{n+2r})}{k}$
   
   When $\frac{n-m}{r}$ is even,
   $S = F_m + F_{m+2r} + \dots + F_n$
   $- (F_{m+r} + F_{m+3r} + \dots + F_{n-r})$
   $= (-1)^{2r-1} \frac{(F_n - F_{m-2r}) + (F_{n+2r} - F_m)}{k}$
   $- (-1)^{3r-1} \frac{(F_{n-r} - F_{m-r}) + (F_{n+r} - F_{m+r})}{k}$
   $= \frac{F_{m-2r} - F_n + F_{n+2r} - F_m + F_{n-r} - F_{m-r} + F_{n+r} - F_{m+r}}{k}$
   $= \frac{(F_{m-2r} - F_{m-r} - F_m + F_{m+r}) + (F_{n-r} - F_n - F_{n+r} + F_{n+2r})}{k}$
   ... (ii)

Combining (i) and (ii), we get
   $S = \frac{(F_{m-2r} - F_{m-r} - F_m + F_{m+r}) + (-1)^x (F_{n-r} - F_n - F_{n+r} + F_{n+2r})}{F_r + 2 F_{r-1} - (1+(-1)^r)}$

   This eq$^n$ is also satisfied whether r is even
   or odd ($r \neq 0$)
   If $r=0, S = F_m - F_m + F_m - \dots$ k terms
   If k is even, $S=0$,
   else, k is odd, $S=F_m$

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

In (i) if we put $r = m+1$, we get
   $F_m = (F_{m+1})^2 + (F_{m-1})^2$ if m is odd.

   and if $r = \frac{m}{2}$, we get
   $F_m = F_{\frac{m}{2}} (F_{\frac{m}{2}+1} + F_{\frac{m}{2}-1})$ if m is even.
   $= F_{\frac{m}{2}} (F_{\frac{m}{2}} + 2 F_{\frac{m}{2}-1})$
   $= (F_{\frac{m}{2}})^2 + 2 F_{\frac{m}{2}} F_{\frac{m}{2}-1} = (F_{\frac{m}{2}})^2 + (F_{\frac{m}{2}} + F_{\frac{m}{2}-1})^2 - (F_{\frac{m}{2}-1})^2 - (F_{\frac{m}{2}})^2$ (Algebra check needed)
   $= (F_{\frac{m}{2}} + F_{\frac{m}{2}-1})^2 - (F_{\frac{m}{2}-1})^2$
   $= (F_{\frac{m}{2}+1})^2 - (F_{\frac{m}{2}-1})^2$

Corr (1) $S = (F_1)^2 + (F_2)^2 + (F_3)^2 + \dots + (F_{2n})^2$ can be
   found out by applying (1).
   $\because F_1^2 + F_2^2 = F_3$, $F_3^2 + F_4^2 = F_7$ and so on.
   $\therefore S_2 = F_3 + F_7 + F_{11} + \dots + F_{4n-1}$
   $= \frac{F_{4n+2} + F_{4n-1}}{S_4(iii)}$ ? (Formula using sum of AP index F-series)

   By adding $(F_{2n+1})^2$, we get $S_3 = F_1^2 + \dots + (F_{2n+1})^2$
   $= \frac{F_{4n+2} + F_{4n-1} + (F_{2n+1})^2 \times 5}{5}$
   $= \dots$

(2) If we put $x=a, m-r+1=b$ in (i), we get
   $F_{a+b-1} = F_a F_b + F_{a-1} F_{b-1}$

**Proof:**
   If P is prime and $P \neq 5$
   Let $F_{P-1} R_P = 1 \text{ or } 0$
   $\dots F_P R_P = \pm 1$ ($\because P = F(F_{P \pm 1})$)

   Now, by eq$^n$ (i),
   1) $F_1 = F_r F_{2-r} + F_{r-1} F_{1-r}$
   $\Rightarrow 1 = -(-1)^r F_r F_{r-2} - (-1)^{r-1} (F_{r-1})^2$
   $\Rightarrow (-1)^{r-1} = F_r F_{r-2} - (F_{r-1})^2$
   $\Rightarrow (F_{r-1})^2 = F_r F_{r-2} + (-1)^r$

   Putting $r = P+1$, we get
   $F_P = F_{P+1} + 1 = (F_P+1)^2$ ? (Text messy)
   $\dots$
   $\Rightarrow R(1-R) + 1$
   $\Rightarrow R-R^2+1 \dots$
   $\Rightarrow 5R - 5R^2 = 0$
   $\Rightarrow R(1-R) = 0$
   or $P=5$
   $\therefore R=0, \text{ or } R=1$ when $P \neq 5$
   Hence, proved.

   $\dots$ Now, $F_{m+2P} R_P = \dots$
   $F_{2P} = (F_{P+1})^2 - (F_{P-1})^2$
   $R_P = R^2 - (1-R)^2$
   $= 2R-1$
   $= F_P R_P$

   If $F_P R_P = 1 = F_1 R_P$, then $F_{m+P} = F_{m+P-1} R_P \dots$
   $\dots$
   Now, $F_m + F_{m+P} = (-1)^m (F_{m+P} - F_{m-P}) + (F_{m+2P} - F_m)$
   $F_{P+1} + F_{P-1} - (1+(-1)^P)$
   $\Rightarrow F_{m+P} R_P = \frac{F_{m+2P} + F_{m+P} - F_m - F_{m-P} R_P}{F_{P+1} + F_{P-1}}$
   $= \frac{F_{m+2P} + F_{m+P} - F_m - F_{m-P}}{2} R_P$ ($\because F_{P+1} + F_{P-1} R_P = 1$)

   $\Rightarrow 2 F_{m+P} R_P = F_{m+2P} - F_{m-P} R_P$
   Let $m < P$, $\therefore$ if $m > P, F_m R_P = F_{m-2P} R_P \dots$
   where k is one of the above.
   $2 F_{m} R_P = F_{m+2P} + (-1)^{P-m} F_{P-m} R_P$
   $F_{m+2P} + (-1)^{m-1} F_{P-m} R_P$
   
   Now $F_{m+2P} R_P = F_{m+2P-2}(P \pm 1) R_P$ (Acc. as $P=F(F_{P \pm 1})$)
   $= F_{m+2} R_P$
   $2 F_m - F_{m+2} R_P = (-1)^{m-1} F_{P-m} R_P$
   which on simplification gives,
   $\pm F_{m \pm 1} R_P = (-1)^{m-1} F_{P-m} R_P$
   Putting $m = P-m$, we get
   P.T.O

$(-1)^m F_m R_P = \pm F_{P-m \pm 1} R_P$, according as
   $P = F(F_{P \pm 1})$
   When $P = F(F_{P+1})$ and $P \le m \le 2P$ then
   $F_m R_P = - F_{m-P} R_P$
   $\dots$
   $F_m R_P = -F_{m-P-1} R_P$
   $\dots$
   If $m = P+k, 0 < k < P$, then
   $F_{P+k} R_P = -F_{k-1} R_P$

**General condition for a to be a term of General Fibonacci series.**
   We know, if a and b are consecutive terms
   of the series, $a(a+b) - b^2 = \pm 1$
   $\Rightarrow a^2 + ab - b^2 \mp 1 = 0$
   $\Rightarrow a = \frac{-b + \sqrt{b^2 + 4b^2 \pm 4}}{2}$ (only + since a and b are positive)
   $\Rightarrow a = \frac{b + \sqrt{5b^2 \pm 4} - b}{2}$

   Since a and b $\in W$, $\sqrt{5b^2 \pm 4} \in W$.
   This is the required condition.
   Hence, if a is any no. such that $5a^2 \pm 4$ is a
   perfect square, a is a term of General fibonacci
   series.

   Now, we know If P is a prime no. then
   $P = F(F_{P \pm 1})$
   Now, if $P_1 = F(F_P)$, $P_1 \in Prime$ then
   $P = F(P_1 \pm 1)$ (here $\pm$ does not depend on $F_P R_P$)
   $P_1 = F_P$
   Now, $P_1 = F(F_{P_1})$
   $\because P = F(P_1 \pm 1) \Rightarrow P_2 = F(\frac{P_1 \pm 1}{2})$ ? (Text at bottom $P_1 \pm 1$ even)

$P_1 = F(F_{P \pm 1})$
   $4 = F(P_1 - 1)$
   If $P_1, P_2$ etc. are the prime factors of $F_P$,
   $4 = F(P_1-1) \dots$
   $4 = F(F_{P-1})$, if P is prime.
   We know R-series of 4 in Fibonacci nos is
   1, 1, 2, 3, 1, 0, 1, 1
   $F_R R_4 = F_{R+6} R_4$
   where $F_1, F_2$ and $F_5$ gives remainder 1 and where
   $F_{1+6k}$ and $F_{5+6k}$ are odd terms. $\therefore$ Any
   prime no. must be of the form $1+6k$ or $5+6k$.
   exception : 3

**Proposition:** If a be any no. prime or non-prime
   then there must be a no. k such that
   $a = F(F_k)$ and there will be another no. k, such
   that $F_m R_a = F_{m+nk_1} R_a$ and $k = F(k_1)$

Proof of the $2^{nd}$ half :-
   i.e. T.P if $a = F(F_k)$, there's another no. $k_1$
   such that $k = F(k_1)$ and $F_m R_a = F_{m+nk_1} R_a$

Proof - $a = F(F_k) \therefore F_k R_a = 0$
   Now, let $F_{k-1} = b_1 \therefore F_{k+1} = b_1$, $F_{k+2} R_a = b_1$
   and hence $F_{k+m} R_a = b_1 F_m R_a$
   $\Rightarrow F_{2k-1} R_a = b_1 F_{k-1} R_a = b_1^2 R_a$
   Let if $b_1^2 R_a = b_2$.

   If $b_2 = 1$, then $F_{2k+1} R_a = 1 \dots F_{2k+2} R_a = 1$
   $k_1 = 2k$ and $F_m R_a = F_{m+2kn} R_a$
   If $b_2 \neq 1$, $b_1 \neq b_2$ ($\because$ if $b_1 = b_2 \Rightarrow b_1^2 R_a = b_1 \Rightarrow b_1 = 1$)
   or $b_1=0$ as $b_1 \neq 1$)
   $\therefore$ The same process will continue till
   $b^n R_a = 1$
   $\therefore 1 \le b_1 < a$, and every time a different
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

   Case II : If $a = p_1 p_2 p_3 \dots p_n$, where $p_1, p_2, p_3$ etc. are
   different prime nos. with no repetitions.
   Here, $p_1 = F(F_{p_1 \pm 1})$, $p_2 = F(F_{p_2 \pm 1})$ etc.
   $\therefore a = F(F_{(p_1 \pm 1)(p_2 \pm 1)(p_3 \pm 1) \dots (p_n \pm 1)})$
   Hence, proved.



**Case III :- If $a = P^n$, $n$ is any whole no. $P \in Prime$**
Let $P = F(F_k)$, $k = P+1 \text{ or } P-1$.
and $n=2$, $a=P^2$
We can prove $P^2 = F(F_{P^k})$ as follows.
we have $F_{Pk} = F_k ( c^{P-1} - \dots (-1)^k c^{P-3} \dots C_1 + \dots )$
$\dots k$ is even, $-(-1)^k = -1$
$C = F_{k-1} + F_{k+1} = \frac{F_{k+1} + F_{k-1}}{1} = L_k$? (Text says $F_{P^k} = \dots C \dots$)
$\Rightarrow c R_P = \frac{F_{k-1} + F_{k+1}}{1} R_P$
if $k=P-1$, $c R_P = 1+1=2$,
$k=P+1$, $c R_P = -1-1=-2$.
$\therefore \frac{F_{Pk}}{F_k} R_P = (\pm 2)^{P-1} - {}^{P-2}C_1 (\pm 2)^{P-3} + \dots \dots ) R_P$
$= (2^{P-1} - {}^{P-2}C_1 \cdot 2^{P-3} + {}^{P-3}C_2 \cdot 2^{P-5} - \dots)$
$= (\dots)$
( - $\because P-1, P-3, \dots$ are even)

We can prove that term being any no.,
$(2^{m-1} - {}^{m-2}C_1 2^{m-3} \dots - \dots = m)$
$\frac{F_{Pk}}{F_k} R_P = P R_P = 0$
$\therefore P = F(\frac{F_{Pk}}{F_k}) \Rightarrow P^2 = F(F_{Pk})$ ($\because P \cdot F(F_k)$)
$\dots F_{k-1} R_P = \pm 1$, $F_{nk-1} R_P = (\pm 1)^n$ as proved earlier -
$\therefore F_{p^2k} = F_{P^2k} ( c^{P-1} - \dots c^{P-3} \dots \dots ) F_{Pk}$ ?
where $c R_P = \dots$
$= \pm 2$

The rest proof is similar.
$P_3 = F(F_{p^2k})$
Let us prove now that if $P^m = F(F_{P^{m-1}k})$
then $P^{m+1} = F(F_{P^mk})$
We have $\frac{F_{P^m k}}{F_{P^{m-1}k}} R_P = (c^{P-1} - {}^{P-2}C_1 c^{P-3} + \dots - \dots) R_P$
where $c = F_{P^{m-1}k-1} + F_{P^{m-1}k+1}$ ?
$* (\pm 1)^n : 2$
The rest proof being similar.
$P = F(\frac{F_{P^mk}}{F_{P^{m-1}k}})$
$\Rightarrow P^{m+1} = F(F_{P^mk})$
Hence, proved.

**Case IV : If $a = P_1^{e_1} \cdot P_2^{e_2} \dots P_n^{e_n}$**
The proof is similar to that of Case II.
Hence for all numbers, the proposition is proved.

**Note (1)** In Case III, if P=2, the proof is slightly different.
$\dots c R_2 = \pm 2 R_2 = 0$.
$\Rightarrow P 2^n = F(F_{2^{n-1}k})$, the rest proof being similar.

(2) In proving the first half we saw if $a = F(F_k)$
there is another no. say $k_1$ such that $k=F(k_1)$
and $F_{k_1+1} R_a = 1$.
i.e. if $F_{k-1} R_a = b$, $F_{k_1-1} R_a = b^{k_1}$ ?
$b^{k_1} R_a = 1$, $F_{k_1-1} R_a = 1$
We can however prove if $b^2 R_a = 1$.
$1 \le n \le 2$. i.e. either $b R_a = 1$ or $b R_a = -1$.
or $a = F(b^2-1)$
Proof: Let $a = p_1^{e_1} \cdot p_2^{e_2} \dots p_m^{e_m}$ ($p_1, p_2 \dots p_m$ prime)
Hence we can write, $a = P_1 c_1 = P_2 c_2 = \dots = P_m c_m$
$\dots$
If $a = F(F_k)$, $P_1 = F(F_{k_1})$, $P_2 = F(F_{k_2}) \dots$ etc.
then $k_1, k_2, \dots k_m = F(k)$
Now :- $P_1, P_2 \dots P_m$ are prime.
$F_{k_1-1} R_{P_1} = \pm 1$, $F_{k_2-1} R_{P_2} = \pm 1$ and so on.
Let $F_{k-1} R_a = b$
$\Rightarrow F_{k-1} = aq+b$
But We have, $(P_1, P_2 \dots P_m) = F(\frac{F_{k-1}^2-1}{F_{k-1} \pm 1})$ ?
$\Rightarrow (P_1, P_2 \dots P_m) = F(\frac{b^2-1}{\text{may be}})$
where + or - is different for each P.
But together, $(P_1 P_2 \dots P_m) = F(b^2-1)$
or $a = F(b^2-1)$
$\Rightarrow a = F(F_{2k-1} - 1)$ ($\because F_{2k-1} R_a = b^2$)
$\Rightarrow F_{2k-1} R_a = 1$
Hence, proved.
$\therefore F_m R_n = F_{m+2k} R_a$, where $a=F(F_k)$.

**Exception :-** If $P_1 = 5$, we get $F_{k-1} R_{P_1} = 3$ But
since other prime factors say $P_2$ ($P_2$ is even)
$F_{k-1} R_5 = 3 = \pm 1$ as $2^2 R_5 = \pm 1$
Rest proof is similar
But since $2 = F(F_3)$ and 3 is odd only
$F_{k-1} R_{10} \neq 1$. But for all other nos. the result is true.

$\star$ **Hence the modified statement of the proposition is that** for 'a' being any no. prime or non-prime, there exists another no. k such that $a = F(F_k)^*$ and $F_m R_a = F_{m+2nk} R_a^*$ where m and n are any whole no. or integer. (Exception - 5, 10)

**Corr.** If $a = p_1^{e_1} p_2^{e_2} \dots p_m^{e_m}$, $(p_1, p_2 \dots p_m)$ $\in$ Prime and different
then $k = p_1^{e_1-1} p_2^{e_2-1} \dots p_m^{e_m-1} \cdot \text{LCM} (k_1, k_2 \dots k_m)$
$= a \cdot \frac{\text{LCM}(k_1, k_2 \dots k_m)}{p_1 p_2 \dots p_m}$
where $p_r = F(F_{k_r})$
**Corr (2) :** $C_a = a (P_1-1)(P_2-1) \dots (P_m-1)$
$P_1 P_2 \dots P_m$
Hence if $k_1 = P_1-1, k_2 = P_2-1$ and so on, then
$k = F(C_a)$

* $\star$ If a is prime, $k = a \pm 1$. Even if
$a = F_{a+1}/n$, otherwise $F_m R_a \neq F_{m+2nk} R_a$

**Theorem:** We know that $P = F(F_{P \pm 1})$. We can show that only if $R_{10} = \pm 1$, $P = F(F_{P-1})$, otherwise $P=F(F_{P+1})$. The converse is also true. i.e. if $P R_{10} = \pm 1$, $P = F(F_{P-1})$.

$F_a F_{a+2k} - (F_{a+k})^2 = (-1)^{a+k} F_k$ ? (Text formula check)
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
Again $F_1^2 + \dots + F_{k-1}^2 = F_{k-1} F_k - F_k^2$
$= F_k (F_{k-1} - F_k)$
$= -F_k F_{k-2}$ ? No.
$= F_k F_{k-1}$
and it's also true for k-1.
Since for k=2, it is true, it is true for all integers. Hence proved.

**Alternative proof.**
Let $S = F_1^2 + \dots + F_k^2$
$\therefore 2S = F_1^2 + (F_1^2 + F_2^2) + (F_2^2 + F_3^2) + \dots + (F_{k-1}^2 + F_k^2) + F_k^2$
$= F_1 + F_3 + F_5 + \dots + F_{2k-1} + F_k^2$ ($F_{k-1}^2+F_k^2 = F_{2k-1}$)
$= F_1 + F_3 + F_2 + F_4 + \dots + F_{2k-1} + F_k^2$ ?
$= F_{2k} + F_k^2$
$= F_k (F_{k-1} + F_{k+1}) + F_k^2$
$= F_k (F_{k-1} + F_{k+1} + F_k)$
$= F_k (2 F_{k+1})$
$\therefore S = F_k F_{k+1}$.
Hence proved.

To prove that if a is any no. such that $5a^2 \pm 4$ (one) is a perfect square then a is a term of General fibonacci series.
**Proof:** We already saw the converse to be true.
i.e. If a is a fibonacci element, $5a^2 \pm 4$ is a perfect square. In that case, the next term of the series say b,
$5b^2 \mp 4$ (not $\pm$) is a perfect square.
of course that's because, $a(a+b) - b^2 = \pm 1$
$\therefore b = \frac{a + \sqrt{5a^2 \pm 4}}{2}$ ... (i)
and $a = \frac{-b + \sqrt{5b^2 \mp 4}}{2}$ ... (ii)
$\because$ a being a whole no., $5a^2 \pm 4$ is a perfect square, then a can be expressed as in (ii)

where b is (i) $\therefore$ let $5a^2 \pm 4 = k^2$
$\therefore b = \frac{a+k}{2}$
and $5b^2 \mp 4$ is a perfect square
again say $k_1^2 \therefore a = \frac{k_1-b}{2}$
Now let C be a no. such that
$\frac{b(b+c) - c^2 = \mp 1}{c = \frac{b + \sqrt{5b^2 \mp 4}}{2}}$
$= \frac{b+k_1}{2}$
Clearly, $a+b = \frac{k_1-b}{2} + b = \frac{k_1+b}{2} = c$
$\therefore a, b, c$ constitute a fibonacci series.
Hence we see if a no. b, $5b^2 \pm 4 = k_1^2, k_1 \in W$, then $a = \frac{k_1-b}{2}$, $5a^2 \mp 4 = k^2, k \in W$, and b, a, b-a etc. are terms of fibonacci series.
Since $1, 1, 2, \dots$ satisfy $5a^2 \pm 4 = k^2$, so a, b must be in that series only.
Hence proved.

**Generalisation of Fibonacci series**
We know in the fibonacci series, for $F_0=0, F_1=1$ and $F_m = F_{m-1} + F_{m-2}, m > 1$.
Now we define a new series such that $F_0=0, F_1=1$, and $F_m = a F_{m-1} + b F_{m-2}, m > 1$
Obviously, for a=1, the series becomes the General Fibonacci series. lets denote this series by 'a' F-series and its elements by $F^a_n$ where $F^a_n$ is the $n^{th}$ element.
Now, we see
$F^a_0 = 0, F^a_1 = 1 \Rightarrow F^a_2 = a, F^a_3 = a^2+1$ (mistake in text: formula $F_3 = a(a)+b(1) = a^2+b$).
We know, again, a is called the generator of the series.
Again, $F^a_1 = a \cdot F^a_0 + F^a_{-1}$
or $F^a_{-1} = 1$
Similar $F^a_{-2} = -a, F^a_{-3} = a^3+1 \dots$ (Text shows $a^2+1$)
We can easily say that
$F^a_{-n} = (-1)^{n-1} F^a_n$

Here $G_a = Lt_{k \to \infty} \frac{F_k}{F_{k-1}} = \frac{a + \sqrt{a^2+4}}{2}$ (Here it assumes $b=1$)
Proof: When $n \to \infty$, $\frac{F_n}{F_{n-1}} \to \frac{F_{n+1}}{F_n}$
Let $\frac{F_{n+1}}{F_n} = x$
$\therefore x = a + \frac{1}{x} \Rightarrow x^2 - ax - 1 = 0$
$\Rightarrow x = \frac{a + \sqrt{a^2+4}}{2}$
* When a doesn't change in a theorem, $F^a_n$ can be simply written as $F_n$.

$\Rightarrow a \frac{F_n}{F_{n-1}} + \frac{F_{n-2}}{F_{n-1}} = x$ (Typo in equation logic)
$\Rightarrow a + \frac{F_{n-2}}{F_{n-1}} = x$
when $n \to \infty$, $a + \frac{1}{x} = x$
or $x^2 - ax - 1 = 0$
or, $x = G = \frac{a + \sqrt{a^2+4}}{2}$
$\therefore G^2 = aG + 1$
We can prove that
$G^k = F_k G + F_{k-1}$, $k \in Z$
Proof: We know, $G^1 = F_1 G + F_0$ ($\because F_1=1, F_0=0$)
and $G^2 = aG + 1$
$= F_2 G + F_1$ ($\because F_2=a, F_1=1$)
$\therefore$ For $k=1, 2$, it is true.
Let's assume for $k=m$, it is true
$\therefore G^m = F_m G + F_{m-1}$
or $G^{m+1} = F_m G^2 + F_{m-1} G$
$= F_m (aG+1) + F_{m-1} G$
$= G (a F_m + F_{m-1}) + F_m$
$= G \cdot F_{m+1} + F_m$ ($\because F_{m+1} = a F_m + F_{m-1}$)
$\therefore$ If $P(m)$ is true, $P(m+1)$ is true.
Again $G^{m-1} = \frac{F_m}{G} + \frac{F_{m-1}}{G}$
Now, $\frac{1}{G} = G-a$ ($\because G^2 = aG+1 \Rightarrow G-a = 1/G$)
... (bottom cut off in image)

Right Page:
2. $G^{m-1} = F_m + F_{m-1} (G-a)$
$= F_m + F_{m-1} G - F_{m-1} a$
$= F_{m-1} G + F_{m-2}$ ($\because F_m = a F_{m-1} + F_{m-2}$)
$\therefore P(m-1)$ is true.
$\therefore P(k)$ is true for all $k \in Z$

Now, $F_n = \frac{1}{\sqrt{a^2+4}} (G^n + (-1)^{n+1} G^{-n})$
Proof: R.H.S
$= \frac{1}{\sqrt{a^2+4}} (F_n G + F_{n-1} + (-1)^{n+1} (F_{-n} G + F_{-n-1}))$
$= \frac{1}{\sqrt{a^2+4}} (F_n G + F_{n-1} + (-1)^{n-1} (-1)^{n-1} (F_n G - F_{n+1}))$ (Using $F_{-n}$ property)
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
F_{2m} = \frac{1}{2^{2m-1}} \left[ ^{2m}C_1 a^{2m-1} + ^{2m}C_3 a^{2m-3} k + ^{2m}C_5 a^{2m-5} k^2 + \dots + C_{2m-1} a k^{m-1} \right] \dots (i)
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

Based on the above analogies, these are some of the following results:-

1) $n(A \cup B) = n(A) + n(B) - n(A \cap B)$
   $\propto LCM(a,b) = \frac{a \cdot b}{HCF(a,b)}$

2) $n(A \cup B \cup C) = n(A) + n(B) + n(C) - n(A \cap B) - n(B \cap C) - n(C \cap A) + n(A \cap B \cap C)$
   $\propto LCM(a,b,c) = \frac{abc \cdot HCF(a,b,c)}{HCF(a,b) \cdot HCF(b,c) \cdot HCF(a,c)}$

In general,
$n(A_1 \cup A_2 \cup A_3 \cup \dots \cup A_n)$
$\propto 1 - (1-b_1)(1-b_2)\dots(1-b_n)$
where $b_1 \propto n(A_1)$
$b_1b_2 \propto n(A_1 \cap A_2)$
$b_1b_2b_3 \propto n(A_1 \cap A_2 \cap A_3)$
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

4) De Morgan's Laws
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

**Definition of 'M' $\propto$ U**

$M$ is a no. bigger or equal to the nos. $a,b$ and others in context such that
$LCM(a,b, \dots) = F(M)$ and
$LCM(a,b, \dots) \in P$
i.e.
$HCF(M, ab\dots) = LCM(a,b, \dots)$

---

**Difference bet. sets and no. system**
The major difference is that where a set can't contain one element more than once, a no. can contain one prime factor more than once. e.g. $A = \{a,b,a,c,d\}$ is same as $A=\{a,b,c,d\}$.
But $2 \times 3 = 6$ is not same as $2 \times 2 \times 3 = 12$.
Due to this very ambiguity, some of the operations on set are not satisfied analogically in no. system. For e.g. In sets, $(A-B) \cap (A \cap B) = \phi$, but in nos. $HCF(\frac{a}{HCF(a,b)}, HCF(a,b)) \neq 1$ always when $(HCF(a,b))^2 = F(a)$.

But if $a, b$ are nos. such that all the prime factors are present only once in each, all the set operations will be valid in no. system.

$(A_1 \cup A_2 \cup \dots A_n)^c = U - (A_1 \cup A_2 \cup \dots \cup A_n)$
$= U - (A_1^c \cap A_2^c \cap \dots \cap A_n^c)$
$= U - (U-A_1) \cap (U-A_2) \cap \dots \cap (U-A_n)$
Now, $U \cap A = A$
$\therefore n(R.H.S) = n(A_1) + n(A_2) + \dots - n(A_n) - (n(A_1 \cap A_2) + n(A_2 \cap A_3) + \dots) + \dots$

Which is equivalent to
$1 - (1-f_1)(1-f_2)\dots(1-f_n)$
where $f_1, f_2 \dots f_m = n(A_{a_1} \cap A_{a_2} \cap \dots A_{a_m})$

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

$\Rightarrow b | (x-x_1)$, $a | (y_1-y)$
$\therefore$ If we have a value of $x_1$, the other values can be expressed as $x_1+bq$, and corr. to this value of $x_1$, $y_1 = y-aq$, since as $x$ increases, $y$ must decrease or vice-versa.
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
But since, $q \in W^*$, $q = (bx-ay) \oslash (a^2+b^2)$

e. Now lets find the minimum value of $y$. We know, $a = F(k-by) = F(\frac{k-by}{b})$
Such that $b = F(t)$ and $^tRa = 1$
let $^bN_a = n \therefore b^n Ra = 1 \Rightarrow t = b^n$
$\Rightarrow a = F( \frac{k \cdot b^{n-1} - y}{?})$
$\Rightarrow y = k \cdot b^{n-1} Ra$

$\therefore$ The values of $(x,y)$ so that the resultant is minimum is $(x-bq, y+aq)$ where $y = k \cdot b^{n-1} Ra$, $x = \frac{k-by}{a}$, $q = \frac{bx-ay}{a^2+b^2} \dots$

The magnitude of the minimum resultant is $R = \sqrt{a^2+b^2+(x-bq)^2+(y+aq)^2+2k}$

* We can see there are two whole nos. near to $\frac{bx-ay}{a^2+b^2} = q$. They are $[\frac{bx-ay}{a^2+b^2}] = q_1$ and $q_1+1$ (say). Whichever is nearer to $\frac{bx-ay}{a^2+b^2}$ will correspond to lesser $g$. Now if $q$ is nearer to $q_1$, $q-q_1 < \frac{1}{2}$ and if it is nearer to $q_1+1$, $q_1+1-q < \frac{1}{2}$

---

Now let $\frac{bx-ay}{a^2+b^2} = R$.
$\therefore q_1 = \frac{bx-ay-R}{a^2+b^2}$
Hence if $q-q_1 < \frac{1}{2} \Rightarrow \frac{R}{a^2+b^2} < \frac{1}{2}$
$\Rightarrow 2R < a^2+b^2 \Rightarrow R < \frac{a^2+b^2}{2}$
Similarly if $q-q_1 > \frac{1}{2}$, we can see $R > \frac{a^2+b^2}{2}$
Hence, we can add $R > \frac{a^2+b^2}{2}$ to $\frac{bx-ay}{a^2+b^2}$ to get the $q$.
$\therefore q = \frac{bx-ay \dots \frac{a^2+b^2}{2}}{a^2+b^2}$

Now let $\frac{bx-ay}{a^2+b^2} = R$
$q = \frac{bx-ay-R}{a^2+b^2}$
$= \frac{bx-ay+R-R_1}{a^2+b^2}$, $R_1 = \frac{a^2+b^2}{2}$
let $R-R_1 = r$
$\therefore q = \frac{bx-ay+r}{a^2+b^2}$
$\therefore x-bq = x - \frac{b(bx-ay+r)}{a^2+b^2}$
$= \frac{a^2x+aby-b^2x+aby-br}{a^2+b^2} = \frac{ak+br}{a^2+b^2}$

Similarly, $y+aq = y + \frac{a(bx-ay+r)}{a^2+b^2}$
$= \frac{bk+ar}{a^2+b^2}$
$\therefore R = \sqrt{a^2+b^2 + \left(\frac{bk+ar}{a^2+b^2}\right)^2 + \left(\frac{ak-br}{a^2+b^2}\right)^2 + 2k}$

where $r = R-R_1$
$R_1 = \frac{a^2+b^2}{2}$, $R = \frac{bx-ay}{a^2+b^2} \cdot (a^2+b^2)$
On further simplification,
$R = \sqrt{a^2+b^2 + \frac{k^2+r^2}{a^2+b^2} + 2k}$
$= \sqrt{(c+\frac{k}{c})^2 + (\frac{r}{c})^2}$
Where $c = \sqrt{a^2+b^2}$

Note:- If $(x,y)$ corresponds to the minimum resultant, then $r = \pm(bx-ay)$.
Proof: we have $k^2+r^2 = a^2+b^2 \dots$ ?? no $k^2+r^2 = x^2+y^2$
$\Rightarrow (ax+by)^2 + r^2 = (ax+by)^2 + (bx-ay)^2$
$\Rightarrow r = \pm(bx-ay)$.

---

## Relational Functions

Often we come across equations like
$K=a$, if $B>C$
$=b$, if $C>D$
$=e$, if $C=D$
These are known as conditional equations whose value, as in the case of above eg. depends whether $C \gtrless D$ or not. We see, we cannot directly write this eq^n in one line for no other than defining our own symbol. So for e.g., it can be written using ternary operation ?: such as $k = (C>D) ? a : b$
But this can't be a mathematically correct eq^n as mathematics don't support ternary operator.
When in different eq^ns, conditions get changed we need to write the eq^n or define the f^ns in two steps, which is inappropriate.
Hence in this chapter we shall see how a conditional eq^n can be written in one line. Let us first define an important f^n called signum function ($g(x)$)
$g(x) = \{ \frac{|x|}{x}, \text{when } x \neq 0 \}$
$= \{ 0, \text{when } x = 0 \}$
Thus $g$ is a conditional function.

## Relations / Conditions

There are basically two types of Relations -
1) Simple, 2) Compound.
1) Simple relations are basically 7 in nos. They are -
(i) ==, (ii) !=, (iii) >, (iv) <, (v) >=, (vi) <=, (vii) divides.
Basically, $a$ divides $b$ is another form of relation $b\%a == 0$.

2) Compound relations are formed when more than 1 simple or compound relations are joined by 'And' (&) or 'Or' (||).

**Conditional eq^n in one line**
Let $k = a R_b ? c : d$, where $a R_b$ is a certain relation.
Then in one line, $k$ can be written as
$k = c + (d-c) \cdot f$, where $f$ is a function involving $a$ and $b$.
This $f$ depends on the type of relation bet. $a$ and $b$ and is known as the determinant function of $R$. Denoted as $R_f$.
$R_f$ of all the relations are given as follows:

* It is evident that $f=0$ or $1$ so that $k=c$ or $d$.

---

**$R$** | **$R_f$**
1) $a==b$ | $|g(a-b)|$
Proof: When $a=b$, $a-b=0 \Rightarrow g(a-b)=0$
We know if $k = (a==b) ? c : d$
$K = c + (d-c) \cdot R_f$
if $a=b$, $k=c \Rightarrow R_f=0$. $|g(a-b)|=0$.
When $a \neq b \Rightarrow g(a-b) = \pm 1 \Rightarrow |g(a-b)|=1$
Again, $k=d \Rightarrow R_f=1 = |g(a-b)|$.
$\therefore R_f = |g(a-b)| \dots (i)$

2) $a < b$ | $|(g(g(a-b)+1))|$
Proof: $K = c + (d-c) \cdot R_f$
If $a < b$, $R_f=0$,
$a \not< b$, $R_f=1$.
Again, when $a<b$, $a-b < 0 \Rightarrow g(a-b)=-1$
$\therefore g(g(a-b)+1) = 0$
$\therefore g(g(a-b)+1) = 0$
when $a > b$, $a-b > 0 \dots$
$\therefore R_f = |g(g(a-b)+1)| \dots (ii)$

3) $a > b$ | $|g(g(a-b)-1)|$
Similar proof.

4) $a\%b == 0$ | $|g(a\%b)|$
Proof:
let $k = (a\%b==0) ? c : d$
$= c + (d-c) \cdot R_f$
From (i) $R_f = |g((a\%b)-0)| = |g(a\%b)|$

We can see that $R_f$ in all 4 above are modulus of a signum function. The reason is that $g()$ gives 3 values -1, 1, 0 while $R_f$ can only attain 2 values - 1, 0.
For the other three f^n, viz. <=, >= and != $R_f$ can be determined as follows:-
Complement Relation ($R^c$): - If $R$ is a relation between $a$ and $b$, then the opposite of $aR_b$ is the complement of $R$. If $aR_b$, $aR^c_b$ i.e. If $a$ is not related to $b$, $a$ is complemently related to $b$.
for e.g. let $aR_b \Rightarrow a>b$. Then if $a \not> b$
$\Rightarrow a <= b$. $\therefore R^c \Rightarrow <=$.
Similarly $(==)^c \Rightarrow !=$, $(<)^c \Rightarrow >=$.
One important statement -
If $R_f = f$, then $R^c_f = 1-f$

---

Proof: let $k = a R_b ? c : d$
$= c + (d-c) R_f \dots (i)$
Here if $a R_b$, $k=c \Rightarrow R_f = 0$
if $a R^c_b$, $k=d \Rightarrow R_f = 1$
Otherwise $k=c$.
$k = a R^c_b ? d : c$
$= d + (c-d) R^c_f$
$= d - (d-c) R^c_f \dots (ii)$
Subtracting (ii) from (i), we get
$0 = c-d + (d-c)(R_f + R^c_f)$
$\Rightarrow (R_f + R^c_f) = \frac{-(c-d)}{d-c} = 1$
$\Rightarrow R^c_f = 1 - R_f$       (iii)
Hence proved.

5) $\therefore$ We get, for $R=$
$a >= b$ | $R_f$
Since, $(>=) = (<)^c$, use (2) and (iii)
$1 - |g(g(a-b)+1)|$

6) $a <= b$
$(<=) = (>)^c$
$1 - |g(g(a-b)-1)|$

7) $a != b$
$\therefore (!=) = (==)^c$
$1 - |g(a-b)|$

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
Hence proved.

2) $R_1 \&\& R_2 \&\& \dots \&\& R_n$
$R_f = g(R_{1f} + R_{2f} + \dots + R_{nf})^*$

**Proof:** Here if all the relations are true, i.e. all $(R_f)s = 0$, then $R_f = 0$, otherwise $R_f=1$. Hence if $(R_{1f} + R_{2f} + \dots + R_{nf}) > 0$, $g()=1$, $\therefore R_{kf}$ is positive. If all of them are separately 0, $g(0) = 0 \therefore R_f=0$.
Hence proved.

* When a relation contains a combination of $||$ and $\&\&$, $(R_f)s$ are separately calculated using above theorems until only one ($||$) or ($\&\&$) is left. Then it is calculated finally.
for e.g. If $R = (R_1 || R_2) \&\& (R_3 || (R_4 \&\& R_5))$

$(R_1 || R_2)_f = R_{1f} \cdot R_{2f}$
$(R_4 \&\& R_5)_f = g(R_{4f} + R_{5f})$
$\therefore (R_3 || (R_4 \&\& R_5))_f = R_{3f} \cdot g(R_{4f} + R_{5f})$
$\therefore R_f = g(R_{1f} \cdot R_{2f} + R_{3f} \cdot g(R_{4f} + R_{5f}))$

* See July 14 Note

**if else if format**
Until now, we have been working with if a else b, i.e. there are 2 conditions.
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
$\therefore f(n) = (x < -3) ? 2x+1 : K$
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

But if $f_k = 1$, L.H.S = 0
$\therefore R_f = 1 - L.H.S$
$= 1 - (1-f_1)(1-f_2)\dots(1-f_n)$
We know $R^c_f = 1 - R_f$
$\therefore R^c_f = 1 - f_1 \cdot R^c_2f \dots R^c_n f = 1-R_f$
$\therefore R_f = 1 - R^c_{1f} \cdot R^c_{2f} \dots R^c_{nf}$
But $R_{1f} \dots R_{nf} = (R_1^c || R_2^c || \dots || R_n^c)_f$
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
$= f_1 f_2 + f_2 f_3 - f_1 f_2 f_3 + f_2 f_3 + f_3^2 - f_2 f_3^2 - f_1 f_2 f_3 - f_1 f_3^2 + f_1 f_2 f_3^2$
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
$= |g(g(a-b)+1)| \cdot |g(g(a-b))|$ No
$= |g(g(a-b)+1)| \cdot |g(g(a-b)+1-1)|$ No
$= g(|(a-b) \cdot g(a-b)+1|) = g(|(a-b) \cdot g(a-b)+a-b|)$ No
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

This updating of changing variables depends on a proper function called update function.
Now loop is used for continuous execution and hence it should return a value or modify a value. Let $f$ be a function.
Therefore, $f = (\text{While}) R_n ? \phi(a_n) : a_n$

let $a$ be some initial value of the function and $^aR_a$ be the original relation.
Again let after $n$ execution, values of $a, p, q$ has changed to $a_n, p_n, q_n$ where successive changes are determined by the update functions $\phi()$, $\Phi()$ and $\delta()$ respectively.
Then at $(n+1)^{th}$ execution, the relation will be $p_n R q_n$ and if it is satisfied $f = \phi(a_n)$ else $f = a_n$ and the loop terminates.
Hence $f$ can be written as after $n$ execution,
$f = p_n R q_n ? \phi(a_n) : a_n$
$= a_n + (\phi(a_n) - a_n) \cdot f_n$, where $f_n = (p_n R q_n)_f \dots (i)$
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

Now, $a_n - a_{n-1} = f_{n-1}(\phi(a_{n-1}) - a_{n-1})$
$\therefore f = a + f_0^2(\phi(a)-a) + f_1^2(\phi(a_1)-a_1) + \dots$
($\because f_n^2=f_n$)
$= a + \sum_{n=0}^{\infty} f_n(\phi(a_n)-a_n) \dots (iv)$
where $f_n = 1 - (p_n R q_n)_f$ (via eq (i) & (ii))

This is the generalised eq^n of while loop.
If $\phi()$ and $\delta()$ are constant functions, then $f_n=1$ for all values of $n$ if $f_0=1$.
$\therefore f = \phi(a_\infty)$ where $a_n = \phi(a_{n-1})$
This is the generalised eq^n of infinite series.

**Example :-** (1) $HCF(a,b)$ is a function and one method to find its value is to divide $b$ by $a$. Then if the remainder is non-zero, $a$ is substituted by $r$ and $b$ by $a$. The division process is continued until remainder becomes zero. In that instant, the value of $a$ is the HCF of initial $a, b$. Since the execution is carried on more than once, it can be written using while loop. The ternary form statement will be
$f = (\text{while}) (b\%a != 0) ? (\phi(a), \phi(b)) : a$
Here the condition is $b\%a != 0$
$\therefore f_n = g(1^{b_n R a_n})$

The update functions are
$\phi(a_n) = b_n \% a_n$, $\Phi(b_n) = a_n$
Since after each execution, $a$ is substituted by $b\%a$ and $b$ by $a$.
$\therefore$ The mathematical expression will be
$HCF(a,b) = a + \sum_{n=0}^{\infty} g(b_n \% a_n) \cdot (b_n \% a_n - a_n)$
* See August 5 (from (iv))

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
$= 1 - (1+f_3 f_4) [f_1 f_2 (1-f_5) + f_5 (1-f_1 f_2) (1-f_2 f_4)]$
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
   $= (1-f_2-f_1 f_2) + \omega f_2 (1-2f_1)$
   where $f_1 = (^n R_3 == 1)_f$
         $f_2 = (^n R_3 == 0)_f$

Now, we illustrate some calculations involving while loop.

4) $^P E_x = \sum_{n=0}^{\infty} (p_n > x)_f \cdot [\frac{x}{p_{n+1}}]$
   Here $\phi(a_n) = a_n + [\frac{x}{p_{n+1}}]$, $a_0 = 0$
   $\phi(k_n) = k_n + f_n$, $k_0 = 1$
   $f_n = (p_{k_n} > x)_f$

5) To check whether $x$ is prime or not. Return 1 as truth value and 0 as false value.
   $f(x) = 1 - f_1$
   where, $f_1 = \left( (\sum_{n=0}^{\infty} (x \% q_n == 0)_f) == (x-2) \right)_f$
   $q_{n+1} = q_n + (x \% q_n == 0)_f$, $q=2$

6) To check whether $x$ is perfect no. or not.
   $f(x) = 1 - (f==x)_f$
   where $f = \sum_{n=0}^{\infty} (q_n >= x)_f (x \% q_n != 0)_f \cdot q_n$
   $q_{n+1} = q_n + (q_n >= x)_f$, $q=1$

The example (5) and (6) illustrates the combination of while loop and if-else statement. After calc is done in loop it is checked for a value.

7) $\arg(x+iy) = \alpha + 2(\pi-\alpha) f_2 + f_1 (1-2f_2)(\pi-2\alpha)$
   where, $\alpha = \tan^{-1} |\frac{y}{x}|$
   $f_1 = (x > 0)_f$
   $f_2 = (y > 0)_f$

8) $\lfloor x = 1 + \sum_{n=0}^{\infty} f_n a_n (a_{n-1})$
   where $f_n = (q_n > x)_f$
         $q_{n+1} = q_n + f_n$, $q=1$
         $a_{n+1} = a_n + f_{n+1} a_n(q_{n-1})$, $a=1$

9) To check whether a no. is pallindrome or not.
   $f(x) = 1 - (f==x)_f$
   where,
   $f = \sum_{n=0}^{\infty} (p_n <= 0)_f \cdot (9 a_n + \frac{p_n}{10} R_{10})$
   $\phi(p_n) = [\frac{p_n}{10}]$, $p=x$, $a=0$
   $f_n = (p_n <= 0)_f$

10) If $F_n$ denotes the $n$th term of General Fibonacci Series,
    $F_{mk} = c^{m-1} (-1)^{k \cdot \frac{m-2}{?}} C_1 c^{m-3} + \dots + ^{m-2}C_2 c^{m-5} - \dots + x$

    where $c = F_{k-1} + F_{k+1}$ and
    $x = f_1 [1 - f_3 (1-(-1)^k) ] (-1)^k (1-f_2(1+(-1)^k))$
    $- (-1)^k (1-f_2(1+(-1)^k))$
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

$f(n)$
Corollary: If $= (x-a_1)^{\pm 1} \cdot (x-a_2)^{\pm 1} \dots (x-a_n)^{\pm 1}$
Then
Domain of $x$ ($D_f$) when
(i) $f(x) > 0 = (k_1, \infty) \cup (k_3, k_2) \cup \dots \cup (k_{2m+1}, k_{2m}) \cup \dots$
    where,
    $k_i = \sum_{j=0}^{n} a_j [ (\sum_{p=1}^{n} (a_p > a_j)_f)! = i ]_f$

(ii) $f(x) < 0 = (k_2, k_1) \cup (k_4, k_3) \cup \dots \cup (k_{2m}, k_{2m-1}) \cup \dots$
     where $k_i$ is same as above.
     The interval $(-\infty, k_n)$ comes in the domain of (i) or (ii) depending whether $n$ is even or odd respectively,
     $\therefore [(-\infty, k_n) \in D_{(f(x)>0)}]_f = (n \% 2 == 0)_f$

It can also be written as
$(-\infty, k_n) \in D_{(f(x)(1-2f_1) > 0)} \in D_{((-1)^n f(x) > 0)}$
where $f_1 = (n \% 2 == 0)_f$
$\therefore$ When $f_1=0$, $1-2f_1=1 \Rightarrow f(x)>0$
$f_1=1$, $1-2f_1=-1 \Rightarrow -f(x)>0 \Rightarrow f(x)<0$
$f(n)$

Note: - If $a_1 \dots a_n$ be arranged in ascending order, $k_m = \sum_{x=1}^{n} a_x \cdot [(\sum_{i=1}^{n} (a_x < a_i)_f)! == m]_f$

Sometimes, it may be that it is known for how many times, the loop will iterate. For that case, the loop may not be an infinite loop with no conditional function. In that case, $f(n)$ is such that
$f(n) = a + \sum_{n=0}^{m} \phi(a_n) - a_n$

For e.g. Sum of first $n$ natural nos.
$= \sum_{n=1}^{m} n$
Here $a=0$, $\phi(a_n) = a_n + n$

**A very important illustration of for loop.**

If $a_1, a_2, \dots, a_n$ be $n$ nos., then find $k_1, k_2, \dots k_n$ be those nos. arranged in descending order, then,
$k_m = \sum_{x=1}^{n} a_x \cdot [(\sum_{i=1}^{n} (a_x > a_i)_f)! == m]_f$

Explanation: Obviously, if $(a_x > a_i)$, $f=1$
$\therefore$ If no. of '$i$'s for which $a_x > a_i$ be $m$, $\sum f = m$. Again this no. will be equal to the position of $a_x$ when arranged in descending order. If $\sum f != m$, $(\sum f == m)_f = 0$ and nothing will be added in outer for loop, otherwise $a_x$ will be added. $\therefore k_m = a_x$.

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
$= a_1 + \sum_{m=1}^{n-1} [ x_m + \sum_{i=0}^{\infty} g | y_{m_n} R_{x_{m_n}} | (y_{m_n} R_{x_{m_n}} - x_{m_n}) - S_{m-1} ]$
$+ \sum_{m=1}^{n-1} S_m - S_{m-1}$
where $\phi(x_m) = S_m$, $x_1 = a_1, S_0 = a_1$
$\phi(y_m) = a_{m+1}$
$\psi(x_{mn}) = y_{mn} R_{x_{mn}}$
$\sigma(y_{mn}) = x_{mn}$
$S_m = x_m + \sum_{i=0}^{\infty} g | y_{mn} R_{x_{mn}} | (y_{mn} R_{x_{mn}} - x_{mn})$

This example illustrates the combination of for and while loops.

2) $LCM(a_1, \dots a_n) = \frac{a_1 a_2 \dots a_n m}{HCF(\frac{m}{a_1}, \frac{m}{a_2}, \dots \frac{m}{a_n})}$
   where $m = a_1 a_2 \dots a_n$
   $= \frac{m}{\frac{m}{a_1} + \sum_{k=1}^{n-1} S_k - S_{k-1}}$
   where all variables are as in above (i)

Note: - 1) If $R = R_1 || R_1^c$,
$R_f = 0$, i.e. $R$ is true always
Proof: Let $(R_1)_f = f_1$
$(R_1^c)_f = 1-f_1$
$\therefore R_f = f_1 (1-f_1) = f_1 - f_1^2 = f_1 - f_1 = 0$
Also since if $R_1$ is false, $R_1^c$ is true, and vice-versa, $R_1$ or $R_1^c$ is always true, i.e. both can't be false.

2) If $R = R_1 \&\& R_1^c$, $R_f=1$, i.e. $R$ is false
Proof: Let $(R_1)_f = f \Rightarrow (R_1^c)_f = 1-f$
$\therefore R_f = 1 - (1-f) \cdot f$
$= 1 - 0$
$= 1$

**Subrelation:** - If $R$ is a relation and $R_1$ be another relation such that whenever $R_1$ is true $R$ is also true then $R_1$ is called the subrelation of $R$. Denoted as $R_1 \subseteq R$. Every relation is a subrelation of itself e.g. $(<) \subseteq (\le)$, $(==) \subseteq (\ge)$ etc.

**Intersection and union of relations**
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
1) $W_f = 1 - (1-f_1)(1-f_2)$ where $f_1 = (x >= 0)_f$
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
   $C_f = ((A \cup B)-(A \cap B))_f = 1 - (1-f_1 f_2)(1-(1-(1-f_1)(1-f_2)))$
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

One more examples :-
1) $C_x$ (Coprime Tendency)
   $= x + \sum_{n=2}^{x-1} - \frac{a_n f_n}{n}$
   where $f_n = 1 - (x \% n == 0)_f \cdot (HCF)$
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


Let $DC$ be $l$ and $BC$ be $a$.
$\therefore DA = l-a$ and $DB = l+BC$
According to condition,
$\frac{AC}{BC} = \frac{AD}{BD} \Rightarrow \frac{a}{BC} = \frac{l-a}{l+BC}$
and hence, $BC = \frac{al}{l-2a} \therefore \frac{AC}{BC} = \frac{l-2a}{l} = k$

From $\triangle DPA$, we get $AP^2 = AD^2 + DP^2 - 2 AD \cdot DP \cos \theta$
$\Rightarrow AP^2 = (l-a)^2 + (l \sin \theta)^2 - 2(l-a)(l \sin \theta) \dots$ ??
$= (l-a)^2 + l^2 \sin^2 \theta - 2l(l-a) \sin^2 \theta$
$= (l-a)^2 + (l^2 \cos^2 \theta - 2l(l-a)) \sin^2 \theta$
$= (l-a)^2 + (l^2-2l^2+2al) (1-\cos^2 \theta)$
$= l^2-2al+a^2 - l^2+2al \dots$
   $- (l(l-2a) (\cos^2 \theta)$
$= a^2 - l(l-2a) \cos^2 \theta$

Again $BP^2 = PQ^2 + PE^2$
$= (PC+CQ)^2 + PE^2$
Now, $PC = l \cos \theta$, $CQ = BC \cos \theta$
$= (\frac{al}{l-2a}) \cos \theta$
and $PE = (\frac{al}{l-2a}) \sin \theta$
$\therefore BP^2 = (l+\frac{al}{l-2a})^2 \cos^2 \theta + (\frac{al}{l-2a})^2 \sin^2 \theta$
$= \frac{l^2(l-a)^2}{(l-2a)^2} \cos^2 \theta + a^2 l^2 \sin^2 \theta$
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
If we take $AB=l$, and the common ratio be $k$ then we get $AC = \frac{kl}{1-k}$ $\Rightarrow AC = \frac{kl}{1+k}$
and $AO = \frac{kl}{1+k}$ $\Rightarrow AD = \frac{kl}{1-k}$
$\therefore$ Diameter of the circle = $\frac{kl}{1+k} + \frac{kl}{1-k}$
$= \frac{2kl}{1-k^2}$
and the radius ($r_c$) = $\frac{kl}{1-k^2}$

Note: When $k=1$, $r=\infty$, i.e. the circle is a straight line. a straight line is a circle with $\infty$ radius. Clearly so, since $C$ is the midpoint of $AB$ and the line is $\perp$ bisector of $AB$. It can be verified that every point on the line is equidistant from $A$ and $B$, i.e. $k=1$.

## Power Factors

If $P$ is a prime no. and $m$ is any other no. greater than or equal to $P$ then
if $P^n = F(m)$ and $P^{n+1} \neq F(\frac{m}{P^n})$ then $n$ is called the exponent of factor $P$ for $m$ and is denoted $^m E_p$. If $P=2$, it is simply denoted as $E_m$. It is evident that $0 \le E_m$.
If $2 \nmid F(m)$, $n=E_m=0$

Now $E_m$ for some common functions of $x$.

(i) Let $f(n) = n! = 1 \cdot 2 \dots n$. To find $E_x$ of $x!$.
We know, $x! = x(x-1)(x-2) \dots 2 \cdot 1$
Here we can see Among $x, x-1, \dots, 1$, 2 is present $^x\Theta_2$ times, $2^2$ is present $^x\Theta_4$ times $2^3$ is present $^x\Theta_8$ times and so on. But when 4 = F(q) then 2 = F(q) also. $\therefore$ 2 is already counted. An extra 2 ($\because 4=2 \times 2$) is counted similarly $^x\Theta_8$, $^x\Theta_{16} \dots$ etc are counted once. Hence $E_{x!} = ^x\Theta_2 + ^x\Theta_4 + \dots$

(ii) Let $f(x) = ^x C_r$.
$^x C_r = \frac{x!}{r!(x-r)!}$
$\therefore E_{^xC_r} = E_{x!} - (E_{r!} + E_{(x-r)!})$

---

$E_{f(x)} = (^x\Theta_2 + ^x\Theta_4 + \dots) - (^r\Theta_2 + ^r\Theta_4 + \dots + ^{x-r}\Theta_2 + ^{x-r}\Theta_4 + \dots)$
$= (^x\Theta_2 - (^r\Theta_2 + ^{x-r}\Theta_2)) + (^x\Theta_4 - (^r\Theta_4 + ^{x-r}\Theta_4)) + \dots$

Now $^x\Theta_2 = \frac{x - ^xR_2}{2}$ or $\frac{x-x\%2}{2}$
$= \frac{r+ (x-r) - ^xR_2}{2} = \frac{r - ^rR_2 + (x-r) - ^{x-r}R_2 + ^rR_2 + ^{x-r}R_2 - ^xR_2}{2}$
$= ^r\Theta_2 + ^{x-r}\Theta_2 + \frac{^rR_2 + ^{x-r}R_2 - ^xR_2}{2}$
$\therefore ^x\Theta_2 - (^r\Theta_2 + ^{x-r}\Theta_2) = \frac{^rR_2 + ^{x-r}R_2 - ^xR_2}{2}$
$= ^rR_2 + ^{x-r}R_2 ( \frac{^xR_2}{2} )$
$\therefore E_{f(x)} = \sum \frac{^rR_{2^k} + ^{x-r}R_{2^k} - ^xR_{2^k}}{2}$
$= \sum (^{r}R_{2^k} + ^{x-r}R_{2^k} > 2^k ? 1 : 0)$
Now $(^rR_{2^k} + ^{x-r}R_{2^k} > 2^k)$ can max number 1 or else 0
If $x > 2^k$ but $(r, x-r) < 2^k$ then it is 0
but if $x < 2^k$, $0 > (r/x-r) \ge 2^k$, it is 0.

Note: $E_{xy} = E_x + E_y$. let $E_x = 2^k m$ and $E_y = 2^k n$
$x = 2^m k_1$, $y = 2^n k_2$ where $k_1, k_2$ odd
$xy = 2^{m+n} k_1 k_2 = 2^{m+n} k_3$ where $k_3$ is odd.
$\therefore E_{xy} = m+n = E_x + E_y$. Similarly $E_{x/y} = E_x - E_y$

2. If $E_x > E_y$ then $E_{x+y} = E_y$. Let $E_x=m, E_y=n$ such that $m>n$. $\therefore x = 2^m k_1, y = 2^n k_2$, $(k_1, k_2)$ odd
$\therefore x \pm y = 2^m k_1 \pm 2^n k_2$
$= 2^n (2^{m-n} k_1 \pm k_2)$ ($\because m>n$)
$= 2^n (2a \pm b)$ where $b$ is odd
$= 2^n \cdot \text{odd}$
$\therefore E_{x \pm y} = n = E_y$

3. If $E_x = E_y$, $E_{x+y} > E_y$. Let $E_x = E_y = m$
$x+y = 2^m (k_1 \pm k_2)$, $(k_1, k_2) \in$ odd
$\therefore k_1 \pm k_2$ is even
Hence $E_{x+y} > (m = E_y = E_x)$. If $k_1 = k_2$ then $E_{x-y} = \infty$. If $k_1 \neq k_2$ and $E_{x}=E_y$ then $x=y$. $x-y=0$. $E_0=\infty$.

Now, we introduce another term $q$ such that
$P^q \le x < P^{q+1}$ or $0 < ^x\Theta_{P^q} < P$
For $P=2$, $0 < ^x\Theta_{2^q} < 2$ or $^x\Theta_{2^q} = 1$
$\therefore E_{x!} = ^x\Theta_2 + ^x\Theta_4 + \dots + ^x\Theta_{2^q}$
$= x-2^{-1} \Theta_{2^q} + x^{2^{q-2}} \Theta_{2^q} + \dots + ^x\Theta_{2^q}$
$= x(2^{-1} + 2^{-2} + \dots + 1) \Theta_{2^q} - r$, where $r$ is a small no.
$= x(2^q-1) \Theta_{2^q} - r$
$= x - ^x\Theta_{2^q} - r$
$\therefore x \Theta_{2^q} = 1$, $\therefore$ if $x = 2^q$
$x - ^x\Theta_{2^q} = x-1$
But if $x > 2^q$ then $x - ^x\Theta_{2^q} = x-2$
$E_{x!} = x-2-r$

Now $^x\Theta_2 + 3^x\Theta_4 - (^x\Theta_2 + ^x\Theta_4)$ can max be 1 and max hence
$^x\Theta_{2^q} - (^x\Theta_{2^2} + ^x\Theta_{2^4} + ^x\Theta_{2^q})$
$= 3^x\Theta_8 + ^x\Theta_2 - (^x\Theta_{2^2} + ^x\Theta_4 + ^x\Theta_8) + \dots$
$= 3^x\Theta_8 - (^x\Theta_4 + ^x\Theta_8)$ can max be 2.
and so on.
$\therefore x-2 \le r$ can maximum be $n-1$.
$\therefore x-2-r \le E_{x!} \le x-2$
$\therefore x-2-(n-1) \le E_{x!} \le x-2$
$\Rightarrow x-(n+1) \le E_{x!} \le x-2$
$\therefore$ The approximacy of $E_{x!} = x - 2 - (x-(n+1)) = n-1$
Hence, as $x$ increases, approximacy of $E_{x!}$ also increases according to this formula. For small 'n' however, this is almost accurate.
If $x = 2^q$ or $2^q+1$, $E_{x!}$ is accurate.
Since $x=2^q$,
$E_{x!} = ^x\Theta_{2} + ^x\Theta_{4} + \dots + ^x\Theta_{2^q}$
$= 2^{q-1} \Theta_2 + 2^{q-2} \Theta_4 + \dots + ^x\Theta_{2^q}$
$= 2^{q-1} + 2^{q-2} + \dots + 1$
$= 2^q - 1$
$= x-1$
When $x = 2^q+1$
$E_{x!} = 2^{q+1}\Theta_2 + 2^{q+1}\Theta_4 + \dots + 2^{q+1}\Theta_{2^q}$
$= (2^q \Theta_2 + 2^q \Theta_4 + \dots + 2^q \Theta_{2^q} + ^1\Theta_2 + ^1\Theta_4 + \dots + ^1\Theta_{2^q}) = 0$
$= 2^q - 1 = x-2$

## General case

When $x = 2^{q_1} + 2^{q_2} + \dots + 2^{q_n}$, such that $q_1 > q_2 > \dots > q_n \ge 0$.
(Remembering every no. can be expressed as such)
$E_{x!} = ^x\Theta_2 + ^x\Theta_4 + \dots + ^x\Theta_{2^{q_1}}$
$= ^x\Theta_2 + \dots + ^x\Theta_{2^{q_n}} + \dots + ^x\Theta_{2^{q_1}}$
$= (^x\Theta_2 + \dots + ^{2^{q_n}}\Theta_{2^{q_n}}) + (^x\Theta_2 + \dots + ^{2^{q_2}}\Theta_{2^{q_2}}) + \dots$
$+ \dots + (^x\Theta_2 + \dots + ^{2^{q_1}}\Theta_{2^{q_1}})$
$(\because 2^{q_n} \Theta_{2^{q_n+m}} = 0$, hence the other terms vanish)
$= 2^{q_1}-1 + 2^{q_2}-1 + \dots + 2^{q_n}-1$
(From (i))
$= (2^{q_1} + 2^{q_2} + \dots + 2^{q_n}) - n$ ($\because$ the total no. of terms = $n$)
$= x-n$
$\therefore E_{x!} = x-n$ where $n$ is the no. of '1's in the no. being represented in binary form.

This is an accurate formula.
$\therefore E_{^xC_r} = E_{x!} - (E_{r!} + E_{(x-r)!})$
$= x-n_1 - (r-n_2 + x-r-n_3)$ where $n_1, n_2, n_3$ are no. of '1's in $x, r$ and $(x-r)$ resp. being represented in binary form.

2) $E_{^xC_r} = n_2 + n_3 - n_1$
Now if $x = 2^{q-1}$
$= 2^{q-1} + \dots + 2^0$
$\therefore n_1 = q$
together at
Now $r$ and $(x-r)$ must contain sum of the terms of $x$'s formation ($n_2+n_3$) will always be equal to $n_1 \therefore E_{^xC_r} = 0$ and nothing more.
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
No. of $r = ^nC_1 + ^nC_2 + ^nC_3 + \dots + ^nC_n = 2^n$
But $^xC_r = ^xC_{x-r}$ So for $^xC_r$ to be unique, no. of $r = 2^{n-1}$.

If $n = 2^q$, then $n=1$. $\therefore$ No. of $r$ for which $^xC_r$ is unique and odd $= 2^0 = 1$ which is when $r=0$. $\therefore$ Thus, when $x=2^q$, $^xC_r$ is even if $0 < r < x$.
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
then if $p_m = 0, p_{m-1} \neq 1, \dots p_{m-k} \neq k$ but $p_{m-k-1} > k+1$
then $n_{x+1} = n_x + 1 - k - n$
Proof: If $p_m \ge 0$, then $x+1 = 2^{p_1} + 2^{p_2} + \dots + 2^{p_m} + 2^0$
$\because p_1 > p_2 > \dots > p_m > 0$
Hence $n_{x+1} = m+1 = n_x + 1$
If $p_m = 0$, $p_{m-1} > 1$,
then $x+1 = 2^{p_1} + \dots + 2^{p_{m-1}} + 2^1$
$\therefore p_1 > \dots > p_{m-1} > 1 > 0$
$n_{x+1} = n_x$
Similarly if $p_m=0, p_{m-1}=1, \dots p_{m-k+1}=k-1, p_{m-k} > k$, then $n_{x+1} = n_x - k + 1$ and so on.

---

Corollary 1: To find $n_{x+2}$, we get two cond.
(i) If $p_m > 0, p_{m-1} \ge 1 \dots p_{m-k} \ge k, p_{m-k-1} > k+1$
then $n_{x+2} = n_x + 1 - k$ (Can be easily proved as before so not shown)
(ii) If $p_m=1, p_{m-1}=2, \dots p_{m-k}=k+1, p_{m-k-1} > k+2$
then $n_{x+2} = n_x + 2 - k$

To find $n_{x+3}$, we again get two cond.
(i) If $p_m \ge 0, p_{m-1} = 2, \dots p_{m-k} = k+1, p_{m-k-1} > k+2$
then $n_{x+2} = n_x - k$
(ii) If $p_m > 1, p_{m-1} = 2, \dots p_{m-k} = k+1, p_{m-k-1} > k+2$
then $n_{x+2} = n_x + 1 - k$

No. of conditions for $n_{x+k}$ are therefore $q$ where $k = 2^{q-1} + \dots$
$E_{^xQ_{2^q+k}} = \frac{2^q+k}{2} \Theta_2 + \frac{2^q+k}{4} \Theta_4 + \dots$
$= 2^{q-1} + 2^{q-2} + \dots + 1 + ^k\Theta_2 + ^k\Theta_{2^2} + \dots$
$= 2^q - 1 + E_{k!}$
$= E_{2^q!} + E_{k!}$ (If $n < 2^q$)
$= E_{2^q! k!}$
$\therefore E_{2^q!k} = E_{2^q! k!}$
or $E_{\frac{2^q!k}{2^q!k}} = 0$
$\therefore ^{2^q+k}C_k$ is odd for any value of $k$ and $k < 2^q$ whole no.

General case: $^P E_{f(x)}$. ($P < x$) and $P$ is prime.
1) $f(x) = x!$
Let $x = a_0 P^n + a_1 P^{n-1} + \dots + a_{n-1} P + a_n$
where, $0 \le a_n < P$
$\therefore ^P E_{x!} = ^x\Theta_P + ^x\Theta_{P^2} + ^x\Theta_{P^3} + \dots + ^x\Theta_{P^n}$
$= a_0 P^{n-1} + \dots + a_n \Theta_P + a_0 P^{n-2} + \dots + a_n \Theta_{P^2} + \dots$
$= a_0 (P^{n-1} + \dots + 1) + a_1 (P^{n-2} + \dots + 1) + \dots + a_{n-1}$
$= \frac{a_0(P^n-1)}{P-1} + \frac{a_1(P^{n-1}-1)}{P-1} + \dots + \frac{a_{n-1}(P-1) + a_n(1-1)}{P-1}$
$= \frac{a_0 P^n + a_1 P^{n-1} + \dots + a_n - (a_0 + a_1 + \dots + a_n)}{P-1}$
$= \frac{x}{P-1} - \frac{\sum a_n}{P-1}$
$= \frac{x - \sum a_n}{P-1} \dots (i)$
Putting $P=2$, we get $E_{x!} = x - n$, $n$ the no. of '1's as obtained earlier. ($\because$ For $P=2, a_n=1$)

2) $f(x) = ^x C_r$. Let $\sum a_n$ for $x = S_1$, $r = S_2$, $x-r = S_3$
$\therefore ^P E_{^xC_r} = \frac{x-S_1}{P-1} - (\frac{r-S_2}{P-1} + \frac{x-r-S_3}{P-1})$
$= \frac{S_2 + S_3 - S_1}{P-1}$

---

Now by definition, we have $\sum a_n =$ Sum of all the digits of $x$ being represented in base $P$. Instead of $\sum a_n$ lets denote this sum by $S_P$, for instance.
$\therefore$ From (i),
$S_P = x - E_{x!} (P-1)$
Now $E_{x!} = ^x\Theta_P + ^x\Theta_{P^2} + \dots + ^x\Theta_{P^n}$
$\therefore S_P = x - (P-1) \sum ^x\Theta_{P^n}$ *

Condition for $^xC_r$ to be Coprime to $P$. (i.e. $^P E_{^xC_r} = 0$)
Let $x = a_0 P^n + a_1 P^{n-1} + \dots + a_q P^{n-q} + \dots + a_{n-1} P + a_n$
and $r = b_0 P^{n-q} + b_1 P^{n-q-1} + \dots + b_{q-1} P + b_q$
$\therefore x-r = a_0 P^n + a_1 P^{n-1} + \dots + P^{n-q} (a_q - b_0) + P^{n-q-1} (a_{q+1} - b_1) + \dots + (a_n - b_q)$
Now if any of the terms $a_q - b_0, a_{q+1} - b_1, \dots a_n - b_q$ is negative, $x-r = a_0 P^n + \dots + a_{q-1} P^{n-q-1} - c_1 P^{n-q} \dots - c_q$
where, $c_1, c_2, \dots c_q$ are positive whole nos.
$\therefore$ The constants will need change to retain positive values and hence $S_2 + S_3 > S_1$ as was proved in case of $P=2$.
$\therefore$ For $^xC_r$ to be coprime to $P$, Condition is: -
$a_q > b_0, a_{q+1} > b_1, \dots a_n > b_q$

* Though $E_{x!} = \sum ^x\Theta_{P^k}$ only when $P$ is prime, the above eq^n is true.

The laws of $E_x$ applies for any value of $P$. These are
1) $^P E_{xy} = ^P E_x + ^P E_y$
2) $^P E_{x/y} = ^P E_x - ^P E_y$
3) $^P E_{x+y} = ^P E_y$, if $^P E_y \le ^P E_x$
4) If $^P E_x = ^P E_y$, $^P E_{x+y} \ge (^P E_y = ^P E_x)$
5) $^P E_0 = \infty$
6) $^1 E_x = \infty$
These laws are true whether $x$ and $y$ are independent or not. But $x$ is dependent of $P$ i.e, $x = f(P) = P_q$, where $E_q = E_x - 1$, unless $E_x = 0$ ($P$ is a prime no.)
Now let $q = f(x)$. Then even if $E_x=0$, it does not imply $E_q=0$. for e.g. if $y = F_x$, i.e. the $x^{th}$ term of the General Fibonacci Series, then $y = f(x)$. But even when $E_x=0$, $^P E_{F_x}$ may not be 0. If $x=3$, $^2 E_3 = 0$, But $^2 E_{F_3} = ^2 E_2 = 1$.
Again if $x > P$, then $E_{x!} \neq 0$, even if $E_x=0$.
In fact in some cases, $E_{f(x)}$ is always $>0$ if $E_x > 0$. For e.g., if $f(x) = x^{P-1}-1$ and $E_x=0$ then $E_{f(x)} \ge 1$.
Again if $f(x) = |x-2|$ and $P=2$ then $^2 E_{f(x)} = 1$. This is surely the case when $x$ is prime.
In this respect, it is relevant to mention that $^x E_{|x-2|}$ cannot be calculated as was given earlier since $x > x-2$. (Except when $x$ is prime).

---

In that case, let $x = P_1^{e_1} P_2^{e_2} \dots P_n^{e_n}$ where $(P_1, P_2, \dots P_n)$ are primes and $1 \le (P_1, P_2 \dots P_n) < x$. $0 < (e_1, e_2 \dots e_n) < x$.
i.e. $x$ is not prime.
$\therefore$ Now $P_1, P_2, \dots P_n < x$, we can assume they're $\le x-2$. No prime factor of $x$ can be equal to $x-1$.
$\therefore ^{P_1} E_{|x-2|} > 0, ^{P_2} E_{|x-2|} \dots ^{P_n} E_{|x-2|} > 0$.
Let $|x-2| = P_1^{^{P_1} E_{|x-2|}} \dots P_n^{^{P_n} E_{|x-2|}} k$ where $k$ is some no. coprime to $P_1, P_2 \dots P_n$.
$\therefore \frac{|x-2|}{x} = P_1^{^{P_1} E_{|x-2|} - e_1} P_2^{^{P_2} E_{|x-2|} - e_2} \dots P_n^{^{P_n} E_{|x-2|} - e_n} k$.
which is a whole positive no.
$\therefore ^{P_m} E_{|x-2|} \ge e_m \implies ^x E_{|x-2|} \neq 0$.
It is also evident $^x E_{|x-2|} = m$, where $P_1 E_{|x-2|} \ge m e_1, P_2 E_{|x-2|} \ge m e_2, \dots P_n E_{|x-2|} \ge m e_n$ and there is at least one Prime factor of $x$ say $P_r$ such that $^{P_r} E_{|x-2|} < e_r (m+1)$.
If $x = \frac{P^{n+1}-1}{P-1} = P^n + P^{n-1} + \dots + 1$
$\therefore \sum ^P a_n = n+1$
$\therefore ^P E_{x!} = \frac{x-n-1}{P-1}$

Properties regarding $S_P$.

At first we generalize and modify $S_P$ more.
Let $^x S_P = \sum a_n$. Then since $^x S_P$ is an integer denote it by $y$. Then $^y S_P$ can also be found out. Again if $^y S_P = z$, $^z S_P$ can be found out. Lets denote the no. of times $S_P$ is carried out on $x$ by $n$, and the resulting $S_P$ by $^x_n S_P$. $^x_n S_P$ can be called the relative value of $x$ to $P$ of $n^{th}$ order.
It can be easily seen $^x_n S_P$ can be found out upto a certain range. Since $^x_n S_P$ decreases with increase in $n$, after a certain $n$, $^x_n S_P$ will be less than $P$. Obviously with subsequent increase of $n$, $^x_n S_P$ will be the same since $^x S_P$ when $x < P$ is $x$. Thus the minimum value of $^x_n S_P$ for a certain $x$ and $P$, which is in the range $1$ and $P-1$. We shall call this value the absolute relative value of $P$ or in brief $^x A_P$.
Prop 1: - $^x A_P = ^{x+q(P-1)} A_P$. ($q \in W$)
Proof: -
Let $x = a_0 P^n + a_1 P^{n-1} + \dots + a_n$.
$\therefore x+P-1 = a_0 P^n + \dots + P(a_{n-1}+1) + a_n - 1$ $(a_0 \dots a_n < P)$
Case 1: If $a_{n-1} + 1 < P$.
We have $^x S_P = \sum a_n$
and $^{x+P-1} S_P = a_0 + \dots + a_{n-1} + 1 + a_n - 1$
$= \sum a_n$
$\therefore ^x S_P = ^{x+P-1} S_P \Rightarrow ^x A_P = ^{x+P-1} A_P$.

---

Similarly, $^x A_P = ^{x+P-1} A_P = ^{x+2(P-1)} A_P \dots = ^{x+q(P-1)} A_P$.
Hence, proved.
Case 2 :- If $a_{n-1}+1 = P$.
$^{x+P-1} S_P = a_0 P^n + \dots + P(a_{n-2}+1) + a_{n-1}$
$^{x+P-1} S_P = a_0 + a_1 + \dots + a_{n-2} + 1 + a_{n-1}$
$= \sum a_n - a_{n-1}$
$= ^x S_P - (P-1)$ $(\because a_{n-1} = P-1)$
$\Rightarrow ^x S_P = ^{x+P-1} S_P + P-1 \dots (i)$
Again if $^{x+P-1} S_P = a_0 P^m + \dots + P(a_{m-1}) + a_m$
where $a_{m-1} < P-1$, then eq^n (i) is true. Otherwise we have to resort to $^x_2 S_P$ and so on. Since for $^x A_P$, Coefficient of $P$ is $0$, i.e. $< P-1$, we have $^x A_P = ^{x+P-1} A_P$ from eq^n (i). Hence, proved. $\Rightarrow ^x A_P = ^{x+q(P-1)} A_P$.

Note 1: If $P=2$, $^x A_P = 1$. $\therefore$ the range 1 and $P-1$, i.e. 1 coincide in this case.
Note 2: For $^x S_P$ to be equal to $^{x+(P-1)} S_P$, the general condition is in the formation of $x$ in $S_P$, coefficient of $P$ must be less than $P-1$.

Case 3: If $a_n = 0$, we have
$x+P-1 = a_0 P^n + \dots + P(a_{n-1}) + P-1$
$= a_0 P^n + \dots + P a_{n-1} + P-1$
$\therefore ^{x+P-1} S_P = ^x S_P + P-1$.
Similar proof as in case 2, follows.
Hence, $^x A_P = ^{x+P-1} A_P = \dots ^{x+q(P-1)} A_P$ for all cases. Proved.

**Note:** - General condition for $^xS_p$, $^xS_{p^2} \dots ^xS_{p^n}$.
In the formation of $^x_{n-1}S_p$, coefficient of $P$ must be less than $P-1$ and the constant must be greater than 0. For $^x_nS_p$ to be $^x_{n-1}S_p$, formation of $x$ is to be considered. $* x = ^xS_p$ in real sense.

**Corr:** If $x$ is a low multiple of $P-1$, $^xS_p = ^{2x}S_p = ^{3x}S_p = \dots = ^{qx}S_p$, for $q \le (\frac{P-1}{x})^2$
It is clear, that $x \le (P-1)^2$.
**Proof:** Let $x = k(P-1)$, $1 \le k < P-1$
$\therefore x < P^2 - 2P + 1 < P(P-2) + 1$
i.e. coefficient of $P < P-1$ and constant $> 0$
$\therefore x = P(k-1) + P-k$
$\because (k < P-1)$, we have $k-1 < P-1$ and $P-k > 0$
$\therefore ^xS_p = ^{x+P-1}S_p$.
Again, we have $qx = qk(P-1)$
$= P(qk-1) + P-qk \dots (i)$
For, $q \le (\frac{P-1}{k})^2$, we have
**From (i)**,
$\Rightarrow qk \le P(qk-1) + P - (\frac{P-1}{k})^2 \times \frac{k}{P-1}$
$\Rightarrow qk \le P(P-1)^2 \frac{k}{P-1} + (P-1)$
$\Rightarrow qk \le P(P-2) + 1$
$\Rightarrow qk \le P(P-2) + 1$, i.e.
coefficient of $P < P-1$ and constant $\ge 1 > 0$.
Hence, proved.

---

For e.g. $12 = F(24) \therefore$ For $q$ in the range $1, 6$
$^{24q}S_{13} = 12$.
$qxS_p = qk-1 + P-qk = P-1$
We also have $^xS_p = ^xA_p$.

**If $x = q(P-1)$, finding $^xS_p$ and $^xA_p$.**
Let $x = q(P-1)$
$= Pq - q$ the coefficients
$= P(q-k) + kP - q$ (To make it positive and $< P$)
$\therefore 0 \le kP - q < P$
$\Rightarrow P(R-1) \le q \le PR$
$\therefore k-1 = q \oslash_P \Rightarrow k = ^q\oslash_p + 1$
Now let $q \oslash_p = k'$
$\therefore x = P(q-k) + kP-q$
$= P^2 k' + P(q-k-k'P) + kP-q$
Again, say $k' \oslash_p = k'' \Rightarrow ^k\oslash_{p^2} = k''$
then $x = P^3 k'' + P^2(k'-k''P) + P(q-k-k'P) + kP-q$
and so on upto $P^n k^{(n-1)}$ such that $k^{(n-1)} < P$
$\therefore ^xS_p = \text{Sum of coefficients}$
$= kP - q + q - k - k'P + k' - k''P + k'' \dots$
$= k(P-1) - k'(P-1) - k''(P-1) - \dots$
$= (P-1)(k-k'-k''-\dots)$
$= (P-1)(k - ^qk_{\oslash_p} - ^qk_{\oslash_{p^2}} - \dots)$
where $k = ^q\oslash_p + 1$
$\therefore$ If $P-1 = F(x)$, $P-1 = F(^xS_p) = \dots = F(^xA_p)$
But $1 \le ^xA_p < P$. In this range only $P-1$ is a multiple of $P-1$. $\therefore$ If $P-1 = F(x)$
$^xA_p = P-1$

**Finding $^xA_p$ for any $x$.**
We know, $^xA_p = ^{x-q(P-1)}A_p = \dots = ^{x-^x\oslash_{(P-1)}(P-1)}A_p$
But when $x - q(P-1) < P$,
which is equal to $^xR_{P-1}$. But when $^xR_{P-1} = 0$
i.e., $P-1 = F(x)$, $\therefore ^xA_p$ cannot be $0$, it is equal to $(P-1)$, which was obtained earlier.
i.e., when $P-1 \neq F(x)$, $^xA_p = ^xR_{P-1}$
and $P-1 = F(x)$, $^xA_p = P-1$. As such $^xA_p = P-1 \cdot ^{P-1}F(0)$

**Important:** If $x$ and $y$ are two nos., then
**Proof:** $^{x \pm y}A_p = (^xA_p \pm ^yA_p)A_p$
$^{x \pm y}A_p = ^{x \pm y}R_{P-1} = (^xR_{P-1} \pm ^yR_{P-1})_{R_{P-1}}$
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
$0 \le kP + a_n - q < P$, whence $k = ^q\oslash_P - ^a\oslash_P + 1$
let $x+q(P-1) = y$

---

$\therefore y = a_0 P^n + \dots + a_{n-2}P^2 + P(a_{n-1}+q-k) + kP + a_n - q$
Now let $a_{n-1}+q-k = ^q\oslash_P = k'$. Then we have
$y = a_0 P^k + \dots + P^2(a_{n-2}+k') + P(a_{n-1}+q-k-k'P)$
$+ kP + a_n - q$
Similarly if $a_{n-2}+k' \oslash_P = k''$, we have
$y = a_0 P^k + \dots + P^3(a_{n-3}+k'') + P^2(a_{n-2}+k'-k''P)$
$+ P(a_{n-1}+q-k-k'P) + kP + a_n - q$
and so on until $a_{n-m} + k^{(m-1)} < P$
$\therefore ^yS_p = kP + a_n - q + a_{n-1} + q - k - k'P + a_{n-2} + k' - k''P + \dots$
$k'' - k'''P + k''' - \dots$
$= k(P-1) - k'(P-1) - k''(P-1) - \dots$
$+ a_n + a_{n-1} + \dots$
$= (P-1)(k - k' - k'' - \dots) + ^xS_p$
where $k = ^q\oslash_P + 1$, $k' = ^{a_{n-1}+q-k}\oslash_P$, $k'' = ^{a_{n-2}+k'}\oslash_P$
$k''' = ^{a_{n-3}+k''}\oslash_P$ and so on.

Now if $x < P$, $a_n = x$, $a_{n-1} = \dots = a_0 = 0$
$\therefore ^{x+q(P-1)}S_p = ^xS_p + (P-1)(k-k'-k''-\dots)$
where $k = ^{q-x}\oslash_P + 1$, $k' = ^{q-k}\oslash_P$, $k'' = ^{k'}\oslash_P$, $k''' = ^{k''-k'''P}\oslash_P$
and so on.
$^{x+q(P-1)}S_p = x + (P-1) (k - ^qk_{\oslash_p} - ^qk_{\oslash_{p^2}} - \dots)$
$(\because ^xS_p = x, \text{when } x < P)$

**Condition for $^xS_p$ to be equal to $^xA_p$.**
Let $^xA_p = y$. $\therefore$ Then $q = \frac{x-y}{P-1}$
Then if $^xS_p = y + (P-1)(k - ^qk_{\oslash_p} - ^qk_{\oslash_{p^2}} - \dots)$

If $^xS_p = ^xA_p = y$, we have
$(P-1)(k - ^qk_{\oslash_p} - ^qk_{\oslash_{p^2}} - \dots) = 0$
$\Rightarrow k = ^qk_{\oslash_p} + ^qk_{\oslash_{p^2}} + \dots$
$= ^qE_{\oslash_{12-k}}$
where $q = ^x\oslash_{P-1}$ $^x\oslash_{P-1} (\frac{a_n-k}{P}) = k'$
and $k = ^{a_n-q}\oslash_P + 1$
**Note:** If $q < ^xA_p$, $^qxA_p < P$. we have
$q < P$ and $^xA_p - q < P$. $\therefore ^{q-^xA_p}\oslash_P = -1$
$\therefore k=0$
Again since $^qE_{\oslash_{12-k}}$ is where $q < P$
$^{P}\oslash_{12-k} = 0$ ($\because P$ is prime)
$\therefore k = ^qE_{\oslash_{12-k}} = 0$
This implies that if $^x\oslash_{P-1} < ^xR_{P-1}$ then $^xS_p = ^xA_p$ always.
If $P-1 = F(x-y)$, then let $q_1 = ^x\oslash_{P-1}$, $q_2 = ^y\oslash_{P-1}$
and $^xA_p = ^yA_p$. Then we have $^xS_p = a + (P-1) (k_1 - ^qE_{1 \oslash_{12-k}})$
$= a + (P-1)(k_1 - ^PF_{E_{|q_1-k_1|}})$
and $^yS_p = a + (P-1)(k_2 - ^PF_{|q_2-k_2|})$
$\therefore ^xS_p - ^yS_p = (P-1)(k_1 - k_2 - (^PF_{|q_1-k_1|} - ^PF_{|q_2-k_2|}))$
$\Rightarrow ^xS_p = ^yS_p + (P-1) (k_1 - k_2 - ^PF_{|q_1-k_1| \over |q_2-k_2|})$
where $q_1 = ^x\oslash_{P-1}$, $k_1 = ^{q_1-^a\oslash_P+1}\oslash_P$
$q_2 = ^y\oslash_{P-1}$, $k_2 = ^{q_2-^a\oslash_P+1}\oslash_P$
and $P-1 = F(x-y)$
So if $^xS_p = ^yS_p$, it implies $k_1 - k_2 = ^PF_{|q_1-k_1| \over |q_2-k_2|}$

---

When $^xA_p = P-1$, we get $^xS_p = P-1 + (P-1)(k - ^{q-k}E_{\oslash_{P-1}})$
$\Rightarrow ^xS_p = (P-1)(1 + k - ^PF_{|q-k|})$
where $q = ^x\oslash_{P-1}$ and $k = ^{^x\oslash_{P-1}-P}\oslash_{P} + 1$
1) $q = ^x\oslash_{P-1}$, $k = ^{^x\oslash_{P-1}-P}\oslash_{P} + 1$
2) $q = \frac{x}{P-1}-1$, $k = ^q\oslash_P$, say
$\Rightarrow q = t-1$, $k = ^t\oslash_P$, say
where $x = t(P-1)$
$\therefore ^xS_p = (P-1)(1 + ^t\oslash_P - ^PE_{|q-^t\oslash_P|})$
Now Let $^t\oslash_P (P-1) = y \Rightarrow ^{y}\oslash_{P-1} = ^t\oslash_P$
$\therefore ^xS_p = (P-1)(1 + ^{nt}Q_P - ^PE_{|^{nt}Q_P - 1 - ^{nt}Q_P|})$
$y S_p = (P-1)(1 + ^{nt}Q_P - ^PE_{|^{nt}Q_P - 1 - ^{nt}Q_P|})$
For $^yS_p$, $^tQ_p - ^PE_{|t - ^tQ_p|} = ^{nt}Q_p - ^PF_{|nt - ^{nt}Q_p|}$
$\Rightarrow ^PE_{|nt - ^{nt}Q_p|} \over |t - ^tQ_p|} = ^{nt}Q_p - ^tQ_p$
$\Rightarrow q-k = \frac{x-a}{P-1} - \frac{x-a}{P-1} \cdot a - R$ No
$= \frac{x-a}{P-1} - ^{x-a \over P-1}Q_P - 1$
$= \frac{x-a}{P-1} - \frac{\frac{x-a}{P-1} - a(P-1) - R(P-1)}{P} - 1$
$= \frac{x-a}{P-1} - \frac{x-a-a(P-1)-R(P-1)}{P(P-1)} - 1$
$= \frac{xP - aP - x + a + a(P-1) + R(P-1) - P(P-1)}{P(P-1)}$
$= \frac{x(P-1) - (P-1)(P+R)}{P(P-1)} = \frac{x-(P+R)}{P} \therefore r < P \Rightarrow P > r < P$

$\Rightarrow q_k = ^x\oslash_P$
$\Rightarrow ^x\oslash_{P-1} - k = ^x\oslash_P$
$\Rightarrow k = ^x\oslash_{P-1} - ^x\oslash_P$
$\therefore ^xS_p = a + (P-1) (^x\oslash_{P-1} - ^x\oslash_P - ^PE_{|^{x}\oslash_P|})$
$= a + (P-1) (^x\oslash_{P-1} - ^x\oslash_P)$
We can obtain it thus too: -
We know $^PE_{x!} = \frac{x - ^xS_p}{P-1}$
$\Rightarrow ^xS_p = x - (P-1)(^PE_{x!})$
$\Rightarrow ^xS_p = a + x - a - (P-1)(^PE_{x!})$
$= a + (P-1)(\frac{x-a}{P-1} - ^PE_{x!})$
$= a + (P-1)(^x\oslash_{P-1} - ^PE_{x!}) \dots (i)$
Let $x > y$, then, Again, if $P-1 = F(x-y)$, $^xA_p = ^yA_p = a$
$^yS_p = a + (P-1)(^y\oslash_{P-1} - ^PE_{y!})$ (ii)
Sub (ii) from (i), $^xS_p - ^yS_p = (P-1)(^x\oslash_{P-1} - ^y\oslash_{P-1} - (^PE_{x!} - ^PE_{y!}))$
if $^xS_p = ^yS_p$, it implies that
$^x\oslash_{P-1} - ^y\oslash_{P-1} = ^P E_{x! \over y!}$
$\Rightarrow ^{x-y}\oslash_{P-1} = ^P E_{x! \over y!}$ ($\because P-1 = F(x-y)$)
$\Rightarrow \frac{x-y}{P-1} = ^P E_{x! \over y!}$

Now, $^xS_p = a + (P-1)(^x\oslash_{P-1} - ^PE_{x!})$
$^xS_{p^2} = a + (P-1)(^x\oslash_{P-1} - ^PE_{x!}) \oslash_{P}$
$= a + (P-1)(^x\oslash_{P-1} \oslash_{P} - ^PE_{x!} \oslash_{P})$ ($\because ^xS_p \oslash_{P} + ^PE_{x!}$)
$= a + (P-1)(^x\oslash_{P-1} - ^PE_{x!} \oslash_{P})$ NO
Similarly, $^xS_p = a + (P-1)(^x\oslash_{P-1} - ^PE_{x!} \dots \dots \dots \text{ from } i)$

---

Now after certain $n$, $^x_nS_p = a$.
$^x\oslash_{P-1} = ^P E_{x!} + \sum ^x_nS_p - \dots - n(^xS_p)$
when $^x_nS_p = a$. $\sum ^x_nS_p = n \cdot a$
When $^nS_p = a$, $^x\oslash_{P-1} - ^PE_{x!} = \sum ^n\oslash_{P^n}$

**Sum of all factors of a no.**
Let $a = P_1^{e_1} \cdot P_2^{e_2} \cdot \dots P_n^{e_n}$, $(P_1, P_2 \dots P_n) \in P$
let $S$ be the sum of all factors.
All factors of $P_1^{e_1}$ are $1, P_1, P_1^2 \dots P_1^{e_1}$
$\therefore$ let $S_1 = 1 + P_1 + P_1^2 + \dots + P_1^{e_1}$
$= \frac{P_1^{e_1+1} - 1}{P_1 - 1}$
Now when $a = P_1^{e_1} \cdot P_2^{e_2}$
all factors of $a$ are formed by joining all factors of $P_1^{e_1}$ with all factors of $P_2^{e_2}$. Hence they're $S_2 = \sum_{m=1, n=1}^{e_1, e_2} P_1^m P_2^n$
$= (1+P_1+\dots+P_1^{e_1})(1+P_2+\dots+P_2^{e_2})$
$= (\frac{P_1^{e_1+1}-1}{P_1-1}) (\frac{P_2^{e_2+1}-1}{P_2-1})$
In the same way, it can be proved that
$S = (\frac{P_1^{e_1+1}-1}{P_1-1})(\frac{P_2^{e_2+1}-1}{P_2-1}) \dots (\frac{P_n^{e_n+1}-1}{P_n-1})$

**Lets recall on the basic properties of the nos. that can be expressed as sum of two squares.** i.e. $m = a^2+b^2$.

1) If $m = a^2+b^2$, $n = c^2+d^2$ then
$mn = k_1^2 + k_2^2$
$= k_3^2 + k_4^2$
where $k_1 = ac+bd$, $k_2 = ad-bc$
$k_3 = ad+bc$, $k_4 = ac-bd$
i.e. if $m$ and $n$ are two nos. which can be represented as the sum of two squares, $mn$ can also be rep. as the sum of two squares in 2 ways.
In general, if $a_1, a_2, a_3, \dots, a_n$ are $n$ nos. being rep. by sum of two squares, $a_1 a_2 a_3 \dots a_n$ can also be rep. as that in $2^{n-1}$ ways. This is because, $a_1 a_2$ gives rise to 2 ways each of which combines to $a_3$ giving rise to $4=2^2$ ways. Similarly, $a_1 \dots a_n$ gives rise to $2^{n-1}$ ways.

2) Converse of (1).
If $m = a^2+b^2$, and $P$ is a prime factor of $m$. Then
$P = c^2+d^2$, $(c,d \in W)$
i.e. all prime factors of a sq. sum nos. are also sq. sum nos.
* $^PE_m$ must be odd.

**Proof of this property will be given later.**

3) If $m = a^2+b^2$, $(a,b) \in W$
then $2^n m = a_1^2+b_1^2$, $(a_1, b_1) \in W$
Proof: We know, $2 = 1^2+1^2$
$\therefore 2m = (a^2+b^2)(1^2+1^2)$
$= (a+b)^2 + (a-b)^2$ (from (i))
$= a_1^2+b_1^2$
Similarly, $2^2m = 2 \cdot 2m = 2(a_1^2+b_1^2)$
$= (a_1+b_1)^2 + (a_1-b_1)^2$
and so on. $\therefore 2^n m = a_n^2+b_n^2$, $(a_n, b_n) \in W$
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

6) If $m$ is an odd prime no. of the form $m=4k+1$, $k \in N$, then $m$ is a sq. sum no.
i.e. $m = a^2+b^2$, $(a,b) \in W$
Proof: $m = 4k+1$
$\Rightarrow 4 = F(m-1)$
$\therefore$ There are two nos. $a, b$ less than $m$ such that
$m = F(\frac{a^4-b^4}{a^2-b^2}) = F(a^2+b^2)$
$\therefore m = c^2+d^2$, $(c,d) \in W$ (from Prop(2))
Hence proved.

**Proof of Prop(2)**
let $m = Pq = a^2+b^2$
and $m = Pq$
where $P$ is a prime no., $n$ is odd and $P \neq F(q)$
$\Rightarrow m = P(p^{k-1} q)$
$\Rightarrow \frac{m}{P^{k-1}} = Pq \Rightarrow Pq = \frac{a^2+b^2}{P^{2k}}$, where $n=2k+1$
$\Rightarrow Pq = c^2+d^2$ (from Prop(5))
$\Rightarrow P = F(c^2+d^2)$

Now, let $n = c^2+d^2$
$\therefore$ There'll be a no. $k$ such that
$n = F(k^2+1)$ As proved in the earlier in this diary
$\Rightarrow P = F(k^2+1) = F(\frac{k^4-1}{k^2-1})$

---

$(kRp) N_p = 4$
But it can only happen if $4 = F(P-1)$
or, $P=4KH$, $K \in W$
Now $Pq = c^2+d^2$
If $q = r^2+s^2$
then we can easily find $P = a_1^2+b_1^2$
such that $a_1r + b_1s = c \dots (i)$
$a_1s - b_1r = d \dots (ii)$
Solving (i) and (ii), we can get $a_1$ and $b_1$.
So If $P$ is not a sq. sum no., $c^2+d^2$ is not too.

But both of them are of the form $4K+1$.
$\therefore$ So, we conclude, product of two nos. only one of which is a sq. sum is not a sq-sum no.
Again if Product of two nos. $P$ and $q$ is a sq. sum no. rep. in 2 ways, i.e.
$Pq = a^2+b^2$
$= c^2+d^2$, $a \neq c$, and $a \neq d$.
then $P$ is also a sq. sum no.
$\because$ If we assume, $a = mx+ny$, $b = my-nx$
$c = mn-xy$, $d = mx+ny$
we get, $\frac{a+c}{d-b} = \frac{m}{n}$ and $\frac{a+c}{b+d} = \frac{x}{y}$
$\therefore (\frac{a+c}{d-b})^2+1 = \frac{m^2+n^2}{n^2}$ and $(\frac{a+c}{b+d})^2+1 = \frac{x^2+y^2}{y^2}$
i.e. we find $P = m^2+n^2 = \text{sq-sum no.}$
$q = x^2+y^2 = \text{sq sum no.}$

Thus if $P$ and $q$ are not sq. sum no., but $Pq$ is so, $Pq$ can only be rep. in one way.
(Note: From now on, sq. sum nos. shall be symbolically written as $[S]_n$ where $n$ is the no. of ways).
$\therefore Pq = [S]_1$
Now let $r$ be an arbitrary no. such that
$r$ is a $[S]_1$.
$\therefore Pqr = [S]_2 \dots (i)$ ($\because$ Product of two $[S]_1$ is a $[S]_2$)
But $Pqr = P(qr)$ where $P \neq [S]$ and $q \neq [S]$.
$\therefore qr \neq [S]$ ($\because$ Product of $Pqr$ cant be $[S]_2$, (i) one $[S]$ and a but other can be either $[S]_0$ non $[S]$ is a or $[S]_1$ non $[S]$)
Thus the two results (i) and (ii) contradicts each other. Hence $P$ must be $[S]_1$.
$\therefore$ Thus every prime factor of a with an odd exponent in a $[S]$ is a $[S]_1$. Q.E.D.

**Corr:** No composite no. can be a $[S]_1$.
Proof: No composite no. with two or more prime factors having odd exp. can be $[S]_1$.
**Proof:** We know every P.F having odd exp. in $[S]$ is a $[S]_1$.
$\therefore$ Two or more P.F. when multiplied, gives $[S]_n$ where $n > 1$, $\therefore n \neq 1$.

---

$\therefore$ Two or more multiplied gives $[S]_n$.

## Probability Function
(Sequel of cond. f^n)

Lets consider a Relation set $R$
where $R = \{ (x,y) : x R_y \} \subseteq A \times B, x \in A, y \in B$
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
**Note:** $(R_f)_{A \times B}$ is also written in short as $R_f, f_R$ etc.
for simplicity.
* It is obvious that $0 \le f_n \le 1$.
$f=0$ when no element of $A$ can be related in $R$ with any element of $B$.
$f=1$, when all elements of $A$ can be related in $R$ with all elements of $B$.
In all other cases, $0 < f < 1$.
Sometimes when set $B$ is absent, $R$ is not a relation set but a single member set then $(R_f)_A$ is defined as the probability of the members of set $A$ to be a member of $R$.
Obviously,
$(R_f)_A = \frac{n(A \cap R)}{n(A)}$
$R_f$ is defined especially when $A, B$ contains finite no. of elements. For $n(A) = \infty$, $R_f=0$ for most of the times. But in some if $n(R)$ is finite but $n(A)n(B) = \infty$ then $P(R)=0$.

---

Cases, $R_f \neq 0$ and can be determined by taking the limit of $\frac{n(A \cap R)}{n(A)}$ when $n(A) \to \infty$.
Mathematically, $(R_f)_A = \text{lt}_{n(A) \to \infty} \frac{n(A \cap R)}{n(A)}$
for e.g. if $R = \{ x : x \in W, x \text{ is even} \}$
and $A = \{ x : x \in W \}$
Obviously $n(A) = \infty$
$(R_f)_A$ can be obtained by letting $n(A) = x$
$\Rightarrow$ Obviously, in $x$ elements, no. of even nos. $= \frac{x}{2}$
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
   then $(\sum R_{if})_C = 1$
   or $n(C \cap R_1) + n(C \cap R_2) + \dots + n(C \cap R_n) = n(C)$

   for e.g. let $R_1 = \{ (x,y) : x = y \}$
   $R_2 = \{ (x,y) : x > y \}$
   $R_3 = \{ (x,y) : x < y \}$
   $R_1 \cup R_2 \cup R_3 = R_u$

   let $A = \{ 1, 2, 3, 4, 5 \}$
   $B = \{ 2, 4, 6, 8, 10 \}$
   $\therefore (R_{1f})_C = \frac{2}{25} = 0.08$
   $(R_{2f})_C = \frac{4}{25} = 0.16$
   $(R_{3f})_C = \frac{19}{25} = 0.76$
   Obviously $(R_{1f})_C + (R_{2f})_C + (R_{3f})_C = 1 = (R_u)_f$

---

$(R_f)_{A \times B}$ can be obtained using determinant function considering single one element each from the sets $A$ and $B$.
Mathematically, $(R_f)_{A \times B} = \frac{n((A \times B) \cap R)}{n(A) \cdot n(B)} = \frac{\sum_{i=1}^{n(A)} \sum_{j=1}^{n(B)} (A_i R B_j)_f}{n(A) \cdot n(B)}$

**Note:** $\bar{R} \subseteq A \times B$
$\therefore P(R) = \frac{n(R)}{n(A) \cdot n(B)}$

1) $P(R_1 \&\& R_2 \&\& \dots \&\& R_n)$ where $R_1, \dots, R_n$ are mutually independent events
   $= P(R_1) \cdot \dots \cdot P(R_n)$

2) $P(R_1 || R_2 || \dots || R_n) = 1 - (1-P(R_1))(1-P(R_2))\dots(1-P(R_n))$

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
Thus $a$ and $b$ are the extreme possible values of $k$ and the interval $[a,b]$ or $[b,a]$ is called the general range of $k$ interval of $k$.
If $P(A)=0$ or $P(R)=1$ is not possible for a certain relation, the range of $k$ is $(a,b]$ or $[a,b)$ or $(a,b)$.
**Note:** $P(x \in Q) = P(x \in R) = \sum_{n=0}^{\infty} P(x \cdot (10^n-1) \in Z)$
rational no set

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
Thus for an elementary variable sample space $P(A)$ is same as the determinant function of $B$ where $A = "S \subseteq B"$
But $P(A) = \frac{n(B \cap S)}{n(S)}$ is true for all $S$.
When $S$ is a variable sample space $P(A)$ can be found $P(A)$ is also a variable and
$\therefore f(A) = m + P(A) \cdot (n-m) \dots (i)$ (is called a probability eq^n)
$= m(1-P(A)) + n P(A)$
$= m P(A^c) + n P(A)$
$= m P(\bar{A}) + n P(A)$

**Variable Set -**
Thus a variable set $A$ is a set such that all of its members are not constants, i.e. at least one of the members is a variable.
If $n(A)$ is the no. of elements in a set out of which $n$ elements are variable, then $n$ is called the degree of variety of the set and $n$ is called the Variancy. Evidently $n(A)$ for an elementary variable, degree of variety = Variancy = 1.
Denoted by $d_A$

If variancy (denoted by $V_A$) = 1, $A$ is called a pure variable set, if $0 < V_A < 1$, $A$ is called impure variable set and if $V_A=0$, $A$ is called a constant set.
If $A$ is an infinite set, $n(A) = \infty$.
$V_A = 0$, or $A$ is not a variable set.
Note :- Although an element of a variable set is a variable, it does not imply it can attain any value. In fact it can attain values only which satisfy the condition of the set.
2) In this chapter we will consider a variable set to be pure variable unless otherwise mentioned.
3) If $n(A)$ is a variable, $A$ is also a variable set.
If $S$ is a variable sample space, all the events connected to $S$ are also variable events.

**Illustration of a probability eq^n :-**
We know coprime tendency of $n$ is no. of relatively prime nos. of $n$ less than $n$.
Now if $S$ is a set of all natural nos. from $1$ to $n$ and $A$ is an event such that "HCF of $x$ and $n$ is 1", $x \in S$, then obviously, $C_n = n(A)$.
$= \frac{n(A)}{n(S)} \cdot n(S)$
$= P(A) \cdot n$ ($\because n(S)=n$)
$* d_A = V_A \cdot n(A)$

---

This is of the form $k = m P(A) + n P(A^c)$ where $k=C_n$, $m=n$ and $n=0$.
Again since we know, $1$ and $n-1$ are always coprime to $n$, hence if we define $S$ as the set of natural nos. from $2$ to $n-2$, then
$C_n = 2 + P(A)(n-3)$
or $C_{n+1} = 3 P(A^c) + n \cdot P(A)$
Here $k = C_{n+1}$, $m=k$, $n=3$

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
   Here dependency f^n ($D_f$) of $A_m$, $m \ge 2$ is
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
   $\therefore A_5$ doesn't satisfy $C$. Also, $A_6 = A_8 = \dots = A_{2m} = 3$ and $A_7 = A_9 = \dots = A_{2m+1} = 0$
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

---

If we know, $q^{\frac{P-1}{2}} R_p$ when $q$ is odd prime,
and knowing, $2^{\frac{P-1}{2}} R_p = (-1)^{\frac{P^2-1}{8}}$, we can easily find $m^{\frac{P-1}{2}} R_p$ where $m$ is composite.
If $m = P_1^{e_1} \cdot P_2^{e_2} \dots P_n^{e_n}$ and $P_r^{\frac{P-1}{2}} R_p = R_{4r}$ then, we have
$m^{\frac{P-1}{2}} R_p = R_{4_1}^{e_1} R_{4_2}^{e_2} \dots R_{4_n}^{e_n}$

By the above formula, we can find that
$5^{\frac{P-1}{2}} R_p = 1$ when $^PR_{10} = 1$ or $-1$.
In the F-series, $P = F(F_{P-1})$ when $^PR_{10} = 1$ or $-1$ i.e. $^PR_{10} = \pm 1$
$\Rightarrow F(F_{P+1})$, when $^PR_{10} \neq \pm 1$


$t = [ (-1)^{\frac{n(q-1)}{4}} \pm \frac{8 P \sum_{k=1}^q a_k + (q-1)(3q-1)}{8q} ]$, if $q$ is odd
$= [ (-1)^{\frac{n(q-1)}{4}} q^{\pm \frac{8 P \sum a_k - 5q(q-2)}{8q}} ]$, if $q$ is even

i) If $q = F(P-1)$, $a_r = r$.
   So as a special case,
   $t = (-1)^{n(q-1) \pm (\frac{q-1}{2}) [\frac{(p-1)}{2q} (\frac{q+1}{2}) + 1]}$, if $q$ is odd
   $= (-1)^{n(q-1) \pm \frac{q-2}{8} (P-5)}$, if $q$ is even.

ii) If $q = F(P+1)$, $a_r = q-r$
    $t = (-1)^{n(q-1) \pm \frac{(q-2)(3P-5)}{8}}$, if $q$ is even
    $= (-1)^{n(q-1) \pm \frac{(P+1)(q-1)(3q-1)}{8q}}$, if $q$ is odd.

**Ultimate formula for $q^{\frac{P-1}{2}} R_p$ where $q$ is odd prime**
If $^P R_q = r$ and $a$ be a no. $< q$ such that $q = F(ar-1)$
then let $a_1, a_2, a_3, \dots, a_{q-1}$ be the multiple $r$-series of $a$ w.r.t $q$.
then, $q^{\frac{P-1}{2}} R_p = (-1)^{\frac{(q-1)(P-1)}{2} + \frac{(q-1) \sum a_i}{q} + S-1}$
where, $S = \sum_{i=1}^{q-1} a_i$

**Without proof.**

---

We notice that, $q = F(a_1 P - 1)$
$\Rightarrow F(a_1 r P - r)$
But $q = F(a r P - r) \Rightarrow a_1 r R_q$
$\therefore a_1, a_2, \dots, a_{q-1}$ is the multiple $R$ series of $a_1$ w.r.t $q$.
Again $a_r + a_{q-r} = q$
if $q$ is odd $\frac{a_r P-r}{q} + \frac{a_{q-r} P - (q-r)}{q}$
$= P-1$
$\because$ Denom. of R.H.S becomes,
$\prod_{r=1}^{\frac{q-1}{2}} [\frac{a_r P-r}{q}] [\frac{a_{q-r} P - (q-r)}{q}]$ (if $q$ is odd)
and, $(\prod_{r=1}^{\frac{q-2}{2}} [\frac{a_r P-r}{q}] [\frac{a_{q-r} P - (q-r)}{q}]) [\frac{a_{q/2} P - q/2}{q}]$ (if $q$ is even)
$\therefore \text{In } []_R, RHS denom = (-1)^{\sum_{n=1}^{\frac{q-1}{2}} a_r P - r} \dots$ (if $q$ is odd)
$= (-1)^{\sum_{n=1}^{q-1} \frac{a_n P-r}{2} - 1 \cdot \frac{P-1}{2}}$ if even.

On further simplifications and combining with (i), we'll get
$[q^{q_n}]_p = [ t^{2n} \frac{a_1 P-1}{q} - n \frac{a_2 P-2}{q} - n \dots \frac{a_{q-1} P-(q-1)}{q} - n ]$
where,
$* [a]_R$ signifies $a R_p$

Let $a < q \le P$ and let $q = F(a P-1)$ where $1 \le a_1 < q$
Now let $a_n \le \frac{a_1 P-1}{q}$
$\therefore [\frac{a_1 P-1}{q} - n] = [\frac{a_1 P-1}{q} - \frac{(\frac{a_1 P-1}{q}) (\frac{a_1 P - (1+q)}{q}) \dots (\frac{a_1 P - (q(n-1)+1)}{q})}{n!}]$
Within remainder []s w.r.t $P$, we have
$[\frac{a_1 P-1}{q} - n] = (-1)^n q^n [ \frac{1 \cdot (1+q)(1+2q) \dots (1+q(n-1))}{q^n} ]$
Similarly, if $q = F(a_2 P-2) = F(a_3 P-3) \dots = F(a_{q-1} P-(q-1))$,
We can similarly get for $(a_r P-r)$, $1 \le r \le q$
$[\frac{a_r P-r}{q} - n] = \frac{(-1)^n q^n [r(r+q)\dots(r+q(n-1))]}{q^n}$
Multiplying all of them, we get after simplifying
$(-q)^{n(q-1)} \frac{[ \frac{a_1 P-1}{q} - n \dots \frac{a_{q-1} P-(q-1)}{q} - n ]}{(1 \cdot 2 \dots q-1) (q+1)(q+2) \dots (q(n-1)+1)}$
$\Rightarrow [q^{qn}] = (-1)^{qn} \frac{[\frac{a_1 P-1}{q} \dots \frac{a_{q-1} P-(q-1)}{q}]}{\lfloor n \lfloor \frac{a_1 P-1}{q} \dots \lfloor \frac{a_{q-1} P-(q-1)}{q}}$ (1)

---

If $y$ is maxima or minima
$\frac{dy}{dk} = 0$
$\therefore r \frac{km+a}{k} \dots k=a$
$c = (r+1)k$
Again $\frac{d^2 y}{dk^2} = (rm)(r+1)^{m-1} (m-1) (\frac{k^{m-2}}{r} + r a^{m-2}) \ge 0$
$y$ is minimum at $a=k$
$\therefore$ Minimum value of $y = (kr+a)^m$ or $c = k(r+1) = kr+a$
$y \ge (kr+a)^m$
or, $(r+1)^{m-1} (rk^m+a^m) \ge (kr+a)^m$
Now, $\because k^m \le k_1$ and $k_2 = k_1^{1/m}$
$\therefore k_1(r k_1^{1/m} + a) \le (r+1)^{m-1} (r k_2 + a^m) \le (r+1)^{m-1} (r k_1 + a)$
Hence $P(r+1)$ is true.
* $a \frac{d^2y}{dk^2} = r(r+1)^{m-1} (k^{m-2} + r a^{m-2}) m(m-1)$
$RHS > 0$ if $m(m-1) > 0$
i.e. $m < 0$ or $m > 1$
i.e. $m \notin (0,1)$
Now, $P(0) = \sum_{a=1}^{r} a_k^0 = \frac{n}{n} = 1$
$RHS = (\frac{\sum a_k}{n})^0 = 1 \therefore LHS \ge RHS$
$\therefore P(0)$ is true. Hence $P(n)$ is true for all $n \in N$.

We can easily verify that in this case
$\frac{T_n}{T_{n-1}} = \frac{\sum b m k^n}{\sum b m k^{n-1}} = k$
$\therefore <T_n>$ is a Geometric progression with common ratio $k$ and first term $\sum b m$.

To prove $P(k): \frac{\sum_{a=1}^{n} a_k^m}{n} \ge (\frac{\sum_{a=1}^{n} a_k}{n})^m$ if $m \notin (0,1)$
Let $P(n)$ be true $\sum_{a=1}^{n} a_k^m \ge (\frac{\sum_{k=1}^{n} a_k}{n})^m$
Let $LHS = k_1$, $RHS = k_2$, $\therefore k_1 \ge k_2$
$\therefore P(r+1): \frac{r k_1 + a^m}{r+1} \ge (\frac{r k_2^{1/m} + a}{r+1})^m$ where $a = a_{n+1}$
$\Rightarrow (r+1)^{m-1} (r k_1 + a^m) > (r k_2^{1/m} + a)^m$
Let $k_2^{1/m} = k \therefore k^m \le k_1$ if
let $y = (r k^m + a^m)$ and $c = rk+a$ is constant as $a$ varies
$\therefore a = c-rk$
$\therefore \frac{dy}{dk} = (r+1)^{m-2} (m r k^{m-1} - r m a^{m-1})$
$= r m (r+1)^{m-2} (k^{m-1} - a^{m-1})$

---

Now $(\sum_{a=1}^{r} P) (\sum_{a=1}^{k} q)$
$= \sum_{a=1}^{r} (P \sum_{b=1}^{k} q)$
where $a$ is independent of $b$ and $q$ is independent of $a$.
LHS The eq^n becomes
$\sum_{m=1}^{r} (b_m k_m^{n-1} \sum_{a=1}^{n} b_a k_a^n (n k_a) - \sum_{m=1}^{r} (b_m k_m^n \sum_{a=1}^{n} b_a k_a^{n-1} (n k_a)$
$= 0$
(where $a \rightarrow m$ is indep.)
From now on symbols for independence is $a = I(b)$. let $b_a n k_a = c_a$
$\Rightarrow \sum_{m=1}^{r} (b_m k_m^{n-1} (\sum_{a=1}^{n} c_a k_a^n - k_m \sum_{a=1}^{n} c_a k_a^{n-1}))$
$\Rightarrow \sum_{m=1}^{r} (b_m k_m^{n-1} (\sum_{a=1}^{n} c_a k_a^{n-1} (k_a - k_m))) = 0$
For this to be true it must be that $k_a = k_m$.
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
$\Rightarrow (\sum b_m k_m^{n-1}) (\sum b_m k_m^n (n k_m)) - (\sum b_m k_m^n) (\sum b_m k_m^{n-1} (n k_m))$
$= 0$

---

If the series an additional $f(n)$ is added to each term, i.e.
$T_n = \sum_{m=1}^{r} a_m T_{n-m} + f(n)$
Then $T_n = \sum b_m k_m^n + R_n$
where $R_n = f(n) T_1 + f(n-1) T_2 + \dots + f(1) T_n$
$= \sum_{m=1}^{n} T_m f(n+1-m)$
$= \sum_{m=1}^{n} f(n+1-m) \sum_{a=1}^{r} b_a k_a^m$
$\therefore T_n = \sum_{m=1}^{r} b_m k_m^n + \sum_{m=1}^{n} (f(n+1-m) \sum_{a=1}^{r} b_a k_a^m)$
If $f(n) = a = \text{Constant}$
then $T_n = \sum b_m k_m^n + \sum_{m=1}^{n} a \sum_{p=1}^{r} b_p k_p^m$
$\therefore T_n - T_{n-1} = \sum b_m k_m^n - \sum b_m k_m^{n-1} + a \sum_{p=1}^{r} b_p k_p^n$
$= \sum b_m k_m^{n-1} (k_m - 1) + a \sum_{p=1}^{r} b_p k_p^n$
$= \sum b_m k_m^{n-1} (k_m(1+a) - 1)$

$$
\therefore x = \lim_{n \to \infty} \frac{b_1 k_1^n + b_2 k_2^n + \dots + b_r k_r^n}{b_1 k_1^{n-1} + b_2 k_2^{n-1} + \dots + b_r k_r^{n-1}}
$$

Applying L.H. Limit
$n \to \infty$
$$
= \frac{b_1 + b_2 (\frac{k_2}{k_1})^n + \dots + b_r (\frac{k_r}{k_1})^n}{b_1 + b_2 (\frac{k_2}{k_1})^{n-1} + \dots + b_r (\frac{k_r}{k_1})^{n-1}}
$$

App. L'Hospitals theorem, we get
$$
x = k_1 \lim_{h \to \infty} \frac{C_1 (\frac{k_2}{k_1})^n + \dots + C_{r-1} (\frac{k_r}{k_1})^n}{C_1 (\frac{k_2}{k_1})^{n-1} + \dots + C_{r-1} (\frac{k_r}{k_1})^{n-1}}
$$
where, $C_{r-1} = b_{r+1} \ln(\frac{k_{r+1}}{k_1})$

Or,
$$
k = k_1 \cdot \frac{k_2}{k_1} \lim_{h \to \infty} \frac{C_1 + C_2 (\frac{k_3}{k_2})^n + \dots + C_{r-1} (\frac{k_r}{k_2})^n}{C_1 + C_2 (\frac{k_3}{k_2})^{n-1} + \dots + C_{r-1} (\frac{k_r}{k_2})^{n-1}}
$$

Again applying L'Hosp. theorem and continuing the same process, we'll get finally
$$
x = k_r
$$
$$
\therefore \lim_{n \to \infty} \frac{T_n}{T_{n-1}} = k_m \quad \text{where } 1 \le m \le r
$$
since $m$ has no preference.

---

This is a polynomial in $k_m$ of degree $r$. and has $r$ solutions as $k_1, k_2, \dots, k_r$.
We have,
$$
a_1 = k_1 + k_2 + \dots + k_r = \sum k_m
$$
$$
-a_2 = k_1 k_2 + k_2 k_3 + \dots = \sum k_m k_n
$$
$$
a_3 = \sum k_m k_n k_p
$$
and soon.

In general,
$$
a_m = (-1)^{m-1} \sum k_m k_n \dots k_m
$$

The values $b_1, b_2, \dots b_r$ determines the first $r$ terms of the series. Since $b$'s are $r$ in no. $r$ terms are required to know the whole series definite values of $b$'s and hence the whole series. Thus we can say that the series depends on the values of $r$ terms and hence it is a series with $r$ being the degree of dependency.
Always it may be noted that $k$ may not be real. For e.g. if $a_1, a_2, \dots a_r$ are given, $k_1, \dots, k_r$ are the soln's of eq^n
$$
k^r - a_1 k^{r-1} - a_2 k^{r-2} - \dots - a_r = 0
$$
and may not be real.

$\lim_{n \to \infty} \frac{T_n}{T_{n-1}}$ is a def exists - let us find it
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
\therefore \sum_{m=1}^{r} k_m^{n-r} (a_r + a_{r-1} k_m + \dots a_1 k_m^{r-1} - k_m^r) = 0 \dots (i)
$$

Since (i) is an identity and independent of $n$, we must have
$$
a_r + a_{r-1} k_m + \dots + a_1 k_m^{r-1} - k_m^r = 0
$$

---

Obviously $\prod (b_n)$ depend on $n$.
if $n=2$, we got it
for $n=3$, it is as $t [\frac{a}{P_1} - 1] [\frac{a}{P_2} - 1] [\frac{a}{P_3} - 1]$
$$
[\frac{a}{P_1 P_2} - 1] [\frac{a}{P_2 P_3} - 1] [\frac{a}{P_1 P_3} - 1]
$$
and so on.
Formula for $^bC_a$ (with accuracy (potential))
Let $a = P_1^{e_1} P_2^{e_2} \dots P_n^{e_n}$
and $k = ^bC_a$
= union of multiples of $P_1, P_2 \dots P_n$ $\le b$
Let $A_r = \text{multiples of } P_r \le b$
where $1 \le r \le n$

and $B = A_1 \cup A_2 \cup \dots A_n$
So $n(B) = b-k$
Now $n(A_r) = [\frac{b}{P_r}]$

$$
n(B) = \sum_{k=1}^{n} (\sum (-1)^{k-1} [\frac{b}{P_{m_1} P_{m_2} \dots P_{m_k}}])
$$

If $P_1 P_2 \dots P_n = F(b)$
then,
$$
k = b (1 - \frac{1}{P_1}) (1 - \frac{1}{P_2}) \dots (1 - \frac{1}{P_n})
$$

If $B = A_1 \cup A_2 \cup \dots \cup A_n$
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

Anyway, so $(\frac{a-k}{k \cdot \prod(B_r)}) = (a-1)$
or $(\frac{|a-2}{k \cdot \prod(B_r)}) R_a = 1$
$\therefore$ R.H.S = 1, hence L.H.S must not have any multiples of $P_1$ to $P_n$
$\therefore \frac{|a-2}{k} R_a = (\frac{\prod(B_r)}{k_1}) R_a$

where for any $1 \le r \le n$,
$P_r \neq F(L.H.S)$
$\neq F(R.H.S)$

---

Now $R_b = a-1$
$(\because \frac{m}{N_a} = b \Rightarrow R_b = a-1)$
$\therefore (R_1 R_2 \dots R_b) = (a-1)$
Here $(^n R_a \text{ is written as } (n))$
Now, $R_1$ to $R_b$ contains all nos. from 1 to $a-1$ which are coprime to $a$.
$\therefore \prod (R_r) = \frac{|a-1}{k}$
where $k$ is the product of all nos. from 1 to $a-1$ which are not coprime to $a$.
Obviously, they'll contain multiples of $P_1, P_2, \dots P_n$ present without repetitions.
Now, we know, if $n=2$, then
$k = (P_1 \cdot 2P_1 \dots (\frac{a}{P_1}-1)P_1) (P_2 \cdot 2P_2 \dots (\frac{a}{P_2}-1)P_2)$
$$
(P_1 P_2, 2 P_1 P_2, \dots (\frac{a}{P_1 P_2}-1) P_1 P_2)
$$
$$
= P_1^{\frac{a}{P_1}-1} P_2^{\frac{a}{P_2}-1} \frac{|\frac{a}{P_1}-1 \cdot |\frac{a}{P_2}-1}{(P_1 P_2)^{\frac{a}{P_1 P_2}-1} |\frac{a}{P_1 P_2}-1}
$$

This is same as in set theory where
Here let $A_r = \text{multiples } A_1, A_2, \dots A_n$ be $n$ sets where
$A_r = \text{multiples of } P_r \le a$

$$
\therefore \frac{b}{(-b)^n (2G-a)} [ (\frac{-b}{G})^n - G^n ]
$$
$$
= \frac{b}{F_n ((-1)^{n-1} b^n)}
$$
$$
G^n = \frac{F_n G + F_{n-1}}{b}
$$
$$
= \frac{(-1)^{n-1} (F_n G - F_{n+1})}{b^{n+1}}
$$

Very important formula with derivation.
If $a = P_1^{e_1} \cdot P_2^{e_2} \dots P_n^{e_n}$
then to find $\frac{|a-2}{k} R_a$
where for any $1 \le r \le n$, $P_r \neq F(\frac{|a-2}{k})$

We know if $m \to a \in P$, then maximum no. of remainders R-series of $m$ can have is $C_a$.
This $^mS_p$ contains all nos. from 1 to $a-1$ such that all are coprime to $a$. Again, let the remainders be
$R_1, R_2, \dots, R_{C_a}$ where $b=C_a$.
$\therefore (R_1 R_2 \dots R_b) R_a = \frac{R_{1+2+3+\dots+b}}{R_{\frac{b(b+1)}{2}}}$
Now $b$ is even. $\therefore \frac{b(b+1)}{2} R_b = \frac{b}{2}$

---

Note (1)
If is a series, $T_n$ is of the form
Then,
$$
T_n = k_1 k_2 (\frac{k_1^n - k_2^n}{k_1 - k_2}) = \frac{k_1^{n} - k_2^{n}}{\frac{1}{k_2} - \frac{1}{k_1}}
$$
$<T_n>$ is a bidependent series where
$a = k_1 + k_2$
$b = -k_1 k_2$
and $G = k_1$

2) If $f(x)$ can be expressed in the ascending powers of $x$ and $f(k_1)$ and $f(k_2)$ are real then
$$
\frac{f(k_1) - f(k_2)}{\frac{1}{k_2} - \frac{1}{k_1}} = \sum a_n T_n
$$
where $<T_n>$ is a bidependent series having $a = k_1 + k_2$, $b = -k_1 k_2$

3) For $a$ and $b$ to be rational,
obviously $k_1$ and $k_2$ have to be conjugate surds.
If $k_1 = c + \sqrt{d}$
$k_2 = c - \sqrt{d}$
so that $a = 2c$, $b = d-c^2$

4) $F_{-n} = \frac{b}{2G-a} [ G^{-n} - (\frac{-b}{G})^{-n} ]$
$$
= \frac{b}{2G-a} [ \frac{1}{G^n} - \frac{G^n}{(-b)^n} ]
$$

or, $(2G-a) S = e^G - e^{-b/G}$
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

2) $S = F_0 + \frac{F_1}{1!} + \frac{F_2}{2!} + \frac{F_3}{3!} + \dots \infty$
$$
= (1 - \frac{G^2}{2!} + \frac{G^4}{4!} - \dots)
$$
$$
+ (\frac{G}{1!} - \frac{(b/G)^2}{1!} + \frac{(b/G)^4}{1!} - \dots)
$$
$$
= \cos G + \sin (\frac{b}{G})
$$

$$
\therefore S = \sum a_n F_n
$$
$$
= \frac{b}{2G-a} [ \sum a_n G^n - \sum a_n (\frac{-b}{G})^n ]
$$
$$
= \frac{b}{2G-a} (S_1 - S_2) \quad \text{where } S_1 = f(G)
$$
$S_2 = f(\frac{-b}{G})$

---

Type III $S = F_0 + \frac{F_1}{1} + \frac{F_2}{2} + \frac{F_3}{3} + \dots \text{to } \infty$

Note for Type I: If we take $r = \frac{1}{k}$
then we have
$$
S = \frac{1}{k^{n-1}} (F_1 + F_2 k + F_3 k^2 + \dots + F_n k^{n-1})
$$
or, $(\frac{b k^n - F_n b - n F_{n+1}}{r^2 - ar - b}) \frac{1}{r^{n-1}} = F_1 + F_2 k + \dots + F_n k^{n-1}$
$$
\therefore S_1 = \frac{b k^2 - b k^{n+1} F_n - k^n F_{n+1}}{1 - ak - b k^2} \quad (\text{say})
$$

If $|k| < 1$, $k^n \to 0$ as $n \to \infty$
$$
\therefore \lim_{n \to \infty} S_1 = S(\text{say}) = \frac{bk^2}{1-ak-bk^2}
$$

To find $S$ for type III, we need to use the formula for $F_n = \frac{b}{2G-a} [ G^n - (\frac{-b}{G})^n ]$
Putting the values for $F_0, F_1, \dots$ etc in S and simplifying we get
$$
(\frac{2G-a}{b}) S = (1 + \frac{G}{1} + \frac{G^2}{2} + \frac{G^3}{3} + \dots)
$$
$$
- (1 \cdot \frac{-b}{G} + \frac{(-b/G)^2}{2} - \frac{(b/G)^3}{3} + \dots)
$$

Important relation :- We know $\frac{T_n}{F_{n-1}} = G + \Delta_n$
where $\Delta_n \to 0$ as $n \to \infty$
Let $\frac{F_{n-1}}{F_{n-2}} = G + \Delta_{n-1}$

Then relation bet. $\Delta_n$ and $\Delta_{n-1}$ is as follows :-
$F_n = a F_{n-1} + b F_{n-2}$
$\Rightarrow \frac{F_n}{F_{n-1}} = a + \frac{b}{\frac{F_{n-1}}{F_{n-2}}}$

$\Rightarrow G + \Delta_n = a + \frac{b}{G+\Delta_{n-1}}$
$\Rightarrow \frac{b}{G+\Delta_n} = G - a + \Delta_{n-1}$
$\Rightarrow G + \Delta_{n-1} = \frac{b}{G-a+\Delta_n}$

$\Rightarrow G + \Delta_{n-1} = \frac{b}{(G-a)(1+\frac{\Delta_n}{G-a})}$
Now $\frac{b}{G-a} = G$
$\therefore G + \Delta_{n-1} = \frac{G}{1+\frac{\Delta_n}{G-a}} \approx G(1 - \frac{\Delta_n}{G-a})$
($\because \Delta_n \ll G-a$)

$\therefore \Delta_{n-1} = - \frac{G \Delta_n}{G-a} \Rightarrow \Delta_n = -\Delta_{n-1} (\frac{G-a}{G})$

$\because G-a > 0$, $\Delta_{n-1}$ and $\Delta_n$ are different in signs. If $G=a$, $\Delta_n = 0 = \Delta_{n-1}$

---

Simplifying, we get
$$
S_n = \frac{1}{r^2-ar-b} [ b^2(F_{n-1}-1) + 2 b F_n + F_{n+1} - b(n+1) ]
$$
--- (4)

In (4) if $r=G$, $S_n = \lim_{r \to G} (R.H.S)$
Now, $R.H.S = \frac{b r^{n+1} - F_n b - r F_{n+1}}{(r+G-a)(r-G)}$
Now, $G^{n+1} = F_{n+1} G + b F_n$
or $F_n b = b G^{n+1} - F_{n+1} G$
Putting the value of $F_n b$ in RHS and simplifying we get
$$
R.H.S = \frac{b(r^{n+1} - G^{n+1}) - F_{n+1}(r-G)}{(r+G-a)(r-G)}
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
or $S_n - S_{n-1} = F_{n-1} + F_{n-2} + \dots + F_1$ (taking $d=1$)

To find R.H.S
Let $S = F_{n-1} + F_{n-2} + \dots + F_1$
$\therefore bS = b F_{n-1} + b F_{n-2} + \dots + b F_1$
$aS = a F_{n-1} + \dots + a F_1 + a F_1$ No

or $(a+b) S = a F_1 + b F_{n-1} + (F_n + F_{n-1} + \dots + F_3)$
$= ab + b F_{n-1} + F_n + S - F_2 - F_1$
or, $(a+b-1) S = b(F_{n-1}-1) + F_n$
or $S = \frac{b(F_{n-1}-1) + F_n}{a+b-1}$ --- (3)

$\therefore S_n - S_{n-1} = \frac{d}{a+b-1} [ b F_{n-1} - b + F_n ]$
$S_{n-1} - S_{n-2} = \frac{d}{a+b-1} [ b F_{n-2} - b + F_{n-1} ]$
$\dots$
$S_1 - S_0 = \frac{d}{a+b-1} [ b F_0 - b + F_1 ]$

Adding, we get
$S_n - S_0 = \frac{d}{a+b-1} [ b \{ b(F_{n-1}+1)+F_n \} - bn + b(F_{n-1}-1) + F_{n+1} ]$

---

Again,
$b S_n = b F_n + b r F_{n-1} + b r^2 F_{n-2} + \dots + b r^{n-1} F_1$
$r^2 S_n = r^2 F_n + \dots + r^{n-1} b F_3 + r^n F_2 + r^{n+1} F_1$

Subtracting,
$(r^2-b) S_n = r^n F_2 + r^{n+1} F_1 + a r (F_{n-1} + r F_{n-2} + \dots + r^{n-3} F_2) - b F_n - b r F_{n-1}$
$= r^n b + r^{n+1} b - b F_n - b r F_{n-1} + a r^2 (S_{n-1} - r^{n-2} F_1)$
$= b(r^{n+1} - F_n - r F_{n-1}) + a r^2 S_{n-1}$

or, $(r^2-b) S_n - a r^2 S_{n-1} = b(r^{n+1} - F_n - r F_{n-1})$ --- (i)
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

Note: if $|r|<1$, $b r^{n+1} \to 0$ as $n \to \infty$
$\therefore S = $

$100 k_1 k_2 + 100(k_1+k_2) + 21 = 30k+1$
$\Rightarrow 10(k_1 k_2 + k_1+k_2) + 2 = 3k = 3(\frac{5^{2h}-1}{24})$

or, $80(k_1 k_2 + k_1+k_2) + 16 = 5^{2n}-1$
or, $80(k_1 k_2 + k_1+k_2) + 17 = 5^{2n}$
which is not possible since $17 \neq m(5)$ but $80 = m(5)$
$\therefore P = 10k_1 + 1$ Hence proved.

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
$\therefore 3^{\frac{P-1}{2}} R_p = (-1)^{\frac{P+1}{6}} R_p$
where $6 = F(P \pm 1)$

To prove if $P = F(\frac{5^{2n+1}-1}{4})$
then $^P R_{10} = \pm 1$ i.e. $P = 10k \pm 1$
Proof:
Here $\frac{5^{2n+1}-1}{4} = 1 + 5 + 5^2 + \dots + 5^{2n}$
$= 1 + 5(1 + 5 + \dots + 5^{2n-1})$
$= 1 + 5(1+5)(\frac{5^{2n-2}-1}{5^2-1})$
$= 1 + 30 (\frac{5^{2n-2}-1}{24})$
$= 1 + 30 k$
Let assume $P = F(1+30k)$ and $P \neq 10k \pm 1$
$\because P \neq 10k + 5$
$\therefore P = 10k_1 + 3$ or $P = 10k_2 + 7$

$\therefore \frac{1+30k}{10k_1+3} = 10k_2+7$
So that $(10k_1+3)(10k_2+7) = 30k+1$

$$
\frac{(-1)^{\frac{P-1}{2}} \frac{n^{q-1}}{P \cdot \frac{P-3}{3}}}{\lfloor 2.5 \dots (3n-4)}
$$

$$
= \frac{(-1)^{q-1} (-1)^{3n}}{\lfloor \frac{P-1}{3} \lfloor 2.5 \dots (3n-4)}
$$

$$
\frac{(-1)^n 3^n}{(\frac{2P-4}{3}) (\frac{2P-7}{3}) \dots (\frac{2P-(3n-5)}{3}) \lfloor \frac{2(P-1)}{3} - n \lfloor 2.5 \dots (3n-4)}
$$

$$
= \frac{(-1)^{\frac{2n-2}{2}} 3^{2n-2}}{1 \cdot 2 \cdot 4 \cdot 5 \dots (3n-5)(3n-4) \lfloor \frac{2(P+1)}{3} - n}
$$

$$
= \frac{3^{3n-3} \lfloor n-1}{\lfloor \frac{2(P+1)}{3} - n \lfloor 3(n-1)}
$$

Special case: $n = \frac{P+1}{3} - n$
or $n = \frac{P+1}{6}$
$$
\therefore \lfloor \frac{P+1}{6} = \frac{3^{\frac{P-1}{2}-2} \lfloor \frac{P-5}{6}-1}{\lfloor \frac{P-1}{2} - 1 \lfloor \frac{P-1}{2}-2}
$$

$$
\Rightarrow \frac{P+1}{6} = \frac{3^{\frac{P-1}{2}-2}}{(\lfloor \frac{P-1}{2})^2 (\frac{P+1}{2}) (\frac{2}{P-1}) (\frac{2}{P-3})}
$$

$$
\Rightarrow \frac{1}{2} = \frac{3^{\frac{P-1}{2}-1}}{(\lfloor \frac{P-1}{2})^2} \frac{2}{3}
$$

$$
= \frac{-3^{3k}}{\lfloor 2(\frac{P-1}{3}) - n \lfloor 1 \cdot 2 \cdot 3 \dots 3k \dots \dots n}
$$
$$
\therefore \frac{\lfloor \frac{P-1}{3} - n R_P}{\lfloor \frac{2(P-1)}{3} - n \lfloor 3k} = \frac{-3^{3k} \lfloor k}{R_P}
$$

Special case: $n = \lfloor \frac{P-1}{3} - n$
or $n = \frac{P-1}{6}$
$$
\therefore \lfloor \frac{P-1}{6} = \frac{-3^{\frac{P-1}{2}} \lfloor \frac{P-1}{6}}{(\lfloor \frac{P-1}{2})^2}
$$

or, $3^{\frac{P-1}{2}} R_P = \frac{(-1)^{\frac{P-1}{2}} \cdot (-1)}{(-1)^{\frac{P-1}{2}}}$

Thus, if If $3 = F(P-1)$ and $4 = F(P-1)$
is, $12 = F(P-1)$, then $^3N_P = F(\frac{P-1}{2})$

If $6 = F(P-1)$ but $12 \neq F(P-1)$, $^3N_P \neq F(\frac{P-1}{2})$

Similarly,
$$
\lfloor \frac{P+1}{3} - n = \frac{\lfloor \frac{P+1}{3} n \lfloor \frac{P+1}{3}}{\lfloor \frac{P+1}{3}}
$$

$$
\frac{\lfloor \frac{P+1}{3}}{\frac{(\frac{P+1}{3})(\frac{P-2}{3})(\frac{P-5}{3}) \dots (\frac{P-(3n-4)}{3})}{3}} \quad 
$$

Hence $^3N_P = F(\frac{P-1}{2})$, if $8 = F(P+1)$ or $F(P-1)$
$2^{\frac{P-1}{2}} R_P = (-1)^{\frac{P+1}{4}}$
where $4 = F(P+1)$

To find
$\lfloor \frac{P+1}{3} - n$, when $3 = F(P-1)$

$R = \lfloor \frac{P-1}{3} - n = \frac{\lfloor \frac{P-1}{3} \cdot n \cdot \lfloor \frac{P-1}{3}}{\lfloor \frac{P-1}{13}}$

$$
= \frac{\lfloor \frac{P-1}{3}}{(\frac{P-1}{3})(\frac{P-4}{3}) \dots (\frac{P-(3n-2)}{3})}
$$
$$
= \frac{(-1)^n \lfloor 1 \cdot 4 \dots (3n-2)}{3^n}
$$

Now, $\lfloor \frac{P-1}{3} \lfloor 2(\frac{P-1}{3}) = (-1)^{\frac{P-1}{3}} \frac{P-3}{3} = -1$
($\because \lfloor P-1 \lfloor n-1 = (-1)^n$ and $P-\frac{P}{3}$ is odd)

$$
\therefore R = \frac{(-1)^{n-1} 3^n}{\lfloor 2(\frac{P-1}{3}) \lfloor 1 \cdot 4 \dots (3n-2)}
$$

$$
= \frac{2}{\lfloor \frac{2(P-1)}{3}-n \lfloor 1 \cdot 4 \cdot \dots (3n-2)}
$$

$$
\frac{(-1)^{n-1} 3^n}{\lfloor (\frac{2P-2}{3}) (\frac{2P-5}{3}) \dots (\frac{2P-(3n-2)}{3}) \lfloor \frac{2(P-1)}{3} - n \lfloor 1 \cdot 4 \dots (3n-2)}
$$
$$
= \frac{(-1)^{2n-1} 3^{2n}}{\lfloor \frac{2(P-1)}{3} - n \lfloor 1 \cdot 2 \cdot 4 \cdot 5 \dots (3n-2)(3n-1)}
$$

Special cases: -
i) Let $\frac{P-1}{2} - n = n-1$
or $n = \frac{P+1}{4}$ when $4 = F(P+1)$

$$
\therefore \lfloor \frac{P+1}{4} = (-1)^{\frac{P+1}{4}} \cdot 2^{\frac{P-1}{2}} \cdot \lfloor \frac{P+1}{4}
$$
or, $2^{\frac{P-1}{2}} R_P = (-1)^{\frac{P+1}{4}}$ ($\because n = \lfloor \frac{P+1}{2} R_P$)

Thus if $8 = F(P+1)$, $^2N_P = F(\frac{P-1}{2})$
$\theta$ if else, $^2N_P \neq F(\frac{P-1}{2})$

ii) Let $\frac{P-1}{2} - n = n$
or $n = \frac{P-1}{4}$, when $4 = F(P-1)$

$$
\therefore \lfloor \frac{P-1}{4} = (-1)^{\frac{P-1}{4}} \cdot 2^{\frac{P-1}{2}} \cdot \lfloor \frac{P-1}{4} \lfloor \frac{P-5}{4}
$$
$$
\frac{\lfloor \frac{P-3}{2}}{\lfloor \frac{P-1}{2}}
$$
or, $\frac{P-1}{4} = (-1)^{\frac{P-1}{4}} \cdot 2^{\frac{P-3}{2}} (\frac{P-1}{2})$
$$
(\because \frac{\lfloor n}{\lfloor n-1} = n)
$$
or, $2^{\frac{P-1}{2}} R_P = (-1)^{\frac{P-1}{4}}$

Thus, if $8 = F(P-1)$, $^2N_P = F(\frac{P-1}{2})$
else, $^2N_P \neq F(\frac{P-1}{2})$     

**Important property**
If $a^m R_P = b$ then $b^{\frac{(P-1)}{m} q+1} R_P = a$
where $m = F((P-1)q+1)$
Or, $a = b^{\frac{nq+1}{m}} R_P$
where $n = ^aN_P$ and $m = F(nq+1)$

It is obvious that it is possible to find $q$ only if $m \to n \in P$. Hence only if $m$ is coprime to $n$, then $b^x R_P = a$, $x \le n$. Otherwise there's no such $x$ and hence $a \notin ^*S_P$.

**Very Very imp.**
To find $\lfloor \frac{P-1}{2}-n R_P$

For simplicity, we won't use $R_P$ symbol in the derivation but it'll be understood as such.

Let $R = \lfloor \frac{P-1}{2}-n R_P = \lfloor \frac{P-1}{2} \lfloor \frac{P-1}{2}-n$
Let $\lfloor \frac{P-1}{2} R_P = r$
$$
\therefore R = \frac{r}{(\frac{P-1}{2}) (\frac{P-3}{2}) \dots (\frac{P-2n+1}{2})}
$$
$$
= \frac{r}{(-1)^n \frac{1 \cdot 3 \cdot 5 \dots (2n-1)}{2^n}}
$$
$$
= (-1)^n \frac{r \cdot 2^n}{\frac{\lfloor 2n-1}{\lfloor 2n-1 \lfloor n-1}} = (-1)^n \frac{2^{2n-1} r \lfloor n-1}{\lfloor 2n-1}
$$

**Proof:** Since $n_2 = a^{n_1} R_P$,
$^mN_P = \frac{n_1}{HCF(n, n_1)}$
Now, $^mN_P = F(^bN_P)$ if $m \in S_b$.
$= \frac{n_1}{HCF(n, n_1)} = F(n_0)$

$$
\Rightarrow F(HCF(n_1, n_2)) = [L.H.S = F(n_1) = F(n_2)]
$$
$$
\Rightarrow \frac{n_1}{HCF(n_1, n_2)} = F(HCF(n, n_1))
$$
$$
= F(n) \quad (\because L.H.S = F(n_1) = F(HCF(n_1, n_1)))
$$
$$
\therefore x = \frac{k n_1}{HCF(n_1, n_2)}
$$
But: $1 \le k \le HCF(n_1, n_2)$
$\therefore 1 \le k \le HCF(n_1, n_2)$

Special cases :- Hence proved.
i) If $n_1 \to n_2 \in P$, then $HCF(n_1, n_2)=1 \therefore k=1$
and $x = n_1$
Thus in this case only for $a^{n_1} R_P = 1 \in S_b$
ii) If $n_1 = F(n_2) \Rightarrow HCF(n_1, n_2) = n_1$
$\therefore x = k$, $1 \le k \le n_1$
Thus all nos. belonging to $S_a \in S_b$.
When $n_2=P-1$, $n_1=F(n_2)$ always.
Thus where $^bN_P=P-1$, all nos. ($m < P$) $\in S_b$

To prove $q$ exists we assume $P = F(aq-b)$
where $(1 \le q \le P-1)$

Then $b = ^{aq}R_P$ and $a,b \in ^*S_q$
Here, $q$ varies from 1 to $P-1$. $b$ must also be different for diff. values of $q$ and hence it also varies from 1 to $P-1$. Hence for a particular value of $q$, $^{aq}R_P = b$, for all values of $(a,b) < P$.
Thus $q$ exists. And hence $^qN_P > \frac{P-1}{m}$
since $b \notin S_a$ but $(a,b) \in S_q$.
For all values of $m > 1$, we can similarly argue that there is a no. $r$ where $^rN_P > \frac{P-1}{m}$
Thus there exists a no. $r$
such that $^rN_P = P-1$ (greatest)
Hence proved.

**Corr:** Since there exists a no $r$ such that $^rN_P=P-1$, hence for a given no. $n$ where $n=F(P-1)$, there exists a no. $m$ such that $^mN_P = n$. Since $r$ being known, $m$ can be easily found out.

**Condition for a to belong to $S_b$ is $^aN_P = F(^bN_P)$**
Now let $(a,b) < P$ and $^aN_P = n_1$, $^bN_P = n_2$
and let $m < P$ and $m \in S_a$. Then let $m = a^k R_P$
Then condition for $m \in S_b$ also, is
$x = \frac{k n_1}{HCF(n_1, n_2)}$, where $1 \le k \le HCF(n_1, n_2)$

or, $HCF(m^{n-1}, m^{P-1}-1) = m^{n-1}$
which is obviously true.
$\therefore HCF(\frac{m^{P_1}-1}{m^n-1}, \frac{m^{P_2}-1}{m^n-1}) = 1$

**Theorem: (Very imp.)**
For every prime no. $P$, there's at least one no., say $r < P$, such that $^rN_P = P-1$.

**Proof:** Let the above statement is not true, i.e. for a prime no. $P$, there's no $r < P$, such that $^rN_P = P-1$. Also suppose that the highest $N_P$ possible is $\frac{P-1}{m}$, where $m > 1$.
Now, we total no. of numbers $n$'s such that $^nN_P = \frac{P-1}{m}$, is $C_{\frac{P-1}{m}}$. But here since $N_{P-1}$ isn't present, that total no. will be more than $C_{\frac{P-1}{m}}$.

Let one such no be $a$ such that $^aN_P = \frac{P-1}{m}$. Obviously all the nos. $< P$ will not be present in the R-series of $a$. Let $b \notin S_a$. But $b$ will also have a R-series where $a \notin S_b$. Thus $b$ and $a$ don't simultaneously belong to any of the R-series of no. $< P$.
But, if we can prove that there exists a no. $q$ such that both $(a,b) \in S_q$ then the above proposition will be false and hence $^qN_P > \frac{P-1}{m}$
Since we for every $m$.
* Since $^aN_P \ge ^bN_P$

**Theorem:** If $n = HCF(P_1, P_2)$ and $P = F(m^{P_1}-1)$, where $m$ is coprime to $P$
$= F(m^{P_2}-1)$
then $P = F(m^n-1)$

**Proof:** $m^{P_1}-1 = (m^n-1) (1+m^n+m^{2n}+\dots+m^{n(\frac{P_1}{n}-1)})$
$m^{P_2}-1 = (m^n-1) (1+m^n+m^{2n}+\dots+m^{n(\frac{P_2}{n}-1)})$
let $P \neq F(m^n-1)$ and $P_1 \le P_2$
we have to prove $P \neq F(\frac{m^{P_1}-1}{m^n-1})$
Then we need to prove if $P = F(m^{P_1}-1)$, $P \neq F(m^{P_2}-1)$
[Note: This is equivalent to the main statement since if $P = F(m^{P_2}-1)$, the main statement becomes false]
Thus, we need to prove $HCF(\frac{m^{P_1}-1}{m^n-1}, \frac{m^{P_2}-1}{m^n-1}) = 1$
Now, $\Rightarrow HCF(m^{P_1}-1, m^{P_2}-1) = m^n-1$
$\Rightarrow HCF(m^{P_2}-m^{P_1}, m^{P_1}-1) = m^n-1$
($\because HCF(a,b) = HCF(a-b, b)$)
$\Rightarrow HCF(m^{P_2-P_1}-1, m^{P_1}-1) = m^n-1$
($\because m^{P_1} \to (m^{P_1}-1) \in P$)
Similarly, we can prove that it implies
$HCF(m^{P_2-RP_1}-1, m^{P_1}-1) = m^n-1$
Devoting $P_2 R_{P_1} = P_3$ and proceeding in the same manner, we can show that it implies
$HCF(m^{HCF(P_1, P_2)}-1, m^{P_1}-1) = m^n-1$

**Theorem:** $\frac{\sum x_n}{n} \le \sqrt{\frac{\sum x_n^2}{n}}$
i.e. average of $n$ terms is less than or equal to their root mean square

i.e. if $\frac{x_1+x_2+\dots+x_n}{n} \le \sqrt{\frac{x_1^2+x_2^2+\dots+x_n^2}{n}}$

**Proof:** Squaring both sides,
$\frac{(x_1+x_2+\dots+x_n)^2}{n^2} \le \frac{x_1^2+x_2^2+\dots+x_n^2}{n}$
or, $x_1^2+x_2^2+\dots+x_n^2 + 2 \sum x_i x_j \le n(x_1^2+x_2^2+\dots+x_n^2)$
or, $(n-1)x_1^2+(n-1)x_2^2+\dots+(n-1)x_n^2 - 2 \sum x_i x_j \ge 0$
Now, we know $x_i x_j$ has $\frac{n(n-1)}{2}$ terms out of which $x_i$ is contained in $n-1$ terms each. Since $x_i$ can combine with $(n-1)$ terms.
Now since coefficients of $x_i^2$ is $(n-1)$ we can easily write L.H.S
$= \sum (x_i-x_j)^2$
which is $\ge 0$, if $x_i$'s are real.
Hence proved.

Thus,
$\frac{n \sum x_n^2 - (\sum x_n)^2}{n^2}$
$= \sum_{i=1, j>i} (x_i-x_j)^2$

$\therefore b_1-b_2 = \pm (a_2-a_1)$
hence eq^n (x) can be written as
$\frac{P-1}{2} = \frac{\pm (C-y_0(a_1-a_2) \pm x_0(a_1-a_2)) R_P}{b_1 a_2 - a_1 b_2}$
$= [\frac{\pm (a_1-a_2) (C \mp y_0 + x_0)}{b_1 a_2 - a_1 b_2}] R_P$ ... (xiii)

Moreover, $b_1 \neq \pm a_1 \neq 0$
$b_1 \neq a_1$ must be 0.
Thus $^b R_P = \pm ^a R_P$ which violates the third condition. Hence $\sum C_r \neq P(P-1)$. To make it so, we've $\pm (\text{for one diagonal})$.

$Q_R = [\frac{b_1(x-x_0) \mp a_1(c-x) + a_1 y_0}{b_1 a_2 - a_1 b_2}] R_P$
$= [\frac{a_1(y_0 \mp c) - b_1 x_0}{b_1 a_2 - a_1 b_2}] R_P$
Now $b_1 = \mp a_1$
$\therefore Q_R = \frac{a_1(y_0 \mp (c-x_0)) R_P}{a_1(\mp a_2-b_2)}$
constant
$= Q(\text{say})$
$\therefore PQ = \frac{P(P-1)}{2}$
or $[\frac{y_0 \mp (c-x_0)}{\mp a_2-b_2}] R_P = \frac{P-1}{2}$ ... (xiii)

Solving (xiii) and (xiv) we'll get reqd. value of $x_0$ and $y_0$.

$b_1-b_2 R_P \pm (a_1-a_2) R_P = 1 \text{ or } 2$. In any case
$b_1-b_2 R_P \neq \pm (a_1-a_2) R_P \Rightarrow P = F(b_1-b_2 \pm (a_1-a_2))$.
Hence to form a magic square $3 \times 3$,
we've to manipulate $\sum C_r$ in case of diagonals.
Here $x+y \Rightarrow y = \pm(c-x) - x_0(b_1-b_2)$
$R_R = [\frac{x(b_1-b_2) \pm (c-x)(a_2-a_1) \pm y_0(a_1-a_2)}{b_1 a_2 - a_1 b_2}] R_P$
$= [\frac{x(b_1-b_2 \mp (a_1-a_2)) \pm (c+y_0)(a_1-a_2) - x_0(b_1-b_2)}{b_1 a_2 - a_1 b_2}] R_P$
$= (\frac{\pm (c+y_0)(a_1-a_2) - x_0(b_1-b_2)}{b_1 a_2 - a_1 b_2}) R_P = \text{constant} = R(\text{say})$ ... (xi)

Now $\because \sum C_r = P(\frac{\sum Q_R + P_R + 1}{2})$
and $\sum Q_R = \frac{P(P-1)}{2}$
$\therefore$ For $\sum C_r$ to be $= \frac{P(P^2+1)}{2}$, we have
$\frac{P(P-1)}{2} + R+1 = \frac{P^2+1}{2}$
or $R = \frac{P-1}{2}$ ... (xi)

Solving for $x_0$ and $y_0$ from (xi) and (xii), we get $x_0$ and $y_0$ such that $\sum C_r = \frac{P(P^2+1)}{2}$.
Hence we can form the magic square.

Hence we see $\sum C_r = \frac{P(P^2+1)}{2} = \text{a constant}$
all rows, columns and diagonals
if $a_1, b_1, a_2, b_2$ satisfies the following condition
1) $a_1 \neq a_2$ or $^a R_P \neq ^a R_P$
2) $b_1 \neq b_2$ or $^b R_P \neq ^b R_P$
3) $(a_1, b_1) \neq 0$ and $b_1 \neq \pm a_1$
4) $P \neq F(b_1-b_2 \pm (a_1-a_2))$

If all the conditions are simultaneously satisfied the sum of all rows, columns and diagonals are equal i.e. $\frac{P(P^2+1)}{2}$ and such a square is called a magic square. Thus condition and hence algorithm of creating a magic square are as above.
1) Choose $a_1, b_1, a_2, b_2$ satisfying all the above conditions.
2) Write 1 in any box.
3) Fill the square foll- the pattern.
Note: we can similarly prove that when there's any algebraic relation bet. $x$ and $y$ ($C_R$) $R_P$ is either constant or they vary from 0 to $P-1$ attaining all the values.

2) Above algorithm is truly valid when $P \ge 3$. When $P=3$, condition 4 can't be obtained. Since $b_1-b_2 R_P \neq 0$ and $a_1-a_2 R_P \neq 0$, it follows that
$* = [\frac{x(b_1 \pm a_1) + k_1}{b_1 a_2 - a_1 b_2}] R_P$
$\therefore$ If $b_1 \neq \pm a_1$, $\sum Q_R = \frac{P(P-1)}{2}$
$\therefore \sum C_r = \frac{P(P^2+1)}{2}$

2) Columns - Since, here $x$ is constant
We can similarly prove that
$\sum C_r = \frac{P(P^2+1)}{2}$, if $a_1 \neq a_2$
$= P(\frac{P(P-1)}{2} + R+1)$, $R = (\frac{x-x_0}{a_1}) R_P$
if $a_1 = a_2$

3) Diagonals - We know for right diagonals $x+y = P+1$ and for left ones $x=y$.
$\therefore$ eq^n of diag. may be $x \pm y = c$ where $c = P+1$ or 0.
$\therefore y = c \pm x$ or $\pm (c-x)$
$\therefore R_x = [\frac{x(b_1-b_2) \pm (c-x)(a_2-a_1) + k_1}{b_1 a_2 - a_1 b_2}] R_P$
$= [\frac{x(b_1-b_2 \pm (a_2-a_1)) + k_1}{b_1 a_2 - a_1 b_2}] R_P$
$\therefore$ If $P \neq F(b_1-b_2 \pm (a_1-a_2))$,
$R_x$ varies from 0 to $P-1$.
In that case,
$\sum C_r = \frac{P \sum Q_R + P(P-1)}{2} + P$
Now, $\sum Q_R = [\frac{x b_1 \pm a_1(c-x) + k}{b_1 a_2 - a_1 b_2}] R_P$

Both $x_1, x_2 \le P$, only possibility is $x_1=x_2$.
Again since $0 < R_R < P-1$, and hence $R_R$ varies from 0 to $P-1$ and attains all of them.
$\therefore \sum R_R = 0 + 1 + \dots + P-1 = \frac{P(P-1)}{2}$ if $b_1 \neq b_2$.

In the same way, since
$Q_R = [\frac{x b_1+k_2}{b_1 a_2 - a_1 b_2}] R_P$
hence, if $b_1 \neq 0$, $Q_R$ varies from 0 to $P-1$.
$\therefore \sum Q_R = \frac{P(P-1)}{2}$
$\therefore \sum C_r = P \sum Q_R + \sum R_R + P$
$= P(\frac{P(P-1)}{2} + \frac{P-1}{2} + 1)$
$= \frac{P(P^2+1)}{2}$

4) If $b_1=b_2$, then $R_x = [\frac{(y-y_0)(a_2-a_1)}{b_1(a_2-a_1)}] R_P$
$= (\frac{y-y_0}{b_1}) R_P = R(\text{say})$ which is
$\therefore \sum C_r = P \sum Q_R + P R + P$ constant
$= P(\frac{P(P-1)}{2} + R+1)$

Now $\sum x^a$, is obviously an algebraic multiple of $P$. For $P$ to be a numerical factor of $\sum x^a$, $P$ shouldn't be a factor of the denominator in the formula for $\sum x^a$.
For e.g. If $P=3$, $\sum x = \frac{x P(P+1)}{2} = 6$
and $3 \neq F(2)$
$\therefore 3 = F(\sum x)$
But $\sum x^2 = \frac{P(P+1)(2P+1)}{6} = 14$
$\therefore 3 = F(6)$, $3 \neq F(\sum x^2)$
$*$ Thus, if $y = [a_0 x^k + a_1 x^{k-1} + \dots + a_m x^{k-m}] R_P$
and $P \neq F(\text{denom. } (\sum x^n))^*$ for all $n$
then,
$P = F(\sum C(x,y))$

**Sum of rows, columns and diagonals : Magic Square**
1) Rows -
We know for all nos. in a row, $y$ is constant.
$\therefore C_{-1} R_P = R_R = [\frac{x(b_1-b_2)+k}{b_1 a_2 - a_1 b_2}] R_P$
Now, if $x$ can vary from 1 to $P$ and if $b_1-b_2 \neq 0$, $R_R$ will be different in each case. This can be easily seen. $R_R$ is of the form $(x k_1+k_2) R_P$. If $R_R$ is same for $x_1$ and $x_2$, $P = F(k_1(x_1-x_2)) = F(x_1-x_2)$ if $k_1 \neq 0$.

**Subcase (ii) Right diagonal**
Here $x$ and $y$ are related as
$x+y = P+1$
$\Rightarrow y = P+1-x$
$\therefore R_R = [\frac{(x-x_0)(b_1-b_2) + (P+1-x-y_0)(a_2-a_1)}{b_1 a_2 - a_1 b_2}]$
Again separating constant and variable part, we can write
$R_R = (k_1 x + k_2) R_P$
The rest proof is similar.
Hence proved.

Thus the property is there for all of them. We can similarly prove that $\Sigma C_r$ where $x_r$ and $y_r$ possess a specific linear relation, is a multiple of $P$.
Infact, we can find a condition for which if $y$ is the remainder of a polynomial algebric $f^n$ of $x$ of, $\Sigma C(x,y)$ will be a multiple of $P$.
Let $y = [a_0 x^n + a_1 x^{n-1} + a_2 x^{n-2} + \dots + a_m x^{n-m}] R_P$
such that $n > n_1 > n_2 \dots > n_m \ge 0$
and $P > a_n \neq 0$
Then it can be easily seen that
$R_R$ can be written as
$R_R = (k_0 x^n + k_1 x^{n-1} + \dots + k x + k') R_P$
where $k_0, k_1, \dots$ are constants.
Obviously, $\Sigma R_R = k_0 \Sigma x^n + k_1 \Sigma x^{n-1} + \dots + k \Sigma x + P k'$

---

$\therefore \Sigma R_R = (\sum k_1 x_n + \Sigma k_2) R_P$
$= (k_1 \Sigma x_r + P k_2) R_P$
$= k_1 \Sigma x_R R_P$
Now $\Sigma x_R = 1 + 2 + \dots + P$
$= \frac{P(P+1)}{2}$
$\therefore \Sigma x_R R_P = 0$
$\therefore \Sigma R_R$ is a multiple of $P$
$\therefore P = F(\Sigma R_X) = F(\Sigma C_R)$
Hence proved.
Similarly for columns this can be proved by varying $y$ only instead of $x$.

**Case II: Diagonal elements**
**Subcase (i) left diagonal**
Here both $x$ and $y$ varies with the relation $x=y$.
$\therefore R_R = [\frac{(x-x_0)(b_1-b_2) + (x-y_0)(a_2-a_1)}{b_1 a_2 - a_1 b_2}] R_P$
Separating constant and variable part and putting $y_r = x_r$, we can write
$R_R = (k_1 x_r + k_2) R_P$
The rest proof is similar.

**Note:** 1) If in place of $1-P^2$, the filled nos. were $a_1, a_2, \dots, a_{p^2}$ such that $\{a_n\}$ is in A.P. then $C$ would give the term no. of the sequence instead of the element itself. If $c$ is the obtained term no., $a_c = a_1 + (c-1)d$, where $d = a_n - a_{n-1}$

2) In any row, column or diagonal (left and right) sum of all the numbers is always a multiple of $P$.

**Proof:** There are always $P$ nos. in a complete row, column or diagonal. Let denote them by $C_1, C_2, \dots, C_P$.
and $\sum C_r = C_1 + C_2 + \dots + C_P$
Further let $Q_r = ^{C_r-1} Q_P$, $R_r = ^{C_r-1} R_P$
$\therefore C_r = P Q_r + R_r + 1$
$\therefore \sum C_r = P \sum Q_r + \sum R_r + P$
Obviously $\sum C_r = P = F(\sum C_r)$, only if $P = F(\sum R_r)$

**Case I: Row elements.**
When a row is fixed, $y$ is fixed and $x$ varies from 1 to $P$.
$R_r = [\frac{(x-x_0)(b_1-b_2) + (y-y_0)(a_2-a_1)}{b_1 a_2 - a_1 b_2}] R_P$
Here since only $x$ is variable we can write
$R_r = (k_1 x + k_2) R_P$
where $k_1, k_2$ are constants.

---

**Thus,**
For each successive increase in $^{c-1}Q_P$,
the value of bin-ary increases by $b_1 a_2 - a_1 b_2$
$b_1 x - a_1 y = b_1 x_0 - a_1 y_0 + ^{c-1} Q_P (b_1 a_2 - a_1 b_2)$
or, $^{c-1}Q_P = \frac{b_1(x-x_0) - a_1(y-y_0)}{b_1 a_2 - a_1 b_2}$
Since $0 \le ^{c-1}Q_P \le P$ ($\because 1 \le c \le P^2$)
$^{c-1}Q_P = [\frac{b_1(x-x_0) - a_1(y-y_0)}{b_1 a_2 - a_1 b_2}] R_P \dots (vi)$

Putting the value of $^{c-1}Q_P$ in (v) or (iv) and simplifying for the value of $^{c-1}R_P$ we'll end up finding that
$^{c-1}R_P = [\frac{(x-x_0)(b_1-b_2) + (y-y_0)(a_2-a_1)}{b_1 a_2 - a_1 b_2}] R_P \dots (viii)$

If $x$ and $y$ are given, we'll find $^{c-1}Q_P$ and $^{c-1}R_P$ from (vii) and (viii) and find $c$ as
$c = c-1+1 = P \cdot ^{c-1}Q_P + ^{c-1}R_P + 1 \dots (ix)$
* The formula fails when $b_1 a_2 - a_1 b_2 = 0$, or $\frac{a_1}{a_2} = \frac{b_1}{b_2}$
Hence as stated earlier,
$\frac{a_1}{a_2} \neq \frac{b_1}{b_2}$. Also if $P = F(b_1 a_2 - a_1 b_2)$, the formula fails.
If $P$ is not prime, breaker step may be encountered after other nos. other than its multiples depending on $a_1$ and $b_1$.

**To find $c_2$**
Breaker step is encountered only when a multiple of $P$ comes. But the multiple is not affected by the breaker step and is filled according to its previous no.
No. of breaker steps encountered will obviously be $^{c-1}Q_P - 1$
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

and change if $S(x_0+a_2, y_0+b_2)$ where $S(x,y) = P$ and $\frac{a_2}{a_1} \neq \frac{b_2}{b_1}$
Thus position of $P+1$ and again $2P+1, 3P+1$, soon will be shifted to a new position other than the normal sequence position. In this way, overlapping is avoided and the whole square is filled.

**Formula for predicting position of a no.**
Let $1 \le C \le P^2$ and $S(x,y) = C$.
We have to find $x$ and $y$.
Now out of $C$ fillings, 1 is already filled in a position we know $(x_0, y_0)$.
Out of $C-1$ fillings, we'll have certain no. of times, say $c_1$ for which the normal sequence is maintained and $c_2$ no. of times for which the breaker step is done.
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
...
and $S(x_0+(n-1)a_1, y_0+(n-1)b_1) = n$
Is it always true?
If $x_0+(n-1)a_1$ or $y_0+(n-1)b_1 > P$ then the boxes doesn't belong to the square at all. Thus the correct eq^n must be
$S((x_0+(n-1)a_1)R_P, (y_0+(n-1)b_1)R_P) = n$

Again, there is a problem.
When $n-1=P$, $x_0+(n-1)a_1 R_P = x_0+P a_1 R_P$
We have, $= x_0$
and $y_0+(n-1)b_1 R_P = y_0$
But $S(x_0, y_0) = 1$
and $n = P+1$, will fall upon 1, which we can't let happen. This sort of situation when a multiple of $p$ is encountered is called sequence-breaker. To deal with this breaker, we need to modify the position of '$P+1$' further

---

**Filling a square matrix**
Let $S$ be a square matrix of size $P \times P$ such that $P$ is an odd prime no. Hence there're $P$ columns and $P$ rows. We will denote $x$ as the column and $y$ as the rows and the box as $S(x,y)$ where $x$ is the column no. and $y$ is the row no.
There are innumerable no of ways of filling a square matrix. But for filling in a pattern, no. of ways can be calculated.
Here filling in a pattern means a general sequence will be maintained for filling every no. Obviously, total no. of elements that can be filled is $P^2$. Hence if we put first element anywhere in the matrix, no. of ways of doing so is $P^2$. Out of remaining $P^2-1$ boxes, only 1 box is filled with the second element. Now the filling of the other elements are not independent but dependent of the relation between the first two filling. Thus, total no. of ways of filling a matrix in a pattern is $P^2(P^2-1)$. For filling in random, total no. of ways is $P^2!$. Obviously this is too big almost uncountable when P is somewhat large.
Here we'll confine ourselves to filling of a matrix with nos $1-P^2$ in a pattern.

**General term of a magic (partial or full) square**
of size $2n-1$.
$a(x,y) = \sum_{c=1}^{(2n-1)^2} 1 - f(x,y,c)$
where $f = ((x_c == x) \&\& (y_c == y))_f$
$x_0, y_0 - \text{choice}$
$x_c = \phi(x_c-1) + f \cdot (x_c-1 - \phi(x_c-1))$
$y_c = g(y_c-1) + f \cdot (y_c-1 - g(y_c-1))$
and, $\phi(x_c) = (c \% 2n-1 == 0) ? x_c \pm m : ((x_c >= 2n-1) ? \dots : x_c+n)$
$g(y_c) = (c \% 2n-1 == 0) ? y_c \mp m : ((y_c <= 1) ? \dots : y_c+n)$

Let a magic square be of $(a \times a)$ size, $a$ is odd.
Let the column represent $x$-coordinates and rows - the $y$-coordinates. Then $(x,y)$ is as in the figure.
$y \downarrow 1 (1,1) (2,1) (3,1)$
$2 (1,2) (2,2) (3,2)$
$3 (1,3) (2,3) (3,3)$

---

$$
(x^{m-1} + x^{m-2} + \dots + 1)
$$
If $y = \frac{x^m-1}{x-1}$, $m$ is odd
and $z = x^{ma_1} + x^{ma_2} + \dots + x^{m a_n + m - 1}$
then $y = F(z)$

**Proof:** Dividing $z$ by $y$, we'll get the remainder
as
$R = x^{m a_2+1} + x^{m a_3+2} + \dots + x^{m a_n+m-1} - (x^{m a_1-1} + x^{m a_1-2} + \dots + x^{m a_1-m+1} \dots)$
$= (x^{m a_2+1} - x^{m a_1-m+1}) + (x^{m a_3+2} - x^{m a_1-m+2}) + \dots + (x^{m a_n+m-1} - x^{m a_1-1})$
$= x^{m a_1-m+1} (x^{m(a_2-a_1+1)}-1) + x^{m a_1-m+2} (x^{m(a_3-a_1+1)}-1) + \dots + x^{m a_1-1} (x^{m(a_n-a_1)-1})$
Now each term is a multiple of $y$,
hence $y = F(R)$
$= F(z)$

**Note:** $z-y$
$= (x^{m a_1}-1) + x(x^{m a_2}-1) + x^2(x^{m a_3}-1) + \dots + x^{m-1}(x^{m a_n}-1)$
$= \text{div. by } y$

or $V = 2\pi (\frac{r^2[x]_0^r}{1} - \frac{[x^3]_0^r}{3})$
$= 2\pi (r^3 - \frac{r^3}{3})$
$= \frac{4}{3} \pi r^3$

**Cone**
1) **Volume** -
Let this be a cone of height $h$, radius $r$ and semi-vertical $\angle a, \therefore r = h \tan a$
Let $OB=x$ and $CD$ be a circular disc with centre $O$ and thickness $dx$.
$\therefore CO = x \tan a$
Vol. of disc = $dv = \pi (x \tan a)^2 dx$
$= \pi \tan^2 a x^2 dx$
$\therefore$ Vol. of cone $V = \int_0^h dv = \pi \tan^2 a \int_0^h x^2 dx$
$= \pi \tan^2 a [\frac{x^3}{3}]_0^h$
$= \frac{1}{3} \pi (h \tan a)^2 \cdot h$
$= \frac{1}{3} \pi r^2 h$

---

As $ds$ is very small, $ds$ can be neglected.
$\therefore ds \cos a = dx - 2r = r d\theta$
$\therefore \text{Area of circle } (a) = \int_0^{2\pi r} da = \int_0^{2\pi} r ds$
$\Rightarrow a = \frac{r}{2} \cdot 2\pi r = \pi r^2$

**Sphere**
1) **Volume** - Let this be a sphere of radius $r$ and centre $O$.
Let $ABCD$ be a section of the sphere whose thickness is $dx$ and $AB$ is situated $x$ units distance from $O$.
Area of The section is always circular disc.
The section is a circular disc of radius $AP = \sqrt{r^2-x^2}$ and thickness $dx$.
$\therefore dv = \text{Volume of the section}$
$= \pi (r^2-x^2) dx$
$\therefore \text{Volume of sphere } (v) = \int_{-r}^{r} dv = \int_{-r}^{r} \pi(r^2-x^2) dx$
or $V = 2\pi \int_{0}^{r} (r^2-x^2) dx$
$= 2\pi [r^2 x - \frac{x^3}{3}]_0^r = 2\pi (r^3 - \frac{r^3}{3}) = \frac{4}{3} \pi r^3$

1) **Circumference** -
Let this be a circle with centre $O$ and radius $r$.
$OA=r$
Now let $\angle AOB = d\theta$, a very infinitesimal small angle. $\therefore AB$ is almost equal to $AB = ds$ (say).
In $\triangle AOB$,
$AB = \sqrt{OA^2+OB^2 - 2 OA \cdot OB \cos d\theta}$
$= \sqrt{2r^2 - 2r^2 \cos d\theta}$
$= r \sqrt{2(1-\cos d\theta)}$
$= r \sqrt{2 \cdot 2 \sin^2 \frac{d\theta}{2}} = 2r \sin \frac{d\theta}{2}$
or, $ds = 2r \sin \frac{d\theta}{2}$
Now, as $d\theta \to 0$, $\sin \frac{d\theta}{2} \to \frac{d\theta}{2}$
$\therefore ds = 2r \cdot \frac{d\theta}{2} = r d\theta$
$\therefore Circ (S) = \int_0^{2\pi} ds = \int_0^{2\pi} r d\theta$
$\Rightarrow S = 2\pi r$

2) **Area** - Area of isoceles $\triangle AOB$ ($da$)
$= \frac{AB}{4} \sqrt{4r^2-AB^2}$
$= \frac{ds}{4} \sqrt{4r^2-(ds)^2}$

---

Now, let $z = c^2-v^2$
$\therefore dz = -2v dv$
or $v dv = -\frac{dz}{2}$
$\therefore -\frac{1}{2} \int_{0}^{v} \frac{dz}{z} = m \int_{m_0}^{m} \frac{dm}{m}$
$\Rightarrow -\frac{1}{2} [\ln(c^2-v^2)]_0^v = [\ln m]_{m_0}^m$
$\Rightarrow -\frac{1}{2} \ln(1-\frac{v^2}{c^2}) = \ln(\frac{m}{m_0})$
$\Rightarrow \ln(\frac{1}{\sqrt{1-\frac{v^2}{c^2}}}) = \ln(\frac{m}{m_0})$
or, $m = \frac{m_0}{\sqrt{1-\frac{v^2}{c^2}}} \dots (ii)$
$\therefore$ from (i)
$\therefore$ Actual kinetic energy is given by
$W = \int_0^v v d(mv) = \int_{m_0}^{m} c^2 dm$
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

$*$ if $a+ib = c$, $c \in R^+$ then
$\ln(-c) = \ln a + i \pi$
$\because \arg(-c) = \pi$

**Summary**
To express the following f^n involving complex nos. in the form $c+id$; $c,d \in R$.
1) $e^{a+ib} = e^a \cos b + i \cdot e^a \sin b$
2) $(a+ib)^{c+id} = e^{(ac-bd)} (\cos (ad+bc) + i \sin (ad+bc))$
where $a_1 = \ln |a+ib|$, $b_1 = \arg(a+ib)$
3) $\ln(a+ib) = \ln|a+ib| + i \cdot \arg(a+ib)^*$
4) $\sin(a+ib) = \frac{\sin a (e^{2b}+1)}{2e^b} + i \frac{\cos a (1-e^{2b})}{2e^b}$
5) $\cos(a+ib) = \frac{\cos a (e^{2b}+1)}{2e^b} + i \frac{\sin a (e^{2b}-1)}{2e^b}$
6) $\cos^{-1} c$, where $c > 1 = i \ln(c \pm \sqrt{c^2-1})$
7) $\sin^{-1} c \quad = \frac{\pi}{2} + i \ln(c \pm \sqrt{c^2-1})$
8) $\log_a m$, $m > 1$, $a+ib$, $a \in Z$
where $b = \frac{-1}{2\pi} (\log_e m)$
Since $1^{-\frac{i}{2\pi} \ln m} = e^{\frac{-i}{2\pi} \ln m (-i 2\pi)} = e^{\ln m} = m$
Also $(1)^a = 1 \therefore 1^{a+ib} = 1^a \cdot 1^{ib} = 1 \cdot m = m$

**11) If $|c|>1$, to find $\cos^{-1} c, \sin^{-1} c$**
We know, $\cos i\theta = \frac{e^{-\theta} + e^\theta}{2} = \frac{e^{-2\theta}+1}{2e^{-\theta}}$
Also, $\cos i\theta = \frac{b^2+1}{2b}$, $b=e^{-\theta}$
Now, $\frac{b^2+1}{2b}$ is always $\ge 1$ if $b$ is real.
Let $c = \frac{b^2+1}{2b} \Rightarrow b^2-2bc+1=0$
or, $b = \frac{2c \pm \sqrt{4c^2-4}}{2} = c \pm \sqrt{c^2-1}$
$\Rightarrow e^{-\theta} = c \pm \sqrt{c^2-1}$
$\Rightarrow \theta = -\ln(c \pm \sqrt{c^2-1}) = \ln(\frac{1}{c \pm \sqrt{c^2-1}})$
$= \ln(c \mp \sqrt{c^2-1})$
$\therefore \cos^{-1} c = i \ln(c \pm \sqrt{c^2-1})$, if $c>1$

Similarly,
$\sin^{-1} c = \frac{\pi}{2} - \cos^{-1} c$
$= \frac{\pi}{2} - i \ln(c \pm \sqrt{c^2-1})$

---

**4) Similarly $\cos i\theta = \sqrt{1-\sin^2 i\theta} = \sqrt{1-(i \frac{e^\theta-e^{-\theta}}{2})^2}$**
$= \sqrt{1+\frac{e^{2\theta}+e^{-2\theta}-2}{4}} = \frac{e^\theta+e^{-\theta}}{2}$

**8) $\tan i\theta = \frac{\sin i\theta}{\cos i\theta} = i (\frac{e^\theta-e^{-\theta}}{e^\theta+e^{-\theta}}) = i \tanh \theta$**
or $i \frac{1-e^{-2\theta}}{1+e^{-2\theta}}$

**9) $\sin(a+ib) = \sin a \cosh b + i \cos a \sinh b$**
$= \sin a (\frac{e^b+e^{-b}}{2}) + i \cos a (\frac{e^b-e^{-b}}{2})$

**10) $\cos(a+ib) = \cos a \cosh b - i \sin a \sinh b$**
$= \cos a (\frac{e^b+e^{-b}}{2}) - i \sin a (\frac{e^b-e^{-b}}{2})$


**If $d = \frac{b}{2}$, from (i), we get**
$2c^2 + 3b^2-2 = 0$ No
$c = \pm \frac{1}{2} \sqrt{2-3b^2} \dots (iv)$
Now, $c$ and $d$ are real, only one set is possible for a particular $b$, depending whether $3b^2-2 \ge 0$ or not.
If $3b^2-2 \ge 0 \Rightarrow b^2 \ge \frac{2}{3}$ or $3e^{-2\theta} \ge 2$
$\Rightarrow e^{-2\theta} \ge \frac{2}{3}$
$\Rightarrow -2\theta \le \ln \frac{2}{3} \Rightarrow \theta \le \ln \sqrt{\frac{3}{2}}$

Then, $\sin i\theta = i \frac{1 \pm \sqrt{3-2e^{2\theta}}}{2e^\theta}$ putting $b=e^{-\theta}$ in (ii)
else, if $\theta > \ln \sqrt{\frac{3}{2}}$
$\sin i\theta = \pm \sqrt{\frac{2e^{2\theta}-3}{2e^\theta}} + \frac{i}{2e^\theta}$, putting $b=e^{-\theta}$ in (iv)

$b^2-1-2bia = 0$
Now, let $a = c+id$. $b^2-1-2bci+2bd=0$
$\Rightarrow b^2-1+2bd-2bc i = 0+i0$
Comparing real and complex part
we get $c=0$, $d = \frac{1-b^2}{2b}$
$\therefore \sin i\theta = i (\frac{1-e^{2\theta}}{2e^\theta})$

---

**6) To find $\sin i\theta$**
We know, $\cos x + i \sin x = e^{ix}$
Let $x=i\theta$.
$\cos i\theta + i \sin i\theta = e^{i^2\theta} = e^{-\theta}$
let $\sin i\theta = a$, $\cos i\theta = \sqrt{1-a^2}$
let $e^{-\theta} = b$
$\therefore \sqrt{1-a^2} + ia = b$
$\Rightarrow \sqrt{1-a^2} = b-ia$
$\Rightarrow 1-a^2 = b^2-a^2-2bia$
$\Rightarrow 2a^2 - 2bia + b^2-1 = 0$
Now let $a = c+id$
Then, $2(c+id)^2 - 2bi(c+id) + b^2-1 = 0$
$\Rightarrow 2(c^2-d^2+2cid) - 2bci + 2bd + b^2-1 = 0$
$\Rightarrow 2(c^2-d^2+bd) + b^2-1 + i(4cd-2bc) = 0+i0$
Comparing real and complex part, we get
$2c(2d-b) = 0 \dots (i)$
$2(c^2-d^2+bd) + b^2-1 = 0 \dots (ii)$
from (i), we get either $c=0$, or $d=\frac{b}{2}$

If $c=0$, from (ii), $-2d^2+2bd+b^2-1=0$
Solving, we get
$d = \frac{-2b \pm \sqrt{4b^2-8(1-b^2)}}{-4}$
$= \frac{b \pm \sqrt{3b^2-2}}{2} \dots (iii)$

$$
f(x) = f(0) + x f'(0) + \frac{x^2}{2} f''(0) + \frac{x^3}{3} f'''(0) + \dots
$$
$$
f(x+h) = f(x) + h f'(x) + \frac{h^2}{2} f''(x) + \dots
$$

**A very important theorem**
**To prove $e^{xi} = \cos x + i \sin x$**
**Proof :-**
$$
e^{xi} = 1 + xi + \frac{x^2 i^2}{2} + \frac{x^3 i^3}{3} + \dots
$$
Now, $i^2=-1, i^4=1, i^3=-i$
$$
\therefore e^{xi} = 1 + xi - \frac{x^2}{2} - i \frac{x^3}{3} + \frac{x^4}{4} + \dots
$$
$$
= (1 - \frac{x^2}{2} + \frac{x^4}{4} - \dots) + i(x - \frac{x^3}{3} + \frac{x^5}{5} - \dots)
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

**2) $a^i = e^{i \ln a}$**
$= \cos \ln a + i \sin \ln a$
$= \cos (\ln a) + i \sin (\ln a)$

**3) $m^{a+ib} = m^{(a+ib) \ln m}$**
$= e^{a \ln m} \cdot e^{ib \ln m}$
$= e^{a \ln m} (\cos(b \ln m) + i \sin(b \ln m))$
If $n = \ln m$, we get
$m^{a+ib} = (e^{an} \cos bn) + i (e^{an} \sin bn)$
$= e^a (\cos b + i \sin b)$ if $n=1$ i.e. $m=e$.

**4) $x(\cos \theta + i \sin \theta) = e^{\ln x + i\theta}$**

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
**By reduction of absurdum.**
If $Pq = a^2+b^2$. If we assume none of $P$ and $q$ are of form $m^2+n^2$, & then $Pq = T_1^2$
Since if $Pq = a^2+b^2$, we can easily find
that $P = (\frac{a \pm c}{b \mp d})^2 + (\frac{a \mp c}{b \pm d})^2$ ??
$\therefore Pq = 2 T_1$. Now let $r$ be a $T_1^2 = x^2+y^2$
$\therefore Pqr = (ax+by)^2 + (ay-bx)^2$
$= (ay+bx)^2 + (ax-by)^2$
$= c^2+d^2$
But $Pqr = P(qr)$ where $P$ and $qr$ are not of form $m^2+n^2$. $m,n \in W$.
$P(qr) = T_1^2$ and not $2 T_1^2$. But this contradicts the above proposition. Hence, $P$ and $q$ are of form $T_1^2$.
This proves that if a is of the form $m^2+n^2$, $m, n \in W$ then every prime factor of a with odd exponent is of the form $m^2+n^2$, $m, n \in W$.

---

Now,
If $P_2 F(M^2+1)$, $\Rightarrow P_2 F((P-M)^2+1)$
$M^2+1$ and $(P-M)^2+1$ are equal to $M_{m+1}$ and $M_{P_m+1}$ where $M_m$ and $M_{P_m}$ are perfect squares.
Now, acc. to formula $M_{P_m} = P-2m + M_m$, if $M_m$ is a square, $P-2m + M_m$ is also a square.
If we consider $M_m = a^2$, $M_{P_m} = b^2$ then
$P-2m + a^2 = b^2$
$\Rightarrow a^2-b^2 = 2m-P$
$\Rightarrow (a+b)(a-b) = 2m-P$, (when $m > P/2$)
$(2m-P$ is positive)
and $= 2m R_P$
If $Pq = m^2+n^2$ and $q = a^2+b^2$, then
$p$ is of $a_2 T^2$.
Proof: $Pq = m^2+n^2 \Rightarrow P(a^2+b^2) = m^2+n^2$
$\Rightarrow \frac{P}{1} m = am+bn$ where $P = x^2+y^2$
$\Rightarrow n = ay-bx$
$\Rightarrow p(a^2+b^2) = (am+bn)^2 + (ay-bx)^2$
Simplifying, we will get $x = \frac{an+bm}{a^2+b^2}$ $y = \frac{am-bn}{a^2+b^2}$
Since values of $x$ and $y$ can be found out $P$ is a $T^2$.
Conversely if $q$ is $T^2$ and $P$ is $T^2$ and $P \neq T^2$ then $Pq$ is not $T^2$.



