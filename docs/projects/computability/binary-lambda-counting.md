# Exact binary lambda term counts

The source is Katarzyna Grygiel and Pierre Lescanne, *Counting Terms in
the Binary Lambda Calculus*, arXiv:1401.0379v1, 2 January 2014. The SHA-256
of the reviewed v1 PDF is
`bbc3c6ffec01b97a2375cf24ee4acac44c1fd3be32e7f8aa2741d50ee2bc2550`.
[arXiv record](https://arxiv.org/abs/1401.0379v1) · [PDF](https://arxiv.org/pdf/1401.0379v1)

## Conventions and results

- **§2, bit length.** The paper's one-based index $i$ is Lean's
  `Term.var (i - 1)`. Its code is $i$ ones followed by a zero, so a
  zero-based index $j$ costs $j+2$ bits. Both abstraction and application
  cost two header bits. The checked size is `(encode t).length`.
  [Codec definitions](../../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Defs.lean)
- **§4, fixed context.** The formula (2) counts terms that fit under
  $m$ fixed outer binders, as expressed by `WellScoped m`. The paper's
  phrase “at most $m$ distinct free indices” can also describe a different
  count. For example, `Term.var 1` uses one free index but requires two
  available binders. At total length $n+2$, the variable case is
  `Term.var n` and contributes one exactly when $n<m$, equivalently
  $m \ge n+1$. An abstraction uses a body of length $n$ at depth $m+1$.
  An application uses an ordered pair at depth $m$ with lengths $k$
  and $n-k$, for each $0 \le k \le n$. The encoding length of the left
  subterm identifies its split uniquely. Lean proves membership in this
  partition, absence of duplicates, and the sum of the branch cardinalities.
  [Counting theorems](../../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Counting/Thms.lean)
- **§5, unrestricted terms.** Every term of length $n$ fits under
  $n-1$ outer binders, using natural-number subtraction. The resulting
  unrestricted count satisfies the recurrence with variable contribution one.
  Lean checks both tables in the paper at bit lengths 0–19, together with
  the context boundary at length 3.
  [Checked examples](../../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Counting/Examples.lean)
- **§7, unranking computability.** `unrank` takes a zero-based
  `Fin (count m n)` and indexes the verified list. The order is
  abstraction, applications by increasing left size and then left and
  right rank, and variable. Lean proves that every eligible term occurs
  at a rank and that distinct ranks have distinct encodings. At total
  length $n$, the variable threshold is $m \ge n-1$, as in Figure 3.
  The application's prose condition prints $m \ge n+1$ at that same
  total length. Figure 3 uses quotient and remainder by the right
  block's count for the ordered pair, where the prose refers to Cantor
  pairing. The implementation materializes the list for unranking.
  [Counting definitions](../../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Counting/Defs.lean)

## Formal generating series

The coefficients of `series m` and `seriesAll` in `PowerSeries ℚ` are the
existing counts $S_{m,n}$ and $S_{\infty,n}$ at degree $n$, the total bit
length. The variable contribution at degree $n+2$ comes from the exponent
$n$ in the variable series, so the bounded case uses $n+1 \le m$ and the
unrestricted case contributes one. Section 5's coefficient stabilization
holds for $m \ge n-1$, with natural subtraction. In particular the diagonal
coefficient $[z^n]S_n(z)$ is $S_{\infty,n}$, including the zero coefficient
at $n=0$. [Series definitions](../../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Counting/Series/Defs.lean)

The equations below use the formal inverse of $1-z$, which has constant
coefficient one. They follow coefficient by coefficient from the size
recurrences, with multiplication giving the convolution over ordered splits.

$$
\begin{aligned}
z^2 S_m(z)^2 - S_m(z) + z^2 \frac{1-z^m}{1-z} + z^2 S_{m+1}(z) &= 0, \\
z^2 S_\infty(z)^2 - (1-z^2) S_\infty(z) + \frac{z^2}{1-z} &= 0.
\end{aligned}
$$

The first is Equation (3) in §4. In the proof of Theorem 1 on p. 6, v1
prints the final term of the unrestricted recurrence form as $z^2 S_\infty(z)$.
The application convolution and the radical that follows give the quadratic
term $z^2 S_\infty(z)^2$ used above. The two-bit shift forces the constant
and linear coefficients to vanish. Induction on degree proves that the
fixed-context equations determine the entire family at once and that the
unrestricted quadratic has a unique formal solution.
[Series theorems](../../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Counting/Series/Thms.lean)
· [v1 PDF, p. 6](https://arxiv.org/pdf/1401.0379v1#page=6)

The encoding injects the size-$n$ ranks into the $2^n$ binary strings of
length $n$. Geometric comparison proves absolute summability of the
fixed-context and unrestricted coefficient series for complex $|z|<1/2$.
The exact radii, singularity analysis, radicals and coefficient asymptotics
remain outside the checked scope. [Convergence theorems](../../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Counting/Series/Convergence/Thms.lean)

```sh
lake build --wfail \
  +Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.Examples \
  +Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.Series.Thms \
  +Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.Series.Convergence.Thms
scripts/check-layout.sh
```
