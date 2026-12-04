# Eventual periodicity for OEIS A117339

For the recurrence in [OEIS A117339](https://oeis.org/A117339), let $a_0$ and $a_1$ be positive integers. For each $n \ge 0$, set $s = a_n + a_{n+1}$ and define

$$
a_{n+2} =
\begin{cases}
s & \text{if } s \text{ is prime}, \\
\dfrac{s}{P^{+}(s)} & \text{if } s \text{ is composite},
\end{cases}
$$

where $P^{+}(s)$ is the largest prime factor of $s$. For every pair of positive seeds, there are a starting index $N$ and an integer $p > 0$ such that $a_{n+p} = a_n$ for all $n \ge N$. The formalized claim is eventual periodicity, and the possible cycles remain outside its scope.

## Mathematical context and proof

The OEIS entry reports computations for starting pairs $(1, b)$ with $1 \le b \le 2000$ and conjectures eventual periodicity for all positive starting pairs. The theorem settles that conjecture for the largest-prime-factor divisor rule. For comparison, [Back and Caragiu](https://doi.org/10.1080/00150517.2010.12428090) prove eventual periodicity for a recurrence that replaces the sum by its largest prime factor. [Conway's subprime Fibonacci rule](https://arxiv.org/abs/1207.5099) divides a composite sum by its least prime factor. These problems connect local arithmetic rules with the long-term behavior of Fibonacci-like recurrences.

The proof handles orbits starting from two even terms by boundedness and reduces the remaining case to coprime pairs. Its [height estimate weighted by residues modulo six](A117339/Comparison.lean#L223) strengthens the R2.H1 descent argument from 7-smooth to 5-smooth sums, whose prime factors all belong to $\{2, 3, 5\}$. The height contracts at steps whose sums have a prime factor above five. If no consecutive pair repeats, the height tends to infinity. Along a suitable normalized subsequence, a constant divisor gives an ordinary step in the limiting recurrence, and a diverging divisor gives a zero output.

The proof derives a specialized lower bound for linear forms in logarithms from the [upstream Lean formalization of Baker's estimate](https://github.com/mccorvie/riemann-masullo/pull/7682). Mark the offsets at which the actual sums are eventually 5-smooth along the chosen subsequence. Using the bound, the [alignment argument](A117339/Alignment.lean#L939) shows that the ratio of the actual sums at any two fixed marked offsets eventually equals the ratio of the corresponding sums in the limiting recurrence. Finite comparison inequalities, checked in Lean, exclude the resulting limiting behavior.

The modular proof passed local Comparator verification on 3 December 2026 (UTC+8). The [Left to Solve pull request](https://github.com/lefttosolve2/open-math-agents/pull/187349) was opened the next day. Its [submitted commit](https://github.com/lefttosolve2/open-math-agents/commit/44f710079e1fd0ecb533af8feca7fd4e61b7cbf4) uses the R3 parity reduction and splits the proof across files to fit the default 512 KiB per-file limit. This project proves the same theorem directly in its own Lean modules and shares proof ideas with the R3 version.

## Statement and verification

`Challenge.lean` states the [Left to Solve conjecture](https://lefttosolve.com/p/oeis-a117339) as `OMA.S_oeis_a117339.main`, and `Solution.lean` proves the matching declaration. `comparator.json` selects this theorem and the three permitted axioms. `lean-toolchain` and `lake-manifest.json` pin the build environment.

```sh
lake exe cache get
lake build
lake comparator
```

Comparator's sandboxed mode uses `bubblewrap` on Linux.

The original single-file Lean proof will be available from the repository's [Releases page](https://github.com/fstyou/oeis-a117339-proof/releases) together with its SHA-256 checksum file and OpenTimestamps proof. The checksum is also recorded in [Left to Solve issue #186318](https://github.com/lefttosolve2/open-math-agents/issues/186318).

## Production and review

I selected the problem from Left to Solve, commissioned the work in OpenAI Codex, and maintain the repository, as recorded in the [formalization metadata](formalization.yaml). Codex generated the project-specific mathematical argument and original single-file Lean proof. It also ported the proof to the modular project and drafted parts of the submission documentation. The development adapts the RiemannMasullo Lean port of the HOL Light development for Baker's estimate. I have not independently understood or reviewed the argument. Local Comparator verification of the modular proof passed with Lean 4.35.0 and NanoDa. The declaration uses `propext`, `Classical.choice`, and `Quot.sound`.

## Citation

Fengshi Zhan. [*Eventual periodicity for OEIS A117339*](https://github.com/fstyou/oeis-a117339-proof). Lean formalization, 2026.

## Licence and attribution

The repository is distributed under [Apache-2.0](LICENSE). The [third-party attribution](NOTICE) identifies the RiemannMasullo and HOL Light notices retained in the adapted Baker source.
