# The asymptotic of Grekos’s typical order

**The limit is 2.** For an additive basis of the natural numbers, deleting a single element can nearly double the order, even if we are allowed to disregard any finite set of exceptional elements.

[Written proof](PAPER.md) · [Formal statements](Challenge.lean) · [Lean proof](Solution.lean) · [Verification record](CHECKS.md) · [Discussion in issue 1597](https://github.com/1337isnot1337/solved-conjectures/issues/1597)

## The result

Write $`hA`$ for the set of sums of exactly $`h`$ elements of $`A`$, allowing repetitions. Let $`S(h)`$ be the least $`s`$ for which every set $`A`$ of nonnegative integers with cofinite $`hA`$ has only finitely many elements $`a`$ such that $`s(A\setminus\{a\})`$ misses infinitely many integers. For every $`h\ge 9`$ we prove

```math
2h-3\lfloor\sqrt h\rfloor \le S(h) \le 2h,
\qquad \lim_{h\to\infty}\frac{S(h)}{h}=2.
```

[Cassaigne and Plagne](https://doi.org/10.1090/S0002-9939-04-07344-7) proved the upper bound. The new ingredient is the lower bound. It answers [Plagne’s Problem 6, p. 199](https://gaceta.rsme.es/abrir.php?id=549#page=9), the question after (7) in [Lambert, Lê and Plagne](https://home.olemiss.edu/~leth/papers/additive_bases.pdf#page=2), and the natural-number case in [Bienvenu, Girard and Lê, §1.4](https://arxiv.org/pdf/2002.03919v3#page=6). The exact values at individual orders are a separate question.

For example, at order 100, one basis has infinitely many elements whose individual deletion leaves a basis of order at least 172. The sharper bound in the [paper](PAPER.md) gives this value with $`T=10`$ and $`q=90`$.

**Concurrent work.** [1337isnot1337](https://github.com/1337isnot1337/solved-conjectures/issues/1597#issuecomment-7638570516) posted a different candidate construction for the same limit shortly before this repository went public. We developed the digit-block proof independently. See the [comparison and links](PAPER.md#concurrent-work).

## How the proof was found

[mk03133-netizen](https://github.com/mk03133-netizen) directed the project and is publishing this result. **GPT-6.3 Astra**, working through Codex, developed the mathematical argument, wrote the exposition and formalized the proof in Lean 4. A separate AI agent reviewed the original proof and checked the formal statement against the published definition. This is an AI-generated research result. External mathematical review is welcome.

The search began with attempts at [Erdős problem 881](https://erdosproblems.ai/wiki/problems/additive_bases/E0881) on removing infinite subsets from a basis. Several attempts tried to force a gap after **every** individual deletion. For Grekos’s function we only need **infinitely many** costly deletions in the same basis. That observation made it possible to give each designated element its own block of digits.

In its block the designated element changes all the digits at once, whereas each ordinary summand can change only one directly. A second set of digit restrictions forces any proposed representation of a chosen target to use up an entire row of summands. Without the designated element, too few terms remain to supply the required digits, even accounting for carries. Revisiting each element at larger targets turns one missing sum into infinitely many. The [paper](PAPER.md) gives the construction, the coverage argument and the relationship to concurrent work.

## Reproduce the formal checks

The project pins Lean and mathlib v4.36.0. With Lean installed through elan, run the following from the repository root.

```sh
lake exe cache get
lake build Solution
lake env lean -DwarningAsError=true Solution.lean
```

* [Challenge.lean](Challenge.lean) states the claims directly using mathlib sumsets. Its two intentional `sorry` placeholders define the tasks for comparison.
* [Solution.lean](Solution.lean) imports [Grekos.lean](Grekos.lean) and proves both claims independently of the challenge. Neither proof file contains a placeholder. The solution prints the axiom dependencies.
* [CHECKS.md](CHECKS.md) records the local statement comparison and acceptance by Lean’s kernel, NanoDa and con-ron. On a supported Linux host with bubblewrap, the corresponding Lake comparison command is `lake comparator --config comparator.json`.

Please report any discrepancy in the mathematics, formal statement, attribution or prior literature through this repository’s issues.
