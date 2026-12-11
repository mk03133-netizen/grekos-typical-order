# The asymptotic of Grekos’s function on the natural numbers

11 December 2026 · [mk03133-netizen](https://github.com/mk03133-netizen) · [Formal statements](Challenge.lean) · [Lean proof](Solution.lean)

GPT-6.3 Astra developed the argument, wrote this paper and produced the Lean formalization under human direction. The [discovery account](README.md#how-the-proof-was-found) explains the role of the AI agents and the review performed.

## Statement

For $`A\subseteq\mathbb N_0`$, write $`jA`$ for sums of exactly $`j`$ terms of $`A`$, allowing repetition. Write $`\operatorname{ord}^*(A)`$ for the least positive $`j`$ for which $`jA`$ is cofinite, with value infinity if none exists. Let $`S(k)`$ be the least $`s`$ such that, for every basis $`A`$ of order at most $`k`$, at most finitely many $`a\in A`$ satisfy $`\operatorname{ord}^*(A\setminus\{a\})>s`$.

**Theorem.** For every integer $`k\ge9`$, put $`T=\lfloor\sqrt{k}\rfloor`$, $`q=k-T`$. Then
```math
  2k-2T-\left\lfloor\frac{q}{T+1}\right\rfloor\ \le\ S(k)\ \le\ 2k.
```
In particular $`S(k)\sim 2k`$.

The upper bound is due to Cassaigne and Plagne. The argument below proves the lower bound by constructing one set $`A`$ with $`0,1\in A`$, $`kA=\mathbb N_0`$, and infinitely many distinct elements $`b_i>1`$, each of which leaves infinitely many gaps at order
```math
 h=k+q-\left\lfloor q/(T+1)\right\rfloor-T-1.
```
Since zero survives, these gaps also exclude every smaller order. Every marked deletion is regular. Indeed replacing each appearance of $`b_i`$ by $`b_i`$ copies of 1 and padding by zeros gives order at most $`kb_i`$ after deletion. The construction therefore also applies to the definition using a limsup over regular elements.

## The question

Grekos [asked for the evaluation of $`S`$](https://dml.cz/bitstream/handle/10338.dmlcz/120520/ActaOstrav_06-1998-1_11.pdf#page=7). [Plagne, Problem 6](https://gaceta.rsme.es/abrir.php?id=549#page=9), asked in 2006 whether $`S(k)\sim\beta k`$ for some real $`\beta`$. The theorem proves this with $`\beta=2`$. It also improves the general lower bound in his Theorem 7 for sufficiently large orders, as requested in Problem 5. The exact value of $`S(k)`$ at each $`k`$ is a separate question.

## Why the leading constant matters

The definition allows a different finite list of exceptional elements for each basis. A single costly deletion could therefore leave $`S(k)`$ unaffected. The construction gives an unbounded sequence of costly deletions **in the same basis**. For $`k\ge9`$, the order after each of these deletions is at least $`2k-3\lfloor\sqrt{k}\rfloor`$, and all sufficiently large ones leave a basis of order at most $`2k`$. Thus even after discarding any finite list, the general upper bound can be approached to within a vanishing relative error.

## Blocks of ordinary digits

Put $`C=2k+1`$, $`P=(T+1)C`$. For a positive integer $`X`$, its block in $`x\ge0`$ consists of the $`q`$ digits
```math
 d_j(x;X)=\left\lfloor\frac{x}{XP^j}\right\rfloor\bmod P,
 \qquad 0\le j<q,
```
where residues are chosen in $`[0,P-1]`$. Introduce finitely many blocks successively, with $`X_{i+1}`$ a multiple of $`X_i P^q`$. Write $`D=X_mP^q`$ for the period after $`m`$ blocks and $`D=1`$ initially. A number is **ordinary** if each block contains at most one nonzero digit. This property is periodic modulo $`D`$. The mark of block $`i`$ is
```math
 b_i=C X_i\sum_{j=0}^{q-1}P^j.
```
It has digit $`C`$ throughout that block, zeros in all other blocks, and lies strictly between $`X_i`$ and $`X_iP^q`$.

Every residue modulo $`D`$ is a sum of $`q`$ ordinary residues. In the mixed radix expansion of its representative, put digit $`j`$ of each block in summand $`j+1`$, and all digits in the intervening gaps and below the first block in the first summand. This adds without carries because the place values form a divisibility chain. Zero residues allow any larger number of summands.

**A lifting observation.** Fix $`D`$, $`H`$, a fixed nonnegative offset $`a`$ from a finite list, and $`q\le\ell\le k`$. For all sufficiently large multiples $`L`$ of $`D`$, suppose $`L\le S<2L`$ and $`\ell`$ prescribed residues modulo $`D`$ sum to $`S-a\pmod D`$. We can choose integers $`u_1,\ldots,u_\ell`$ in those classes, all strictly between $`H`$ and $`L`$, with sum $`S-a`$. Choose the first $`\ell-1`$ within $`D`$ of $`(S-a)/\ell`$, then use the forced last value. Each differs from the mean by at most $`kD`$, and the mean lies between $`(L-a)/k`$ and $`2L/q`$. Here $`q\ge6`$. This works uniformly in $`S`$ and all prescribed residues.

## Making a missing sum for one mark

Fix finitely many blocks and one of their marks $`b=b_i`$. We construct restrictions that force a particular large multiple of $`D`$ to be absent from $`h(A\setminus\{b\})`$, yet permit all sufficiently large $`k`$-sums. Two facts about the digits of block $`i`$ are decisive.

1. For any residue $`y\pmod D`$ there is $`t\in\{0,\ldots,T\}`$ such that at least
   ```math
   w=q-\left\lfloor q/(T+1)\right\rfloor
   ```
   digits of $`-y+tb`$ in this block are at least $`h`$. To see this, start with the representative of $`-y\bmod D`$. Each digit of $`tb`$ in this block equals $`tC<P`$. At a fixed position the resulting digit is the original digit plus $`tC`$ and a carry of zero or one, reduced modulo $`P`$. For distinct $`t`$, the circular distance between the resulting digits is at least $`C-1`$, since before the carries they are equally spaced at distance $`C`$ on a circle of length $`P`$. As $`C-1\ge h`$, at most one choice of $`t`$ puts that digit in $`[0,h-1]`$. Averaging the number of such bad positions proves the claim. Reduction modulo $`D`$ keeps these digits.
2. If $`s\le h`$ terms each have at most one nonzero digit in this block, their sum has at most $`s`$ digits there that are at least $`h`$. Indeed, in any unoccupied position of place value $`V= X_iP^j`$, the only contribution modulo $`P`$ is the carry $`\lfloor\sum_{l=1}^s(x_l\bmod V)/V\rfloor`$, strictly less than $`s`$ when $`s>0`$. The empty sum is zero. There are at most $`s`$ occupied positions.

For each residue $`y\bmod D`$ choose such a $`t=t(y)`$ and form a row of $`\ell=k-t\ge q`$ distinct labelled slots carrying ordinary residues summing to $`y-tb\pmod D`$. The intended $`k`$-term representation appends $`t`$ copies of the actual mark. Suppose an $`h`$-term sum of residue zero avoids $`b`$, every term has at most one nonzero digit in block $`i`$, and it contains one term for every slot of some row, in the required classes. The remaining
```math
 s=h-\ell=w-T-1+t\le w-1
```
terms have residue $`-y+tb`$. This contradicts facts 1 and 2. It remains to force a complete row in any attempted representation of one target, regardless of which row it might be.

## Forcing a complete row

Set $`B=h+2`$. List all ways of selecting one slot from each row, one selection for each digit position $`d=0,\ldots,J-1`$. This is a finite nonempty list. A slot permits a nonnegative quotient whose first $`J`$ base-$`B`$ digits are zero at every position where the slot was not selected. All higher digits are unrestricted. Every full row can realize any nonnegative quotient as a sum of permitted quotients, by sending each low digit to the selected slot of that row and all higher digits to the first slot.

Take a sufficiently large multiple $`M`$ of $`D`$, and set $`N=M(B^J-1)`$. A new point $`x\le N`$ must match a slot, meaning it has the specified residue modulo $`D`$ and the quotient $`\lfloor x/M\rfloor`$ is permitted by that slot. Old points are all below $`M`$ and have quotient zero.

Suppose $`h`$ points sum to $`N`$. Label each new occurrence by any matching slot, leaving old ones unlabelled. If no full row appears, select in each row an absent slot. At the corresponding position $`d`$, all quotients have digit zero. The carry from adding the remainders modulo $`M`$ is at most $`h-1`$. The lower quotient digits and this carry contribute at most
```math
 h(B^d-1)+h-1<h B^d.
```
The quotient of the sum cannot have digit $`B-1=h+1`$ at that position, whereas $`N/M=B^J-1`$ does. Therefore a full row appears. If every point except $`b`$ has at most one nonzero digit in block $`i`$, the preceding section forces every such representation to contain $`b`$.

## Operations that preserve coverage

Maintain a working set $`W\subseteq\mathbb N_0`$ with $`kW=\mathbb N_0`$, consisting of ordinary points and the current marks. Fix a cutoff $`H\ge1`$ above or equal to all current marks. Every operation preserves membership through $`H`$. Start with $`W=\mathbb N_0`$, $`H=1`$, and no blocks.

**Introduce one new block.** Choose a multiple $`X`$ of the current period $`D`$ sufficiently large for the lifting observation with offset zero and cutoff $`H`$. Keep all of $`W\cap[0,X)`$, add the new mark and add every integer greater than $`H`$ ordinary for the enlarged list of blocks. The old points have zeros in the new block. Targets below $`X`$ retain their representations by nonnegativity. For $`n\ge X`$ write
```math
 S=X+(n\bmod X),\qquad Q=(n-S)/X\ge0.
```
Split $`Q`$ among $`k`$ nonnegative quotients by distributing its first $`q`$ base-$`P`$ digits one per summand, assigning everything higher to the first. Split $`S`$ modulo the **old** period into $`k`$ ordinary classes. Lift these classes to remainders in $`(H,X)`$ summing to $`S`$ by the observation. Add the corresponding multiples of $`X`$ from the quotient split. The resulting $`k`$ points all have the required old digits since $`D\mid X`$, and each has at most one nonzero new digit. They give the required sum. Update the period to $`XP^q`$ and increase the fixed cutoff to that period.

**Protect a chosen mark.** With the current blocks fixed, form the rows and digit permissions above. Choose $`M`$ large enough for the lifting observation with offsets $`0,b,\ldots,Tb`$ and cutoff $`H`$. Keep $`W\cap[0,M)`$. Add all ordinary points greater than $`H`$ that match a slot if at most $`N`$, and all ordinary points above $`N`$. In particular newly allowed points with quotient zero may be added in $`(H,M)`$. The argument above excludes $`N`$ after deletion of the chosen mark, since other marks have zeros throughout its block. Targets below $`M`$ retain their representations. For each $`n\ge M`$, take the row $`y=n\bmod D`$ with its value $`t`$ and let
```math
 S=M+(n\bmod M),\qquad Q=(n-S)/M\ge0.
```
Route $`Q`$ among the $`k-t`$ slots of this row. Their residues sum to $`S-tb\pmod D`$ because $`D\mid M`$. Lift to remainders in $`(H,M)`$ with that exact sum. Appending the allocated multiples of $`M`$ preserves ordinariness and gives matching points. These, together with $`t`$ copies of $`b`$, represent $`n`$. Increase the fixed cutoff to $`N`$.

**Force least order exactly $`k`$.** As an extra operation take the same construction as for a protected mark, but set $`t(y)=0`$ for all rows, using $`k`$ ordinary slots summing to $`y`$ in each. The coverage proof applies with offset zero. Even with all marks present, a proposed $`(k-1)`$-term representation of the new $`N`$ cannot fill a row. At the position selected to avoid its occupied slots the lower digits and remainder carry are at most $`(k-1)B^d-1`$, which excludes the target digit. This forces a gap in $`(k-1)W`$ at the new cutoff.

## Limit

At stage $`m`$ introduce block $`m`$, protect each mark $`b_1,\ldots,b_m`$ in turn, and perform the extra operation, always using the updated cutoff. The cutoffs grow strictly. The stabilized prefixes define $`A`$. Every target has a representation once the cutoff reaches it, which then persists because all summands are nonnegative. Each mark is protected at infinitely many distinct targets, and no point added later can enter a representation of an earlier target. The extra targets likewise stay outside $`(k-1)A`$, so $`0\in A`$ gives $`\operatorname{ord}^*(A)=k`$. The marks are distinct and unbounded. This proves the lower bound. Since $`k<(T+1)^2`$, we have $`q/(T+1)<T+1`$, hence $`\lfloor q/(T+1)\rfloor\le T`$. It follows that $`2k-3T\le S(k)\le2k`$, giving the claimed limit after division by $`k`$. $`\square`$

## Finite proof of the upper bound used in Lean

This counting argument specializes the repair idea in [Bienvenu, Girard and Lê, §5](https://ems.press/content/serial-article-files/37164?nt=1#page=38). Suppose $`kA`$ covers every integer from $`n_0`$ onward and fix $`c\in A`$. For $`a\in A\setminus\{c\}`$, one integer $`y\ge0`$ with
```math
 y+ia+(k-i)c\in k(A\setminus\{a\})\qquad(0\le i\le k)
```
suffices to make $`2k(A\setminus\{a\})`$ cofinite. Indeed, in a representation of $`x\ge n_0`$ replace the $`i`$ copies of $`a`$ by $`c`$. Adding the corresponding displayed sum gives $`x+y+kc`$ with exactly $`2k`$ surviving terms.

Suppose $`2k(k+1)+1`$ distinct $`a\ne c`$ in $`A`$ lack such a $`y`$. Bound those elements and $`c`$ by $`D`$, and put $`L=kD+1`$. For every such $`a`$ and $`n_0\le y<n_0+L`$ choose a failing $`i`$. Its target $`z=y+ia+(k-i)c`$ lies in $`[n_0,n_0+2L)`$. Fix a $`k`$-term representation of each possible $`z`$. One of its terms must equal $`a`$. The target, the position of that term and $`i`$ together determine $`a,y`$. There are at most $`2Lk(k+1)`$ such triples, fewer than the number of pairs. This proves the upper bound.

## Formal verification

[Grekos.lean](Grekos.lean) is self-contained over mathlib v4.36.0 (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). The two statements in [Challenge.lean](Challenge.lean) use only mathlib sumsets and elementary quantifiers. [Solution.lean](Solution.lean) proves both without importing the challenge. See [the check record](CHECKS.md) for verification details. The listed dependencies are `propext`, `Classical.choice` and `Quot.sound`.

* `Grekos.S_le_iff` characterizes $`S(k)\le s`$ using the finite complements of mathlib sumsets and a finite exceptional set for each $`A`$.
* `Grekos.construction` and `Grekos.exact_witness` give a basis of least order $`k`$ with arbitrarily large regular deletions that require at least the stated lower bound.
* `Grekos.bounds` and `Grekos.asymptotic` give both finite inequalities for $`k\ge9`$ and the real limit $`S(k)/k\to2`$.

The formal construction simplifies the rows. It uses $`q`$ ordinary slots, $`t`$ copies of the mark and $`T-t`$ zeros. Rows are indexed modulo $`M`$, and the protected block uses $`C=q+1`$. Each row leaves exactly $`s=q-\lfloor q/(T+1)\rfloor-1`$ terms to complete a forbidden representation. Since $`s<q`$, the carry test only needs to distinguish digits at least $`q`$. The extra operation for least order uses $`k`$ ordinary slots. The formal proof also derives the upper bound directly by the preceding finite count.

## References and scope

* J. Cassaigne and A. Plagne, [Grekos’ S function has a linear growth](https://doi.org/10.1090/S0002-9939-04-07344-7), Proc. Amer. Math. Soc. 132 (2004), 2833–2840. Upper bound.
* V. Lambert, T. H. Lê and A. Plagne, [Additive bases in groups](https://home.olemiss.edu/~leth/papers/additive_bases.pdf#page=2), §1.1, equations (6)–(7) and the question following them. This asks for existence of a linear asymptotic on the natural numbers.
* P.-Y. Bienvenu, B. Girard and T. H. Lê, [On additive bases in infinite abelian semigroups](https://ems.press/content/serial-article-files/37164?nt=1#page=9), J. Comb. Algebra 7 (2023), 1–44, §1.4 and Theorem 9. The [December 2024 revision, §1.4](https://arxiv.org/pdf/2002.03919v3#page=6) also states the natural-number asymptotic as open.

## Concurrent work

These publicly circulated arguments provide context. The proof above uses none of them as a premise. [Issue 1597](https://github.com/1337isnot1337/solved-conjectures/issues/1597) tracks the all-orders question.

On 11 December 2026, 1337isnot1337 posted a [candidate proof of the same limit](https://github.com/1337isnot1337/solved-conjectures/issues/1597#issuecomment-7638570516) and a [refinement](https://github.com/1337isnot1337/solved-conjectures/issues/1597#issuecomment-7638620783) in that issue. These sketches appeared before our public release. We learned of them after independently completing the written proof and Lean formalization. Their approach assigns a separate modulus to each marked element and uses a thin additive basis to force gaps. The refinement also proposes a common exact order after deleting any nonempty subset of the marked elements. Our proof treats individual deletions. We have not independently checked the modular argument.

* The [9 December order-five construction for Erdős problem 881](https://github.com/AAdityaisme/open-math-problem/blob/54ad63b49fad50ca91f5117bcb874172e3512e50/erdos-881/order5-proof.tex) contains a stronger singleton implication than its headline. Its schedule returns to a fixed positive element $`a`$ at the stages indexed by $`(a,r)`$ for every sufficiently large $`r`$. The increasing targets remain missed after deleting $`a`$. Conditional on the construction, this gives $`S(5)\ge7`$, hence $`S(k)\ge k+2`$ for $`k\ge5`$ by [Plagne, Theorem 8](https://gaceta.rsme.es/abrir.php?id=549#page=8). See also [the public discussion of this implication](https://github.com/1337isnot1337/solved-conjectures/issues/1530#issuecomment-7636421502).
* A [separate manuscript](https://github.com/1337isnot1337/solved-conjectures/tree/655feb0f04a2f76c6846b6be6e4d05adf17d7770/results/erdos-nathanson-simultaneous-orders) claims a family with exact order $`k+2`$ after every nonempty finite deletion for $`k\ge4`$. Another [11 December manuscript](https://github.com/1337isnot1337/solved-conjectures/tree/78d9da8c792000a5582226020d200feb16367b3c/research/grekos-typical-order) claims $`S(3)=5`$. We have not independently verified these manuscripts. Even if both hold, strict increase from a fixed order only propagates a constant additive gain. Our theorem concerns the leading coefficient for unbounded orders. Its witnesses make a claim about infinitely many individual deletions in one set, with no requirement on the other deletions.
* For the distinct question of removing an infinite subset at order $`k+1`$, see [Guillabert and Camelo](https://arxiv.org/abs/2612.07791) and [Yan](https://arxiv.org/abs/2612.11282).
