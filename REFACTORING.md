# Instructions for refactoring Isabelle proofs

Apply these guidelines with judgment: the aim is to improve clarity and discard chaff while preserving useful results and the structure of the proof.

## Simple cosmetic issues

Lets of tiny theory files (< 15KB) should be avoided by combining closely related files (when convenient).

Actual Greek letters α, β, γ, ... are preferable to `alpha`, `beta`, `gamma`, excluding only those (notably λ) that are already reserved. In an ε-δ proof, ε is preferable to `eps` or `e`. Recall that Isabelle files must use special character escapes like \<alpha> rather than any Unicode character.

The syntax ¦x¦ is preferable to `abs x`. Ditto for `floor`, `ceiling`, etc.
Always use \<rat> never Rats, etc. for other number sets. Prefer \<dots> to "...".

The functions `of_nat`, `of_int`, etc., may need a type constraint, but type-constrained variants of some exist; `real N` is always better than `(of_nat N :: real)`; there's also `real_of_nat`, etc.

Implicit type coercions are occasionally desirable: `... / real N` can usually be abbreviated to `... / N` and similarly for `of_int N * π`. 

Judge line lengths as they appear in Isabelle. An escape such as `\<alpha>` counts as one character. Join short lines when the expression fits comfortably in about 80 displayed characters. When a break helps, put it at a boundary in the expression or proof.

## Eliminating needless proofs

A typical development will have either (1) a headline result and perhaps corollaries of that result or (2) a library of useful results. Use `proposition` or `theorem` for end results and `lemma` for supporting facts when that distinction clarifies the presentation. Delete or inline unreferenced internal results that have no clear independent use; retain useful statements regardless of whether the theory file calls them lemmas, propositions, or theorems. You can use `unused_thms` to list all theorems proved in a theory and not used.

Within an individual proof, facts that do not take part in the conclusion should be deleted. 

Any lemma or local fact that is simply an instance of an existing theorem should be deleted. 

Since deletion can reveal other unused material, this step should be iterated. 

## Eliminating the clutter of unnecessary assumption/fact labels

If the proof has `using` or `from` or even `metis` / `meson` that refers to the label of the previous proof, use `then` or `with` to eliminate the reference. And if it refers to several previous labels, try to rewrite the proof using either `moreover` / `ultimately` or `also` / `finally` to eliminate those references. 

Subscripting of facts is undesirable; e.g. replace `arith_simps(63)` by the original lemma name if it exists. 

Use `assms` and `that` whenever possible, assigning labels to individual assumptions only when necessary to avoid subscripting. 

Brief facts of no more than five symbols, e.g. `T ≠ 0` or `f x ∈ A` do not need labels and can instead be referenced using cartouches. 

After carrying out these steps, unused labels should be deleted. 

## Tips about descriptions: SOME (Hilbert Choice), LEAST, etc.

A definition involving SOME can be difficult to work with. A model to follow is `choose_central_vx` in Diagonal_Ramsey/Book.thy. (1) the body of the SOME is defined separately for ease of reference and (2) typical use cases are pre-proved as lemmas right afterwards. Once you've done this, existing proofs that reason explicitly about SOME can be cleaned up significantly. Similarly for LEAST and other operators that describe a value by a formula.

## Making proofs more concise

We want to make proofs smaller 
* by making them more direct
* eliminating needless repetition  
* shortening overly long calculations

Proving "∃x. P x & Q x" via "have" and feeding the result to "obtain" has a wasted step; the "obtain" should be provable directly.

If a proof proceeds by building up a long chain of facts with trivial proofs, consider shortening the chain by combining adjacent steps. Ditto for a long `also` / `finally` chain where the separate steps are trivial.

When the *statement* of a lemma or local fact is much longer (as text) than the *proof* of that fact, that lemma is a candidate for elimination, especially if it is used only once or twice, by incorporating its short proof into subsequent proofs to reduce the repetition of formulas; however, not if the new proof becomes significantly more complicated. 

A theorem with long and complicated assumptions or conclusions is always undesirable, especially if those formulas are repeated elsewhere. Consider whether those formulas actually describe some abstract concept, which should be captured formally using a definition or locale.

Abbreviation via `abbreviation` / `let` is valuable for avoiding repetition, but never for large formulas or with repeated arguments in the defininens. 

In any proof of the form X=Y where X or Y (presumed to be complicated) are repeated, use the abbreviation facility `(is "?lhs = ?rhs")` in the theorem/fact header. 

