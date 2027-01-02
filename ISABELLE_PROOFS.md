# Developing Isabelle/HOL proofs

These conventions cover planning a formalisation, introducing definitions
and theorem statements, and drafting structured Isar proofs.

## Develop and check the proof

- Before proving anything substantial, inspect the relevant theory, its
  imports, and existing nearby lemmas. Search the current project first, then
  Isabelle library material, then AFP if needed.
- Decide early whether the proof is likely to be short or long. For a short
  proof, try one or two steps at a time and inspect the result. For a longer
  proof, sketch structured Isar first, then fill in the subgoals one by one.
  Factor recurring arguments into lemmas.
- Keep automation bounded. Prefer explicit fact sets and small search spaces
  over repeated blind `simp`/`auto`/`metis` attempts.
- Recheck often at the smallest useful scope. Inspect the proof state first,
  then check the theory file, then the session.
- When interactive proof tools are unavailable, say so briefly and use
  shell-based exploration and local checks. Use plain `isabelle build` for
  final validation or when working without interactive tools.

## Choose statements that callers can use

- Search for the mathematical fact before adding a lemma. If an existing theorem
  gives the required instance directly, instantiate it at the point of use.
  Give a useful independent result a name even when it has a single caller.
  Use `theorem` or `proposition` for the headline results and `lemma` for
  supporting facts when that helps the reader find the main result.
- When the same hypotheses or construction recur, identify the shared
  mathematics. A predicate can express admissibility, a locale can fix
  assumptions for a family of results, and a lemma can capture a repeated
  argument. Preserve bounds or hypotheses that distinguish the cases.
- For a definition using `SOME` with a substantial body, name the predicate
  and prove the rules callers will need immediately after the definition.
  Prove that the selected value satisfies the predicate under an existence
  hypothesis. If admissible witnesses give the same value, prove how to
  evaluate it from any one of them. If the definition specifies a default,
  give that case its own rule. The AFP theory `Diagonal_Ramsey/Book.thy`
  illustrates this pattern with `choose_central_vx`.

## Write the Isar argument

- Use Sledgehammer to find proofs of simple facts. Keep a suggestion only
  if it replays and reads clearly. As a rule of thumb, keep at most five
  explicitly cited facts. Minimise a longer suggestion and recheck it. If
  it still needs more than five facts, look for a direct lemma or split
  the argument into meaningful Isar steps.
- Use `obtain` directly for a witness needed only inside a proof. For a long equation,
  bind its sides with `(is "?lhs = ?rhs")` when they recur in the proof.
- To obtain a local witness function in Isabelle/HOL, chain the preceding
  `\<forall>x. \<exists>y. P x y` fact into
  `then obtain f where "\<forall>x. P x (f x)" by metis`.
  This usually saves an explicit `SOME` definition. For pointwise existence
  restricted to `A`, keep the domain condition in the conclusion,
  e.g. `then obtain f where "P x (f x)" if "x \<in> A" for x by metis`.
- Use `then` when the next step consumes the preceding fact and `with` when
  it also needs another fact. Collect independent facts with `moreover` and
  `ultimately`. Use `also` and `finally` when the intermediate expressions
  explain a calculation.
- Use `assms`, `that`, or a cartouche such as `\<open>i \<in> I\<close>` for
  short, unambiguous facts. Name a fact when the name explains a substantial
  step, supports repeated reference, or makes an instantiation readable.
- Break lines where the proof changes structure. When a `have` needs a
  second line, put the break before `if` and keep the side condition together.

  ~~~isabelle
  have "f x \<in> f ` A"
    if "x \<in> A" for x
    using that by blast
  ~~~
