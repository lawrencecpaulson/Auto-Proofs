theory Unify_Cycle_Regression
  imports Main
begin

method_setup fails = \<open>
  Method.text_closure >> (fn text => fn ctxt => fn facts => fn st =>
    if is_none (Seq.pull (Seq.filter_results (Method.evaluate_runtime text ctxt facts st)))
    then Seq.single (Seq.Result st)
    else Seq.single (Seq.Error (fn () => "fails: the method has a result")))
\<close>

lemma False_aux:
  "(G True, \<lambda>x::bool \<Rightarrow> bool. x (\<not> F v)) = (False, v) \<Longrightarrow> F = (\<lambda>w. w id) \<Longrightarrow> False"
  by (metis (no_types) id_apply prod.inject)

lemma attempted_bad: False
  apply (rule False_aux)
  apply (fails \<open>rule refl\<close>)
  oops

end
