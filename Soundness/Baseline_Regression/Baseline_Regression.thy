theory Baseline_Regression
  imports Main
begin

method_setup fails = \<open>
  Method.text_closure >> (fn text => fn ctxt => fn facts => fn st =>
    if is_none (Seq.pull (Seq.filter_results (Method.evaluate_runtime text ctxt facts st)))
    then Seq.single (Seq.Result st)
    else Seq.single (Seq.Error (fn () => "fails: the method has a result")))
\<close>

lemma "\<exists>p f. p = (\<not> f p)"
  apply (intro exI)
  apply (fails \<open>rule refl\<close>)
  oops

lemma "\<exists>v. \<forall>y. v y = y (v (\<lambda>z::'b. d::'b))"
  apply (rule exI, rule allI)
  apply (fails \<open>rule refl\<close>)
  oops

lemma "\<exists>F G. (\<forall>j::bool. F (\<lambda>z. z j) = (G::bool)) \<and> F (\<lambda>z. True) = True \<and> F (\<lambda>z. False) = False"
  apply (rule exI, rule exI, rule conjI, rule allI)
  apply (fails \<open>rule refl, rule conjI, rule refl, rule refl\<close>)
  oops

end
