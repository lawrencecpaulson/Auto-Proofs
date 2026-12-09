theory Hermite_Resolution_Regression
  imports Main
begin

text \<open>A Boolean reduction of the slow chained forw_subst step in
  AFP Hermite, with all domain-specific symbols replaced by fixed functions.
  The repeated pivot term is expanded before resolution.\<close>
context
  fixes f0 :: "bool \<Rightarrow> bool \<Rightarrow> bool"
  fixes f1 :: "bool"
  fixes f2 :: "bool \<Rightarrow> bool"
  fixes f3 :: "(bool \<Rightarrow> bool \<Rightarrow> bool) \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool"
  fixes f4 :: "(bool \<Rightarrow> bool) \<Rightarrow> bool"
  fixes f5 :: "bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool"
  fixes f6 :: "(bool \<Rightarrow> bool \<Rightarrow> bool) \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool"
  fixes f7 :: "(bool \<Rightarrow> bool) \<Rightarrow> bool \<Rightarrow> bool"
begin

ML \<open>
  val ctxt = @{context};
  val pivot = @{term \<open>f4 (\<lambda>n. f7 (f6 f0 (f2 f1)) n \<noteq> False)\<close>};
  val template = @{term \<open>f7 (f6 (f5 (f0 (f0 (f2 (f2 (pivot))) (f2 (pivot))) (f7 (f6 (f3 f0 (f2 f1) (f0 (f2 (f7 (f0 f1) (pivot))) (f7 (f6 f0 (f2 f1)) (pivot)))) (f2 f1)) (pivot)))) f1) (f4 (\<lambda>n. f7 (f6 f0 f1) n \<noteq> False))\<close>};
  val rhs = Term.subst_free [(Free ("pivot", @{typ bool}), pivot)] template;
  val lhs = @{term \<open>a::bool\<close>};
  val eq = Thm.assume (Thm.cterm_of ctxt
    (HOLogic.mk_Trueprop (HOLogic.mk_eq (lhs, rhs))));
  val neq = Thm.assume (Thm.cterm_of ctxt
    (HOLogic.mk_Trueprop (HOLogic.mk_not (HOLogic.mk_eq (rhs, @{term False})))));
  val rule = Proof_Context.get_thm ctxt "forw_subst";
  val start = Time.now ();
  val result = Seq.pull (Drule.multi_resolve (SOME ctxt) [eq, neq] rule);
  val _ = if is_some result then () else error "resolution failed";
  val _ = writeln ("Hermite resolution step: " ^
    Time.toString (Time.- (Time.now (), start)));
\<close>

end
end
