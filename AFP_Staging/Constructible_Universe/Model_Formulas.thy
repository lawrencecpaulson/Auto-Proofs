section \<open>First-order predicates in transitive models\<close>

theory Model_Formulas
  imports Absolute_Tuples
begin

definition represents where
  "represents p P \<longleftrightarrow> (\<forall>M e. transitive_ZF M \<longrightarrow> range e \<subseteq> M \<longrightarrow>
    set_satisfies M e p = P M e)"

definition first_order where "first_order P \<longleftrightarrow> (\<exists>p. represents p P)"
definition formula_for where "formula_for P = (SOME p. represents p P)"

lemma formula_for_correct: "first_order P \<Longrightarrow> represents (formula_for P) P"
  unfolding first_order_def formula_for_def by (rule someI_ex)

lemma first_orderI:
  assumes "\<And>M e. transitive_ZF M \<Longrightarrow> range e \<subseteq> M \<Longrightarrow> set_satisfies M e p = P M e"
  shows "first_order P"
  using assms unfolding first_order_def represents_def by blast

context transitive_ZF
begin

lemma formula_for: "\<lbrakk>first_order P; range e \<subseteq> M\<rbrakk> \<Longrightarrow> set_satisfies M e (formula_for P) = P M e"
  using formula_for_correct transitive_ZF_axioms unfolding represents_def by blast

lemma separate_formula:
  assumes "first_order P" "A \<in> M" "range e \<subseteq> M"
  shows "ZFC_in_HOL.set {x\<in>elts A. P M (e(v:=x))} \<in> M"
proof -
  have "P M (e(v:=x)) = set_satisfies M (e(v:=x)) (formula_for P)" if "x \<in> elts A" for x
    by (rule formula_for[OF assms(1), symmetric], rule model_env_update[OF assms(3)])
       (use transitive[OF assms(2)] that in blast)
  then have "{x\<in>elts A. P M (e(v:=x))} = {x\<in>elts A. set_satisfies M (e(v:=x)) (formula_for P)}" by blast
  with separation[OF assms(2,3), where v=v and p="formula_for P"] show ?thesis by simp
qed

end

named_theorems first_order_intros

lemma fo_mem [first_order_intros]: "first_order (\<lambda>M e. e i \<in> elts (e j))"
  by (rule first_orderI[where p="Member i j"]) simp

lemma fo_equal [first_order_intros]: "first_order (\<lambda>M e. e i = e j)"
  by (rule first_orderI[where p="Equal i j"]) simp

lemma fo_neg [first_order_intros]: "first_order P \<Longrightarrow> first_order (\<lambda>M e. \<not> P M e)"
  unfolding first_order_def represents_def by (metis Membership_Logic.satisfies.simps(3))

lemma fo_conj [first_order_intros]:
  "first_order P \<Longrightarrow> first_order Q \<Longrightarrow> first_order (\<lambda>M e. P M e \<and> Q M e)"
  unfolding first_order_def represents_def by (metis Membership_Logic.satisfies.simps(4))

lemma fo_disj [first_order_intros]:
  "first_order P \<Longrightarrow> first_order Q \<Longrightarrow> first_order (\<lambda>M e. P M e \<or> Q M e)"
  using fo_neg[OF fo_conj[OF fo_neg[of P] fo_neg[of Q]]] by simp

lemma fo_imp [first_order_intros]:
  "first_order P \<Longrightarrow> first_order Q \<Longrightarrow> first_order (\<lambda>M e. P M e \<longrightarrow> Q M e)"
  using fo_disj[OF fo_neg[of P], of Q] by (simp only: imp_conv_disj)

lemma fo_iff [first_order_intros]:
  "first_order P \<Longrightarrow> first_order Q \<Longrightarrow> first_order (\<lambda>M e. P M e = Q M e)"
  using fo_conj[OF fo_imp[of P Q] fo_imp[of Q P]] by (simp only: iff_conv_conj_imp)

lemma fo_exists [first_order_intros]:
  assumes "first_order (\<lambda>M e. P M (e \<circ> Suc) (e 0))"
  shows "first_order (\<lambda>M e. \<exists>x\<in>M. P M e x)"
proof -
  from assms obtain p where represents: "represents p (\<lambda>M e. P M (e \<circ> Suc) (e 0))"
    unfolding first_order_def by blast
  show ?thesis
  proof (rule first_orderI[where p="call_formula (Membership_Logic.Exists 0 p) [0] 0"])
    fix M and e :: "nat \<Rightarrow> V" assume "transitive_ZF M" "range e \<subseteq> M"
    let ?g = "case_nat (e 0) e"
    have "set_satisfies M (?g(0:=x)) p = P M e x" if "x \<in> M" for x
    proof -
      have env: "range (?g(0:=x)) \<subseteq> M" using that \<open>range e \<subseteq> M\<close>
        by (auto simp: image_subset_iff split: nat.splits)
      have "(?g(0:=x)) \<circ> Suc = e" by (rule HOL.ext) simp
      with represents env \<open>transitive_ZF M\<close> show ?thesis unfolding represents_def by fastforce
    qed
    then show "set_satisfies M e (call_formula (Membership_Logic.Exists 0 p) [0] 0) = (\<exists>x\<in>M. P M e x)"
      by (simp add: satisfies_call_zero cong: bex_cong)
  qed
qed

lemma fo_all [first_order_intros]:
  assumes "first_order (\<lambda>M e. P M (e \<circ> Suc) (e 0))"
  shows "first_order (\<lambda>M e. \<forall>x\<in>M. P M e x)"
  using fo_neg[OF fo_exists[where P="\<lambda>M e x. \<not> P M e x", OF fo_neg[OF assms]]] by simp

method_setup synthesize_formula = \<open>Scan.succeed (fn ctxt =>
  let
    val rules = Named_Theorems.get ctxt \<^named_theorems>\<open>first_order_intros\<close>
    val ss = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps @{thms comp_apply}
  in SIMPLE_METHOD' (REPEAT_ALL_NEW (resolve_tac ctxt rules THEN_ALL_NEW asm_full_simp_tac ss)) end)\<close>

abbreviation formula_test where
  "formula_test p M xs \<equiv> set_satisfies M (prefix_env xs (\<lambda>_. hd xs)) p"

lemma fo_test:
  assumes "js \<noteq> []"
  shows "first_order (\<lambda>M e. formula_test p M (map e js))"
  by (rule first_orderI[where p="rename_formula p (prefix_env js (\<lambda>_. hd js))"])
     (simp only: satisfies_rename_formula prefix_env_map, simp add: assms hd_map comp_def)

lemma fo_pair [first_order_intros]: "first_order (\<lambda>M e. e k = \<langle>e i,e j\<rangle>)"
  by (rule first_orderI[where p="pair_fm i j k"]) (simp add: transitive_ZF.satisfies_pair_fm)

lemma fo_next [first_order_intros]: "first_order (\<lambda>M e. e j = succ (e i))"
  by (rule first_orderI[where p="next_fm i j"]) (simp add: transitive_ZF.satisfies_next_fm)

lemma fo_zero [first_order_intros]: "first_order (\<lambda>M e. e i = 0)"
  by (rule first_orderI[where p="zero_fm i"]) (simp add: transitive_ZF.satisfies_zero_fm)

lemma fo_ord [first_order_intros]: "first_order (\<lambda>M e. Ord (e i))"
proof (rule first_orderI[where p="rename_formula ordinal_formula (\<lambda>_. i)"])
  fix M and e :: "nat \<Rightarrow> V" assume "transitive_ZF M" "range e \<subseteq> M"
  interpret transitive_ZF M by fact
  have "range (e \<circ> (\<lambda>_. i)) \<subseteq> M" using \<open>range e \<subseteq> M\<close> by auto
  from ordinal_formula_absolute[OF this transitive] show "set_satisfies M e (rename_formula ordinal_formula (\<lambda>_. i)) = Ord (e i)"
    by (simp add: satisfies_rename_formula)
qed

lemma fo_cong:
  assumes "first_order P" "\<And>M e. \<lbrakk>transitive_ZF M; range e \<subseteq> M\<rbrakk> \<Longrightarrow> P M e = Q M e"
  shows "first_order Q"
  using assms unfolding first_order_def represents_def by blast

lemma fo_subset [first_order_intros]: "first_order (\<lambda>M e. e i \<le> e j)"
proof (rule fo_cong[where P="\<lambda>M e. \<forall>x\<in>M. x \<in> elts (e i) \<longrightarrow> x \<in> elts (e j)"])
  show "first_order (\<lambda>M e. \<forall>x\<in>M. x \<in> elts (e i) \<longrightarrow> x \<in> elts (e j))" by synthesize_formula
  fix M and e :: "nat \<Rightarrow> V" assume "transitive_ZF M" "range e \<subseteq> M"
  interpret transitive_ZF M by fact
  have "elts (e i) \<subseteq> M" using \<open>range e \<subseteq> M\<close> transitive by blast
  then show "(\<forall>x\<in>M. x \<in> elts (e i) \<longrightarrow> x \<in> elts (e j)) = (e i \<le> e j)" unfolding less_eq_V_def by blast
qed

lemma fo_row [first_order_intros]: "first_order (\<lambda>M e. \<langle>e i,e j\<rangle> \<in> elts (e r))"
  by (rule first_orderI[where p="row_fm r i j"]) (simp add: transitive_ZF.satisfies_pair_member_call)

lemma fo_test3 [first_order_intros]: "first_order (\<lambda>M e. formula_test p M [e i,e j,e k])"
  using fo_test[of "[i,j,k]" p] by simp

lemma fo_test4 [first_order_intros]: "first_order (\<lambda>M e. formula_test p M [e i,e j,e k,e l])"
  using fo_test[of "[i,j,k,l]" p] by simp

lemma fo_omega [first_order_intros]: "first_order (\<lambda>M e. e i = \<omega>)"
proof (rule fo_cong[where P="\<lambda>M e. \<forall>x\<in>M. x \<in> elts (e i) \<longleftrightarrow>
                      x=0 \<or> (\<exists>y\<in>M. y \<in> elts (e i) \<and> x=succ y)"])
  show "first_order (\<lambda>M e. \<forall>x\<in>M. x \<in> elts (e i) \<longleftrightarrow> x=0 \<or> (\<exists>y\<in>M. y \<in> elts (e i) \<and> x=succ y))"
    by synthesize_formula
  fix M and e :: "nat \<Rightarrow> V" assume "transitive_ZF M" "range e \<subseteq> M"
  interpret transitive_ZF M by fact
  have dom: "elts (e i) \<subseteq> M" using \<open>range e \<subseteq> M\<close> transitive by blast
  show "(\<forall>x\<in>M. x \<in> elts (e i) \<longleftrightarrow> x=0 \<or> (\<exists>y\<in>M. y \<in> elts (e i) \<and> x=succ y)) \<longleftrightarrow> e i = \<omega>"
    (is "?ind \<longleftrightarrow> _")
  proof
    assume ind: ?ind
    have "ord_of_nat n \<in> elts (e i)" for n
    proof (induction n)
      case 0 from ind[rule_format, OF zero_closed] show ?case by simp
    next
      case (Suc n)
      from ind[rule_format, OF nat_closed[of "Suc n"]] Suc.IH nat_closed[of n] show ?case by auto
    qed
    moreover have "x \<in> elts \<omega>" if "x \<in> elts (e i)" for x
      using that
    proof (induction x rule: eps_induct)
      case (step x)
      then have "x = 0 \<or> (\<exists>y\<in>M. y \<in> elts (e i) \<and> x=succ y)" using ind dom by blast
      with step show ?case by auto
    qed
    ultimately show "e i = \<omega>" by (intro V_equalityI) (auto simp: elts_\<omega>)
  next
    assume "e i = \<omega>"
    moreover have "x=0 \<or> (\<exists>y\<in>M. y \<in> elts \<omega> \<and> x=succ y)" if "x \<in> elts \<omega>" for x
    proof -
      obtain n where "x = ord_of_nat n" using \<open>x \<in> elts \<omega>\<close> unfolding elts_\<omega> by blast
      then show ?thesis by (cases n) (auto intro: nat_closed)
    qed
    ultimately show ?ind by auto
  qed
qed

end
