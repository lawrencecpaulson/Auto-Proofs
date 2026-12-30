section \<open>Cardinal bounds for constructible levels\<close>

theory Constructible_Cardinality
  imports Constructible_Hierarchy
begin

lemma indexed_union_lepoll:
  assumes "infinite K" "I \<lesssim> K" "\<And>i. i \<in> I \<Longrightarrow> F i \<lesssim> K"
  shows "(\<Union>i\<in>I. F i) \<lesssim> K"
proof -
  have "(\<Union>i\<in>I. F i) = snd ` Sigma I F" by force
  also have "\<dots> \<lesssim> Sigma I F" by (rule image_lepoll)
  also have "\<dots> \<lesssim> I \<times> K" by (intro Sigma_lepoll_mono subset_refl assms)
  also have "\<dots> \<lesssim> K \<times> K" by (intro times_lepoll_mono assms lepoll_refl)
  also have "\<dots> \<approx> K" by (rule infinite_times_eqpoll_self[OF assms(1)])
  finally show ?thesis .
qed

lemma countable_lepoll_infinite: "countable I \<Longrightarrow> infinite K \<Longrightarrow> I \<lesssim> K"
  using countable_iff_lepoll infinite_le_lepoll lepoll_trans by blast

lemma finite_parameters_lepoll:
  assumes "infinite K" "A \<lesssim> K"
  shows "lists A \<lesssim> K"
  using lists_lepoll_mono[OF assms(2)] infinite_eqpoll_lists[OF assms(1)] by (rule lepoll_trans2)

lemma countable_list_images_lepoll:
  fixes f :: "'i::countable \<Rightarrow> 'a list \<Rightarrow> 'b"
  assumes "infinite K" "A \<lesssim> K"
  shows "(\<Union>i. f i ` lists A) \<lesssim> K"
proof (rule indexed_union_lepoll[OF assms(1)])
  show "(UNIV::'i set) \<lesssim> K" by (rule countable_lepoll_infinite) (simp_all add: assms)
  show "f i ` lists A \<lesssim> K" for i by (rule lepoll_trans[OF image_lepoll finite_parameters_lepoll[OF assms]])
qed

lemma Def_lepoll:
  assumes "infinite K" "elts A \<lesssim> K"
  shows "elts (Def A) \<lesssim> K"
proof -
  let ?d = "\<lambda>p bs. ZFC_in_HOL.set {x\<in>elts A. set_satisfies (elts A) ((!) (x#bs)) p}"
  have "elts (Def A) \<subseteq> (\<Union>p. ?d p ` lists (elts A))"
  proof
    fix X assume "X \<in> elts (Def A)"
    then obtain p bs where "defines_subset A p bs X" by (auto simp: mem_Def_iff)
    then have "bs \<in> lists (elts A)" and "elts X = {x\<in>elts A. set_satisfies (elts A) ((!) (x#bs)) p}"
      unfolding defines_subset_def by auto
    then have "bs \<in> lists (elts A)" "X = ?d p bs" by (metis set_of_elts)+
    then show "X \<in> (\<Union>p. ?d p ` lists (elts A))" by blast
  qed
  then have "elts (Def A) \<lesssim> (\<Union>p. ?d p ` lists (elts A))" by (rule subset_imp_lepoll)
  also have "\<dots> \<lesssim> K"
    by (rule countable_list_images_lepoll[OF assms])
  finally show ?thesis .
qed

theorem Llevel_lepoll:
  assumes "Ord a" "infinite K" "elts a \<lesssim> K"
  shows "elts (Llevel a) \<lesssim> K"
  using assms(1,3)
proof (induction a rule: eps_induct)
  case (step a)
  have "elts (Llevel a) = (\<Union>b\<in>elts a. elts (Def (Llevel b)))" by (auto simp: mem_Llevel)
  also have "\<dots> \<lesssim> K"
  proof (rule indexed_union_lepoll[OF assms(2) step.prems(2)])
    fix b assume "b \<in> elts a"
    then have "Ord b" "elts b \<subseteq> elts a" using step.prems(1) by (auto intro: Ord_in_Ord Ord_trans)
    then have "elts (Llevel b) \<lesssim> K" using step.IH[OF \<open>b \<in> elts a\<close>] step.prems(2) subset_imp_lepoll lepoll_trans by blast
    then show "elts (Def (Llevel b)) \<lesssim> K" by (rule Def_lepoll[OF assms(2)])
  qed
  finally show ?case .
qed

corollary infinite_Llevel_eqpoll:
  assumes "Ord a" "infinite (elts a)"
  shows "elts (Llevel a) \<approx> elts a"
  using Llevel_lepoll[OF assms lepoll_refl] ordinals_of_Llevel[OF assms(1)]
  by (intro lepoll_antisym) (auto intro: subset_imp_lepoll)

end
