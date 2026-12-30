section \<open>The Mostowski collapse for a set-like relation\<close>

theory Mostowski_Collapse
  imports Membership_Logic
begin

locale set_like_collapse =
  fixes D :: "'a set" and r :: "('a \<times> 'a) set"
  assumes well_founded: "wf r"
    and set_like: "x \<in> D \<Longrightarrow> small {u \<in> D. (u,x) \<in> r}"
    and extensional: "\<lbrakk>x \<in> D; y \<in> D; \<And>u. u \<in> D \<Longrightarrow> (u,x) \<in> r \<longleftrightarrow> (u,y) \<in> r\<rbrakk> \<Longrightarrow> x = y"
begin

abbreviation collapse where "collapse \<equiv> ordermap D r"

lemma elts_collapse:
  assumes "x \<in> D"
  shows "elts (collapse x) = collapse ` {u \<in> D. (u,x) \<in> r}"
  by (subst ordermap[OF well_founded]) (simp add: set_like[OF assms])

lemma collapse_injective:
  assumes "x \<in> D" "y \<in> D" "collapse x = collapse y"
  shows "x = y"
  using well_founded assms
proof (induction x arbitrary: y rule: wf_induct_rule)
  case (less x)
  have eq: "collapse ` {u \<in> D. (u,x) \<in> r} = collapse ` {v \<in> D. (v,y) \<in> r}"
    using elts_collapse[OF less.prems(1)] elts_collapse[OF less.prems(2)] less.prems(3) by simp
  show ?case
  proof (rule extensional[OF less.prems(1,2)])
    fix u assume "u \<in> D"
    show "(u,x) \<in> r \<longleftrightarrow> (u,y) \<in> r"
    proof
      assume "(u,x) \<in> r"
      with eq \<open>u \<in> D\<close> obtain v where "v \<in> D" "(v,y) \<in> r" "collapse u = collapse v" by blast
      with less.IH[OF \<open>(u,x) \<in> r\<close> \<open>u \<in> D\<close> \<open>v \<in> D\<close>] show "(u,y) \<in> r" by simp
    next
      assume "(u,y) \<in> r"
      with \<open>u \<in> D\<close> have "collapse u \<in> collapse ` {v \<in> D. (v,x) \<in> r}"
        unfolding eq by blast
      then obtain v where "v \<in> D" "(v,x) \<in> r" "collapse v = collapse u" by auto
      with less.IH[OF \<open>(v,x) \<in> r\<close> \<open>v \<in> D\<close> \<open>u \<in> D\<close>] show "(u,x) \<in> r" by simp
    qed
  qed
qed

lemma collapse_membership:
  assumes "x \<in> D" "y \<in> D"
  shows "collapse x \<in> elts (collapse y) \<longleftrightarrow> (x,y) \<in> r"
  unfolding elts_collapse[OF assms(2)] using assms collapse_injective by blast

lemma collapse_transitive:
  "a \<in> collapse ` D \<Longrightarrow> elts a \<subseteq> collapse ` D"
  using elts_collapse by blast

theorem collapse_satisfies:
  assumes "range e \<subseteq> D"
  shows "set_satisfies (collapse ` D) (collapse \<circ> e) p \<longleftrightarrow> satisfies D r e p"
  using assms
proof (induction p arbitrary: e)
  case (Exists i p)
  have point: "set_satisfies (collapse ` D) ((collapse \<circ> e)(i:=collapse x)) p
             \<longleftrightarrow> satisfies D r (e(i:=x)) p" if "x \<in> D" for x
  proof -
    have "range (e(i:=x)) \<subseteq> D" using Exists.prems that by (auto simp: image_subset_iff)
    have upd: "(collapse \<circ> e)(i:=collapse x) = collapse \<circ> (e(i:=x))"
      by (rule HOL.ext) (simp add: comp_def)
    show ?thesis unfolding upd by (rule Exists.IH[where e="e(i:=x)", OF \<open>range (e(i:=x)) \<subseteq> D\<close>])
  qed
  show ?case using point by (auto simp: comp_def)
qed (auto simp: collapse_membership image_subset_iff intro: collapse_injective)

end

subsection \<open>First-order extensionality\<close>

definition same_members_fm where
  "same_members_fm = Neg (Exists 2 (Neg (Conj
    (Neg (Conj (Member 2 0) (Neg (Member 2 1))))
    (Neg (Conj (Member 2 1) (Neg (Member 2 0)))))))"

lemma satisfies_same_members:
  "satisfies D r e same_members_fm \<longleftrightarrow>
   (\<forall>u\<in>D. (u,e 0) \<in> r \<longleftrightarrow> (u,e 1) \<in> r)"
  by (auto simp: same_members_fm_def)

end
