section \<open>Absolute set constructions\<close>

theory Rudimentary_Functions
  imports Internal_Stages
begin

text \<open>Variables name sets. A local binding composes constructions, and a
  bounded image binds a variable ranging over the elements of its domain.
  In both cases the binding has scope only in the body.\<close>

datatype (registers: 'v) set_construction =
    Argument 'v
  | Doubleton 'v 'v
  | Difference 'v 'v
  | Union_of 'v
  | If_member 'v 'v "'v set_construction" "'v set_construction"
  | Bind 'v "'v set_construction" "'v set_construction"
  | Image_of 'v 'v "'v set_construction"

primrec construct :: "'v set_construction \<Rightarrow> ('v \<Rightarrow> V) \<Rightarrow> V" where
  "construct (Argument i) e = e i"
| "construct (Doubleton i j) e = ZFC_in_HOL.set {e i, e j}"
| "construct (Difference i j) e = ZFC_in_HOL.set (elts (e i) - elts (e j))"
| "construct (Union_of i) e = Sup (elts (e i))"
| "construct (If_member i j s t) e = (if e i \<in> elts (e j) then construct s e else construct t e)"
| "construct (Bind i s t) e = construct t (e(i := construct s e))"
| "construct (Image_of i j t) e = ZFC_in_HOL.set ((\<lambda>a. construct t (e(i := a))) ` elts (e j))"

abbreviation fm_all where "fm_all i p \<equiv> Neg (Membership_Logic.Exists i (Neg p))"

abbreviation fm_let where
  "fm_let i j p \<equiv> Membership_Logic.Exists i (Conj (Equal i j) p)"

lemma satisfies_let:
  assumes "i \<noteq> j" "e j \<in> M"
  shows "set_satisfies M e (fm_let i j p) \<longleftrightarrow> set_satisfies M (e(i := e j)) p"
  using assms by auto

text \<open>The output variable is above every source variable. Auxiliary
  variables are allocated above the output. A temporary holds the argument
  of a binding before the body reuses a source variable.\<close>

primrec construction_graph :: "nat set_construction \<Rightarrow> nat \<Rightarrow> membership_formula" where
  "construction_graph (Argument i) k = Equal k i"
| "construction_graph (Doubleton i j) k = doubleton_fm k i j (Suc k)"
| "construction_graph (Difference i j) k =
     fm_all (Suc k) (fm_iff (Member (Suc k) k)
       (Conj (Member (Suc k) i) (Neg (Member (Suc k) j))))"
| "construction_graph (Union_of i) k =
     fm_all (Suc k) (fm_iff (Member (Suc k) k)
       (fm_bex (Suc (Suc k)) i (Member (Suc k) (Suc (Suc k)))))"
| "construction_graph (If_member i j s t) k =
     fm_or (Conj (Member i j) (construction_graph s k))
           (Conj (Neg (Member i j)) (construction_graph t k))"
| "construction_graph (Bind i s t) k =
     Membership_Logic.Exists (Suc k) (Conj (construction_graph s (Suc k))
       (fm_let i (Suc k) (construction_graph t k)))"
| "construction_graph (Image_of i j t) k =
     fm_all (Suc k) (fm_iff (Member (Suc k) k)
       (fm_bex (Suc (Suc k)) j
         (fm_let i (Suc (Suc k)) (construction_graph t (Suc k)))))"

definition output_register :: "nat set_construction \<Rightarrow> nat" where
  "output_register t = Suc (Max (registers t))"

lemma register_lt_output:
  assumes "i \<in> registers t"
  shows "i < output_register t"
proof -
  have "finite (registers t)" by (induction t) simp_all
  from Max_ge[OF this assms] show ?thesis by (simp add: output_register_def)
qed

context transitive_ZF
begin

lemma doubleton_closed:
  assumes "a \<in> M" "b \<in> M"
  shows "ZFC_in_HOL.set {a,b} \<in> M"
  using transitive[OF pair_closed[OF assms]] by (auto simp: vpair_def')

lemma difference_closed:
  assumes "a \<in> M" "b \<in> M"
  shows "ZFC_in_HOL.set (elts a - elts b) \<in> M"
proof -
  have "ZFC_in_HOL.set {x \<in> elts a. set_satisfies M ((\<lambda>_. b)(0 := x)) (Neg (Member 0 1))} \<in> M"
    by (rule separation[OF \<open>a \<in> M\<close>]) (use \<open>b \<in> M\<close> in simp)
  then show ?thesis by (simp add: set_diff_eq)
qed

lemmas model_extensionality = extensionality_on[OF transitive transitive]

text \<open>The induction permits different valuations for evaluation and for
  the compiled formula. They must agree on the source variables. The
  formula can then use the remaining slots for its witnesses.\<close>

lemma construction_graph_correct:
  assumes "range e \<subseteq> M" and vars: "\<And>i. i \<in> registers t \<Longrightarrow> i < k \<and> e i = f i"
  shows "construct t f \<in> M \<and> (set_satisfies M e (construction_graph t k) \<longleftrightarrow> e k = construct t f)"
  using assms
proof (induction t arbitrary: e f k)
  case (Argument i)
  have "e i \<in> M" using Argument.prems(1) by blast
  moreover have "e i = f i" using Argument.prems(2)[of i] by simp
  ultimately show ?case by simp
next
  case (Doubleton i j)
  then have ij: "i < k" "j < k" "e i = f i" "e j = f j" by auto
  have eq: "set_satisfies M e (doubleton_fm k i j (Suc k)) \<longleftrightarrow>
        set_satisfies UNIV e (doubleton_fm k i j (Suc k))"
    by (rule bounded_absolute[OF bounded_doubleton Doubleton.prems(1) transitive]) simp
  have fresh: "Suc k \<notin> {k,i,j}" using ij by auto
  have "ZFC_in_HOL.set {e i,e j} \<in> M"
    by (rule doubleton_closed) (use Doubleton.prems(1) in blast)+
  with eq satisfies_doubleton[OF fresh, where e=e] ij show ?case by simp
next
  case (Difference i j)
  then have ij: "i < k" "j < k" "e i = f i" "e j = f j" by auto
  have "e k \<in> M" "e i \<in> M" "e j \<in> M" using Difference.prems(1) by blast+
  then have closed: "ZFC_in_HOL.set (elts (e i) - elts (e j)) \<in> M" by (intro difference_closed)
  show ?case using ij closed model_extensionality[OF \<open>e k \<in> M\<close> closed]
    by (simp add: satisfies_iff_connective) blast
next
  case (Union_of i)
  then have i: "i < k" "e i = f i" by auto
  have "e k \<in> M" "e i \<in> M" using Union_of.prems(1) by blast+
  have closed: "Sup (elts (e i)) \<in> M" by (rule union_closed[OF \<open>e i \<in> M\<close>])
  have domain: "elts (e i) \<subseteq> M" by (rule transitive[OF \<open>e i \<in> M\<close>])
  show ?case using i closed model_extensionality[OF \<open>e k \<in> M\<close> closed] domain
    by (simp add: satisfies_iff_connective) blast
next
  case (If_member i j s t)
  have eq: "e i = f i" "e j = f j" using If_member.prems by auto
  have s: "\<And>h. h \<in> registers s \<Longrightarrow> h < k \<and> e h = f h"
    and t: "\<And>h. h \<in> registers t \<Longrightarrow> h < k \<and> e h = f h"
    using If_member.prems(2) by auto
  from If_member.IH(1)[OF If_member.prems(1) s] If_member.IH(2)[OF If_member.prems(1) t]
  show ?case by (simp add: eq)
next
  case (Bind i s t)
  have vars: "i < k" "\<And>j. j \<in> registers s \<union> registers t \<Longrightarrow> j < k \<and> e j = f j"
    using Bind.prems by auto
  let ?a = "construct s f"
  let ?b = "construct t (f(i := ?a))"
  have first: "?a \<in> M \<and> (set_satisfies M (e(Suc k := a)) (construction_graph s (Suc k)) \<longleftrightarrow> a = ?a)"
    if "a \<in> M" for a
  proof -
    have env: "range (e(Suc k := a)) \<subseteq> M"
      using Bind.prems(1) that by (auto simp: image_subset_iff)
    have agree: "h < Suc k \<and> (e(Suc k := a)) h = f h" if "h \<in> registers s" for h
      using vars(2)[of h] that by auto
    show ?thesis using Bind.IH(1)[where e="e(Suc k := a)" and f=f and k="Suc k", OF env agree] by (simp add: fun_upd_def)
  qed
  have "?a \<in> M" using first[OF zero_closed] by blast
  have second: "?b \<in> M \<and> (set_satisfies M (e(Suc k := ?a, i := ?a)) (construction_graph t k)
               \<longleftrightarrow> e k = ?b)"
  proof -
    have env: "range (e(Suc k := ?a, i := ?a)) \<subseteq> M"
      using Bind.prems(1) \<open>?a \<in> M\<close> by (auto simp: image_subset_iff)
    have agree: "h < k \<and> (e(Suc k := ?a, i := ?a)) h = (f(i := ?a)) h"
      if "h \<in> registers t" for h using vars(2)[of h] that by auto
    show ?thesis using Bind.IH(2)[where e="e(Suc k := ?a, i := ?a)" and f="f(i := ?a)" and k=k, OF env agree] vars(1) by (simp add: fun_upd_def)
  qed
  have bind: "set_satisfies M (e(Suc k := a)) (fm_let i (Suc k) (construction_graph t k))
     \<longleftrightarrow> set_satisfies M (e(Suc k := a, i := a)) (construction_graph t k)" if "a \<in> M" for a
    using satisfies_let[where i=i and j="Suc k" and e="e(Suc k := a)" and M=M]
      vars(1) that by simp
  have step: "set_satisfies M (e(Suc k := a)) (Conj (construction_graph s (Suc k))
      (fm_let i (Suc k) (construction_graph t k))) \<longleftrightarrow>
      a = ?a \<and> set_satisfies M (e(Suc k := a, i := a)) (construction_graph t k)"
    if "a \<in> M" for a
    by (simp only: Membership_Logic.satisfies.simps(4) bind[OF that] conjunct2[OF first[OF that]])
  have "set_satisfies M e (construction_graph (Bind i s t) k) \<longleftrightarrow>
        (\<exists>a\<in>M. a = ?a \<and> set_satisfies M (e(Suc k := a, i := a)) (construction_graph t k))"
    unfolding construction_graph.simps Membership_Logic.satisfies.simps(5)
    by (intro bex_cong refl step)
  with second \<open>?a \<in> M\<close> show ?case by (simp only: construct.simps) auto
next
  case (Image_of i j t)
  have vars: "i < k" "j < k" "e j = f j"
    "\<And>h. h \<in> registers t \<Longrightarrow> h < k \<and> e h = f h" using Image_of.prems by auto
  let ?F = "\<lambda>a. construct t (f(i := a))"
  let ?R = "ZFC_in_HOL.set (?F ` elts (f j))"
  have domain: "f j \<in> M" "e k \<in> M" unfolding vars(3)[symmetric] using Image_of.prems(1) by blast+
  have body: "?F a \<in> M \<and> (set_satisfies M g (construction_graph t (Suc k)) \<longleftrightarrow> g (Suc k) = ?F a)"
    if "range g \<subseteq> M" "\<forall>h<k. h \<noteq> i \<longrightarrow> g h = e h" "g i = a" for g a
  proof (rule Image_of.IH[OF that(1)])
    fix h assume "h \<in> registers t"
    from vars(4)[OF this] that(2,3) show "h < Suc k \<and> g h = (f(i := a)) h" by auto
  qed
  have graph: "computes_in M (construction_graph t (Suc k)) e i (Suc k) a (?F a)"
    if "a \<in> elts (f j)" for a
  proof -
    have "a \<in> M" using that transitive[OF domain(1)] by blast
    have "?F a \<in> M \<and> (set_satisfies M (e(i := a, Suc k := z)) (construction_graph t (Suc k))
          \<longleftrightarrow> z = ?F a)" if "z \<in> M" for z
      using body[of "e(i := a, Suc k := z)" a] vars(1) \<open>a \<in> M\<close> that Image_of.prems(1)
      by (auto simp: image_subset_iff)
    then show ?thesis using zero_closed by (auto simp: computes_in_def)
  qed
  have closed: "?R \<in> M" by (rule replace[OF domain(1) Image_of.prems(1) _ graph]) (use vars in simp)
  have point: "set_satisfies M (e(Suc k := z, Suc (Suc k) := a, i := a)) (construction_graph t (Suc k))
                \<longleftrightarrow> z = ?F a" if "z \<in> M" "a \<in> elts (f j)" for z a
    using body[of "e(Suc k := z, Suc (Suc k) := a, i := a)" a] vars(1) that
          transitive[OF domain(1)] Image_of.prems(1) by (auto simp: image_subset_iff)
  let ?p = "fm_let i (Suc (Suc k)) (construction_graph t (Suc k))"
  let ?q = "fm_bex (Suc (Suc k)) j ?p"
  have member: "set_satisfies M (e(Suc k := z)) ?q \<longleftrightarrow> z \<in> elts ?R" if "z \<in> M" for z
  proof -
    have step: "set_satisfies M (e(Suc k := z, Suc (Suc k) := a)) ?p \<longleftrightarrow> z = ?F a"
      if "a \<in> elts (f j)" for a
    proof -
      have "a \<in> M" using transitive[OF domain(1)] that by blast
      have "set_satisfies M (e(Suc k := z, Suc (Suc k) := a)) ?p \<longleftrightarrow>
            set_satisfies M (e(Suc k := z, Suc (Suc k) := a, i := a)) (construction_graph t (Suc k))"
        by (subst satisfies_let) (use vars(1) \<open>a \<in> M\<close> in simp_all)
      with point[OF \<open>z \<in> M\<close> that] show ?thesis by simp
    qed
    have "set_satisfies M (e(Suc k := z)) ?q \<longleftrightarrow>
          (\<exists>a\<in>elts (f j). set_satisfies M (e(Suc k := z, Suc (Suc k) := a)) ?p)"
      by (subst satisfies_bounded_exists) (use vars(2,3) transitive[OF domain(1)] in simp_all)
    also have "\<dots> \<longleftrightarrow> (\<exists>a\<in>elts (f j). z = ?F a)" by (intro bex_cong refl step)
    finally show ?thesis by (simp add: image_iff)
  qed
  have row: "set_satisfies M (e(Suc k := z)) (fm_iff (Member (Suc k) k) ?q)
         \<longleftrightarrow> (z \<in> elts (e k) \<longleftrightarrow> z \<in> elts ?R)" if "z \<in> M" for z
    by (simp only: satisfies_iff_connective member[OF that] Membership_Logic.satisfies.simps(2)) simp
  have "set_satisfies M e (construction_graph (Image_of i j t) k) \<longleftrightarrow>
        (\<forall>z\<in>M. z \<in> elts (e k) \<longleftrightarrow> z \<in> elts ?R)"
    unfolding construction_graph.simps Membership_Logic.satisfies.simps(3,5)
    using row by blast
  with model_extensionality[OF domain(2) closed] closed show ?case by (simp only: construct.simps)
qed

theorem construction_absolute:
  assumes "range e \<subseteq> M" "registers t \<subseteq> {..<k}"
  shows "construct t e \<in> M"
    and "set_satisfies M e (construction_graph t k) \<longleftrightarrow> e k = construct t e"
  using construction_graph_correct[where e=e and f=e and t=t and k=k, OF assms(1)] assms(2) by auto

text \<open>For use with Replacement, the input occupies register i. The compiler
  chooses an output register fresh for both the term and the input.\<close>

corollary computes_construction:
  fixes t :: "nat set_construction" and i :: nat
  assumes "range e \<subseteq> M" "a \<in> M"
  defines "k \<equiv> max (output_register t) (Suc i)"
  shows "computes_in M (construction_graph t k) e i k a (construct t (e(i := a)))"
proof -
  have point: "construct t (e(i := a)) \<in> M \<and>
      (set_satisfies M (e(i := a, k := z)) (construction_graph t k)
       \<longleftrightarrow> z = construct t (e(i := a)))" if "z \<in> M" for z
  proof -
    have env: "range (e(i := a, k := z)) \<subseteq> M"
      using assms(1,2) that by (auto simp: image_subset_iff)
    have agree: "h < k \<and> (e(i := a, k := z)) h = (e(i := a)) h"
      if "h \<in> registers t" for h
      using register_lt_output[OF that] by (auto simp: k_def)
    show ?thesis using construction_graph_correct[where e="e(i := a, k := z)"
      and f="e(i := a)" and k=k and t=t, OF env agree] by simp
  qed
  show ?thesis using point point[OF zero_closed] by (auto simp: computes_in_def)
qed

end

subsection \<open>Sections of a relation table\<close>

definition ordered_pair_term :: "nat \<Rightarrow> nat \<Rightarrow> nat set_construction" where
  "ordered_pair_term i j =
    (let h = Suc (max i j) in
     Bind h (Doubleton i i) (Bind (Suc h) (Doubleton i j) (Doubleton h (Suc h))))"

lemma construct_ordered_pair [simp]:
  "construct (ordered_pair_term i j) e = \<langle>e i,e j\<rangle>"
  by (simp add: ordered_pair_term_def Let_def vpair_def' max_def)

text \<open>Registers 0, 1 and 2 supply the domain, the table and the coded
  tuple of parameters. Each matching row contributes a singleton.\<close>

definition section_term :: "nat set_construction" where
  "section_term = Bind 4
    (Image_of 3 0 (Bind 4 (ordered_pair_term 3 2)
      (If_member 4 1 (Doubleton 3 3) (Difference 3 3))))
    (Union_of 4)"

lemma construct_section:
  assumes "e 2 = tuple_code bs"
  shows "construct section_term e = table_section (e 0) (e 1) bs"
proof -
  have small: "small (f ` (elts A \<inter> B))" for f :: "V \<Rightarrow> V" and A B
    by (rule replacement) (rule smaller_than_small[OF small_elts Int_lower1])
  show ?thesis using assms unfolding section_term_def table_section_def
    by (intro ZFC_in_HOL.ext) (auto simp: small split: if_splits)
qed

corollary (in transitive_ZF) table_section_absolute:
  assumes "range e \<subseteq> M" "e 2 = tuple_code bs"
  shows "table_section (e 0) (e 1) bs \<in> M"
    and "set_satisfies M e (construction_graph section_term 6) \<longleftrightarrow>
         e 6 = table_section (e 0) (e 1) bs"
proof -
  have "registers section_term \<subseteq> {..<6}"
    by (simp add: section_term_def ordered_pair_term_def)
  from construction_absolute[OF assms(1) this] show
    "table_section (e 0) (e 1) bs \<in> M"
    "set_satisfies M e (construction_graph section_term 6) \<longleftrightarrow>
       e 6 = table_section (e 0) (e 1) bs"
    by (simp_all add: construct_section[where e=e, OF assms(2)])
qed

end
