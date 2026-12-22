section \<open>A first-order definition of measurability\<close>

theory Measurability_Formula
  imports Coded_Measures Finite_Iteration
begin

definition subset_fm where
  "subset_fm a b = call_formula (fm_ball 2 0 (Member 2 1)) [a,b] 0"

lemma satisfies_subset_fm:
  "set_satisfies UNIV e (subset_fm a b) \<longleftrightarrow> e a \<le> e b"
  by (auto simp: subset_fm_def satisfies_call_zero less_eq_V_def)

definition lepoll_fm where
  "lepoll_fm a b = call_formula (Membership_Logic.Exists 2
    (Conj (fm_ball 3 0 (fm_bex 4 1 (row_fm 2 3 4)))
          (fm_all 3 (fm_all 4 (fm_all 5
             (fm_imp (Conj (row_fm 2 3 5) (row_fm 2 4 5)) (Equal 3 4))))))) [a,b] 0"

lemma lepoll_relational_code:
  "elts a \<lesssim> elts b \<longleftrightarrow> (\<exists>r. (\<forall>x\<in>elts a. \<exists>y\<in>elts b. \<langle>x,y\<rangle> \<in> elts r) \<and>
                      (\<forall>x z y. \<langle>x,y\<rangle> \<in> elts r \<and> \<langle>z,y\<rangle> \<in> elts r \<longrightarrow> x=z))"
  (is "_ \<longleftrightarrow> ?rel")
proof
  assume "elts a \<lesssim> elts b"
  then obtain f where "inj_on f (elts a)" "f ` elts a \<subseteq> elts b" unfolding lepoll_def by blast
  then show ?rel
    by (intro exI[of _ "VLambda a f"]) (auto simp: VLambda_def inj_on_def intro!: bexI[where x="f _"])
next
  assume ?rel
  then obtain r where total: "\<forall>x\<in>elts a. \<exists>y\<in>elts b. \<langle>x,y\<rangle> \<in> elts r"
    and unique: "\<And>x z y. \<lbrakk>\<langle>x,y\<rangle> \<in> elts r; \<langle>z,y\<rangle> \<in> elts r\<rbrakk> \<Longrightarrow> x=z" by blast
  show "elts a \<lesssim> elts b" by (rule lepoll_relational_full[where R="\<lambda>y x. \<langle>x,y\<rangle> \<in> elts r"])
    (use total unique in blast)+
qed

lemma satisfies_row_UNIV: "set_satisfies UNIV e (row_fm r i j) \<longleftrightarrow> \<langle>e i,e j\<rangle> \<in> elts (e r)"
  by (simp add: satisfies_call_zero satisfies_pair_member)

lemma satisfies_lepoll_fm:
  "set_satisfies UNIV e (lepoll_fm a b) \<longleftrightarrow> elts (e a) \<lesssim> elts (e b)"
proof -
  have total: "set_satisfies UNIV g (fm_ball 3 0 (fm_bex 4 1 (row_fm 2 3 4))) \<longleftrightarrow>
    (\<forall>x\<in>elts (g 0). \<exists>y\<in>elts (g 1). \<langle>x,y\<rangle> \<in> elts (g 2))" for g
    by (simp add: satisfies_bounded_all satisfies_bounded_exists satisfies_row_UNIV Ball_def Bex_def)
  have unique: "set_satisfies UNIV g (fm_all 3 (fm_all 4 (fm_all 5
             (fm_imp (Conj (row_fm 2 3 5) (row_fm 2 4 5)) (Equal 3 4))))) \<longleftrightarrow>
    (\<forall>x z y. \<langle>x,y\<rangle> \<in> elts (g 2) \<and> \<langle>z,y\<rangle> \<in> elts (g 2) \<longrightarrow> x=z)" for g
    by (simp add: satisfies_row_UNIV) blast
  show ?thesis unfolding lepoll_fm_def lepoll_relational_code
    by (simp only: satisfies_call_zero Membership_Logic.satisfies.simps(5,4) total unique) simp
qed

definition lesspoll_fm where "lesspoll_fm a b = Conj (lepoll_fm a b) (Neg (lepoll_fm b a))"

lemma satisfies_lesspoll_fm:
  "set_satisfies UNIV e (lesspoll_fm a b) \<longleftrightarrow> elts (e a) \<prec> elts (e b)"
  unfolding lesspoll_fm_def lesspoll_def
  by (simp add: satisfies_lepoll_fm) (meson lepoll_antisym eqpoll_imp_lepoll eqpoll_sym)

definition cardinal_fm where
  "cardinal_fm k = call_formula
     (Conj ordinal_formula (fm_ball 1 0 (lesspoll_fm 1 0))) [k] 0"

lemma satisfies_cardinal_fm: "set_satisfies UNIV e (cardinal_fm k) \<longleftrightarrow> Card (e k)"
proof -
  have initial: "Card a \<longleftrightarrow> Ord a \<and> (\<forall>b\<in>elts a. elts b \<prec> elts a)" for a
    using Card_iff_initial[of a] by (metis Card_is_Ord Ord_in_Ord Ord_mem_iff_lt lt_Card_imp_lesspoll lesspoll_def)
  show ?thesis unfolding cardinal_fm_def initial
    by (simp add: satisfies_call_zero ordinal_formula_absolute satisfies_lesspoll_fm Ball_def)
qed

definition complement_fm where
  "complement_fm k a b = call_formula (fm_all 3 (fm_iff (Member 3 2)
    (Conj (Member 3 0) (Neg (Member 3 1))))) [k,a,b] 0"

lemma satisfies_complement_fm:
  "set_satisfies UNIV e (complement_fm k a b) \<longleftrightarrow> e b = ZFC_in_HOL.set (elts (e k) - elts (e a))"
proof -
  have eq: "(e b = ZFC_in_HOL.set (elts (e k) - elts (e a))) =
    (\<forall>x. x \<in> elts (e b) \<longleftrightarrow> x \<in> elts (e k) \<and> x \<notin> elts (e a))"
    using extensionality_on[where M=UNIV and a="e b" and b="ZFC_in_HOL.set (elts (e k) - elts (e a))"]
    by simp
  show ?thesis by (simp add: complement_fm_def satisfies_call_zero satisfies_iff_connective eq) blast
qed

definition intersection_fm where
  "intersection_fm k t b = call_formula (fm_all 3 (fm_iff (Member 3 2)
    (Conj (Member 3 0) (fm_ball 4 1 (Member 3 4))))) [k,t,b] 0"

lemma satisfies_intersection_fm:
  "set_satisfies UNIV e (intersection_fm k t b) \<longleftrightarrow> e b = measure_intersection (e k) (e t)"
  by (simp add: intersection_fm_def satisfies_call_zero satisfies_iff_connective measure_intersection_def)
     (auto, rule V_equalityI, auto)

text \<open>The first two registers hold the carrier and omega. Register 2
  holds the proposed measure. Registers 3 and 4 are local to its axioms.\<close>

definition filter_fm where
  "filter_fm = Conj (Member 0 2) (Conj (fm_ball 3 2 (Neg (zero_fm 3)))
    (Conj (fm_ball 3 2 (subset_fm 3 0))
      (fm_ball 3 2 (fm_all 4 (fm_imp (Conj (subset_fm 3 4) (subset_fm 4 0)) (Member 4 2))))))"

definition decides_fm where
  "decides_fm = fm_all 3 (fm_imp (Conj (subset_fm 3 0) (Neg (Member 3 2)))
       (fm_bex 4 2 (complement_fm 0 3 4)))"

definition nonprincipal_fm where
  "nonprincipal_fm = fm_ball 3 0 (fm_ball 4 2 (Neg (doubleton_fm 4 3 3 5)))"

definition complete_fm where
  "complete_fm = fm_all 3 (fm_imp (Conj (subset_fm 3 2) (lesspoll_fm 3 0))
       (fm_bex 4 2 (intersection_fm 0 3 4)))"

definition measure_fm where
  "measure_fm = Conj (cardinal_fm 0) (Conj (Member 1 0)
    (Conj filter_fm (Conj decides_fm (Conj nonprincipal_fm complete_fm))))"

lemma satisfies_filter_fm:
  "set_satisfies UNIV e filter_fm \<longleftrightarrow>
     e 0 \<in> elts (e 2) \<and> 0 \<notin> elts (e 2) \<and> (\<forall>a\<in>elts (e 2). a \<le> e 0) \<and>
     (\<forall>a\<in>elts (e 2). \<forall>b. a \<le> b \<longrightarrow> b \<le> e 0 \<longrightarrow> b \<in> elts (e 2))"
  by (simp add: filter_fm_def satisfies_bounded_all universe.satisfies_zero_fm satisfies_subset_fm) blast

lemma satisfies_decides_fm:
  "set_satisfies UNIV e decides_fm \<longleftrightarrow> (\<forall>a. a \<le> e 0 \<longrightarrow> a \<notin> elts (e 2) \<longrightarrow>
     ZFC_in_HOL.set (elts (e 0) - elts a) \<in> elts (e 2))"
  by (simp add: decides_fm_def satisfies_bounded_exists satisfies_subset_fm satisfies_complement_fm) blast

lemma satisfies_nonprincipal_fm:
  "set_satisfies UNIV e nonprincipal_fm \<longleftrightarrow> (\<forall>i\<in>elts (e 0). ZFC_in_HOL.set {i} \<notin> elts (e 2))"
  by (simp add: nonprincipal_fm_def satisfies_bounded_all satisfies_doubleton Ball_def)

lemma satisfies_complete_fm:
  "set_satisfies UNIV e complete_fm \<longleftrightarrow> (\<forall>t. t \<le> e 2 \<longrightarrow> elts t \<prec> elts (e 0) \<longrightarrow>
     measure_intersection (e 0) t \<in> elts (e 2))"
  by (simp add: complete_fm_def satisfies_bounded_exists satisfies_subset_fm satisfies_lesspoll_fm
      satisfies_intersection_fm)

lemma satisfies_measure_fm:
  assumes "e 1 = \<omega>"
  shows "set_satisfies UNIV e measure_fm \<longleftrightarrow> coded_measure (e 0) (e 2)"
  unfolding measure_fm_def coded_measure_def
  by (simp add: satisfies_cardinal_fm satisfies_filter_fm satisfies_decides_fm satisfies_nonprincipal_fm
      satisfies_complete_fm assms[simplified])

definition measurable_fm where
  "measurable_fm k w = call_formula (Membership_Logic.Exists 2 measure_fm) [k,w] 0"

lemma satisfies_measurable_fm:
  assumes "e w = \<omega>"
  shows "set_satisfies UNIV e (measurable_fm k w) \<longleftrightarrow> measurable_cardinal (e k)"
  unfolding measurable_fm_def measurable_iff_coded
  by (simp add: satisfies_call_zero satisfies_measure_fm assms)

end
