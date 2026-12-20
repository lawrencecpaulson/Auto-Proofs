section \<open>An Aronszajn tree at the first uncountable ordinal\<close>

theory Aronszajn_Tree
  imports Cardinal_Trees
begin

text \<open>We construct finite-to-one maps from the countable ordinals to the
  natural numbers which agree modulo finite changes on overlaps. Their
  finite modifications form the levels of a tree under restriction.\<close>

definition finite_fibres_on :: "'a set \<Rightarrow> ('a \<Rightarrow> nat) \<Rightarrow> bool" where
  "finite_fibres_on A f \<longleftrightarrow> (\<forall>n. finite {x\<in>A. f x \<le> n})"

definition almost_agree where
  "almost_agree A f g \<longleftrightarrow> finite {x\<in>A. f x \<noteq> g x}"

lemma almost_agree_refl [simp]: "almost_agree A f f" by (simp add: almost_agree_def)

lemma almost_agree_sym: "almost_agree A f g \<Longrightarrow> almost_agree A g f"
  unfolding almost_agree_def by (simp add: eq_commute)

lemma almost_agree_subset: "almost_agree B f g \<Longrightarrow> A \<subseteq> B \<Longrightarrow> almost_agree A f g"
  unfolding almost_agree_def by (auto elim: finite_subset[rotated])

lemma almost_agree_trans:
  assumes "almost_agree A f g" "almost_agree A g h"
  shows "almost_agree A f h"
proof -
  have "{x\<in>A. f x \<noteq> h x} \<subseteq> {x\<in>A. f x \<noteq> g x} \<union> {x\<in>A. g x \<noteq> h x}" by auto
  then show ?thesis using assms unfolding almost_agree_def by (meson finite_UnI finite_subset)
qed

lemma finite_fibres_almost_agree:
  assumes "finite_fibres_on A f" "almost_agree A f g"
  shows "finite_fibres_on A g"
proof -
  have "{x\<in>A. g x \<le> n} \<subseteq> {x\<in>A. f x \<le> n} \<union> {x\<in>A. f x \<noteq> g x}" for n by auto
  then show ?thesis using assms unfolding finite_fibres_on_def almost_agree_def by (meson finite_UnI finite_subset)
qed

text \<open>At a countable limit we paste a sequence of maps. On the points first
  covered at stage @{term n} we raise every value to at least @{term n}.
  Each bounded fibre can then meet only finitely many stages.\<close>

lemma countable_coherent_union:
  fixes D :: "nat \<Rightarrow> 'a set"
  assumes fibres: "\<And>n. finite_fibres_on (D n) (h n)"
    and agree: "\<And>n m. almost_agree (D n \<inter> D m) (h n) (h m)"
  obtains f where "finite_fibres_on (\<Union>n. D n) f" "\<And>n. almost_agree (D n) f (h n)"
proof -
  define first where "first x = (LEAST n. x \<in> D n)" for x
  have first: "x \<in> D (first x)" "first x \<le> n" if "x \<in> D n" for x n
    using that unfolding first_def by (rule LeastI, rule Least_le)
  define f where "f x = max (first x) (h (first x) x)" for x
  have "finite_fibres_on (\<Union>n. D n) f"
  proof (unfold finite_fibres_on_def, intro allI)
    fix k
    have "{x\<in>(\<Union>n. D n). f x \<le> k} \<subseteq> (\<Union>n\<in>{..k}. {x\<in>D n. h n x \<le> k})"
      unfolding f_def using first(1) by auto
    moreover have "finite (\<Union>n\<in>{..k}. {x\<in>D n. h n x \<le> k})"
      using fibres unfolding finite_fibres_on_def by simp
    ultimately show "finite {x\<in>(\<Union>n. D n). f x \<le> k}" by (rule finite_subset)
  qed
  moreover have "almost_agree (D m) f (h m)" for m
  proof -
    let ?bad = "\<lambda>n. {x\<in>D n. h n x \<le> m} \<union> {x\<in>D n \<inter> D m. h n x \<noteq> h m x}"
    have "{x\<in>D m. f x \<noteq> h m x} \<subseteq> (\<Union>n\<in>{..m}. ?bad n)"
    proof
      fix x assume "x \<in> {x\<in>D m. f x \<noteq> h m x}"
      then have "first x \<le> m" "x \<in> ?bad (first x)"
        using first[of x m] by (auto simp: f_def max_def)
      with \<open>x \<in> {x\<in>D m. f x \<noteq> h m x}\<close> show "x \<in> (\<Union>n\<in>{..m}. ?bad n)" by blast
    qed
    moreover have "finite (\<Union>n\<in>{..m}. ?bad n)"
      using fibres agree unfolding finite_fibres_on_def almost_agree_def by simp
    ultimately show ?thesis unfolding almost_agree_def by (rule finite_subset)
  qed
  ultimately show thesis by (rule that)
qed

definition coherent_extension where
  "coherent_extension i h f \<longleftrightarrow> finite_fibres_on (elts i) f \<and>
    (\<forall>j\<in>elts i. almost_agree (elts j) f (h j))"

lemma coherent_extension_exists:
  assumes "i \<in> elts \<omega>1" and earlier: "\<And>j. j \<in> elts i \<Longrightarrow> coherent_extension j h (h j)"
  shows "\<exists>f. coherent_extension i h f"
proof -
  have "Ord i" using assms(1) by (rule Ord_in_Ord[OF Ord_\<omega>1])
  then show ?thesis
  proof (cases rule: Ord_cases)
    case 0
    then show ?thesis by (simp add: coherent_extension_def finite_fibres_on_def)
  next
    case (succ j)
    have "j \<in> elts i" by (simp flip: succ(2))
    then have ext: "coherent_extension j h (h j)" by (rule earlier)
    have "{x\<in>elts i. h j x \<le> n} \<subseteq> insert j {x\<in>elts j. h j x \<le> n}" for n
      using succ by auto
    then have "finite_fibres_on (elts i) (h j)" using ext
      unfolding finite_fibres_on_def coherent_extension_def by (meson finite.insertI finite_subset)
    moreover have "almost_agree (elts k) (h j) (h k)" if "k \<in> elts i" for k
      using that succ ext by (auto simp: coherent_extension_def)
    ultimately show ?thesis unfolding coherent_extension_def by blast
  next
    case limit
    have "elts i \<noteq> {}" using limit by (auto simp: Limit_def)
    with less_\<omega>1_imp_countable[OF assms(1)]
    have enum: "range (from_nat_into (elts i)) = elts i" by simp
    let ?e = "from_nat_into (elts i)"
    have member: "?e n \<in> elts i" for n using enum by blast
    have overlap: "almost_agree (elts j \<inter> elts k) (h j) (h k)" if "j \<in> elts i" "k \<in> elts i" for j k
    proof -
      have "j \<in> elts k \<or> j = k \<or> k \<in> elts j"
        by (rule Ord_linear[OF Ord_in_Ord[OF \<open>Ord i\<close> that(1)] Ord_in_Ord[OF \<open>Ord i\<close> that(2)]])
      then show ?thesis using earlier[OF that(1)] earlier[OF that(2)]
        unfolding coherent_extension_def by (meson Int_lower1 Int_lower2 almost_agree_subset almost_agree_sym almost_agree_refl)
    qed
    obtain f where fibres: "finite_fibres_on (\<Union>n. elts (?e n)) f"
      and agrees: "\<And>n. almost_agree (elts (?e n)) f (h (?e n))"
      by (rule countable_coherent_union[where D="\<lambda>n. elts (?e n)" and h="\<lambda>n. h (?e n)"])
         (use earlier member overlap in \<open>auto simp: coherent_extension_def\<close>)
    have cover: "(\<Union>n. elts (?e n)) = elts i"
    proof
      show "(\<Union>n. elts (?e n)) \<subseteq> elts i" using member \<open>Ord i\<close> Ord_trans by blast
      show "elts i \<subseteq> (\<Union>n. elts (?e n))"
      proof
        fix x assume "x \<in> elts i"
        then have "succ x \<in> range ?e" using enum limit by (simp add: succ_in_Limit_iff)
        then obtain n where "?e n = succ x" by (metis rangeE)
        then show "x \<in> (\<Union>n. elts (?e n))" by (metis UN_I UNIV_I elts_succ insertI1)
      qed
    qed
    have "almost_agree (elts j) f (h j)" if "j \<in> elts i" for j
    proof -
      obtain n where "?e n = j" using from_nat_into_surj[OF less_\<omega>1_imp_countable[OF assms(1)] \<open>j \<in> elts i\<close>] by blast
      with agrees[of n] show ?thesis by simp
    qed
    with fibres[unfolded cover] have "coherent_extension i h f" unfolding coherent_extension_def by blast
    then show ?thesis by blast
  qed
qed

definition coherent_map :: "V \<Rightarrow> V \<Rightarrow> nat" where
  "coherent_map = transrec (\<lambda>h i. SOME f. coherent_extension i h f)"

lemma coherent_map_spec:
  assumes "i \<in> elts \<omega>1"
  shows "coherent_extension i coherent_map (coherent_map i)"
  using assms
proof (induction i rule: eps_induct)
  case (step i)
  let ?h = "\<lambda>j\<in>elts i. coherent_map j"
  have "coherent_extension j ?h (?h j)" if "j \<in> elts i" for j
  proof -
    have "j \<in> elts \<omega>1" using step.prems that Ord_trans Ord_\<omega>1 by blast
    then have "coherent_extension j coherent_map (coherent_map j)" using step.IH that by blast
    moreover have "elts j \<subseteq> elts i" using step.prems that Ord_trans Ord_in_Ord Ord_\<omega>1 by blast
    ultimately show ?thesis using that by (auto simp: coherent_extension_def)
  qed
  then have "\<exists>f. coherent_extension i ?h f" by (rule coherent_extension_exists[OF step.prems])
  then have "coherent_extension i ?h (SOME f. coherent_extension i ?h f)" by (rule someI_ex)
  moreover have "coherent_map i = (SOME f. coherent_extension i ?h f)"
    unfolding coherent_map_def by (rule transrec)
  ultimately show ?case by (simp add: coherent_extension_def)
qed

subsection \<open>The levels and their branches\<close>

abbreviation nat_graph where "nat_graph i f \<equiv> VLambda i (ord_of_nat \<circ> f)"

definition aronszajn_level where
  "aronszajn_level i = nat_graph i ` {f. almost_agree (elts i) f (coherent_map i)}"

lemma aronszajn_level_countable:
  assumes "i \<in> elts \<omega>1"
  shows "countable (aronszajn_level i)"
proof -
  let ?a = "coherent_map i"
  let ?codes = "{C. finite C \<and> C \<subseteq> elts i \<times> (UNIV::nat set)}"
  let ?decode = "\<lambda>C x. if x \<in> fst ` C then (THE n. (x,n) \<in> C) else ?a x"
  have "aronszajn_level i \<subseteq> (\<lambda>C. nat_graph i (?decode C)) ` ?codes"
  proof
    fix t assume "t \<in> aronszajn_level i"
    then obtain f where t: "t = nat_graph i f" and "almost_agree (elts i) f ?a"
      unfolding aronszajn_level_def by blast
    let ?C = "(\<lambda>x. (x, f x)) ` {x\<in>elts i. f x \<noteq> ?a x}"
    have "?C \<in> ?codes" using \<open>almost_agree (elts i) f ?a\<close> by (auto simp: almost_agree_def)
    moreover have "nat_graph i (?decode ?C) = t"
      unfolding t by (intro VLambda_cong_on) (auto simp: image_iff)
    ultimately show "t \<in> (\<lambda>C. nat_graph i (?decode C)) ` ?codes" by blast
  qed
  moreover have "countable ?codes"
    by (intro countable_Collect_finite_subset countable_SIGMA less_\<omega>1_imp_countable assms countableI_type)
  ultimately show ?thesis by (blast intro: countable_subset)
qed

lemma aronszajn_levels_form_tree:
  "cardinal_tree \<omega>1 aronszajn_level ancestor_restriction"
proof (rule restriction_tree[OF Ord_\<omega>1])
  show "aronszajn_level i \<noteq> {}" for i
    by (auto simp: aronszajn_level_def intro: exI[of _ "coherent_map i"])
next
  have "\<not> countable (elts \<omega>1)" by (simp add: countable_iff_less_\<omega>1)
  moreover have "(UNIV::nat set) \<lesssim> elts \<omega>1"
    by (meson countable_finite infinite_le_lepoll calculation)
  ultimately have "(UNIV::nat set) \<prec> elts \<omega>1"
    unfolding lesspoll_def using countableI_type countable_lepoll eqpoll_sym eqpoll_imp_lepoll by blast
  then show "aronszajn_level i \<prec> elts \<omega>1" if "i \<in> elts \<omega>1" for i
    using aronszajn_level_countable[OF that] countable_iff_lepoll lesspoll_trans1 by blast
next
  fix i j t assume "j \<in> elts \<omega>1" "i \<in> elts j" "t \<in> aronszajn_level j"
  then obtain f where t: "t = nat_graph j f" and near: "almost_agree (elts j) f (coherent_map j)"
    unfolding aronszajn_level_def by blast
  have "elts i \<subseteq> elts j" using \<open>i \<in> elts j\<close> \<open>j \<in> elts \<omega>1\<close> Ord_\<omega>1 Ord_trans Ord_in_Ord by blast
  then have "almost_agree (elts i) f (coherent_map j)" using near almost_agree_subset by blast
  moreover have "almost_agree (elts i) (coherent_map j) (coherent_map i)"
    using coherent_map_spec[OF \<open>j \<in> elts \<omega>1\<close>] \<open>i \<in> elts j\<close> unfolding coherent_extension_def by blast
  ultimately have "almost_agree (elts i) f (coherent_map i)" by (rule almost_agree_trans)
  moreover have "VLambda i (app t) = nat_graph i f"
    using \<open>elts i \<subseteq> elts j\<close> by (intro VLambda_cong_on) (auto simp: t)
  ultimately show "VLambda i (app t) \<in> aronszajn_level i" unfolding aronszajn_level_def by blast
qed

lemma countable_bounded_omega1:
  assumes "countable A" "A \<subseteq> elts \<omega>1"
  obtains i where "i \<in> elts \<omega>1" "A \<subseteq> elts i"
proof -
  have "small A" using assms(2) by (rule down)
  have "Ord (Sup A)" using assms(2) by (blast intro: Ord_Sup Ord_in_Ord Ord_\<omega>1)
  have "countable (elts (Sup A))" using assms by (simp add: \<open>small A\<close> less_\<omega>1_imp_countable subset_iff)
  then have "Sup A \<in> elts \<omega>1"
    using \<open>Ord (Sup A)\<close> by (simp add: countable_iff_less_\<omega>1 Ord_mem_iff_lt)
  then have "succ (Sup A) \<in> elts \<omega>1" by (simp add: succ_in_Limit_iff)
  moreover have "A \<subseteq> elts (succ (Sup A))"
  proof
    fix x assume "x \<in> A"
    then have "Ord x" using assms(2) Ord_in_Ord[OF Ord_\<omega>1] by blast
    moreover have "x \<le> Sup A" using \<open>x \<in> A\<close> \<open>small A\<close> by (rule ZFC_in_HOL.Sup_upper)
    ultimately show "x \<in> elts (succ (Sup A))" by (simp only: in_succ_iff \<open>Ord (Sup A)\<close>)
  qed
  ultimately show thesis by (rule that)
qed

lemma regular_cardinal_omega1: "regular_cardinal \<omega>1"
proof -
  have bounded: "\<exists>i\<in>elts \<omega>1. A \<subseteq> elts i" if "A \<subseteq> elts \<omega>1" "A \<prec> elts \<omega>1" for A
  proof -
    have "small A" using \<open>A \<subseteq> elts \<omega>1\<close> by (rule down)
    then have "elts (set A) \<prec> elts \<omega>1" using \<open>A \<prec> elts \<omega>1\<close> by simp
    from lesspoll_imp_Card_less[OF this] have "countable (elts (set A))"
      by (simp only: countable_iff_vcard_less1 vcard_Aleph)
    then have "countable A" using \<open>small A\<close> by simp
    then show ?thesis using countable_bounded_omega1[OF _ \<open>A \<subseteq> elts \<omega>1\<close>] by blast
  qed
  have "\<omega> \<le> \<omega>1" using OrdmemD[OF Ord_\<omega>1 omega_\<omega>1] by simp
  with bounded show ?thesis by (auto simp: regular_cardinal_def)
qed

theorem omega1_aronszajn_tree:
  "aronszajn_tree \<omega>1 aronszajn_level ancestor_restriction"
proof -
  have False if branch: "tree_branch \<omega>1 aronszajn_level ancestor_restriction b" for b
  proof -
    obtain g where agree: "\<And>i x. i \<in> elts \<omega>1 \<Longrightarrow> x \<in> elts i \<Longrightarrow> g x = app (b i) x"
      by (rule branch_union[OF Limit_\<omega>1 branch]) blast
    let ?f = "inv ord_of_nat \<circ> g"
    have local: "finite_fibres_on (elts i) ?f" if "i \<in> elts \<omega>1" for i
    proof -
      have "b i \<in> aronszajn_level i" using branch that unfolding tree_branch_def by blast
      then obtain h where node: "b i = nat_graph i h" and near: "almost_agree (elts i) h (coherent_map i)"
        unfolding aronszajn_level_def by blast
      have "finite_fibres_on (elts i) (coherent_map i)"
        using coherent_map_spec[OF that] unfolding coherent_extension_def by blast
      then have "finite_fibres_on (elts i) h"
        using almost_agree_sym[OF near] by (rule finite_fibres_almost_agree)
      moreover have "?f x = h x" if "x \<in> elts i" for x
        using agree[OF \<open>i \<in> elts \<omega>1\<close> that] that by (simp add: node inj_ord_of_nat)
      ultimately show ?thesis unfolding finite_fibres_on_def
        by (metis (mono_tags, lifting) Collect_cong)
    qed
    have "finite {x\<in>elts \<omega>1. ?f x \<le> n}" for n
    proof (rule ccontr)
      assume "infinite {x\<in>elts \<omega>1. ?f x \<le> n}"
      then obtain A where A: "A \<subseteq> {x\<in>elts \<omega>1. ?f x \<le> n}" "countable A" "infinite A"
        using infinite_countable_subset' by blast
      obtain i where "i \<in> elts \<omega>1" "A \<subseteq> elts i" by (rule countable_bounded_omega1[OF A(2)]) (use A(1) in auto)
      then have "finite {x\<in>elts i. ?f x \<le> n}" using local unfolding finite_fibres_on_def by blast
      moreover have "A \<subseteq> {x\<in>elts i. ?f x \<le> n}" using \<open>A \<subseteq> elts i\<close> A(1) by blast
      ultimately have "finite A" by (rule rev_finite_subset)
      with A(3) show False by contradiction
    qed
    then have "countable (\<Union>n. {x\<in>elts \<omega>1. ?f x \<le> n})" by (intro countable_UN countableI_type countable_finite)
    moreover have "(\<Union>n. {x\<in>elts \<omega>1. ?f x \<le> n}) = elts \<omega>1" by auto
    ultimately have "countable (elts \<omega>1)" by simp
    then show False by (simp add: countable_iff_less_\<omega>1)
  qed
  then show ?thesis using aronszajn_levels_form_tree unfolding aronszajn_tree_def by blast
qed

corollary omega1_fails_tree_property: "\<not> tree_property \<omega>1"
  using omega1_aronszajn_tree unfolding tree_property_iff_no_aronszajn by blast

end
