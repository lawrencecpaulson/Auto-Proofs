theory Tensor_Determinant
  imports
    "Polynomial_Wronskians.Kronecker_Minor"
    Univariate_Index
begin

section \<open>Univariate Hasse derivatives and Wronskians\<close>

lemma roth_mchoose_single [simp]:
  "pjet_mchoose (Poly_Mapping.single v n) (Poly_Mapping.single v k) =
    (n choose k)"
  by (simp add: pjet_mchoose_on_set[of "{v}"])

lemma roth_univariate_hasse_coeff:
  fixes p :: "rat poly"
  shows "MPoly_Type.coeff
      (pjet_hasse (Poly_Mapping.single v k) (poly_to_mpoly v p))
      (Poly_Mapping.single v n) =
    Polynomial.coeff p (n + k) * of_nat ((n + k) choose k)"
  by (simp add: pjet_hasse_coeff_exact
    Poly_Mapping.single_add[symmetric] coeff_poly_to_mpoly)

lemma roth_hasse_vars_subset:
  fixes P :: "rat mpoly"
  shows "vars (pjet_hasse J P) \<subseteq> vars P"
  by (auto simp: vars_def in_keys_iff coeff_def[symmetric] pjet_hasse_coeff_exact lookup_add)

lemma roth_univariate_hasse_at:
  fixes p :: "rat poly"
  shows "mpoly_to_poly v (pjet_hasse (Poly_Mapping.single v k) (poly_to_mpoly v p)) = hderiv k p"
  by (simp add: poly_eq_iff roth_univariate_hasse_coeff)

lemma roth_univariate_hasse_one:
  fixes p :: "rat poly"
  shows "pjet_hasse (Poly_Mapping.single v 1) (poly_to_mpoly v p) = poly_to_mpoly v (pderiv p)"
proof -
  have vl: "vars (pjet_hasse (Poly_Mapping.single v 1) (poly_to_mpoly v p)) \<subseteq> {v}"
    using roth_hasse_vars_subset roth_vars_poly_to_mpoly by blast
  show ?thesis
    using vl by (metis roth_univariate_hasse_at hderiv_one mpoly_to_poly_inverse)
qed

no_notation suminf (binder \<open>\<Sum>\<close> 10)

section \<open>Separating the last variable\<close>

lemma roth_monom_last_split:
  fixes c :: rat
  shows "MPoly_Type.monom I c =
    MPoly_Type.monom (remove_key v I) c *
      MPoly_Type.monom
        (Poly_Mapping.single v (Poly_Mapping.lookup I v)) 1"
  by (simp add: MPoly_Type.mult_monom remove_key_sum)

definition roth_last_coeff ::
  "rat mpoly \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> rat mpoly"
  where "roth_last_coeff P v e \<equiv>
    (\<Sum>I \<in> {I \<in> Poly_Mapping.keys (mapping_of P).
        Poly_Mapping.lookup I v = e}.
      MPoly_Type.monom (remove_key v I) (MPoly_Type.coeff P I))"

lemma roth_last_coeff_mul:
  "roth_last_coeff P v e *
      MPoly_Type.monom (Poly_Mapping.single v e) 1 =
    (\<Sum>I\<in>{I\<in>Poly_Mapping.keys (mapping_of P).
        Poly_Mapping.lookup I v = e}.
      MPoly_Type.monom I (MPoly_Type.coeff P I))"
  unfolding roth_last_coeff_def sum_distrib_right
  by (rule sum.cong) (auto simp: roth_monom_last_split[symmetric])

lemma roth_last_split_support:
  "P = (\<Sum>e\<in>(\<lambda>I. Poly_Mapping.lookup I v) `
      Poly_Mapping.keys (mapping_of P).
      roth_last_coeff P v e *
        MPoly_Type.monom (Poly_Mapping.single v e) 1)"
proof -
  let ?S = "Poly_Mapping.keys (mapping_of P)"
  let ?T = "(\<lambda>I. Poly_Mapping.lookup I v) ` ?S"
  have "(\<Sum>e \<in> ?T.
      \<Sum>I \<in> {I \<in> ?S. Poly_Mapping.lookup I v=e}.
        MPoly_Type.monom I (MPoly_Type.coeff P I)) =
      (\<Sum>I\<in>?S. MPoly_Type.monom I (MPoly_Type.coeff P I))"
    by (rule sum.group) auto
  then show ?thesis using pjet_sum_monom[of P]
    by (simp add: roth_last_coeff_mul)
qed

lemma roth_last_coeff_not_in_support:
  assumes "e \<notin> (\<lambda>I. Poly_Mapping.lookup I v) ` Poly_Mapping.keys (mapping_of P)"
  shows "roth_last_coeff P v e = 0"
proof -
  have empty: "{I\<in>Poly_Mapping.keys (mapping_of P).
      Poly_Mapping.lookup I v=e} = {}"
    using assms by auto
  show ?thesis by (simp add: roth_last_coeff_def empty)
qed

lemma roth_last_split_box:
  fixes P :: "rat mpoly"
  assumes box: "pjet_poly_in_box m r P" and "v<m"
  shows "P = (\<Sum>e\<le>r v.
    roth_last_coeff P v e *
      MPoly_Type.monom (Poly_Mapping.single v e) 1)"
    (is "_ = ?rhs")
proof -
  let ?S = "Poly_Mapping.keys (mapping_of P)"
  let ?T = "(\<lambda>I. Poly_Mapping.lookup I v) ` ?S"
  have sub: "?T \<subseteq> {..r v}"
  proof
    fix e
    assume "e\<in>?T"
    then obtain I where "I\<in>?S" and eq: "e = Poly_Mapping.lookup I v" by blast
    have "I \<in> pjet_exponent_box m r"
      using box \<open>I\<in>?S\<close> by (auto simp: pjet_poly_in_box_def)
    with eq pjet_exponent_box_iff \<open>v<m\<close> show "e \<in> {..r v}"
      by auto
  qed
  have "?rhs =
    (\<Sum>e\<in>?T. roth_last_coeff P v e * MPoly_Type.monom (Poly_Mapping.single v e) 1)"
    by (intro sub sum.mono_neutral_right) (auto simp: roth_last_coeff_not_in_support)
  then show "P = (\<Sum>e\<le>r v. roth_last_coeff P v e * MPoly_Type.monom (monomial e v) 1)"
    using roth_last_split_support by presburger
qed

lemma roth_remove_last_box:
  assumes "I \<in> pjet_exponent_box (Suc n) r"
  shows "remove_key n I \<in> pjet_exponent_box n r"
proof (rule pjet_exponent_boxI)
  show "Poly_Mapping.keys (remove_key n I) \<subseteq> {..<n}"
    using pjet_exponent_box_keys[OF assms]
    by (auto simp: remove_key_keys[symmetric])
  fix v
  assume "v<n"
  then have "v<Suc n" by simp
  have "Poly_Mapping.lookup I v \<le> r v"
    by (rule pjet_exponent_box_lookup_le[OF assms \<open>v<Suc n\<close>])
  with \<open>v<n\<close> show "Poly_Mapping.lookup (remove_key n I) v \<le> r v"
    by (simp add: remove_key_lookup when_def)
qed

lemma roth_last_coeff_box:
  fixes P :: "rat mpoly"
  assumes "pjet_poly_in_box (Suc n) r P"
  shows "pjet_poly_in_box n r (roth_last_coeff P n e)"
  unfolding roth_last_coeff_def
proof (rule pjet_poly_in_box_sum)
  show "finite {I\<in>Poly_Mapping.keys (mapping_of P).
      Poly_Mapping.lookup I n = e}" by simp
  fix I
  assume "I\<in>{I\<in>Poly_Mapping.keys (mapping_of P).
      Poly_Mapping.lookup I n = e}"
  with assms have "I\<in>pjet_exponent_box (Suc n) r"
    by (auto simp: pjet_poly_in_box_def)
  then show "pjet_poly_in_box n r
      (MPoly_Type.monom (remove_key n I) (MPoly_Type.coeff P I))"
    by (simp add: pjet_poly_in_box_monom roth_remove_last_box)
qed

lemma roth_last_coeff_some_nonzero:
  fixes P :: "rat mpoly"
  assumes box: "pjet_poly_in_box m r P"
    and "v<m" and "P\<noteq>0"
  shows "\<exists>e\<le>r v. roth_last_coeff P v e \<noteq> 0"
proof (rule ccontr)
  assume "\<not> (\<exists>e\<le>r v. roth_last_coeff P v e \<noteq> 0)"
  then show False using roth_last_split_box[OF box \<open>v<m\<close>] \<open>P\<noteq>0\<close>
    by simp
qed

section \<open>Finite coefficient bases\<close>

lemma roth_mpoly_vector_space:
  "vector_space (MPoly_Type.smult :: rat \<Rightarrow> rat mpoly \<Rightarrow> rat mpoly)"
  by unfold_locales
    (simp_all add: MPoly_Type.smult_conv_mult
      MPoly_Type.monom_add MPoly_Type.mult_monom algebra_simps)

interpretation roth_vs: vector_space
  "MPoly_Type.smult :: rat \<Rightarrow> rat mpoly \<Rightarrow> rat mpoly"
  by (rule roth_mpoly_vector_space)

lemma roth_mpoly_finite_basis:
  assumes "finite (S::rat mpoly set)"
  shows "\<exists>B. B \<subseteq> S \<and> roth_vs.independent B \<and>
    S \<subseteq> roth_vs.span B \<and> card B \<le> card S"
  using assms
  by (metis roth_vs.basis_exists roth_vs.dim_le_card roth_vs.span_superset)

lemma roth_last_coeff_basis:
  assumes "pjet_poly_in_box (Suc n) r (P::rat mpoly)"
  shows "\<exists>B. B \<subseteq> roth_last_coeff P n ` {..r n} \<and>
    roth_vs.independent B \<and>
    roth_last_coeff P n ` {..r n} \<subseteq> roth_vs.span B \<and>
    card B \<le> Suc (r n) \<and>
    (\<forall>b\<in>B. pjet_poly_in_box n r b)"
proof -
  let ?S = "roth_last_coeff P n ` {..r n}"
  have "finite ?S" by simp
  obtain B where B: "B \<subseteq> ?S" "roth_vs.independent B"
    "?S \<subseteq> roth_vs.span B" "card B \<le> card ?S"
    using roth_mpoly_finite_basis[OF \<open>finite ?S\<close>] by auto
  have "card ?S \<le> Suc (r n)"
    using card_image_le[of "{..r n}" "roth_last_coeff P n"] by simp
  with \<open>card B \<le> card ?S\<close> have "card B \<le> Suc (r n)"
    by linarith
  then show ?thesis
    using B roth_last_coeff_box[OF assms] by blast
qed

lemma roth_last_coeff_basis_nonempty:
  assumes box: "pjet_poly_in_box (Suc n) r (P::rat mpoly)"
    and "P \<noteq> 0"
    and "roth_last_coeff P n ` {..r n} \<subseteq> roth_vs.span B"
  shows "B \<noteq> {}"
  using roth_last_coeff_some_nonzero[OF box _ \<open>P \<noteq> 0\<close>, of n] assms by auto

lemma roth_last_coeff_representation:
  assumes ind: "roth_vs.independent B"
    and "roth_last_coeff P n ` {..r n} \<subseteq> roth_vs.span B"
    and "finite B" and "e \<le> r n"
  shows "roth_last_coeff P n e =
    (\<Sum>b\<in>B. MPoly_Type.smult
      (roth_vs.representation B (roth_last_coeff P n e) b) b)"
  using roth_vs.sum_representation_eq[OF ind _ \<open>finite B\<close> subset_refl] assms by auto

lemma roth_last_coeff_basis_coordinates:
  assumes "B \<subseteq> roth_last_coeff P n ` {..r n}"
    and ind: "roth_vs.independent B" and "b \<in> B"
  shows "\<exists>e\<le>r n. \<forall>c\<in>B.
    roth_vs.representation B (roth_last_coeff P n e) c =
      (if c=b then 1 else 0)"
  using roth_vs.representation_basis[OF ind \<open>b \<in> B\<close>] assms by force

lemma roth_smult_monom_move:
  "MPoly_Type.smult (a::rat) (b::rat mpoly) *
    MPoly_Type.monom I 1 = b * MPoly_Type.monom I a"
  by (simp add: MPoly_Type.smult_conv_mult
      MPoly_Type.mult_monom algebra_simps)

lemma roth_tensor_sums_swap:
  "(\<Sum>e \<in> E. (\<Sum>b \<in> (B::rat mpoly set).
      MPoly_Type.smult (c e b) b) *
      MPoly_Type.monom (Poly_Mapping.single n e) 1) =
    (\<Sum>b \<in> B. b * (\<Sum>e \<in> E.
      MPoly_Type.monom (Poly_Mapping.single n e) (c e b)))"
  by (auto simp: sum_distrib_right roth_smult_monom_move sum_distrib_left intro: sum.swap)

lemma roth_tensor_basis_split:
  assumes box: "pjet_poly_in_box (Suc n) r (P::rat mpoly)"
    and ind: "roth_vs.independent B"
    and spans: "roth_last_coeff P n ` {..r n} \<subseteq> roth_vs.span B"
    and "finite B"
  shows "P = (\<Sum>b\<in>B. b * (\<Sum>e\<le>r n.
    MPoly_Type.monom (Poly_Mapping.single n e)
      (roth_vs.representation B (roth_last_coeff P n e) b)))"
    (is "_ = ?rhs")
proof -
  have eq: "roth_last_coeff P n e =
    (\<Sum>b\<in>B. MPoly_Type.smult
      (roth_vs.representation B (roth_last_coeff P n e) b) b)"
    if "e\<le>r n" for e
    using \<open>finite B\<close> ind roth_last_coeff_representation spans that by blast
  have "P = (\<Sum>e\<le>r n. roth_last_coeff P n e *
      MPoly_Type.monom (Poly_Mapping.single n e) 1)"
    by (rule roth_last_split_box[OF box]) simp
  also have "... = (\<Sum>e\<le>r n. (\<Sum>b\<in>B. MPoly_Type.smult
      (roth_vs.representation B (roth_last_coeff P n e) b) b) *
      MPoly_Type.monom (Poly_Mapping.single n e) 1)"
    by (auto simp: eq)
  also have "... = ?rhs"
    by (rule roth_tensor_sums_swap)
  finally show ?thesis .
qed

definition roth_right_factor ::
  "rat mpoly \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> rat mpoly set \<Rightarrow> rat mpoly \<Rightarrow> rat mpoly"
  where "roth_right_factor P n d B b \<equiv>
    (\<Sum>e\<le>d. MPoly_Type.monom (Poly_Mapping.single n e)
      (roth_vs.representation B (roth_last_coeff P n e) b))"

lemma roth_single_monom_coeff:
  assumes "j\<le>d"
  shows "MPoly_Type.coeff
    (\<Sum>e\<le>d. MPoly_Type.monom (Poly_Mapping.single n e) (c e))
    (Poly_Mapping.single n j) = (c j::rat)"
  by (simp add: pjet_coeff_sum More_MPoly_Type.coeff_monom
      when_def inj_eq[OF inj_single] assms)

lemma roth_right_factor_coeff:
  assumes "e\<le>d"
  shows "MPoly_Type.coeff (roth_right_factor P n d B b)
    (Poly_Mapping.single n e) =
    roth_vs.representation B (roth_last_coeff P n e) b"
  by (simp add: roth_right_factor_def roth_single_monom_coeff assms)

lemma roth_coeff_smult_sum:
  fixes \<psi> :: "rat mpoly \<Rightarrow> rat mpoly"
  assumes "finite (B::rat mpoly set)"
  shows "MPoly_Type.coeff (\<Sum>b\<in>B. MPoly_Type.smult (c b) (\<psi> b)) I =
         (\<Sum>b\<in>B. c b * MPoly_Type.coeff (\<psi> b) I)"
  unfolding pjet_coeff_sum[OF assms] by (simp add: pjet_coeff_smult)

lemma roth_sum_coordinate:
  assumes "finite (B::rat mpoly set)" and "b\<in>B"
  shows "(\<Sum>u\<in>B. (c u::rat) * (if u=b then 1 else 0)) = c b"
  by (simp add: sum.If_cases assms if_distrib)

lemma roth_right_factor_indep:
  assumes sub: "B \<subseteq> roth_last_coeff P n ` {..d}"
    and ind: "roth_vs.independent B" and "finite B"
    and z: "(\<Sum>u\<in>B. MPoly_Type.smult (c u) (roth_right_factor P n d B u)) = 0"
    and "b\<in>B"
  shows "c b = 0"
proof -
  obtain e where "e\<le>d" and
    coord: "\<forall>u\<in>B. roth_vs.representation B (roth_last_coeff P n e) u = (if u=b then 1 else 0)"
    using roth_last_coeff_basis_coordinates[OF sub ind \<open>b\<in>B\<close>] by blast
  have "MPoly_Type.coeff (\<Sum>u\<in>B. MPoly_Type.smult (c u) (roth_right_factor P n d B u))
               (Poly_Mapping.single n e) = c b"
    by (simp add: roth_coeff_smult_sum[OF \<open>finite B\<close>] roth_right_factor_coeff[OF \<open>e\<le>d\<close>] coord
        roth_sum_coordinate[OF \<open>finite B\<close> \<open>b\<in>B\<close>])
  with z show ?thesis
    by (simp add: MPoly_Type.coeff_def zero_mpoly.rep_eq)
qed

lemma roth_single_in_box:
  assumes "e\<le>r n"
  shows "Poly_Mapping.single n e \<in> pjet_exponent_box (Suc n) r"
  by (rule pjet_exponent_boxI) (auto simp: lookup_single when_def assms)

lemma roth_right_factor_box:
  "pjet_poly_in_box (Suc n) r (roth_right_factor P n (r n) B b)"
  unfolding roth_right_factor_def
  by (auto intro: pjet_poly_in_box_sum pjet_poly_in_box_monom roth_single_in_box)

lemma roth_right_factor_vars:
  "vars (roth_right_factor P n d B b) \<subseteq> {n}"
proof -
  have "vars (\<Sum>e\<le>d.
      MPoly_Type.monom (Poly_Mapping.single n e)
        (roth_vs.representation B (roth_last_coeff P n e) b))
    \<subseteq> (\<Union>e\<le>d. vars (MPoly_Type.monom (Poly_Mapping.single n e)
      (roth_vs.representation B (roth_last_coeff P n e) b)))"
    by (rule vars_setsum) simp
  moreover have "(\<Union>e\<le>d. vars (MPoly_Type.monom (Poly_Mapping.single n e)
              (roth_vs.representation B (roth_last_coeff P n e) b)))
           \<subseteq> {n}"
    by (auto simp: vars_monom_single_cases)
  ultimately show ?thesis by (simp add: roth_right_factor_def)
qed

lemma roth_right_factor_univ_indep:
  assumes sub: "B \<subseteq> roth_last_coeff P n ` {..d}"
    and ind: "roth_vs.independent B" and "finite B"
    and z: "(\<Sum>u\<in>B. Polynomial.smult (c u) (mpoly_to_poly n (roth_right_factor P n d B u))) = 0"
    and "b\<in>B"
  shows "c b=0"
proof -
  obtain e where "e\<le>d" and
    coord: "\<forall>u\<in>B. roth_vs.representation B
      (roth_last_coeff P n e) u = (if u=b then 1 else 0)"
    using roth_last_coeff_basis_coordinates[OF sub ind \<open>b\<in>B\<close>] by blast
  have "Polynomial.coeff (\<Sum>u\<in>B. Polynomial.smult (c u)
               (mpoly_to_poly n (roth_right_factor P n d B u))) e = c b"
    by (simp add: Polynomial.coeff_sum coord
        roth_right_factor_coeff[OF \<open>e\<le>d\<close>] roth_sum_coordinate[OF \<open>finite B\<close> \<open>b\<in>B\<close>])
  with z show ?thesis by simp
qed

text \<open>A coefficient basis that splits the polynomial into a tensor sum
and whose right factors are linearly independent.\<close>
definition roth_tensor_basis ::
  "rat mpoly \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> rat mpoly set \<Rightarrow> bool" where
  "roth_tensor_basis P n r B \<equiv>
    B \<subseteq> roth_last_coeff P n ` {..r n} \<and>
    B \<noteq> {} \<and> card B \<le> Suc (r n) \<and>
    roth_vs.independent B \<and>
    (\<forall>b\<in>B. pjet_poly_in_box n r b) \<and>
    P = (\<Sum>b\<in>B. b * roth_right_factor P n (r n) B b) \<and>
    (\<forall>c. (\<Sum>b\<in>B. MPoly_Type.smult (c b) (roth_right_factor P n (r n) B b)) = 0 \<longrightarrow> (\<forall>b\<in>B. c b = 0))"

theorem roth_tensor_basis_exists:
  assumes box: "pjet_poly_in_box (Suc n) r (P::rat mpoly)"
    and "P\<noteq>0"
  shows "\<exists>B. roth_tensor_basis P n r B"
proof -
  let ?S = "roth_last_coeff P n ` {..r n}"
  obtain B where sub: "B\<subseteq>?S" and ind: "roth_vs.independent B"
    and spans: "?S \<subseteq> roth_vs.span B" and card: "card B\<le>Suc (r n)"
    and boxB: "\<forall>b\<in>B. pjet_poly_in_box n r b"
    using roth_last_coeff_basis[OF box] by blast
  have "finite B"
    using sub by (meson finite_subset finite_imageI finite_atMost)
  have "B\<noteq>{}"
    by (rule roth_last_coeff_basis_nonempty[OF assms spans])
  moreover have "P = (\<Sum>b\<in>B. b * roth_right_factor P n (r n) B b)"
    using roth_tensor_basis_split[OF box ind spans] \<open>finite B\<close>
    by (simp add: roth_right_factor_def)
  moreover have "\<forall>c. (\<Sum>b\<in>B. MPoly_Type.smult (c b) (roth_right_factor P n (r n) B b)) = 0
                \<longrightarrow> (\<forall>b\<in>B. c b = 0)"
    using sub ind \<open>finite B\<close> roth_right_factor_indep by blast
  ultimately show ?thesis using sub ind card boxB
    unfolding roth_tensor_basis_def by blast
qed

section \<open>Hasse derivatives and variable support\<close>

lemma roth_hasse_index_vars:
  fixes P :: "rat mpoly"
  assumes "pjet_hasse J P \<noteq> 0"
  shows "Poly_Mapping.keys J \<subseteq> vars P"
proof
  fix v
  assume vj: "v\<in>Poly_Mapping.keys J"
  obtain I where ci: "MPoly_Type.coeff (pjet_hasse J P) I \<noteq> 0"
    using assms coeff_all_0 by blast
  have "I+J \<in> Poly_Mapping.keys (mapping_of P)"
    using pjet_hasse_coeff_support[OF ci]
    by (simp add: MPoly_Type.coeff_def in_keys_iff)
  moreover have "v \<in> Poly_Mapping.keys (I+J)"
    using vj by (simp add: in_keys_iff lookup_add)
  ultimately show "v \<in> vars P" by (auto simp: vars_def)
qed

lemma roth_hasse_nonzero_split_index:
  fixes \<mu> J K :: "(nat,nat) poly_mapping"
    and \<phi> \<psi> :: "rat mpoly"
  assumes mi: "Poly_Mapping.keys \<mu> \<subseteq> {..<n}"
    and pv: "vars \<phi> \<subseteq> {..<n}"
    and qv: "vars \<psi> \<subseteq> {n}"
    and jnz: "pjet_hasse J \<phi> \<noteq> 0"
    and knz: "pjet_hasse K \<psi> \<noteq> 0"
    and eq: "\<mu> + Poly_Mapping.single n j = J + K"
  shows "J = \<mu> \<and> K = Poly_Mapping.single n j"
proof -
  have Jv: "Poly_Mapping.keys J \<subseteq> {..<n}"
    using roth_hasse_index_vars[OF jnz] pv by auto
  have Kv: "Poly_Mapping.keys K \<subseteq> {n}"
    using roth_hasse_index_vars[OF knz] qv by auto
  have sv: "Poly_Mapping.keys (Poly_Mapping.single n j) \<subseteq> {n}"
    by (auto simp: in_keys_iff lookup_single when_def)
  show ?thesis
    using pjet_disjoint_exponent_unique[OF mi Jv sv Kv _ eq] by auto
qed

lemma roth_hasse_outer_unique:
  fixes \<mu> J :: "(nat,nat) poly_mapping"
    and \<phi> \<psi> :: "rat mpoly"
  assumes mi: "Poly_Mapping.keys \<mu> \<subseteq> {..<n}"
    and pv: "vars \<phi> \<subseteq> {..<n}"
    and qv: "vars \<psi> \<subseteq> {n}"
    and "J \<noteq> \<mu>"
  shows "pjet_hasse J \<phi> *
    (\<Sum>K. (pjet_hasse K \<psi> when (\<mu> + Poly_Mapping.single n j = J + K))) = 0"
proof (rule ccontr)
  assume nz: "pjet_hasse J \<phi> *
    (\<Sum>K. (pjet_hasse K \<psi> when (\<mu> + Poly_Mapping.single n j = J + K))) \<noteq> 0"
  then obtain K where "(pjet_hasse K \<psi> when
    (\<mu> + Poly_Mapping.single n j = J + K)) \<noteq> 0"
    using Sum_any.not_neutral_obtains_not_neutral by force
  then have kz: "pjet_hasse K \<psi> \<noteq> 0"
    and eq: "\<mu> + Poly_Mapping.single n j = J + K"
    by (auto simp: when_def split: if_splits)
  have "J = \<mu>"
    using roth_hasse_nonzero_split_index[OF mi pv qv] nz kz eq by simp
  then show False using \<open>J \<noteq> \<mu>\<close> by blast
qed

lemma roth_hasse_outer_point:
  fixes \<mu> J :: "(nat,nat) poly_mapping"
    and \<phi> \<psi> :: "rat mpoly"
  assumes "Poly_Mapping.keys \<mu> \<subseteq> {..<n}"
    and "vars \<phi> \<subseteq> {..<n}"
    and "vars \<psi> \<subseteq> {n}"
  shows "(pjet_hasse J \<phi> *
    (\<Sum>K. (pjet_hasse K \<psi> when
      (\<mu> + Poly_Mapping.single n j = J + K)))) =
    ((pjet_hasse \<mu> \<phi> *
      (\<Sum>K. (pjet_hasse K \<psi> when
        (\<mu> + Poly_Mapping.single n j = \<mu> + K))))
      when (J = \<mu>))"
  using roth_hasse_outer_unique[OF assms] by (auto simp: when_def)

lemma roth_hasse_disjoint_product:
  fixes \<mu> :: "(nat,nat) poly_mapping"
    and \<phi> \<psi> :: "rat mpoly"
  assumes "Poly_Mapping.keys \<mu> \<subseteq> {..<n}"
    and "vars \<phi> \<subseteq> {..<n}"
    and "vars \<psi> \<subseteq> {n}"
  shows "pjet_hasse (\<mu> + Poly_Mapping.single n j) (\<phi> * \<psi>) =
         pjet_hasse \<mu> \<phi> * pjet_hasse (Poly_Mapping.single n j) \<psi>"
  by (simp add: assms pjet_hasse_mult roth_hasse_outer_point)

section \<open>Tensor determinant factorization\<close>

lemma roth_hasse_tensor_entry:
  fixes \<mu> :: "(nat,nat) poly_mapping"
    and \<phi> \<psi> :: "nat \<Rightarrow> rat mpoly"
  assumes mi: "Poly_Mapping.keys \<mu> \<subseteq> {..<n}"
    and pv: "\<And>l. l<k \<Longrightarrow> vars (\<phi> l) \<subseteq> {..<n}"
    and qv: "\<And>l. l<k \<Longrightarrow> vars (\<psi> l) \<subseteq> {n}"
  shows "pjet_hasse (\<mu> + Poly_Mapping.single n j) (\<Sum>l<k. \<phi> l * \<psi> l) =
         (\<Sum>l<k. pjet_hasse \<mu> (\<phi> l) * pjet_hasse (Poly_Mapping.single n j) (\<psi> l))"
  by (simp add: pjet_hasse_sum roth_hasse_disjoint_product[OF mi] pv qv)

lemma roth_tensor_matrix_product:
  fixes \<mu> :: "nat \<Rightarrow> (nat,nat) poly_mapping"
    and \<phi> \<psi> :: "nat \<Rightarrow> rat mpoly"
  assumes mi: "\<And>i. i<k \<Longrightarrow> Poly_Mapping.keys (\<mu> i) \<subseteq> {..<n}"
    and pv: "\<And>l. l<k \<Longrightarrow> vars (\<phi> l) \<subseteq> {..<n}"
    and qv: "\<And>l. l<k \<Longrightarrow> vars (\<psi> l) \<subseteq> {n}"
  shows "mat k k (\<lambda>(i,j). pjet_hasse (\<mu> i + Poly_Mapping.single n j) (\<Sum>l<k. \<phi> l * \<psi> l)) =
         mat k k (\<lambda>(i,l). pjet_hasse (\<mu> i) (\<phi> l)) *
         mat k k (\<lambda>(l,j). pjet_hasse (Poly_Mapping.single n j) (\<psi> l))"
  by (auto simp: mat_eq_iff scalar_prod_def atLeast0LessThan
    roth_hasse_tensor_entry[OF _ pv qv] mi)

theorem roth_tensor_det_factorization:
  fixes \<mu> :: "nat \<Rightarrow> (nat,nat) poly_mapping"
    and \<phi> \<psi> :: "nat \<Rightarrow> rat mpoly"
  assumes "\<And>i. i<k \<Longrightarrow> Poly_Mapping.keys (\<mu> i) \<subseteq> {..<n}"
    and "\<And>l. l<k \<Longrightarrow> vars (\<phi> l) \<subseteq> {..<n}"
    and "\<And>l. l<k \<Longrightarrow> vars (\<psi> l) \<subseteq> {n}"
  shows "det (mat k k (\<lambda>(i,j). pjet_hasse (\<mu> i + Poly_Mapping.single n j) (\<Sum>l<k. \<phi> l * \<psi> l))) =
    det (mat k k (\<lambda>(i,l). pjet_hasse (\<mu> i) (\<phi> l))) *
    det (mat k k (\<lambda>(l,j). pjet_hasse (Poly_Mapping.single n j) (\<psi> l)))"
  by (subst roth_tensor_matrix_product)
    (use assms in \<open>auto simp: det_mult[where n=k]\<close>)

section \<open>The final-variable Wronskian\<close>

lemma roth_hasse_to_hderiv_at:
  fixes \<psi> :: "rat mpoly"
  assumes "vars \<psi> \<subseteq> {v}"
  shows "mpoly_to_poly v (pjet_hasse (Poly_Mapping.single v k) \<psi>) =
         hderiv k (mpoly_to_poly v \<psi>)"
  using roth_univariate_hasse_at [of v k "mpoly_to_poly v \<psi>"] mpoly_to_poly_inverse[OF assms]
  by simp

lemma roth_right_entry_eval:
  fixes \<psi> :: "rat mpoly"
  assumes "vars \<psi> \<subseteq> {n}"
  shows "insertion (\<lambda>_. t)
    (pjet_hasse (Poly_Mapping.single n j) \<psi>) =
    poly (hderiv j (mpoly_to_poly n \<psi>)) t"
    (is "?lhs = _")
proof -
  have "poly (mpoly_to_poly n (pjet_hasse (Poly_Mapping.single n j) \<psi>)) t =
    ?lhs"
    using assms poly_eq_insertion roth_hasse_vars_subset by blast
  then show ?thesis
    using roth_hasse_to_hderiv_at[OF assms] by simp
qed

lemma roth_right_eval_matrix:
  fixes \<psi> :: "nat \<Rightarrow> rat mpoly"
  assumes "\<And>l. l<k \<Longrightarrow> vars (\<psi> l) \<subseteq> {n}"
  shows "mat k k (\<lambda>(l,j). insertion (\<lambda>_. t) (pjet_hasse (Poly_Mapping.single n j) (\<psi> l))) =
    transpose_mat (mat k k (\<lambda>(j,l). poly (hderiv j (mpoly_to_poly n (\<psi> l))) t))"
  by (auto simp: mat_eq_iff roth_right_entry_eval assms)

lemma roth_right_det_eval:
  fixes \<psi> :: "nat \<Rightarrow> rat mpoly"
  assumes "\<And>l. l<k \<Longrightarrow> vars (\<psi> l) \<subseteq> {n}"
  shows "insertion (\<lambda>_. t)
          (det (mat k k (\<lambda>(l,j). pjet_hasse (Poly_Mapping.single n j) (\<psi> l)))) =
         poly (hwronskian k (\<lambda>l. mpoly_to_poly n (\<psi> l))) t"
  by (simp add: mwr_insertion_det mwr_poly_det hwronskian_def
                roth_right_eval_matrix[OF assms] det_transpose[where n=k])

theorem roth_right_det_nonzero:
  fixes \<psi> :: "nat \<Rightarrow> rat mpoly"
  assumes qv: "\<And>l. l<k \<Longrightarrow> vars (\<psi> l) \<subseteq> {n}"
    and ind: "poly_indep k (\<lambda>l. mpoly_to_poly n (\<psi> l))"
  shows "det (mat k k (\<lambda>(l,j). pjet_hasse (Poly_Mapping.single n j) (\<psi> l))) \<noteq> 0"
proof -
  have "hwronskian k (\<lambda>l. mpoly_to_poly n (\<psi> l)) \<noteq> 0"
    by (rule wr_independent[OF ind])
  then obtain t :: rat where nz: "poly (hwronskian k (\<lambda>l. mpoly_to_poly n (\<psi> l))) t \<noteq> 0"
    by (meson poly_all_0_iff_0)
  have "insertion (\<lambda>_. t)
              (det (mat k k (\<lambda>(l,j). pjet_hasse (Poly_Mapping.single n j) (\<psi> l)))) =
            poly (hwronskian k (\<lambda>l. mpoly_to_poly n (\<psi> l))) t"
    by (rule roth_right_det_eval[OF qv])
  with nz show ?thesis by auto
qed

text \<open>A tensor determinant witness records the separated nonzero factors,
  together with the admissible derivative rows that produce their product.\<close>

definition roth_tensor_det_witness where
  "roth_tensor_det_witness n k P \<mu> U L \<equiv>
    (\<forall>i<k. Poly_Mapping.keys (\<mu> i) \<subseteq> {..<n} \<and>
      mwr_total_order n (\<mu> i) \<le> i) \<and> U \<noteq> 0 \<and> L \<noteq> 0 \<and>
    det (mat k k (\<lambda>(i,j). pjet_hasse (\<mu> i + Poly_Mapping.single n j) P)) = U * L"

theorem roth_tensor_det_factors:
  fixes \<phi> \<psi> :: "nat \<Rightarrow> rat mpoly"
  assumes box: "\<forall>l<k. pjet_poly_in_box n r (\<phi> l)"
    and li: "mwr_mpoly_indep k \<phi>"
    and qv: "\<And>l. l<k \<Longrightarrow> vars (\<psi> l) \<subseteq> {n}"
    and ri: "poly_indep k (\<lambda>l. mpoly_to_poly n (\<psi> l))"
  shows "\<exists>\<mu> U L.
    roth_tensor_det_witness n k (\<Sum>l<k. \<phi> l * \<psi> l) \<mu> U L \<and>
    U = det (mat k k (\<lambda>(i,l). pjet_hasse (\<mu> i) (\<phi> l))) \<and>
    L = det (mat k k (\<lambda>(l,j). pjet_hasse (Poly_Mapping.single n j) (\<psi> l)))"
proof -
  obtain \<mu> where row: "\<forall>i<k.
      Poly_Mapping.keys (\<mu> i) \<subseteq> {..<n} \<and>
      mwr_total_order n (\<mu> i) \<le> i"
    and un: "det (mat k k (\<lambda>(i,l). pjet_hasse (\<mu> i) (\<phi> l))) \<noteq> 0"
    using mwr_generalized_wronskian[OF box li] by blast
  have pv: "\<And>l. l<k \<Longrightarrow> vars (\<phi> l) \<subseteq> {..<n}"
    by (rule pjet_vars_of_box[where r=r]) (use box in auto)
  show ?thesis unfolding roth_tensor_det_witness_def
  proof (intro exI strip conjI)
    show "det (mat k k (\<lambda>(i,j). pjet_hasse (\<mu> i + Poly_Mapping.single n j)
                                (\<Sum>l<k. \<phi> l * \<psi> l))) =
         det (mat k k (\<lambda>(i,l). pjet_hasse (\<mu> i) (\<phi> l))) *
         det (mat k k (\<lambda>(l,j). pjet_hasse (Poly_Mapping.single n j) (\<psi> l)))"
      by (rule roth_tensor_det_factorization) (use row pv qv in auto)
  qed (use roth_right_det_nonzero[OF qv ri] un row in auto)
qed

corollary roth_tensor_det_nonzero:
  fixes \<phi> \<psi> :: "nat \<Rightarrow> rat mpoly"
  assumes "\<forall>l<k. pjet_poly_in_box n r (\<phi> l)"
    and "mwr_mpoly_indep k \<phi>"
    and "\<And>l. l<k \<Longrightarrow> vars (\<psi> l) \<subseteq> {n}"
    and "poly_indep k (\<lambda>l. mpoly_to_poly n (\<psi> l))"
  shows "\<exists>\<mu>.
    (\<forall>i<k. Poly_Mapping.keys (\<mu> i) \<subseteq> {..<n} \<and> mwr_total_order n (\<mu> i) \<le> i) \<and>
    det (mat k k (\<lambda>(i,j).
           pjet_hasse (\<mu> i + Poly_Mapping.single n j) (\<Sum>l<k. \<phi> l * \<psi> l))) \<noteq> 0"
  using roth_tensor_det_factors[OF assms]
  unfolding roth_tensor_det_witness_def by fastforce

section \<open>Indexing a finite tensor basis\<close>

lemma roth_set_indep_coeff:
  fixes B :: "rat mpoly set"
  assumes "finite B"
    and "roth_vs.independent B"
    and "(\<Sum>b\<in>B. MPoly_Type.smult (c b) b) = 0"
    and "b\<in>B"
  shows "c b=0"
  using assms by (auto simp: roth_vs.independent_explicit_finite_subsets)

lemma roth_indep_reindex:
  fixes F :: "'b \<Rightarrow> 'c::zero \<Rightarrow> 'd::comm_monoid_add"
  assumes bij: "bij_betw f S B"
    and ind: "\<And>d b. (\<Sum>b\<in>B. F b (d b)) = 0 \<Longrightarrow> b \<in> B \<Longrightarrow> d b = 0"
    and zero: "(\<Sum>i\<in>S. F (f i) (c i)) = 0" and "j \<in> S"
  shows "c j = 0"
proof -
  have "(\<Sum>b\<in>B. F b (c (inv_into S f b))) = 0"
    using zero bij by (simp add: sum.reindex_bij_betw[OF bij, symmetric] bij_betw_def)
  then have "c (inv_into S f (f j)) = 0"
    by (rule ind) (use bij \<open>j \<in> S\<close> in \<open>auto simp: bij_betw_def\<close>)
  with bij \<open>j \<in> S\<close> show ?thesis by (simp add: bij_betw_def)
qed

lemma roth_indexed_set_indep:
  fixes f :: "nat \<Rightarrow> rat mpoly"
  assumes bij: "bij_betw f {..<k} B" and ind: "roth_vs.independent B"
  shows "mwr_mpoly_indep k f"
proof -
  have "finite B" using bij by (auto simp: bij_betw_def)
  show ?thesis unfolding mwr_mpoly_indep_def
    by (intro allI impI, rule roth_indep_reindex[OF bij, where F="\<lambda>b u. MPoly_Type.smult u b"])
       (auto intro: roth_set_indep_coeff[OF \<open>finite B\<close> ind])
qed

lemma roth_indexed_right_indep:
  fixes f :: "nat \<Rightarrow> rat mpoly"
  assumes bij: "bij_betw f {..<k} B"
    and sub: "B \<subseteq> roth_last_coeff P n ` {..d}"
    and ind: "roth_vs.independent B"
    and "finite B"
  shows "poly_indep k (\<lambda>j. mpoly_to_poly n (roth_right_factor P n d B (f j)))"
  unfolding poly_indep_def
  by (intro allI impI, rule roth_indep_reindex[OF bij,
        where F="\<lambda>b u. Polynomial.smult u (mpoly_to_poly n (roth_right_factor P n d B b))"])
     (auto intro: roth_right_factor_univ_indep[OF sub ind \<open>finite B\<close>])

lemma roth_indexed_tensor_split:
  fixes P :: "rat mpoly"
    and f :: "nat \<Rightarrow> rat mpoly"
  assumes bij: "bij_betw f {..<k} B"
    and spl: "P = (\<Sum>b\<in>B. b * roth_right_factor P n d B b)"
  shows "P = (\<Sum>j<k. f j * roth_right_factor P n d B (f j))"
  using spl sum.reindex_bij_betw [OF bij, of "\<lambda>b. b * roth_right_factor P n d B b"]
  by simp

end
