theory Finite_Grid
  imports Schwartz_Zippel.Schwartz_Zippel
    Diophantine_Universal_Pairs.Substitutions
begin

text \<open>Green, Section 3 ("The Gram matrix is nonsingular"), paragraph after
  Lemma 3.1: the lattice points must satisfy the zero-counting hypothesis
  (2) of that lemma. We derive it from the AFP Schwartz-Zippel bound.\<close>

definition pair_coordinates :: "'a::zero \<times> 'a \<Rightarrow> nat \<Rightarrow> 'a" where
  "pair_coordinates z i = (if i = 0 then fst z else if i = 1 then snd z else 0)"

definition pair_eval :: "'a::comm_semiring_1 mpoly \<Rightarrow> 'a \<times> 'a \<Rightarrow> 'a" where
  "pair_eval P z = insertion (pair_coordinates z) P"

lemma pair_coordinates_bij:
  "bij_betw pair_coordinates (S \<times> S) (PiE_dflt {0::nat, 1} 0 (\<lambda>_. S))"
  by (rule bij_betw_byWitness[where f'="\<lambda>f. (f 0, f 1)"])
     (auto simp: pair_coordinates_def PiE_dflt_def fun_eq_iff)

lemma card_Collect_bij_betw:
  assumes "bij_betw f A B"
  shows "card {x\<in>A. P (f x)} = card {y\<in>B. P y}"
  by (rule bij_betw_same_card, rule bij_betw_Collect[OF assms]) simp

context
  fixes P :: "'a::idom mpoly" and S :: "'a set" and d :: nat
  assumes S: "finite S" "S \<noteq> {}"
    and poly: "P \<noteq> 0" "vars P \<subseteq> {0, 1}" "total_degree P \<le> d"
begin

lemma finite_grid_zeros_functions:
  "card {f \<in> PiE_dflt {0::nat, 1} 0 (\<lambda>_. S). insertion f P = 0} \<le> d * card S"
proof -
  let ?T = "PiE_dflt {0::nat, 1} 0 (\<lambda>_. S)"
  let ?E = "{f \<in> ?T. insertion f P = 0}"
  have card_T: "card ?T = card S ^ 2"
    using S by (simp add: card_PiE_dflt power2_eq_square)
  have prob_bound:
    "measure_pmf.prob (Pi_pmf {0::nat, 1} 0 (\<lambda>_. pmf_of_set S))
       {f. insertion f P = 0} \<le> real d / card S"
    by (rule schwartz_zippel) (use S poly in auto)
  have "finite ?T" "?T \<noteq> {}"
    using S by auto
  have "measure_pmf.prob (Pi_pmf {0::nat, 1} 0 (\<lambda>_. pmf_of_set S))
       {f. insertion f P = 0} = real (card ?E) / card ?T"
    using S \<open>finite ?T\<close> \<open>?T \<noteq> {}\<close>
    by (simp add: Pi_pmf_of_set measure_pmf_of_set Int_def)
  moreover have "card S > 0"
    using S by (simp add: card_gt_0_iff)
  ultimately have "real (card ?E) \<le> real (d * card S)"
    using prob_bound card_T
    by (simp add: field_simps power2_eq_square)
  then show ?thesis by (rule of_nat_le_iff[THEN iffD1])
qed

lemma finite_grid_zeros_pairs:
  "card {z \<in> S \<times> S. pair_eval P z = 0} \<le> d * card S"
  unfolding pair_eval_def
  by (subst card_Collect_bij_betw[OF pair_coordinates_bij, where P="\<lambda>f. insertion f P = 0"])
     (rule finite_grid_zeros_functions)

end

definition diagonal_point :: "complex \<Rightarrow> complex \<times> complex \<Rightarrow> complex \<times> complex" where
  "diagonal_point a p \<equiv> (fst p + a * snd p, fst p - a * snd p)"

definition diagonal_grid :: "complex \<Rightarrow> complex set \<Rightarrow> (complex \<times> complex) set" where
  "diagonal_grid a S \<equiv> diagonal_point a ` (S \<times> S)"

lemma diagonal_point_eq: "diagonal_point a = (\<lambda>(x,y). (x+a*y,x-a*y))"
  by (auto simp: diagonal_point_def split: prod.splits)

lemma linear_coordinates_inj:
  fixes a :: complex
  assumes "a \<noteq> 0"
  shows "inj (diagonal_point a)"
proof -
  have *: "x = u" if e1: "x + a * y = u + a * v"
    and e2: "x - a * y = u - a * v" for x y u v
  proof -
    have "2 * x = (x + a * y) + (x - a * y)"
      by (simp add: algebra_simps)
    also have "... = (u + a * v) + (u - a * v)"
      using e1 e2 by simp
    also have "... = 2 * u"
      by (simp add: algebra_simps)
    finally show ?thesis by simp
  qed
  show ?thesis
    unfolding diagonal_point_eq inj_on_def using assms
    by (auto split: prod.splits dest: *)
qed

lemma diagonal_grid_bij:
  assumes "a \<noteq> 0"
  shows "bij_betw (diagonal_point a) (S \<times> S) (diagonal_grid a S)"
  unfolding diagonal_grid_def
  by (intro inj_on_imp_bij_betw inj_on_subset[OF linear_coordinates_inj[OF assms]]) simp

lemma mpoly_subst_power:
  "poly_subst f (p ^ n) = (poly_subst f (p::'a::comm_semiring_1 mpoly)) ^ n"
  by (induction n) auto

lemma mpoly_subst_comp:
  fixes f g :: "nat \<Rightarrow> 'a::comm_semiring_1 mpoly"
  shows "poly_subst f (poly_subst g P) = poly_subst (\<lambda>i. poly_subst f (g i)) P"
    (is "?lhs = _")
proof -
  have "?lhs =
     (\<Sum>t\<in>keys (mapping_of P). Const (MPoly_Type.coeff P t) *
        poly_subst_monom (\<lambda>i. poly_subst f (g i)) t)"
    unfolding poly_subst_alt[of g P]
    by (simp add: poly_subst_sum poly_subst_monom_alt poly_subst_prod mpoly_subst_power)
  then show ?thesis
    by (metis (full_types) poly_subst_alt)
qed

lemma mpoly_subst_linear_degree:
  fixes f :: "nat \<Rightarrow> 'a::comm_semiring_1 mpoly"
  assumes "\<And>i. i \<in> vars P \<Longrightarrow> total_degree (f i) \<le> 1"
  shows "total_degree (poly_subst f P) \<le> total_degree P"
proof -
  have monom_bound: "total_degree (poly_subst_monom f t) \<le> total_degree P"
    if "t \<in> keys (mapping_of P)" for t
  proof -
    have "keys t \<subseteq> vars P"
      using that by (auto simp: vars_def)
    have "(\<Sum>i\<in>keys t. lookup t i * total_degree (f i)) \<le>
      (\<Sum>i\<in>keys t. lookup t i)"
      by (rule sum_mono) (use assms \<open>keys t \<subseteq> vars P\<close> in auto)
    moreover have "(\<Sum>i\<in>keys t. lookup t i) \<le> total_degree P"
      using that by (auto simp: total_degree.rep_eq)
    ultimately show ?thesis
      using total_degree_poly_subst_monom[of f t] by (simp add: mult.commute)
  qed
  have term_bound: "total_degree (Const (MPoly_Type.coeff P t) * poly_subst_monom f t)
      \<le> total_degree P"
    if "t \<in> keys (mapping_of P)" for t
    using total_degree_mult monom_bound[OF that] 
    by (metis add_0 le_trans total_degree_Const) 
  have "total_degree (poly_subst f P) \<le>
      Max (insert 0 ((\<lambda>t. total_degree (Const (MPoly_Type.coeff P t) *
        poly_subst_monom f t)) ` keys (mapping_of P)))"
    by (simp add: Total_Degree.total_degree_sum poly_subst_alt)
  also have "... \<le> total_degree P"
    using term_bound by (auto intro!: Max.boundedI)
  finally show ?thesis .
qed

definition diagonal_subst :: "complex \<Rightarrow> nat \<Rightarrow> complex mpoly" where
  "diagonal_subst a i \<equiv>
    (if i = 0 then Var 0 + Const a * Var 1
     else if i = 1 then Var 0 - Const a * Var 1 else Var i)"

definition diagonal_inverse :: "complex \<Rightarrow> nat \<Rightarrow> complex mpoly" where
  "diagonal_inverse a i \<equiv>
    (if i = 0 then Const (1/2) * (Var 0 + Var 1)
     else if i = 1 then Const (1/(2*a)) * (Var 0 - Var 1) else Var i)"

lemma diagonal_subst_eval:
  "insertion f (poly_subst (diagonal_subst a) P) =
    insertion (\<lambda>i. if i = 0 then f 0 + a * f 1
                     else if i = 1 then f 0 - a * f 1 else f i) P"
proof -
  have eq: "(insertion f \<circ> diagonal_subst a) =
    (\<lambda>i. if i = 0 then f 0 + a * f 1 else if i = 1 then f 0 - a * f 1 else f i)"
    by (auto simp: diagonal_subst_def)
  show ?thesis by (simp add: insertion_poly_subst eq)
qed

lemma diagonal_inverse_subst:
  assumes "a \<noteq> 0"
  shows "poly_subst (diagonal_inverse a) (diagonal_subst a i) = Var i"
proof -
  have half: "Const (1/2) * (u+v) + Const (1/2) * (u-v) = u"
    "Const (1/2) * (u+v) - Const (1/2) * (u-v) = v" for u v :: "complex mpoly"
    by (simp_all add: algebra_simps mult_2 Notation.Const_add)
  have scaled: "Const a * (Const (1/(2*a)) * (u-v)) = Const (1/2) * (u-v)"
    for u v :: "complex mpoly"
    using assms by (simp add: mult.assoc[symmetric] Notation.Const_mult field_simps)
  show ?thesis by (cases "i = 0"; cases "i = 1")
       (simp_all add: diagonal_subst_def diagonal_inverse_def scaled half)
qed

lemma diagonal_subst_nonzero:
  assumes "a \<noteq> 0" "P \<noteq> 0"
  shows "poly_subst (diagonal_subst a) P \<noteq> 0"
  using assms 
  by (metis (lifting) ext diagonal_inverse_subst mpoly_subst_comp 
      poly_subst_id poly_subst_zero)

lemma diagonal_subst_degree: "total_degree (diagonal_subst a i) \<le> 1"
  by (cases "i = 0"; cases "i = 1")
     (auto simp: diagonal_subst_def
       intro!: order_trans[OF total_degree_add] order_trans[OF total_degree_diff]
         order_trans[OF total_degree_mult])

lemma diagonal_subst_vars:
  "vars (diagonal_subst a i) \<subseteq> {0, 1}" if "i \<in> {0, 1}"
proof -
  have "vars (Var 0 + Const a * Var 1) \<subseteq> {0,1}"
    using vars_add vars_mult by force
  moreover have "vars (Var 0 - Const a * Var 1) \<subseteq> {0,1}"
    using vars_diff vars_mult by force
  ultimately show ?thesis using that by (auto simp: diagonal_subst_def)
qed

lemma diagonal_pullback_vars:
  assumes "vars P \<subseteq> {0,1}"
  shows "vars (poly_subst (diagonal_subst a) P) \<subseteq> {0,1}"
  using assms vars_poly_subst[of "diagonal_subst a" P] diagonal_subst_vars by blast

lemma pair_eval_diagonal_subst:
  "pair_eval (poly_subst (diagonal_subst a) P) z = pair_eval P (diagonal_point a z)"
  unfolding pair_eval_def diagonal_subst_eval
  by (rule arg_cong[where f="\<lambda>g. insertion g P"])
     (auto simp: fun_eq_iff pair_coordinates_def diagonal_point_def)

context
  fixes S :: "complex set" and a :: complex and P :: "complex mpoly" and d :: nat
  assumes grid: "finite S" "S \<noteq> {}" and slope: "a \<noteq> 0"
    and poly: "P \<noteq> 0" "vars P \<subseteq> {0,1}" "total_degree P \<le> d"
begin

lemma diagonal_grid_zeros:
  "card {z \<in> S \<times> S. pair_eval P (diagonal_point a z) = 0} \<le> d * card S"
proof -
  let ?Q = "poly_subst (diagonal_subst a) P"
  have "total_degree ?Q \<le> total_degree P"
    by (rule mpoly_subst_linear_degree) (rule diagonal_subst_degree)
  also have "\<dots> \<le> d" by (rule poly(3))
  finally have "total_degree ?Q \<le> d" .
  from finite_grid_zeros_pairs[OF grid diagonal_subst_nonzero[OF slope poly(1)]
      diagonal_pullback_vars[OF poly(2)] this]
  show ?thesis by (simp only: pair_eval_diagonal_subst)
qed

lemma diagonal_grid_point_zeros:
  "card {z \<in> diagonal_grid a S. pair_eval P z = 0} \<le> d * card S"
proof -
  from card_Collect_bij_betw[OF diagonal_grid_bij[OF slope, where S=S],
      where P="\<lambda>z. pair_eval P z = 0"] diagonal_grid_zeros
  show ?thesis by simp
qed

end

definition natural_grid :: "nat \<Rightarrow> complex set" where
  "natural_grid N \<equiv> complex_of_nat ` {..<N}"

lemma natural_grid_card: "card (natural_grid N) = N"
  unfolding natural_grid_def by (simp add: card_image inj_on_def)

lemma natural_grid_finite: "finite (natural_grid N)"
  by (simp add: natural_grid_def)

lemma natural_grid_nonempty: "natural_grid N \<noteq> {}" if "N > 0"
  using that by (auto simp: natural_grid_def)

lemma natural_diagonal_grid_bound:
  fixes P :: "complex mpoly"
  assumes "N > 0" and "N \<le> J" and "a \<noteq> 0"
    and "P \<noteq> 0" "vars P \<subseteq> {0,1}"
  shows "card {p \<in> diagonal_grid a (natural_grid N). pair_eval P p = 0} \<le> J * total_degree P"
    (is "?count \<le> _")
proof -
  have "?count \<le> total_degree P * N"
    using diagonal_grid_point_zeros[OF natural_grid_finite natural_grid_nonempty[OF \<open>N > 0\<close>]
      \<open>a \<noteq> 0\<close> \<open>P \<noteq> 0\<close> \<open>vars P \<subseteq> {0,1}\<close> le_refl]
    by (simp add: natural_grid_card)
  also have "\<dots> \<le> J * total_degree P"
    using \<open>N \<le> J\<close> by (simp add: mult.commute mult_le_mono2)
  finally show ?thesis .
qed

lemma irrational_mult_rational_eq_imp_zero:
  fixes a x y :: complex
  assumes "a * y = x" "a \<notin> \<rat>" "x \<in> \<rat>" "y \<in> \<rat>"
  shows "y = 0"
  using assms by (metis Rats_divide nonzero_eq_divide_eq)

lemma diagonal_second_inj_on_rational_grid:
  fixes a :: complex
  assumes "S \<subseteq> \<rat>" and "a \<notin> \<rat>"
  shows "inj_on (\<lambda>p. snd (diagonal_point a p)) (S \<times> S)"
proof (rule inj_onI)
  fix p q
  assume p: "p \<in> S \<times> S" and q: "q \<in> S \<times> S"
    and eq: "snd (diagonal_point a p) = snd (diagonal_point a q)"
  have "a * (snd p - snd q) = fst p - fst q"
    using eq by (simp add: diagonal_point_def case_prod_beta algebra_simps)
  then have "snd p - snd q = 0"
    by (rule irrational_mult_rational_eq_imp_zero[OF _ \<open>a \<notin> \<rat>\<close>])
      (use p q \<open>S \<subseteq> \<rat>\<close> in \<open>auto intro!: Rats_diff\<close>)
  with eq show "p = q" by (cases p; cases q) (simp add: diagonal_point_def)
qed

lemma natural_diagonal_second_distinct:
  fixes a :: complex
  assumes "a \<notin> \<rat>"
  shows "inj_on (\<lambda>p. snd (diagonal_point a p))
    (natural_grid N \<times> natural_grid N)"
  by (simp add: assms diagonal_second_inj_on_rational_grid image_subsetI 
      natural_grid_def)

lemma diagonal_grid_second_distinct:
  fixes a :: complex
  assumes "S \<subseteq> \<rat>" and "a \<notin> \<rat>"
  shows "inj_on snd (diagonal_grid a S)"
  unfolding diagonal_grid_def
  by (rule inj_on_imageI) (simp add: comp_def diagonal_second_inj_on_rational_grid[OF assms])

lemma natural_diagonal_grid_second_distinct:
  fixes a :: complex
  assumes "a \<notin> \<rat>"
  shows "inj_on snd (diagonal_grid a (natural_grid N))"
  unfolding natural_grid_def
  by (simp add: assms diagonal_grid_second_distinct image_subset_iff)

end
