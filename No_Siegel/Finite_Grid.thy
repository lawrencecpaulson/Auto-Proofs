theory Finite_Grid
  imports Schwartz_Zippel.Schwartz_Zippel
    Diophantine_Universal_Pairs.Substitutions
begin

text \<open>Green, Section 3 ("The Gram matrix is nonsingular"), paragraph after
  Lemma 3.1: the lattice points must satisfy the zero-counting hypothesis
  (2) of that lemma. We derive it from the AFP Schwartz-Zippel bound.\<close>

lemma finite_grid_zeros_functions:
  fixes P :: "'a::idom mpoly"
  assumes S: "finite S" "S \<noteq> {}"
    and "P \<noteq> 0" "vars P \<subseteq> {0, 1}" "total_degree P \<le> d"
  shows "card {f \<in> PiE_dflt {0::nat, 1} 0 (\<lambda>_. S). insertion f P = 0} \<le> d * card S"
proof -
  let ?T = "PiE_dflt {0::nat, 1} 0 (\<lambda>_. S)"
  let ?E = "{f \<in> ?T. insertion f P = 0}"
  have card_T: "card ?T = card S ^ 2"
    using S by (simp add: card_PiE_dflt power2_eq_square)
  have prob_bound:
    "measure_pmf.prob (Pi_pmf {0::nat, 1} 0 (\<lambda>_. pmf_of_set S))
       {f. insertion f P = 0} \<le> real d / card S"
    by (rule schwartz_zippel) (use assms in auto)
  have "finite ?T"
    using S by auto
  have "?T \<noteq> {}"
    using S by simp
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
  fixes P :: "'a::idom mpoly"
  assumes "finite S" "S \<noteq> {}"
    and "P \<noteq> 0" "vars P \<subseteq> {0, 1}" "total_degree P \<le> d"
  shows "card {(x, y) \<in> S \<times> S.
      insertion (\<lambda>i. if i = 0 then x else if i = 1 then y else 0) P = 0}
    \<le> d * card S"
proof -
  let ?T = "PiE_dflt {0::nat, 1} 0 (\<lambda>_. S)"
  let ?E = "{f \<in> ?T. insertion f P = 0}"
  let ?h = "\<lambda>f. (f 0, f (Suc 0))"
  have canonical: "f = (\<lambda>i. if i = 0 then f 0 else if i = 1 then f (Suc 0) else 0)"
    if "f \<in> ?T" for f
    using that by (auto simp: PiE_dflt_def fun_eq_iff One_nat_def)
  have "inj_on ?h ?E"
  proof (rule inj_on_inverseI[where g="\<lambda>(x,y) i. if i = 0 then x else if i = 1 then y else 0"])
    fix f assume "f \<in> ?E"
    then have "f \<in> ?T" by simp
    from canonical[OF this, symmetric] show
      "(\<lambda>(x,y) i. if i = 0 then x else if i = 1 then y else 0) (?h f) = f" by simp
  qed
  have image: "?h ` ?E = {(x, y) \<in> S \<times> S.
      insertion (\<lambda>i. if i = 0 then x else if i = 1 then y else 0) P = 0}"
  proof (intro equalityI subsetI)
    fix p
    assume "p \<in> ?h ` ?E"
    then obtain f where f: "f \<in> ?E" "p = ?h f" by auto
    show "p \<in> {(x, y) \<in> S \<times> S.
        insertion (\<lambda>i. if i = 0 then x else if i = 1 then y else 0) P = 0}"
      using canonical f by (simp add: PiE_dflt_def)
  next
    fix p
    assume p: "p \<in> {(x, y) \<in> S \<times> S.
        insertion (\<lambda>i. if i = 0 then x else if i = 1 then y else 0) P = 0}"
    obtain x y where xy: "p = (x, y)" by (cases p) auto
    let ?f = "\<lambda>i. if i = 0 then x else if i = 1 then y else 0"
    have "p = ?h ?f" by (simp add: xy One_nat_def)
    moreover have "?f \<in> ?E" using p xy by (auto simp: PiE_dflt_def)
    ultimately show "p \<in> ?h ` ?E"
      by (rule image_eqI)
  qed
  have "card {(x, y) \<in> S \<times> S.
      insertion (\<lambda>i. if i = 0 then x else if i = 1 then y else 0) P = 0}
      = card (?h ` ?E)"
    by (simp only: image)
  also have "... = card ?E"
    by (rule card_image[OF \<open>inj_on ?h ?E\<close>])
  also have "... \<le> d * card S"
    by (rule finite_grid_zeros_functions[OF assms])
  finally show ?thesis .
qed

lemma linear_coordinates_inj:
  fixes a :: complex
  assumes "a \<noteq> 0"
  shows "inj (\<lambda>(x, y). (x + a * y, x - a * y))"
proof (rule injI)
  fix p q :: "complex \<times> complex"
  obtain x y where p: "p = (x, y)" by (cases p) auto
  obtain u v where q: "q = (u, v)" by (cases q) auto
  assume "(case p of (x, y) \<Rightarrow> (x + a * y, x - a * y)) =
    (case q of (x, y) \<Rightarrow> (x + a * y, x - a * y))"
  then have e1: "x + a * y = u + a * v"
    and e2: "x - a * y = u - a * v"
    by (simp_all add: p q)
  have "2 * x = (x + a * y) + (x - a * y)"
    by (simp add: algebra_simps)
  also have "... = (u + a * v) + (u - a * v)"
    using e1 e2 by simp
  also have "... = 2 * u"
    by (simp add: algebra_simps)
  finally have "x = u" by simp
  with e1 have "a * y = a * v"
    by simp
  then have "y = v"
    using assms by simp
  then show "p = q" using p q \<open>x = u\<close> by simp
qed

lemma mpoly_subst_power:
  "poly_subst f (p ^ n) = (poly_subst f (p::'a::comm_semiring_1 mpoly)) ^ n"
  by (induction n) (simp_all add: poly_subst_mult)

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
    by (simp only: poly_subst_alt[of "\<lambda>i. poly_subst f (g i)" P])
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
    using total_degree_mult[of "Const (MPoly_Type.coeff P t)" "poly_subst_monom f t"]
      monom_bound[OF that] by simp
  have "total_degree (poly_subst f P) \<le>
      Max (insert 0 ((\<lambda>t. total_degree (Const (MPoly_Type.coeff P t) *
        poly_subst_monom f t)) ` keys (mapping_of P)))"
    unfolding poly_subst_alt by (rule total_degree_sum, simp)
  also have "... \<le> total_degree P"
    using term_bound by (auto intro!: Max.boundedI)
  finally show ?thesis .
qed

definition diagonal_subst :: "complex \<Rightarrow> nat \<Rightarrow> complex mpoly" where
  "diagonal_subst a i =
    (if i = 0 then Var 0 + Const a * Var 1
     else if i = 1 then Var 0 - Const a * Var 1 else Var i)"

definition diagonal_inverse :: "complex \<Rightarrow> nat \<Rightarrow> complex mpoly" where
  "diagonal_inverse a i =
    (if i = 0 then Const (1/2) * (Var 0 + Var 1)
     else if i = 1 then Const (1/(2*a)) * (Var 0 - Var 1) else Var i)"

lemma diagonal_subst_eval:
  "insertion f (poly_subst (diagonal_subst a) P) =
    insertion (\<lambda>i. if i = 0 then f 0 + a * f 1
                     else if i = 1 then f 0 - a * f 1 else f i) P"
proof -
  have eq: "(insertion f \<circ> diagonal_subst a) =
    (\<lambda>i. if i = 0 then f 0 + a * f 1 else if i = 1 then f 0 - a * f 1 else f i)"
    by (rule ext) (simp add: diagonal_subst_def insertion_add insertion_mult insertion_diff)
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
  assumes "a \<noteq> 0" "P \<noteq> (0::complex mpoly)"
  shows "poly_subst (diagonal_subst a) P \<noteq> 0"
proof
  assume z: "poly_subst (diagonal_subst a) P = 0"
  have "poly_subst (diagonal_inverse a) (poly_subst (diagonal_subst a) P) = P"
    by (simp add: mpoly_subst_comp diagonal_inverse_subst[OF \<open>a \<noteq> 0\<close>] poly_subst_id)
  with z assms show False by simp
qed

lemma diagonal_subst_degree: "total_degree (diagonal_subst a i) \<le> 1"
  by (cases "i = 0"; cases "i = 1")
     (auto simp: diagonal_subst_def
       intro!: order_trans[OF total_degree_add] order_trans[OF total_degree_diff]
         order_trans[OF total_degree_mult])

lemma diagonal_subst_vars:
  "vars (diagonal_subst a i) \<subseteq> {0, 1}" if "i \<in> {0, 1}"
proof -
  have "vars (Var 0 + Const a * Var 1) \<subseteq> {0,1}"
    using vars_add[of "Var 0" "Const a * Var 1"]
      vars_mult[of "Const a" "Var 1"] by auto
  moreover have "vars (Var 0 - Const a * Var 1) \<subseteq> {0,1}"
    using vars_diff[of "Var 0" "Const a * Var 1"]
      vars_mult[of "Const a" "Var 1"] by auto
  ultimately show ?thesis using that by (auto simp: diagonal_subst_def)
qed

lemma diagonal_pullback_vars:
  assumes "vars P \<subseteq> {0,1}"
  shows "vars (poly_subst (diagonal_subst a) P) \<subseteq> {0,1}"
  using assms vars_poly_subst[of "diagonal_subst a" P] diagonal_subst_vars by blast

lemma diagonal_grid_zeros:
  fixes P :: "complex mpoly"
  assumes S: "finite S" "S \<noteq> {}"
    and "a \<noteq> 0"
    and "P \<noteq> 0" and vars: "vars P \<subseteq> {0,1}" and degree: "total_degree P \<le> d"
  shows "card {(x,y) \<in> S \<times> S.
      insertion (\<lambda>i. if i = 0 then x+a*y else if i = 1 then x-a*y else 0) P = 0}
    \<le> d * card S"
proof -
  let ?Q = "poly_subst (diagonal_subst a) P"
  have Q: "?Q \<noteq> 0" "vars ?Q \<subseteq> {0,1}" "total_degree ?Q \<le> d"
    using diagonal_subst_nonzero[OF \<open>a \<noteq> 0\<close> \<open>P \<noteq> 0\<close>] diagonal_pullback_vars[OF vars]
      mpoly_subst_linear_degree[where f="diagonal_subst a" and P=P]
      diagonal_subst_degree degree by auto
  have eval: "insertion (\<lambda>i. if i = 0 then x else if i = 1 then y else 0) ?Q =
    insertion (\<lambda>i. if i = 0 then x+a*y else if i = 1 then x-a*y else 0) P"
    for x y
    unfolding diagonal_subst_eval
    by (rule arg_cong[where f="\<lambda>g. insertion g P"], rule ext)
       (auto split: if_splits)
  have eq: "{(x,y) \<in> S \<times> S.
        insertion (\<lambda>i. if i = 0 then x else if i = 1 then y else 0) ?Q = 0} =
      {(x,y) \<in> S \<times> S.
        insertion (\<lambda>i. if i = 0 then x+a*y else if i = 1 then x-a*y else 0) P = 0}"
    by (auto simp: eval)
  show ?thesis using finite_grid_zeros_pairs[OF S Q] by (simp only: eq)
qed

lemma diagonal_grid_point_zeros:
  fixes P :: "complex mpoly"
  assumes "finite S" "S \<noteq> {}"
    and "a \<noteq> 0"
    and "P \<noteq> 0" "vars P \<subseteq> {0,1}" "total_degree P \<le> d"
  shows "card {p \<in> (\<lambda>(x,y). (x+a*y,x-a*y)) ` (S \<times> S).
    insertion (\<lambda>i. if i = 0 then fst p else if i = 1 then snd p else 0) P = 0}
    \<le> d * card S"
proof -
  let ?E = "{(x,y) \<in> S \<times> S.
    insertion (\<lambda>i. if i = 0 then x+a*y else if i = 1 then x-a*y else 0) P = 0}"
  let ?h = "\<lambda>(x,y). (x+a*y,x-a*y)"
  have "inj_on ?h UNIV"
    using linear_coordinates_inj[OF \<open>a \<noteq> 0\<close>] unfolding inj_def .
  have "inj_on ?h ?E"
    by (rule inj_on_subset[OF \<open>inj_on ?h UNIV\<close>]) simp
  have eval_h: "insertion (\<lambda>i. if i = 0 then fst (?h (x,y))
      else if i = 1 then snd (?h (x,y)) else 0) P =
      insertion (\<lambda>i. if i = 0 then x+a*y else if i = 1 then x-a*y else 0) P"
    for x y
    by (rule arg_cong[where f="\<lambda>g. insertion g P"], rule ext) simp
  have E': "?E = {q \<in> S \<times> S.
    insertion (\<lambda>i. if i = 0 then fst (?h q) else if i = 1 then snd (?h q) else 0) P = 0}"
    using eval_h by auto
  have image: "?h ` ?E = {p \<in> ?h ` (S \<times> S).
    insertion (\<lambda>i. if i = 0 then fst p else if i = 1 then snd p else 0) P = 0}"
    by (subst E') blast
  have "card {p \<in> ?h ` (S \<times> S).
    insertion (\<lambda>i. if i = 0 then fst p else if i = 1 then snd p else 0) P = 0}
    = card (?h ` ?E)"
    by (simp only: image)
  also have "... = card ?E" by (rule card_image[OF \<open>inj_on ?h ?E\<close>])
  also have "... \<le> d * card S" by (rule diagonal_grid_zeros[OF assms])
  finally show ?thesis .
qed

definition natural_grid :: "nat \<Rightarrow> complex set" where
  "natural_grid N = complex_of_nat ` {..<N}"

lemma natural_grid_card: "card (natural_grid N) = N"
  unfolding natural_grid_def by (simp add: card_image inj_on_def)

lemma natural_grid_finite: "finite (natural_grid N)"
  by (simp add: natural_grid_def)

lemma natural_grid_nonempty: "natural_grid N \<noteq> {}" if "N > 0"
  using that by (auto simp: natural_grid_def)

lemma natural_diagonal_grid_zeros:
  fixes P :: "complex mpoly"
  assumes "N > 0" and "N \<le> J" and "a \<noteq> 0"
    and P: "P \<noteq> 0" "vars P \<subseteq> {0,1}"
  shows "card {p \<in> (\<lambda>(x,y). (x+a*y,x-a*y)) ` (natural_grid N \<times> natural_grid N).
    insertion (\<lambda>i. if i = 0 then fst p else if i = 1 then snd p else 0) P = 0}
    \<le> J * total_degree P"
proof -
  have "card {p \<in> (\<lambda>(x,y). (x+a*y,x-a*y)) ` (natural_grid N \<times> natural_grid N).
    insertion (\<lambda>i. if i = 0 then fst p else if i = 1 then snd p else 0) P = 0}
    \<le> total_degree P * N"
    using diagonal_grid_point_zeros[OF natural_grid_finite natural_grid_nonempty[OF \<open>N > 0\<close>]
      \<open>a \<noteq> 0\<close> P le_refl]
    by (simp add: natural_grid_card)
  also have "... \<le> J * total_degree P"
    using \<open>N \<le> J\<close> by (simp add: mult.commute mult_le_mono2)
  finally show ?thesis .
qed

definition pair_eval :: "'a::comm_semiring_1 mpoly \<Rightarrow> 'a \<times> 'a \<Rightarrow> 'a" where
  "pair_eval P p = insertion (\<lambda>i. if i = 0 then fst p else if i = 1 then snd p else 0) P"

definition diagonal_point :: "complex \<Rightarrow> complex \<times> complex \<Rightarrow> complex \<times> complex" where
  "diagonal_point a p = (fst p + a * snd p, fst p - a * snd p)"

definition diagonal_grid :: "complex \<Rightarrow> complex set \<Rightarrow> (complex \<times> complex) set" where
  "diagonal_grid a S = diagonal_point a ` (S \<times> S)"

lemma diagonal_point_eq: "diagonal_point a = (\<lambda>(x,y). (x+a*y,x-a*y))"
  by (rule ext) (auto simp: diagonal_point_def split: prod.splits)

lemma natural_diagonal_grid_bound:
  fixes P :: "complex mpoly"
  assumes "N > 0" and "N \<le> J" and "a \<noteq> 0"
    and "P \<noteq> 0" "vars P \<subseteq> {0,1}"
  shows "card {p \<in> diagonal_grid a (natural_grid N). pair_eval P p = 0} \<le>
    J * total_degree P"
  using natural_diagonal_grid_zeros[OF assms]
  by (simp add: diagonal_grid_def diagonal_point_eq pair_eval_def)

lemma irrational_mult_rational_eq_imp_zero:
  fixes a x y :: complex
  assumes "a * y = x" "a \<notin> Rats" "x \<in> Rats" "y \<in> Rats"
  shows "y = 0"
proof (rule ccontr)
  assume "y \<noteq> 0"
  then have "a = x / y" using \<open>a * y = x\<close> by (simp add: field_simps)
  with assms show False by auto
qed

lemma diagonal_second_inj_on_rational_grid:
  fixes a :: complex
  assumes "S \<subseteq> Rats" and "a \<notin> Rats"
  shows "inj_on (\<lambda>p. snd (diagonal_point a p)) (S \<times> S)"
proof (rule inj_onI)
  fix p q
  assume p: "p \<in> S \<times> S" and q: "q \<in> S \<times> S"
    and eq: "snd (diagonal_point a p) = snd (diagonal_point a q)"
  have "a * (snd p - snd q) = fst p - fst q"
    using eq by (simp add: diagonal_point_def case_prod_beta algebra_simps)
  then have "snd p - snd q = 0"
    by (rule irrational_mult_rational_eq_imp_zero[OF _ \<open>a \<notin> Rats\<close>])
      (use p q \<open>S \<subseteq> Rats\<close> in \<open>auto intro!: Rats_diff\<close>)
  with eq show "p = q" by (cases p; cases q) (simp add: diagonal_point_def)
qed

lemma natural_diagonal_second_distinct:
  fixes a :: complex
  assumes "a \<notin> Rats"
  shows "inj_on (\<lambda>p. snd (diagonal_point a p))
    (natural_grid N \<times> natural_grid N)"
  by (rule diagonal_second_inj_on_rational_grid)
    (use assms in \<open>auto simp: natural_grid_def\<close>)

lemma diagonal_grid_second_distinct:
  fixes a :: complex
  assumes "S \<subseteq> Rats" and "a \<notin> Rats"
  shows "inj_on snd (diagonal_grid a S)"
proof (rule inj_onI)
  fix p q
  assume p: "p \<in> diagonal_grid a S" and q: "q \<in> diagonal_grid a S"
    and "snd p = snd q"
  obtain u where u: "u \<in> S \<times> S" "p = diagonal_point a u"
    using p by (auto simp: diagonal_grid_def)
  obtain v where v: "v \<in> S \<times> S" "q = diagonal_point a v"
    using q by (auto simp: diagonal_grid_def)
  have "u = v"
    using diagonal_second_inj_on_rational_grid[OF assms]
      u v \<open>snd p = snd q\<close> by (auto simp: inj_on_def)
  then show "p = q" using u v by simp
qed

lemma natural_diagonal_grid_second_distinct:
  fixes a :: complex
  assumes "a \<notin> Rats"
  shows "inj_on snd (diagonal_grid a (natural_grid N))"
  by (rule diagonal_grid_second_distinct)
    (use assms in \<open>auto simp: natural_grid_def\<close>)

end
