theory Linear_Arith_Combined_Regression
  imports Complex_Main
begin

text \<open>A contradiction can close a branch before further disequality splits.\<close>
lemma one_disequality:
  fixes x :: real
  assumes "x \<noteq> 0" "0 \<le> x" "x \<le> 0"
  shows False
  using assms by linarith

declare [[linarith_neq_limit = 1]]

text \<open>Only the first disequality premise is relevant to the inequalities.\<close>
lemma capped_real:
  fixes x y :: real
  assumes "x \<noteq> 0" "y \<noteq> 0" "0 \<le> x" "x \<le> 0"
  shows False
  using assms by linarith

text \<open>Duplicate premises need not both be split.\<close>
lemma capped_duplicate:
  fixes x :: real
  assumes "x \<noteq> 0" "x \<noteq> 0" "0 \<le> x" "x \<le> 0"
  shows False
  using assms by linarith

text \<open>Preprocessing may leave irrelevant premises in the branch.\<close>
lemma capped_irrelevant:
  fixes x y :: real and P :: bool
  assumes P "x \<noteq> 0" "y \<noteq> 0" "0 \<le> x" "x \<le> 0"
  shows False
  using assms by linarith

text \<open>The relevant negated conclusion is split before an unrelated premise.\<close>
lemma capped_conclusion:
  fixes x y :: real
  assumes "y \<noteq> 0" "0 \<le> x" "x \<le> 0"
  shows "x = 0"
  using assms by linarith

text \<open>Natural-number disequalities use a different elimination rule.\<close>
lemma capped_nat:
  fixes n m :: nat
  assumes "n \<noteq> 0" "m \<noteq> 0" "n \<le> 0"
  shows False
  using assms by linarith

declare [[linarith_neq_limit = 0]]

text \<open>With no split budget, ordinary inequalities remain available.\<close>
lemma zero_cap:
  fixes x y :: real
  assumes "x \<le> 0" "1 \<le> x" "y \<noteq> 0"
  shows False
  using assms by linarith

declare [[linarith_neq_limit = 9]]

text \<open>More than nine disequalities are harmless when branches close early.\<close>
lemma twelve_nat_cases:
  fixes s :: nat
  assumes "s < 4 \<or> 4 < s \<and> s < 13"
  shows "s = 0 \<or> s = 1 \<or> s = 2 \<or> s = 3 \<or> s = 5 \<or> s = 6 \<or>
         s = 7 \<or> s = 8 \<or> s = 9 \<or> s = 10 \<or> s = 11 \<or> s = 12"
  using assms by arith

text \<open>The final simplifier pass closes a contradiction involving rational constants.\<close>
lemma rational_reconstruction: "(1 / 4 :: real) / (3 / 4) = 1 / 3"
  by linarith

end
