theory Hermite_Resolution_Full_Regression
  imports Main
begin

text \<open>The operators below stand for Hermite operations. The abbreviations expand to the captured terms.\<close>

context
  fixes
    minus_like :: "int \<Rightarrow> int \<Rightarrow> int"
    and divide_like :: "int \<Rightarrow> int \<Rightarrow> int"
    and of_nat_like :: "nat \<Rightarrow> nat"
    and B :: "nat \<Rightarrow> bool \<Rightarrow> int"
    and mult_row_like :: "(nat \<Rightarrow> bool \<Rightarrow> int) \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> int"
    and row_add_like :: "(nat \<Rightarrow> bool \<Rightarrow> int) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> int"
    and least_like :: "(bool \<Rightarrow> bool) \<Rightarrow> bool"
    and index :: "nat"
    and res :: "int \<Rightarrow> int \<Rightarrow> int"
    and ass :: "int \<Rightarrow> int"
    and k :: "nat"
    and suc_like :: "nat \<Rightarrow> nat"
    and A :: "nat \<Rightarrow> bool \<Rightarrow> int"
    and hermite :: "(nat \<Rightarrow> bool \<Rightarrow> int) \<Rightarrow> nat \<Rightarrow> (int \<Rightarrow> int) \<Rightarrow> (int \<Rightarrow> int \<Rightarrow> int) \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> int"
    and nth_matrix :: "(nat \<Rightarrow> bool \<Rightarrow> int) \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> int"
    and nth_row :: "(bool \<Rightarrow> int) \<Rightarrow> bool \<Rightarrow> int"
begin

abbreviation pivot_column :: bool where
  "pivot_column \<equiv> least_like (\<lambda>n. nth_row (nth_matrix B (of_nat_like k)) n \<noteq> 0)"

abbreviation selected_column :: bool where
  "selected_column \<equiv> least_like (\<lambda>n. nth_row (nth_matrix A index) n \<noteq> 0)"

abbreviation scaled_matrix :: "nat \<Rightarrow> bool \<Rightarrow> int" where
  "scaled_matrix \<equiv> mult_row_like B (of_nat_like k) (divide_like (ass (nth_row (nth_matrix B
      (of_nat_like k)) (pivot_column))) (nth_row (nth_matrix B (of_nat_like k)) (pivot_column)))"

abbreviation hermite_lhs :: int where
  "hermite_lhs \<equiv> nth_row (nth_matrix (hermite A (suc_like k) ass res) index) (selected_column)"

abbreviation hermite_rhs :: int where
  "hermite_rhs \<equiv> nth_row (nth_matrix (row_add_like (scaled_matrix) index (of_nat_like k)
      (divide_like (minus_like (res (nth_row (nth_matrix (scaled_matrix) (of_nat_like k)) (pivot_column))
      (nth_row (nth_matrix (scaled_matrix) index) (pivot_column))) (nth_row (nth_matrix (scaled_matrix)
      index) (pivot_column))) (nth_row (nth_matrix (scaled_matrix) (of_nat_like k)) (pivot_column))))
      index) (selected_column)"

lemma hermite_calculation:
  assumes eq: "hermite_lhs = hermite_rhs"
    and nonzero: "hermite_rhs \<noteq> 0"
  shows "hermite_lhs \<noteq> 0"
proof -
  have "hermite_lhs = hermite_rhs" using eq .
  also have "hermite_rhs \<noteq> 0" using nonzero .
  finally show ?thesis .
qed

end

end
