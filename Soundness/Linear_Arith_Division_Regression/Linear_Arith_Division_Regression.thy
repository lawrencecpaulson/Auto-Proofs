theory Linear_Arith_Division_Regression imports Complex_Main begin

text \<open>A linear identity that failed after reconstruction replaced numerical
division by multiplication with an inverse.\<close>

lemma linarith_division_halves:
  fixes e :: real
  assumes "0 < e"
  shows "e / 2 + e / 2 = e"
  using assms by linarith

end
