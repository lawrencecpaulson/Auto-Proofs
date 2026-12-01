theory Completeness_Regression
  imports Main
begin

lemma pattern_occurs_example: "\<exists>p f. p = (\<not> f p)"
  apply (intro exI)
  apply (rule refl)
  done

lemma rigid_occurs_example: "\<exists>v. \<forall>y. v y = y (v (\<lambda>z::'b. d::'b))"
  apply (rule exI, rule allI)
  apply (rule refl)
  done

lemma flexflex_example:
  "\<exists>F G. (\<forall>j::bool. F (\<lambda>z. z j) = (G::bool)) \<and> F (\<lambda>z. True) = True \<and> F (\<lambda>z. False) = False"
  apply (rule exI, rule exI, rule conjI, rule allI)
  apply (rule refl, rule conjI, rule refl, rule refl)
  done

end
