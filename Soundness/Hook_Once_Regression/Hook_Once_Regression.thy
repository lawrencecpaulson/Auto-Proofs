theory Hook_Once_Regression
  imports Main
begin

ML_val \<open>
  val rejected =
    ((Thm.install_derive_hook (fn _ => NONE); false)
      handle Fail "Thm.install_derive_hook: already installed" => true);
  val _ = \<^assert> rejected;
\<close>

(*This proof uses the general unifier, so it also checks that the attempted
  second installation did not replace the existing derivation callback.*)
lemma "\<exists>p f. p = (\<not> f p)"
  apply (intro exI)
  apply (rule refl)
  done

end
