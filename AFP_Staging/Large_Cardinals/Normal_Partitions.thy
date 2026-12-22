section \<open>Simultaneous homogeneity for finite tuples\<close>

theory Normal_Partitions
  imports Normal_Measure
begin

definition increasing_tuples :: "V set \<Rightarrow> nat \<Rightarrow> V list set" where
  "increasing_tuples H n =
    {xs. length xs = n \<and> set xs \<subseteq> H \<and> sorted_wrt (\<lambda>a b. a \<in> elts b) xs}"

lemma increasing_tuples_mono:
  "H \<subseteq> K \<Longrightarrow> increasing_tuples H n \<subseteq> increasing_tuples K n"
  by (auto simp: increasing_tuples_def)

definition stable_below :: "V set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (V list \<Rightarrow> V) \<Rightarrow> bool" where
  "stable_below H k n f \<longleftrightarrow> (\<forall>us xs ys. length us = k \<longrightarrow>
    us @ xs \<in> increasing_tuples H (k + Suc n) \<longrightarrow> us @ ys \<in> increasing_tuples H (k + Suc n) \<longrightarrow>
    f (us @ xs) \<in> elts (hd xs) \<longrightarrow> f (us @ xs) = f (us @ ys))"

lemma stable_belowD:
  assumes "stable_below H k n f" "length us = k"
    "us @ xs \<in> increasing_tuples H (k + Suc n)" "us @ ys \<in> increasing_tuples H (k + Suc n)"
    "f (us @ xs) \<in> elts (hd xs)"
  shows "f (us @ xs) = f (us @ ys)"
  using assms unfolding stable_below_def by blast

lemma stable_below_mono: "stable_below H k n f \<Longrightarrow> K \<subseteq> H \<Longrightarrow> stable_below K k n f"
  unfolding stable_below_def using increasing_tuples_mono[of K H "k + Suc n"] by blast

context cardinal_measure
begin

lemma measure_one_unbounded: "H \<in> U \<Longrightarrow> unbounded_in \<kappa> H"
  unfolding unbounded_in_def using measure_intersects tail_in_measure by blast

lemma measure_one_increasing_tuples:
  "H \<in> U \<Longrightarrow> increasing_tuples H n \<noteq> {}"
proof (induction n arbitrary: H)
  case 0
  have "[] \<in> increasing_tuples H 0" by (simp add: increasing_tuples_def)
  then show ?case by blast
next
  case (Suc n)
  from Suc.prems obtain a where "a \<in> H" using proper by (metis all_not_in_conv)
  then have "a \<in> elts \<kappa>" using subsets[OF Suc.prems] by blast
  from Suc.IH[OF measure_Int[OF Suc.prems tail_in_measure[OF this]]]
  obtain xs where "xs \<in> increasing_tuples (H \<inter> ordinal_tail \<kappa> a) n" by blast
  with \<open>a \<in> H\<close> have "a # xs \<in> increasing_tuples H (Suc n)" by (auto simp: increasing_tuples_def)
  then show ?case by blast
qed

lemma countable_thinning:
  fixes P :: "'i::countable \<Rightarrow> V set \<Rightarrow> bool"
  assumes "\<And>m. \<exists>A\<in>U. P m A" and thin: "\<And>m A B. P m A \<Longrightarrow> B \<subseteq> A \<Longrightarrow> P m B"
  shows "\<exists>H\<in>U. \<forall>m. P m H"
proof -
  obtain A where rows: "\<And>m. A m \<in> U \<and> P m (A m)" using assms(1) unfolding Bex_def by metis
  have "eventually (\<lambda>a. a \<in> A (from_nat m)) measure_filter" for m
    using subsets[of "A (from_nat m)"] rows[of "from_nat m"]
    by (simp add: eventually_measure inf_absorb2 flip: Int_def)
  then have "eventually (\<lambda>a. \<forall>m. a \<in> A (from_nat m)) measure_filter" by (rule measure.countable_complete)
  then have "eventually (\<lambda>a. \<forall>m. a \<in> A m) measure_filter" by eventually_elim (metis from_nat_to_nat)
  then have "{a\<in>elts \<kappa>. \<forall>m. a \<in> A m} \<in> U" (is "?H \<in> U") unfolding eventually_measure .
  moreover have "P m ?H" for m by (rule thin[of m "A m"]) (use rows in auto)
  ultimately show ?thesis by blast
qed

end

context normal_measure
begin

text \<open>Fix the first point of a tuple and thin the possible tails by
  induction. Diagonal intersection makes the thinning for each first
  point available at every later point of the final set.\<close>

lemma diagonal_tail_tuples:
  "a # xs \<in> increasing_tuples (diagonal_set A) (Suc n) \<Longrightarrow> xs \<in> increasing_tuples (A a) n"
  by (auto simp: increasing_tuples_def)

theorem homogeneous_tuples_into:
  assumes "C \<prec> elts \<kappa>" "range c \<subseteq> C"
  shows "\<exists>H\<in>U. \<exists>b\<in>C. \<forall>xs\<in>increasing_tuples H n. c xs = b"
  using \<open>range c \<subseteq> C\<close>
proof (induction n arbitrary: c)
  case 0
  then show ?case by (intro bexI[where x="elts \<kappa>"] bexI[where x="c []"])
    (auto simp: carrier increasing_tuples_def)
next
  case (Suc n)
  have "\<exists>H\<in>U. \<exists>b\<in>C. \<forall>xs\<in>increasing_tuples H n. c (a # xs) = b" for a
    by (rule Suc.IH) (use Suc.prems in blast)
  then obtain A d where rows: "\<And>a. A a \<in> U \<and> d a \<in> C \<and>
      (\<forall>xs\<in>increasing_tuples (A a) n. c (a # xs) = d a)"
    unfolding Bex_def by metis
  let ?H = "diagonal_set A"
  have "?H \<in> U" by (rule diagonal_intersection) (use rows in blast)
  obtain b where "b \<in> C" and large: "{a\<in>?H. d a = b} \<in> U" (is "?S \<in> U")
    by (rule large_fibre[OF \<open>?H \<in> U\<close> \<open>C \<prec> elts \<kappa>\<close>]) (use rows in blast)
  have sub: "increasing_tuples ?S (Suc n) \<subseteq> increasing_tuples ?H (Suc n)"
    by (intro increasing_tuples_mono) auto
  have "c xs = b" if "xs \<in> increasing_tuples ?S (Suc n)" for xs
  proof -
    from that obtain a ys where xs: "xs = a # ys" and "d a = b"
      by (cases xs) (auto simp: increasing_tuples_def)
    moreover have "ys \<in> increasing_tuples (A a) n" using that sub xs
      by (intro diagonal_tail_tuples[where A=A and a=a]) blast
    ultimately show ?thesis using rows[of a] by simp
  qed
  with large \<open>b \<in> C\<close> show ?case by blast
qed

corollary homogeneous_finite_tuples:
  fixes c :: "V list \<Rightarrow> bool"
  shows "\<exists>H\<in>U. \<exists>b. \<forall>xs\<in>increasing_tuples H n. c xs = b"
  using homogeneous_tuples_into[where C="UNIV :: bool set" and c=c and n=n] infinite_cardinal
  by (simp add: InfCard_iff finite_lesspoll_infinite)

theorem simultaneous_homogeneous_tuples:
  fixes c :: "'i::countable \<Rightarrow> V list \<Rightarrow> bool"
  shows "\<exists>H\<in>U. \<forall>m. \<exists>b. \<forall>xs\<in>increasing_tuples H (arity m). c m xs = b"
proof (rule countable_thinning)
  fix m show "\<exists>H\<in>U. \<exists>b. \<forall>xs\<in>increasing_tuples H (arity m). c m xs = b"
    by (rule homogeneous_finite_tuples)
qed (meson increasing_tuples_mono subsetD)

subsection \<open>Regressive values on finite tuples\<close>

text \<open>A regressive value is constant across the possible later points.
  The first argument keeps exactly the values below it, which gives a
  colouring with fewer than @{term \<kappa>} colours. Normality selects one
  of these values when the regressive case has measure one.\<close>

lemma stable_below_first:
  "\<exists>H\<in>U. stable_below H 0 n f"
proof -
  let ?c = "\<lambda>a xs. if f (a # xs) \<in> elts a then f (a # xs) else a"
  have row: "\<exists>S\<in>U. \<exists>b\<in>elts (succ a). \<forall>xs\<in>increasing_tuples S n. ?c a xs = b"
    if "a \<in> elts \<kappa>" for a
  proof (rule homogeneous_tuples_into)
    have "succ a \<in> elts \<kappa>" using infinite_cardinal that by (simp add: InfCard_is_Limit succ_in_Limit_iff)
    then show "elts (succ a) \<prec> elts \<kappa>" by (rule mem_Card_imp_lesspoll[OF _ cardinal])
  qed auto
  obtain A d where rows: "\<And>a. a \<in> elts \<kappa> \<Longrightarrow>
      A a \<in> U \<and> (\<forall>xs\<in>increasing_tuples (A a) n. ?c a xs = d a)"
    using row unfolding Bex_def by metis
  let ?S = "diagonal_set A"
  have "?S \<in> U" by (rule diagonal_intersection) (use rows in blast)
  have first: "hd xs \<in> T \<and> (if f xs \<in> elts (hd xs) then f xs else hd xs) = d (hd xs)"
    if "T \<subseteq> ?S" "xs \<in> increasing_tuples T (Suc n)" for T xs
  proof -
    from that obtain a ys where xs: "xs = a # ys" and "a \<in> T"
      by (cases xs) (auto simp: increasing_tuples_def)
    with that have "a \<in> elts \<kappa>" by blast
    have "a # ys \<in> increasing_tuples ?S (Suc n)"
      using increasing_tuples_mono[OF that(1)] that(2) xs by blast
    from diagonal_tail_tuples[OF this] rows[OF \<open>a \<in> elts \<kappa>\<close>] xs \<open>a \<in> T\<close>
    show ?thesis by (fastforce split: if_splits)
  qed
  let ?R = "{a\<in>?S. d a \<in> elts a}"
  show ?thesis
  proof (cases "?R \<in> U")
    case True
    then obtain b where "{a\<in>?R. d a = b} \<in> U" (is "?H \<in> U") using normal[where S="?R" and f=d] by blast
    moreover have "f xs = b" if "xs \<in> increasing_tuples ?H (Suc n)" for xs
      using first[of "?H" xs] that by (fastforce split: if_splits)
    ultimately show ?thesis unfolding stable_below_def by (intro bexI[where x="?H"]) auto
  next
    case False
    have "?R \<subseteq> elts \<kappa>" using subsets[OF \<open>?S \<in> U\<close>] by blast
    with False have "elts \<kappa> - ?R \<in> U" by (rule decides[rotated])
    then have "?S \<inter> (elts \<kappa> - ?R) \<in> U" (is "?H \<in> U") by (rule measure_Int[OF \<open>?S \<in> U\<close>])
    moreover have "f xs \<notin> elts (hd xs)" if "xs \<in> increasing_tuples ?H (Suc n)" for xs
      using first[of "?H" xs] that by (fastforce split: if_splits)
    ultimately show ?thesis unfolding stable_below_def by (intro bexI[where x="?H"]) auto
  qed
qed

theorem stable_below_finite_prefix:
  "\<exists>H\<in>U. stable_below H k n f"
proof (induction k arbitrary: f)
  case 0 show ?case by (rule stable_below_first)
next
  case (Suc k)
  have "\<exists>S\<in>U. stable_below S k n (\<lambda>xs. f (a # xs))" for a by (rule Suc.IH)
  then obtain A where rows: "\<And>a. A a \<in> U \<and> stable_below (A a) k n (\<lambda>xs. f (a # xs))"
    unfolding Bex_def by metis
  let ?H = "diagonal_set A"
  have "?H \<in> U" by (rule diagonal_intersection) (use rows in blast)
  have "f (us @ xs) = f (us @ ys)" if "length us = Suc k"
    "us @ xs \<in> increasing_tuples ?H (Suc k + Suc n)" "us @ ys \<in> increasing_tuples ?H (Suc k + Suc n)"
    "f (us @ xs) \<in> elts (hd xs)" for us xs ys
  proof -
    from that obtain a vs where us: "us = a # vs" "length vs = k" by (cases us) auto
    with that have tails: "vs @ xs \<in> increasing_tuples (A a) (k + Suc n)"
      "vs @ ys \<in> increasing_tuples (A a) (k + Suc n)"
      by (intro diagonal_tail_tuples[where A=A and a=a], simp)+
    from stable_belowD[OF conjunct2[OF rows[of a]] us(2) tails] that(4)
    show ?thesis by (simp add: us)
  qed
  with \<open>?H \<in> U\<close> show ?case unfolding stable_below_def by blast
qed

end

end
