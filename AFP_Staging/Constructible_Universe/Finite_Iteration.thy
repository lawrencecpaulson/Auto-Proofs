section \<open>Uniform first-order graphs for finite iteration\<close>

theory Finite_Iteration
  imports Formula_Arguments
begin

abbreviation fm_imp where "fm_imp p q \<equiv> fm_or (Neg p) q"
abbreviation row_fm where
  "row_fm r i x \<equiv> call_formula pair_member_fm [0,0,0,r,x,i] 0"

definition zero_fm where "zero_fm i = rename_formula (fm_all 1 (Neg (Member 1 0))) (\<lambda>_. i)"
definition next_fm where
  "next_fm i j = call_formula (fm_all 2 (fm_iff (Member 2 1) (fm_or (Member 2 0) (Equal 2 0)))) [i,j] 0"
definition pair_fm where
  "pair_fm i j z = call_formula (construction_graph (ordered_pair_term 0 1) 4) [i,j,i,i,z] 0"

definition reads where
  "reads M R i x \<longleftrightarrow> \<langle>i,x\<rangle> \<in> elts R \<and> (\<forall>y\<in>M. \<langle>i,y\<rangle> \<in> elts R \<longrightarrow> y=x)"

definition reads_fm where
  "reads_fm r i x = call_formula
    (Conj (row_fm 0 1 2) (fm_all 3 (fm_imp (row_fm 0 1 3) (Equal 3 2)))) [r,i,x] 0"

lemma reads_unique: "reads M R i x \<Longrightarrow> reads M R i y \<Longrightarrow> y \<in> M \<Longrightarrow> x = y"
  unfolding reads_def by blast

definition run_rows where
  "run_rows M R n \<longleftrightarrow> (\<forall>z\<in>elts R. \<exists>i\<in>M. \<exists>x\<in>M.
      z = \<langle>i,x\<rangle> \<and> (i \<in> elts n \<or> i=n))"

definition finite_run where
  "finite_run M S R n a b \<longleftrightarrow>
    run_rows M R n \<and> reads M R 0 a \<and> reads M R n b \<and>
    (\<forall>i\<in>elts n. \<exists>x\<in>M. \<exists>y\<in>M. reads M R i x \<and> reads M R (succ i) y \<and> S i x y)"

text \<open>Registers 0, 1 and 2 hold the length in steps, the initial value
  and the final value. The witness is the graph on the indices from zero
  through the given length, inclusive. The step receives its index and
  its two values, followed by the caller's parameters.\<close>

definition run_rows_fm where
  "run_rows_fm = fm_ball 8 3 (Membership_Logic.Exists 4 (Membership_Logic.Exists 6
    (Conj (pair_fm 4 6 8) (fm_or (Member 4 0) (Equal 4 0)))))"

definition run_steps_fm where
  "run_steps_fm p = fm_ball 4 0 (Membership_Logic.Exists 5 (Conj (next_fm 4 5)
    (Membership_Logic.Exists 6 (Membership_Logic.Exists 7
      (Conj (reads_fm 3 4 6) (Conj (reads_fm 3 5 7) (call_formula p [4,6,7] 10)))))))"

definition run_fm where
  "run_fm p = Conj run_rows_fm (Conj (Membership_Logic.Exists 9 (Conj (zero_fm 9) (reads_fm 3 9 1)))
                       (Conj (reads_fm 3 0 2) (run_steps_fm p)))"

definition iteration_fm where
  "iteration_fm p = call_formula (Membership_Logic.Exists 3 (run_fm p)) [0,1,2,0,0,0,0,0,0,0] 3"

definition run_table where
  "run_table f n = ZFC_in_HOL.set ((\<lambda>i. \<langle>ord_of_nat i, f i\<rangle>) ` {..n})"

lemma elts_run_table:
  "elts (run_table f n) = (\<lambda>i. \<langle>ord_of_nat i, f i\<rangle>) ` {..n}"
  by (simp add: run_table_def finite_imp_small)

abbreviation computes_step where
  "computes_step M p params i x v \<equiv> v \<in> M \<and> (\<forall>y\<in>M.
     set_satisfies M (prefix_env [i,x,y] params) p \<longleftrightarrow> y = v)"

context transitive_ZF
begin

lemma satisfies_zero_fm:
  assumes "range e \<subseteq> M"
  shows "set_satisfies M e (zero_fm i) \<longleftrightarrow> e i = 0"
proof -
  have "e i \<in> M" using assms by blast
  from model_extensionality[OF this zero_closed] show ?thesis
    by (simp add: zero_fm_def satisfies_rename_formula comp_def)
qed

lemma succ_closed: "a \<in> M \<Longrightarrow> succ a \<in> M"
  by (simp add: succ_def vinsert_closed)

lemma satisfies_next_fm:
  assumes "range e \<subseteq> M"
  shows "set_satisfies M e (next_fm i j) \<longleftrightarrow> e j = succ (e i)"
proof -
  have "e j \<in> M" "succ (e i) \<in> M" using assms by (auto intro: succ_closed)
  from model_extensionality[OF this] show ?thesis
    by (simp add: next_fm_def satisfies_call_formula) blast
qed

lemma satisfies_pair_fm:
  assumes "range e \<subseteq> M"
  shows "set_satisfies M e (pair_fm i j z) \<longleftrightarrow> e z = \<langle>e i,e j\<rangle>"
proof -
  let ?g = "prefix_env (map e [i,j,i,i,z]) e"
  have env: "range ?g \<subseteq> M" by (rule range_call_args[OF assms])
  have "registers (ordered_pair_term 0 1) \<subseteq> {..<4}" by (simp add: ordered_pair_term_def)
  from construction_absolute(2)[OF env this] show ?thesis by (simp add: pair_fm_def satisfies_call_formula)
qed

lemma satisfies_reads_fm:
  assumes "range e \<subseteq> M"
  shows "set_satisfies M e (reads_fm r i x) \<longleftrightarrow> reads M (e r) (e i) (e x)"
proof -
  let ?g = "prefix_env (map e [r,i,x]) e"
  have env: "range ?g \<subseteq> M" by (rule range_call_args[OF assms])
  have point: "set_satisfies M (?g(3:=y)) (row_fm 0 1 3) \<longleftrightarrow> \<langle>e i,y\<rangle> \<in> elts (e r)"
    if "y \<in> M" for y
    by (subst satisfies_pair_member_call) (use env that in \<open>auto simp: image_subset_iff\<close>)
  show ?thesis by (simp add: reads_fm_def satisfies_call_formula[simplified, of M e _ "[r,i,x]" 0]
    satisfies_pair_member_call[OF env, simplified] point[simplified] reads_def cong: ball_cong bex_cong)
qed

lemma model_env_update:
  "range e \<subseteq> M \<Longrightarrow> x \<in> M \<Longrightarrow> range (e(i:=x)) \<subseteq> M"
  by (auto simp: image_subset_iff)

lemma satisfies_run_rows:
  assumes "range e \<subseteq> M"
  shows "set_satisfies M e run_rows_fm \<longleftrightarrow> run_rows M (e 3) (e 0)"
proof -
  have domain: "elts (e 3) \<subseteq> M" using assms transitive by blast
  have pair: "set_satisfies M (e(8:=z,4:=i,6:=x)) (pair_fm 4 6 8) \<longleftrightarrow> z = \<langle>i,x\<rangle>"
    if "z \<in> M" "i \<in> M" "x \<in> M" for z i x
      by (subst satisfies_pair_fm) (use assms that in \<open>auto simp: image_subset_iff\<close>)
  show ?thesis unfolding run_rows_fm_def run_rows_def
    by (simp add: pair cong: ball_cong bex_cong) (use domain pair in blast)
qed

lemma satisfies_run_steps:
  fixes p :: membership_formula
  assumes "range e \<subseteq> M"
  defines "S \<equiv> \<lambda>i x y. set_satisfies M (prefix_env [i,x,y] (\<lambda>h. e (10+h))) p"
  shows "set_satisfies M e (run_steps_fm p) \<longleftrightarrow>
     (\<forall>i\<in>elts (e 0). \<exists>x\<in>M. \<exists>y\<in>M.
      reads M (e 3) i x \<and> reads M (e 3) (succ i) y \<and> S i x y)"
proof -
  have domain: "elts (e 0) \<subseteq> M" using assms transitive by blast
  have successor: "set_satisfies M (e(4:=i,5:=j)) (next_fm 4 5) \<longleftrightarrow> j=succ i"
    if "i \<in> M" "j \<in> M" for i j
    by (subst satisfies_next_fm) (use assms that in \<open>auto simp: image_subset_iff\<close>)
  have rows: "set_satisfies M (e(4:=i,5:=j,6:=x,7:=y)) (reads_fm 3 u v) \<longleftrightarrow>
        reads M (e 3) ((e(4:=i,5:=j,6:=x,7:=y)) u) ((e(4:=i,5:=j,6:=x,7:=y)) v)"
    if "i \<in> M" "j \<in> M" "x \<in> M" "y \<in> M" for i j x y u v
    by (subst satisfies_reads_fm) (use assms that in \<open>auto simp: image_subset_iff\<close>)
  have call: "set_satisfies M (e(4:=i,5:=j,6:=x,7:=y)) (call_formula p [4,6,7] 10) = S i x y" for i j x y
    by (simp add: satisfies_call_formula S_def)
  show ?thesis unfolding run_steps_fm_def
    by (simp add: successor rows call cong: ball_cong bex_cong) (use domain successor rows succ_closed in blast)
qed

lemma satisfies_run_fm:
  assumes "range e \<subseteq> M"
  shows "set_satisfies M e (run_fm p) \<longleftrightarrow>
    finite_run M (\<lambda>i x y. set_satisfies M (prefix_env [i,x,y] (\<lambda>h. e (10+h))) p)
      (e 3) (e 0) (e 1) (e 2)"
proof -
  have zero: "set_satisfies M (e(9:=a)) (zero_fm 9) \<longleftrightarrow> a=0" if "a \<in> M" for a
    by (subst satisfies_zero_fm) (use assms that in \<open>auto simp: image_subset_iff\<close>)
  have base: "set_satisfies M (e(9:=0)) (reads_fm 3 9 1) \<longleftrightarrow> reads M (e 3) 0 (e 1)"
    by (subst satisfies_reads_fm) (use assms zero_closed in \<open>auto simp: image_subset_iff\<close>)
  show ?thesis unfolding run_fm_def finite_run_def
    by (simp add: satisfies_run_rows[OF assms] satisfies_run_steps[OF assms] satisfies_reads_fm[OF assms]
                  zero base[simplified] zero_closed cong: bex_cong)
qed

lemma satisfies_iteration_fm:
  assumes "range e \<subseteq> M"
  shows "set_satisfies M e (iteration_fm p) \<longleftrightarrow>
     (\<exists>R\<in>M. finite_run M (\<lambda>i x y. set_satisfies M (prefix_env [i,x,y] (\<lambda>h. e (3+h))) p)
                         R (e 0) (e 1) (e 2))"
proof -
  let ?g = "prefix_env (map e [0,1,2,0,0,0,0,0,0,0]) (\<lambda>h. e (3+h))"
  have env: "range ?g \<subseteq> M" by (rule range_prefix_env) (use assms in auto)
  have tail: "(?g(3:=R)) (10+h) = e (3+h)" for h R by (simp add: numeral_eq_Suc)
  show ?thesis unfolding iteration_fm_def satisfies_call_formula Membership_Logic.satisfies.simps(5)
    by (intro bex_cong refl) (simp only: satisfies_run_fm[OF model_env_update[OF env]] tail, simp)
qed

subsection \<open>Existence and uniqueness of the finite run\<close>

lemma run_table_closed:
  assumes "\<And>i. i \<le> n \<Longrightarrow> f i \<in> M"
  shows "run_table f n \<in> M"
  unfolding run_table_def by (intro finite_set_closed) (auto intro: pair_closed assms)

lemma reads_run_table:
  assumes "i \<le> n"
  shows "reads M (run_table f n) (ord_of_nat i) (f i)"
  using assms by (auto simp: reads_def elts_run_table image_iff)

lemma finite_run_table:
  assumes within: "\<And>i. i \<le> n \<Longrightarrow> f i \<in> M"
    and step: "\<And>i. i < n \<Longrightarrow> S (ord_of_nat i) (f i) (f (Suc i))"
  shows "finite_run M S (run_table f n) (ord_of_nat n) (f 0) (f n)"
proof -
  have rows: "run_rows M (run_table f n) (ord_of_nat n)"
    unfolding run_rows_def elts_run_table
  proof (intro ballI)
    fix z assume "z \<in> (\<lambda>i. \<langle>ord_of_nat i, f i\<rangle>) ` {..n}"
    then obtain i where "i \<le> n" "z = \<langle>ord_of_nat i, f i\<rangle>" by auto
    then show "\<exists>i\<in>M. \<exists>x\<in>M. z = \<langle>i,x\<rangle> \<and> (i \<in> elts (ord_of_nat n) \<or> i = ord_of_nat n)"
      by (intro bexI[of _ "ord_of_nat i"] bexI[of _ "f i"]) (auto simp: le_less within)
  qed
  have base: "reads M (run_table f n) 0 (f 0)" using reads_run_table[of 0 n f] by simp
  have steps: "\<exists>x\<in>M. \<exists>y\<in>M. reads M (run_table f n) i x \<and>
        reads M (run_table f n) (succ i) y \<and> S i x y" if "i \<in> elts (ord_of_nat n)" for i
  proof -
    from that obtain k where "k < n" "i = ord_of_nat k" unfolding mem_ord_of_nat_iff by blast
    then show ?thesis
      using reads_run_table[of k n f] reads_run_table[of "Suc k" n f] step[of k] within[of k] within[of "Suc k"]
      by (intro bexI[of _ "f k"] bexI[of _ "f (Suc k)"]) auto
  qed
  from rows base reads_run_table[of n n f] steps show ?thesis unfolding finite_run_def by blast
qed

lemma finite_run_agrees:
  assumes run: "finite_run M S R (ord_of_nat n) (f 0) b" and "b \<in> M"
    and step: "\<And>i y. \<lbrakk>i < n; y \<in> M; S (ord_of_nat i) (f i) y\<rbrakk> \<Longrightarrow> y = f (Suc i)"
  shows "b = f n" "R = run_table f n"
proof -
  have read: "reads M R (ord_of_nat k) (f k)" if "k \<le> n" for k
    using that
  proof (induction k)
    case 0 with run show ?case by (simp add: finite_run_def)
  next
    case (Suc k)
    then have "k < n" "reads M R (ord_of_nat k) (f k)" by auto
    with run obtain x y where "x \<in> M" "y \<in> M" "reads M R (ord_of_nat k) x"
      "reads M R (succ (ord_of_nat k)) y" "S (ord_of_nat k) x y"
      unfolding finite_run_def by (metis mem_ord_of_nat_iff)
    then have "x = f k" using \<open>reads M R (ord_of_nat k) (f k)\<close> reads_unique by blast
    with step[OF \<open>k < n\<close> \<open>y \<in> M\<close>] \<open>S (ord_of_nat k) x y\<close> have "y = f (Suc k)" by simp
    with \<open>reads M R (succ (ord_of_nat k)) y\<close> show ?case by simp
  qed
  from read[OF order_refl] run \<open>b \<in> M\<close> show "b = f n"
    unfolding finite_run_def by (metis reads_unique)
  show "R = run_table f n"
  proof (rule ZFC_in_HOL.ext, rule set_eqI, rule iffI)
    fix z assume "z \<in> elts R"
    with run obtain i x where "z = \<langle>i,x\<rangle>" "x \<in> M" "i \<in> elts (ord_of_nat n) \<or> i = ord_of_nat n"
      unfolding finite_run_def run_rows_def by blast
    from this(3) obtain k where "k \<le> n" "i = ord_of_nat k" unfolding mem_ord_of_nat_iff
      by (metis less_imp_le order_refl)
    with read[OF \<open>k \<le> n\<close>] \<open>z \<in> elts R\<close> \<open>z = \<langle>i,x\<rangle>\<close> \<open>x \<in> M\<close>
    have "x = f k" unfolding reads_def by blast
    with \<open>z = \<langle>i,x\<rangle>\<close> \<open>i = ord_of_nat k\<close> \<open>k \<le> n\<close> show "z \<in> elts (run_table f n)"
      unfolding elts_run_table by auto
  next
    fix z assume "z \<in> elts (run_table f n)"
    then obtain k where "k \<le> n" "z = \<langle>ord_of_nat k, f k\<rangle>" unfolding elts_run_table by auto
    with read[OF \<open>k \<le> n\<close>] show "z \<in> elts R" unfolding reads_def by simp
  qed
qed

text \<open>The hypothesis concerns only the values reached before the requested
  index. In particular the step can have parameters and a restricted domain.\<close>

theorem iteration_absolute:
  assumes env: "range e \<subseteq> M" and start: "f 0 \<in> M"
    and step: "\<And>i. \<lbrakk>i < n; f i \<in> M\<rbrakk> \<Longrightarrow>
      computes_step M p (\<lambda>h. e (3+h)) (ord_of_nat i) (f i) (f (Suc i))"
    and args: "e 0 = ord_of_nat n" "e 1 = f 0"
  shows "f n \<in> M" "set_satisfies M e (iteration_fm p) \<longleftrightarrow> e 2 = f n"
proof -
  let ?S = "\<lambda>i x y. set_satisfies M (prefix_env [i,x,y] (\<lambda>h. e (3+h))) p"
  have within: "f i \<in> M" if "i \<le> n" for i
    using that
  proof (induction i)
    case (Suc i)
    then have "i < n" "f i \<in> M" by auto
    from step[OF this] show ?case by blast
  qed (simp add: start)
  then show "f n \<in> M" by simp
  have det: "?S (ord_of_nat i) (f i) y \<longleftrightarrow> y = f (Suc i)"
    if "i<n" "y \<in> M" for i y
    using step[OF that(1) within[OF less_imp_le[OF that(1)]]] that(2) by blast
  show "set_satisfies M e (iteration_fm p) \<longleftrightarrow> e 2 = f n"
    unfolding satisfies_iteration_fm[OF env] args
  proof
    assume "\<exists>R\<in>M. finite_run M ?S R (ord_of_nat n) (f 0) (e 2)"
    then obtain R where "finite_run M ?S R (ord_of_nat n) (f 0) (e 2)" by blast
    then show "e 2 = f n" by (rule finite_run_agrees(1)) (use env det in auto)
  next
    assume "e 2 = f n"
    moreover have "finite_run M ?S (run_table f n) (ord_of_nat n) (f 0) (f n)"
    proof (rule finite_run_table[OF within])
      fix i assume "i < n"
      then have "f (Suc i) \<in> M" by (intro within) simp
      from det[OF \<open>i < n\<close> this] show "?S (ord_of_nat i) (f i) (f (Suc i))" by simp
    qed
    moreover have "run_table f n \<in> M" by (rule run_table_closed) (rule within)
    ultimately show "\<exists>R\<in>M. finite_run M ?S R (ord_of_nat n) (f 0) (e 2)"
      by (intro bexI[of _ "run_table f n"]) simp_all
  qed
qed

corollary computes_iteration:
  assumes env: "range e \<subseteq> M" and start: "e 1 = f 0"
    and step: "\<And>i. \<lbrakk>i < n; f i \<in> M\<rbrakk> \<Longrightarrow>
      computes_step M p (\<lambda>h. e (3+h)) (ord_of_nat i) (f i) (f (Suc i))"
  shows "computes_in M (iteration_fm p) e 0 2 (ord_of_nat n) (f n)"
proof -
  have start_in: "f 0 \<in> M" using env start[symmetric] by auto
  have point: "f n \<in> M \<and> (set_satisfies M (e(0:=ord_of_nat n,2:=z)) (iteration_fm p) \<longleftrightarrow> z=f n)"
    if "z \<in> M" for z
  proof -
    let ?g = "e(0:=ord_of_nat n,2:=z)"
    have g: "range ?g \<subseteq> M" using env that by (auto simp: image_subset_iff)
    have tail: "?g (3+h) = e (3+h)" for h by simp
    from iteration_absolute[where e="?g" and f=f and n=n and p=p, OF g start_in]
    show ?thesis using step start by (simp add: tail)
  qed
  show ?thesis using point point[OF zero_closed] by (auto simp: computes_in_def)
qed

end

end
