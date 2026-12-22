section \<open>Absolute operations on tuples of variable arity\<close>

theory Absolute_Tuples
  imports Finite_Iteration
begin

abbreviation tuple_power where "tuple_power A n \<equiv> tabulate A n (\<lambda>_. True)"

lemma elts_tuple_power: "elts (tuple_power A n) = tuple_code ` tuples (elts A) n"
  by (simp add: tabulate_def small_tuples)

lemma tuple_power_zero [simp]: "tuple_power A 0 = ZFC_in_HOL.set {0}"
  by (simp add: tabulate_def)

lemma tuple_power_Suc: "tuple_power A (Suc n) = vtimes A (tuple_power A n)"
  by (rule ZFC_in_HOL.ext) (auto simp: elts_tuple_power tuples_Suc elts_VSigma image_iff)

definition product_term :: "nat set_construction" where
  "product_term = Bind 6 (Image_of 4 3 (Image_of 5 1 (ordered_pair_term 4 5))) (Union_of 6)"

lemma construct_product: "construct product_term e = vtimes (e 3) (e 1)"
  by (rule ZFC_in_HOL.ext) (auto simp: product_term_def VSigma_def)

definition product_step_fm where
  "product_step_fm = call_formula (construction_graph product_term 8) [0,1,2,3,0,0,0,0,2] 0"

definition unit_fm where
  "unit_fm i = call_formula (construction_graph (Bind 1 (Difference 0 0) (Doubleton 1 1)) 2) [i,i,i] 0"

definition power_fm where
  "power_fm = Membership_Logic.Exists 3
     (Conj (unit_fm 3) (call_formula (iteration_fm product_step_fm) [1,3,2,0] 0))"

text \<open>The length graph uses omega as a parameter. A code has length n
  exactly when it belongs to the n-th power of some set of possible entries.\<close>

definition length_fm where
  "length_fm = Conj (Member 1 2) (Membership_Logic.Exists 3 (Membership_Logic.Exists 4
      (Conj (call_formula power_fm [3,1,4] 0) (Member 0 4))))"

definition tail_step_fm where "tail_step_fm = Membership_Logic.Exists 3 (pair_fm 3 2 1)"
definition lookup_fm where
  "lookup_fm = Membership_Logic.Exists 3
    (Conj (call_formula (iteration_fm tail_step_fm) [1,0,3] 0)
          (Membership_Logic.Exists 4 (pair_fm 2 4 3)))"

text \<open>Registers 0 and 1 hold the source tuple and the tuple of indices,
  and register 2 holds a candidate result. The result must have the same
  length as the index tuple. At each position, three lookups compare its
  entry with the selected source entry.\<close>

definition coordinate_fm where
  "coordinate_fm = Membership_Logic.Exists 6 (Conj (call_formula lookup_fm [1,5,6] 0)
         (Membership_Logic.Exists 7 (Conj (call_formula lookup_fm [0,6,7] 0)
                                          (call_formula lookup_fm [2,5,7] 0))))"

definition reindex_fm where
  "reindex_fm = Membership_Logic.Exists 4 (Conj (call_formula length_fm [1,4,3] 0)
     (Conj (call_formula length_fm [2,4,3] 0) (fm_ball 5 4 coordinate_fm)))"

lemma tuple_code_eq [simp]: "tuple_code xs = tuple_code ys \<longleftrightarrow> xs = ys"
  by (rule inj_eq[OF inj_V_of_list]) simp

context transitive_ZF
begin

lemma product_absolute:
  assumes "range e \<subseteq> M"
  shows "vtimes (e 3) (e 1) \<in> M \<and> (set_satisfies M e product_step_fm \<longleftrightarrow> e 2 = vtimes (e 3) (e 1))"
proof -
  let ?g = "prefix_env (map e [0,1,2,3,0,0,0,0,2]) e"
  have env: "range ?g \<subseteq> M" by (rule range_call_args[OF assms])
  have "registers product_term \<subseteq> {..<8}" by (simp add: product_term_def ordered_pair_term_def)
  from construction_absolute[OF env this] show ?thesis
    by (simp add: product_step_fm_def satisfies_call_zero construct_product)
qed

lemma product_closed: "\<lbrakk>A \<in> M; B \<in> M\<rbrakk> \<Longrightarrow> vtimes A B \<in> M"
  using product_absolute[where e="(\<lambda>_. B)(3:=A)"] by (simp add: image_subset_iff)

lemma power_closed: "A \<in> M \<Longrightarrow> tuple_power A n \<in> M"
  using doubleton_closed[OF zero_closed zero_closed]
  by (induction n) (simp_all add: tuple_power_Suc product_closed)

lemma satisfies_unit_fm:
  assumes "range e \<subseteq> M"
  shows "set_satisfies M e (unit_fm i) \<longleftrightarrow> e i = ZFC_in_HOL.set {0}"
proof -
  let ?g = "prefix_env (map e [i,i,i]) e"
  have env: "range ?g \<subseteq> M" by (rule range_call_args[OF assms])
  have "registers (Bind 1 (Difference 0 0) (Doubleton 1 1)) \<subseteq> {..<(2::nat)}" by simp
  from construction_absolute(2)[OF env this] show ?thesis by (simp add: unit_fm_def satisfies_call_zero)
qed

lemma power_iteration:
  assumes env: "range e \<subseteq> M" and args: "e 0 = ord_of_nat n" "e 1 = ZFC_in_HOL.set {0}"
  shows "set_satisfies M e (iteration_fm product_step_fm) \<longleftrightarrow> e 2 = tuple_power (e 3) n"
proof -
  let ?f = "tuple_power (e 3)"
  have A: "e 3 \<in> M" using env by blast
  show ?thesis
  proof (rule iteration_absolute(2)[where f="?f" and n=n, OF env])
    fix i assume "i < n" "?f i \<in> M"
    have step: "set_satisfies M (prefix_env [ord_of_nat i, ?f i, y] (\<lambda>h. e (3+h))) product_step_fm
        \<longleftrightarrow> y = ?f (Suc i)" if "y \<in> M" for y
    proof -
      have "range (prefix_env [ord_of_nat i, ?f i, y] (\<lambda>h. e (3+h))) \<subseteq> M"
        by (rule range_prefix_env) (use env that \<open>?f i \<in> M\<close> in auto)
      from product_absolute[OF this] show ?thesis by (simp add: tuple_power_Suc)
    qed
    with power_closed[OF A] show "?f (Suc i) \<in> M \<and> (\<forall>y\<in>M.
        set_satisfies M (prefix_env [ord_of_nat i, ?f i, y] (\<lambda>h. e (3+h))) product_step_fm
        \<longleftrightarrow> y = ?f (Suc i))" by blast
  qed (use args power_closed[OF A, of 0] in auto)
qed

theorem tuple_power_absolute:
  assumes env: "range e \<subseteq> M" and n: "e 1 = ord_of_nat n"
  shows "set_satisfies M e power_fm \<longleftrightarrow> e 2 = tuple_power (e 0) n"
proof -
  let ?u = "ZFC_in_HOL.set {0}"
  have unit: "set_satisfies M (e(3:=a)) (unit_fm 3) \<longleftrightarrow> a = ?u" if "a \<in> M" for a
    by (subst satisfies_unit_fm) (use env that in \<open>auto simp: image_subset_iff\<close>)
  have U: "?u \<in> M" using doubleton_closed[OF zero_closed zero_closed] by simp
  let ?g = "prefix_env [e 1,?u,e 2,e 0] (e(3:=?u))"
  have "range ?g \<subseteq> M" by (rule range_prefix_env) (use env U in \<open>auto simp: image_subset_iff\<close>)
  note endpoint = power_iteration[where e="?g" and n=n, OF this]
  show ?thesis unfolding power_fm_def
    apply (subst satisfies_unique_exists[where a="?u"])
      apply (rule U)
     apply (rule unit, assumption)
    using endpoint n by (simp add: satisfies_call_zero fun_upd_def)
qed

lemma satisfies_tail_step:
  assumes "range e \<subseteq> M"
  shows "set_satisfies M e tail_step_fm \<longleftrightarrow> (\<exists>x\<in>M. e 1 = \<langle>x,e 2\<rangle>)"
proof -
  have "set_satisfies M (e(3:=x)) (pair_fm 3 2 1) \<longleftrightarrow> e 1 = \<langle>x,e 2\<rangle>" if "x \<in> M" for x
    by (subst satisfies_pair_fm) (use assms that in \<open>auto simp: image_subset_iff\<close>)
  then show ?thesis unfolding tail_step_fm_def Membership_Logic.satisfies.simps(5) by blast
qed

lemma suffix_absolute:
  assumes env: "range e \<subseteq> M" and xs: "list.set xs \<subseteq> M" and k: "k \<le> length xs"
    and args: "e 0 = ord_of_nat k" "e 1 = tuple_code xs"
  shows "set_satisfies M e (iteration_fm tail_step_fm) \<longleftrightarrow> e 2 = tuple_code (drop k xs)"
proof (rule iteration_absolute(2)[where f="\<lambda>i. tuple_code (drop i xs)" and n=k, OF env])
  fix i assume "i < k" "tuple_code (drop i xs) \<in> M"
  with k have i: "i < length xs" by simp
  let ?tail = "tuple_code (drop (Suc i) xs)"
  have closed: "?tail \<in> M" by (rule tuple_code_closed) (meson set_drop_subset subset_trans xs)
  have cons: "tuple_code (drop i xs) = \<langle>xs!i, ?tail\<rangle>"
    by (subst Cons_nth_drop_Suc[OF i, symmetric]) simp
  have "set_satisfies M (prefix_env [ord_of_nat i, tuple_code (drop i xs), y] (\<lambda>h. e (3+h))) tail_step_fm
        \<longleftrightarrow> y = ?tail" if "y \<in> M" for y
  proof -
    have "range (prefix_env [ord_of_nat i,tuple_code (drop i xs),y] (\<lambda>h. e (3+h))) \<subseteq> M"
      by (rule range_prefix_env) (use env that \<open>tuple_code (drop i xs) \<in> M\<close> in auto)
    from satisfies_tail_step[OF this] xs i show ?thesis by (auto simp: cons dest: nth_mem)
  qed
  with closed show "tuple_code (drop (Suc i) xs) \<in> M \<and> (\<forall>y\<in>M.
      set_satisfies M (prefix_env [ord_of_nat i,tuple_code (drop i xs),y] (\<lambda>h. e (3+h))) tail_step_fm
      \<longleftrightarrow> y = tuple_code (drop (Suc i) xs))" by blast
qed (use args tuple_code_closed[OF xs] in auto)

lemma power_call:
  assumes "range e \<subseteq> M" "e j = ord_of_nat n"
  shows "set_satisfies M e (call_formula power_fm [a,j,z] 0) \<longleftrightarrow> e z = tuple_power (e a) n"
proof -
  let ?g = "prefix_env (map e [a,j,z]) e"
  have env: "range ?g \<subseteq> M" by (rule range_call_args[OF assms(1)])
  from tuple_power_absolute[where n=n, OF env] assms(2) show ?thesis by (simp add: satisfies_call_zero)
qed

lemma tuple_power_characterisation:
  "(\<exists>A\<in>M. z \<in> elts (tuple_power A n)) \<longleftrightarrow>
   (\<exists>xs. list.set xs \<subseteq> M \<and> z = tuple_code xs \<and> length xs = n)"
proof
  assume "\<exists>A\<in>M. z \<in> elts (tuple_power A n)"
  then obtain A xs where "A \<in> M" "list.set xs \<subseteq> elts A" "z = tuple_code xs" "length xs = n"
    unfolding elts_tuple_power tuples_def by blast
  with transitive show "\<exists>xs. list.set xs \<subseteq> M \<and> z = tuple_code xs \<and> length xs = n" by blast
next
  assume "\<exists>xs. list.set xs \<subseteq> M \<and> z = tuple_code xs \<and> length xs = n"
  then obtain xs where "list.set xs \<subseteq> M" "z = tuple_code xs" "length xs = n" by blast
  then show "\<exists>A\<in>M. z \<in> elts (tuple_power A n)"
    by (intro bexI[of _ "ZFC_in_HOL.set (list.set xs)"]) (auto simp: elts_tuple_power tuples_def intro: finite_set_closed)
qed

theorem tuple_length_absolute:
  assumes env: "range e \<subseteq> M" and omega: "e 2 = \<omega>"
  shows "set_satisfies M e length_fm \<longleftrightarrow>
         (\<exists>xs. list.set xs \<subseteq> M \<and> e 0 = tuple_code xs \<and> e 1 = ord_of_nat (length xs))"
proof (cases "e 1 \<in> elts \<omega>")
  case False
  then show ?thesis using omega by (auto simp: length_fm_def)
next
  case True
  then obtain n where n: "e 1 = ord_of_nat n" by (auto simp: elts_\<omega>)
  have test: "set_satisfies M (e(3:=A,4:=P)) (call_formula power_fm [3,1,4] 0) \<longleftrightarrow>
        P = tuple_power A n" if "A \<in> M" "P \<in> M" for A P
    by (subst power_call[where n=n]) (use env n that in \<open>auto simp: image_subset_iff\<close>)
  have "set_satisfies M e length_fm \<longleftrightarrow> (\<exists>A\<in>M. e 0 \<in> elts (tuple_power A n))"
    by (simp add: length_fm_def omega True[simplified] test[simplified] power_closed cong: bex_cong)
  with tuple_power_characterisation[of "e 0" n] n show ?thesis by auto
qed

lemma length_call:
  assumes "range e \<subseteq> M" "e w = \<omega>"
  shows "set_satisfies M e (call_formula length_fm [t,n,w] 0) \<longleftrightarrow>
    (\<exists>xs. list.set xs \<subseteq> M \<and> e t = tuple_code xs \<and> e n = ord_of_nat (length xs))"
proof -
  let ?g = "prefix_env (map e [t,n,w]) e"
  have env: "range ?g \<subseteq> M" by (rule range_call_args[OF assms(1)])
  from tuple_length_absolute[OF env] assms(2) show ?thesis by (simp add: satisfies_call_zero)
qed

theorem tuple_lookup_absolute:
  assumes env: "range e \<subseteq> M" and xs: "list.set xs \<subseteq> M" and k: "k < length xs"
    and args: "e 0 = tuple_code xs" "e 1 = ord_of_nat k"
  shows "set_satisfies M e lookup_fm \<longleftrightarrow> e 2 = xs!k"
proof -
  let ?s = "tuple_code (drop k xs)"
  let ?t = "tuple_code (drop (Suc k) xs)"
  have suff: "tuple_code (drop i xs) \<in> M" for i
    by (rule tuple_code_closed) (meson set_drop_subset subset_trans xs)
  have split: "?s = \<langle>xs!k,?t\<rangle>" by (subst Cons_nth_drop_Suc[OF k, symmetric]) simp
  have graph: "set_satisfies M (e(3:=z)) (call_formula (iteration_fm tail_step_fm) [1,0,3] 0)
               \<longleftrightarrow> z = ?s" if "z \<in> M" for z
  proof -
    let ?g = "prefix_env [e 1,e 0,z] (e(3:=z))"
    have "range ?g \<subseteq> M" by (rule range_prefix_env) (use env that in \<open>auto simp: image_subset_iff\<close>)
    from suffix_absolute[where e="?g" and k=k, OF this xs less_imp_le[OF k]] args
    show ?thesis by (simp add: satisfies_call_zero fun_upd_def)
  qed
  have pair: "set_satisfies M (e(3:=?s,4:=y)) (pair_fm 2 4 3) \<longleftrightarrow> ?s = \<langle>e 2,y\<rangle>"
    if "y \<in> M" for y
    by (subst satisfies_pair_fm) (use env suff that in \<open>auto simp: image_subset_iff\<close>)
  show ?thesis unfolding lookup_fm_def
    apply (subst satisfies_unique_exists[where a="?s"])
      apply (rule suff)
     apply (rule graph, assumption)
    apply (simp only: Membership_Logic.satisfies.simps(5))
    using pair split suff[of "Suc k"] by (metis vpair_iff)
qed

lemma lookup_call:
  assumes "range e \<subseteq> M" "list.set xs \<subseteq> M" "k < length xs"
    "e t = tuple_code xs" "e i = ord_of_nat k"
  shows "set_satisfies M e (call_formula lookup_fm [t,i,z] 0) \<longleftrightarrow> e z = xs!k"
proof -
  let ?g = "prefix_env (map e [t,i,z]) e"
  have env: "range ?g \<subseteq> M" by (rule range_call_args[OF assms(1)])
  from tuple_lookup_absolute[OF env assms(2,3)] assms(4,5) show ?thesis by (simp add: satisfies_call_zero)
qed

subsection \<open>Reindexing by a tuple of finite ordinals\<close>

lemma satisfies_coordinate:
  assumes env: "range e \<subseteq> M" and xs: "list.set xs \<subseteq> M" and ys: "list.set ys \<subseteq> M"
    and index: "k < length js" "k < length ys" "js!k < length xs"
    and args: "e 0 = tuple_code xs" "e 1 = tuple_code (map ord_of_nat js)" "e 2 = tuple_code ys" "e 5 = ord_of_nat k"
  shows "set_satisfies M e coordinate_fm \<longleftrightarrow> ys!k = xs!(js!k)"
proof -
  let ?j = "ord_of_nat (js!k)"
  let ?v = "xs!(js!k)"
  have v: "?v \<in> M" using xs nth_mem[OF index(3)] by blast
  have index_graph: "set_satisfies M (e(6:=j)) (call_formula lookup_fm [1,5,6] 0) \<longleftrightarrow> j = ?j"
    if "j \<in> M" for j
    by (subst lookup_call[where xs="map ord_of_nat js" and k=k])
       (use that env args index in \<open>auto simp: image_subset_iff\<close>)
  have input_graph: "set_satisfies M (e(6:=?j,7:=x)) (call_formula lookup_fm [0,6,7] 0) \<longleftrightarrow> x = ?v"
    if "x \<in> M" for x
    by (subst lookup_call[where xs=xs and k="js!k"]) (use that env xs args index in \<open>auto simp: image_subset_iff\<close>)
  show ?thesis unfolding coordinate_fm_def
    apply (subst satisfies_unique_exists[where a="?j"])
      apply simp
     apply (rule index_graph, assumption)
    apply (subst satisfies_unique_exists[where a="?v"])
      apply (rule v)
     apply (rule input_graph, assumption)
    apply (subst lookup_call[where xs=ys and k=k])
    using env v ys args index by (auto simp: image_subset_iff)
qed

theorem tuple_reindex_absolute:
  assumes env: "range e \<subseteq> M" and xs: "list.set xs \<subseteq> M" and js: "list.set js \<subseteq> {..<length xs}"
    and args: "e 0 = tuple_code xs" "e 1 = tuple_code (map ord_of_nat js)" "e 3 = \<omega>"
  shows "tuple_code (map ((!) xs) js) \<in> M"
    and "set_satisfies M e reindex_fm \<longleftrightarrow> e 2 = tuple_code (map ((!) xs) js)"
proof -
  let ?n = "length js"
  let ?N = "ord_of_nat ?n"
  let ?result = "map ((!) xs) js"
  have entries: "list.set ?result \<subseteq> M" using xs js by (auto intro: subsetD[OF xs] nth_mem)
  then show "tuple_code ?result \<in> M" by (rule tuple_code_closed)
  have length_test: "set_satisfies M (e(4:=n)) (call_formula length_fm [1,4,3] 0) \<longleftrightarrow> n = ?N"
    if "n \<in> M" for n
    by (subst length_call) (use env that args in \<open>auto simp: image_subset_iff\<close>)
  let ?g = "e(4:=?N)"
  have g: "range ?g \<subseteq> M" using env by (auto simp: image_subset_iff)
  have shape: "set_satisfies M ?g (call_formula length_fm [2,4,3] 0) \<longleftrightarrow>
        (\<exists>ys. list.set ys \<subseteq> M \<and> e 2 = tuple_code ys \<and> length ys = ?n)"
    by (subst length_call[OF g]) (use args in auto)
  have check: "set_satisfies M ?g (fm_ball 5 4 coordinate_fm) \<longleftrightarrow> ys = ?result"
    if "list.set ys \<subseteq> M" "e 2 = tuple_code ys" "length ys = ?n" for ys
  proof -
    have point: "set_satisfies M (?g(5:=ord_of_nat k)) coordinate_fm \<longleftrightarrow> ys!k = xs!(js!k)"
      if "k < ?n" for k
      by (rule satisfies_coordinate[where k=k and js=js])
         (use g xs js args that \<open>list.set ys \<subseteq> M\<close> \<open>e 2 = tuple_code ys\<close> \<open>length ys = ?n\<close>
          in \<open>auto simp: image_subset_iff dest: nth_mem\<close>)
    have "set_satisfies M ?g (fm_ball 5 4 coordinate_fm) \<longleftrightarrow>
          (\<forall>k<?n. set_satisfies M (?g(5:=ord_of_nat k)) coordinate_fm)"
      by (subst satisfies_bounded_all) (auto simp: elts_ord_of_nat)
    also have "\<dots> \<longleftrightarrow> (\<forall>k<?n. ys!k = xs!(js!k))" using point by blast
    also have "\<dots> \<longleftrightarrow> ys = ?result" using that(3) by (auto intro: nth_equalityI)
    finally show ?thesis .
  qed
  show "set_satisfies M e reindex_fm \<longleftrightarrow> e 2 = tuple_code ?result" unfolding reindex_fm_def
    apply (subst satisfies_unique_exists[where a="?N"])
      apply simp
     apply (rule length_test, assumption)
    unfolding Membership_Logic.satisfies.simps(4) shape
    using check check[of "?result"] entries length_map[of "(!) xs" js] by metis
qed

end

end
