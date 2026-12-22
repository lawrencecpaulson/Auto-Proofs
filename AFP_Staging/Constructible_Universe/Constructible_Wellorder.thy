section \<open>A definable well-order of the constructible universe\<close>

theory Constructible_Wellorder
  imports Constructible_Descriptions
begin

type_synonym ordinal_description = "V \<times> V list"

abbreviation description_order :: "(ordinal_description \<times> ordinal_description) set" where
  "description_order \<equiv> VWF <*lex*> lenlex VWF"

lemmas wf_descriptions = wf_lex_prod[OF wf_VWF wf_lenlex[OF wf_VWF]]
lemmas trans_descriptions = trans_lex_prod[OF trans_VWF lenlex_transI[OF trans_VWF]]
lemmas total_descriptions = total_lex_prod[OF total_VWF total_lenlex[OF total_VWF]]

definition encode_description where
  "encode_description c = \<langle>fst c,\<langle>ord_of_nat (length (snd c)),tuple_code (snd c)\<rangle>\<rangle>"

definition admissible where
  "admissible c \<longleftrightarrow> Ord (fst c) \<and> list.set (snd c) \<subseteq> elts (fst c)"

lemma ordinal_digits: "admissible (a,ds) \<Longrightarrow> list.set ds \<subseteq> ON"
  unfolding admissible_def using Ord_in_Ord by auto

lemma encode_injective [simp]: "encode_description c=encode_description d \<longleftrightarrow> c=d"
  unfolding encode_description_def by (cases c; cases d) auto

definition code_parts where
  "code_parts M C a n D \<longleftrightarrow> Ord a \<and> (\<exists>t\<in>M. C=\<langle>a,t\<rangle> \<and> t=\<langle>n,D\<rangle>) \<and>
    (\<exists>w\<in>M. w=\<omega> \<and> n\<in>elts w) \<and> tuple_over M a n D"

lemma fo_code_parts [first_order_intros]:
  "first_order (\<lambda>M e. code_parts M (e c) (e a) (e n) (e d))"
  unfolding code_parts_def by synthesize_formula

lemma (in transitive_ZF) code_parts_iff:
  assumes "a\<in>M" "n\<in>M" "D\<in>M"
  shows "code_parts M C a n D \<longleftrightarrow> (\<exists>ds. admissible (a,ds) \<and> C=encode_description (a,ds) \<and>
     n= ord_of_nat (length ds) \<and> D=tuple_code ds)"
proof -
  have part: "tuple_over M a (ord_of_nat k) D \<longleftrightarrow> (\<exists>ds. list.set ds \<subseteq> elts a \<and> length ds=k \<and> D=tuple_code ds)" for k
    unfolding tuple_over_iff[OF assms(1,3)] elts_tuple_power tuples_def by auto
  have pair: "\<langle>n,D\<rangle> \<in> M" by (rule pair_closed[OF assms(2,3)])
  show ?thesis
    unfolding code_parts_def admissible_def encode_description_def using pair omega_closed part
    by (auto simp: elts_\<omega>)
qed

lemma code_parameters:
  assumes "admissible (a,ds)"
  shows "a\<in>L_class" "ord_of_nat (length ds)\<in>L_class" "tuple_code ds\<in>L_class" "encode_description (a,ds)\<in>L_class"
proof -
  show "a\<in>L_class" using assms ordinals_constructible unfolding admissible_def by simp
  show "ord_of_nat (length ds)\<in>L_class" using ordinals_constructible by auto
  show "tuple_code ds\<in>L_class"
    by (intro constructible.tuple_code_closed) (use assms ordinal_digits ordinals_constructible in blast)
  from constructible.pair_closed[OF \<open>a\<in>L_class\<close> constructible.pair_closed[OF \<open>ord_of_nat (length ds)\<in>L_class\<close> this]]
  show "encode_description (a,ds)\<in>L_class" by (simp add: encode_description_def)
qed

definition lex_digit where
  "lex_digit M C D N \<longleftrightarrow> (\<exists>k\<in>M. k\<in>elts N \<and> (\<exists>x\<in>M. \<exists>y\<in>M.
    formula_test lookup_fm M [C,k,x] \<and> formula_test lookup_fm M [D,k,y] \<and> x\<in>elts y) \<and>
    (\<forall>j\<in>M. j\<in>elts k \<longrightarrow> (\<exists>x\<in>M. formula_test lookup_fm M [C,j,x] \<and> formula_test lookup_fm M [D,j,x])))"

lemma fo_lex_digit [first_order_intros]: "first_order (\<lambda>M e. lex_digit M (e c) (e d) (e n))"
  unfolding lex_digit_def by synthesize_formula

lemma lex_first_difference:
  assumes "length xs=length ys"
  shows "((xs,ys)\<in>lex r) \<longleftrightarrow> (\<exists>k<length xs. (xs!k,ys!k)\<in>r \<and> (\<forall>j<k. xs!j=ys!j))"
  using assms
proof (induction xs arbitrary: ys)
  case (Cons x xs)
  then obtain y zs where ys: "ys=y#zs" and len: "length xs=length zs" by (cases ys) auto
  have ex: "(\<exists>i<Suc n. P i) \<longleftrightarrow> P 0 \<or> (\<exists>i<n. P (Suc i))" for P n
    by (auto simp: less_Suc_eq_0_disj)
  have all: "(\<forall>i<Suc n. P i) \<longleftrightarrow> P 0 \<and> (\<forall>i<n. P (Suc i))" for P n
    using ex[where n=n and P="\<lambda>i. \<not>P i"] by blast
  show ?case unfolding ys by (simp add: ex all Cons.IH[OF len] len) blast
qed auto

lemma (in transitive_ZF) all_below_nat:
  "(\<forall>j\<in>M. j\<in>elts (ord_of_nat k) \<longrightarrow> P j) \<longleftrightarrow> (\<forall>j<k. P (ord_of_nat j))"
  using nat_closed by (auto simp: elts_ord_of_nat)

lemma (in transitive_ZF) ex_below_nat:
  "(\<exists>j\<in>M. j\<in>elts (ord_of_nat k) \<and> P j) \<longleftrightarrow> (\<exists>j<k. P (ord_of_nat j))"
  using nat_closed by (auto simp: elts_ord_of_nat)

lemma (in transitive_ZF) lex_digit_iff:
  assumes "list.set xs \<subseteq> M" "list.set ys \<subseteq> M" "length xs=length ys"
    "list.set xs \<subseteq> ON" "list.set ys \<subseteq> ON"
  shows "lex_digit M (tuple_code xs) (tuple_code ys) (ord_of_nat (length xs)) \<longleftrightarrow> (xs,ys)\<in>lex VWF"
proof -
  have digit: "xs!i \<in> M" "ys!i \<in> M" "Ord (xs!i)" "Ord (ys!i)" if "i<length xs" for i
    proof -
    have "xs!i \<in> list.set xs" "ys!i \<in> list.set ys" by (intro nth_mem, use that assms(3) in simp)+
    with assms show "xs!i \<in> M" "ys!i \<in> M" "Ord (xs!i)" "Ord (ys!i)" by blast+
  qed
  have look: "formula_test lookup_fm M [tuple_code xs,ord_of_nat i,x] \<longleftrightarrow> x=xs!i"
             "formula_test lookup_fm M [tuple_code ys,ord_of_nat i,x] \<longleftrightarrow> x=ys!i"
    if "i<length xs" "x\<in>M" for i x using assms that by (intro row_lookup; simp)+
  have same: "(\<exists>x\<in>M. formula_test lookup_fm M [tuple_code xs,ord_of_nat j,x] \<and> formula_test lookup_fm M [tuple_code ys,ord_of_nat j,x])
      \<longleftrightarrow> xs!j=ys!j" if "j<length xs" for j using look[OF that] digit(1)[OF that] by blast
  have earlier: "(\<forall>j\<in>M. j\<in>elts (ord_of_nat k) \<longrightarrow>
     (\<exists>x\<in>M. formula_test lookup_fm M [tuple_code xs,j,x] \<and> formula_test lookup_fm M [tuple_code ys,j,x])) \<longleftrightarrow> (\<forall>j<k. xs!j=ys!j)"
    if "k<length xs" for k unfolding all_below_nat using same less_trans[OF _ that] by blast
  have less: "(\<exists>x\<in>M. \<exists>y\<in>M. formula_test lookup_fm M [tuple_code xs,ord_of_nat k,x] \<and>
      formula_test lookup_fm M [tuple_code ys,ord_of_nat k,y] \<and> x\<in>elts y) \<longleftrightarrow> (xs!k,ys!k)\<in>VWF"
    if "k<length xs" for k using look[OF that] digit[OF that]
    by (simp add: Ord_mem_iff_lt cong: bex_cong)
  show ?thesis unfolding lex_digit_def lex_first_difference[OF assms(3)] ex_below_nat
    by (intro ex_cong1 conj_cong refl) (simp_all only: less earlier)
qed

definition code_less where
  "code_less M C D \<longleftrightarrow> (\<exists>a\<in>M. \<exists>n\<in>M. \<exists>s\<in>M. code_parts M C a n s \<and>
    (\<exists>b\<in>M. \<exists>m\<in>M. \<exists>t\<in>M. code_parts M D b m t \<and>
      (a\<in>elts b \<or> (a=b \<and> (n\<in>elts m \<or> (n=m \<and> lex_digit M s t n))))))"

lemma fo_code_less [first_order_intros]: "first_order (\<lambda>M e. code_less M (e c) (e d))"
  unfolding code_less_def by synthesize_formula

lemma code_less_iff:
  assumes "admissible (a,xs)" "admissible (b,ys)"
  shows "code_less L_class (encode_description (a,xs)) (encode_description (b,ys)) \<longleftrightarrow>
         ((a,xs),(b,ys))\<in>description_order"
proof -
  have parts: "code_parts L_class (encode_description (u,zs)) v n D \<longleftrightarrow> v=u \<and> n= ord_of_nat (length zs) \<and> D=tuple_code zs"
    if "admissible (u,zs)" "v\<in>L_class" "n\<in>L_class" "D\<in>L_class" for u zs v n D
    using constructible.code_parts_iff[OF that(2-4)] that(1) by auto
  have ds: "list.set xs \<subseteq> ON" "list.set ys \<subseteq> ON" using assms ordinal_digits by auto
  then have dom: "list.set xs \<subseteq> L_class" "list.set ys \<subseteq> L_class" using ordinals_constructible by blast+
  have lex: "lex_digit L_class (tuple_code xs) (tuple_code ys) (ord_of_nat (length xs)) \<longleftrightarrow> (xs,ys)\<in>lex VWF"
    if "length xs=length ys" using constructible.lex_digit_iff[OF dom that ds] .
  have "Ord a" "Ord b" using assms unfolding admissible_def by simp_all
  then show ?thesis
    unfolding code_less_def using code_parameters[OF assms(1)] code_parameters[OF assms(2)]
    by (simp add: parts[OF assms(1)] parts[OF assms(2)] lex lenlex_conv Ord_mem_iff_lt cong: bex_cong conj_cong)
       (metis lex)
qed


definition describes where
  "describes c x \<longleftrightarrow> admissible c \<and> program_value L_class (tuple_code (snd c)) x"

definition describes_in where
  "describes_in M C x \<longleftrightarrow> (\<exists>a\<in>M. \<exists>n\<in>M. \<exists>D\<in>M. code_parts M C a n D \<and> program_value M D x)"

lemma fo_describes [first_order_intros]: "first_order (\<lambda>M e. describes_in M (e c) (e x))"
  unfolding describes_in_def by synthesize_formula

lemma describes_in_iff: "describes_in L_class C x \<longleftrightarrow> (\<exists>c. describes c x \<and> C=encode_description c)"
proof
  assume "describes_in L_class C x"
  then obtain a n D where "a\<in>L_class" "n\<in>L_class" "D\<in>L_class" "code_parts L_class C a n D" "program_value L_class D x"
    unfolding describes_in_def by blast
  then obtain ds where "admissible (a,ds)" "C=encode_description (a,ds)" "D=tuple_code ds"
    using constructible.code_parts_iff by blast
  with \<open>program_value L_class D x\<close> show "\<exists>c. describes c x \<and> C=encode_description c"
    unfolding describes_def by (intro exI[of _ "(a,ds)"]) simp
next
  assume "\<exists>c. describes c x \<and> C=encode_description c"
  then obtain a ds where ad: "admissible (a,ds)" and "program_value L_class (tuple_code ds) x" "C=encode_description (a,ds)"
    unfolding describes_def by auto
  with constructible.code_parts_iff[OF code_parameters(1-3)[OF ad]] code_parameters[OF ad]
  show "describes_in L_class C x" unfolding describes_in_def by blast
qed

lemma description_exists:
  assumes "x\<in>L_class"
  shows "\<exists>c. describes c x"
proof -
  from constructible_has_program[OF assms]
  obtain ds where ds: "list.set ds \<subseteq> ON" "program_value L_class (tuple_code ds) x" by blast
  have "list.set ds \<subseteq> L_class" using ds(1) ordinals_constructible by blast
  from Llevel_bound[OF small_set this]
  obtain a where "Ord a" "list.set ds \<subseteq> elts (Llevel a)" by blast
  with ordinals_of_Llevel[OF \<open>Ord a\<close>] ds(1) have "list.set ds \<subseteq> elts a" by blast
  with ds(2) \<open>Ord a\<close>
  show ?thesis unfolding describes_def admissible_def by (intro exI[of _ "(a,ds)"]) simp
qed

lemma describes_closed: "describes c x \<Longrightarrow> encode_description c \<in> L_class"
  unfolding describes_def using code_parameters by (cases c) auto

lemma describes_unique:
  assumes "describes c x" "describes c y" "x\<in>L_class" "y\<in>L_class"
  shows "x=y"
proof -
  obtain a ds where c: "c=(a,ds)" by (cases c)
  have "admissible (a,ds)" using assms(1) unfolding c describes_def by blast
  from constructible.program_value_iff[OF code_parameters(3)[OF this]] assms
  show ?thesis by (simp add: c describes_def)
qed

text \<open>Compare the ordinal bounds first, then lengths, then digits from
  left to right. The bound makes the predecessors of each description small.
  Several descriptions may compute the same set. Select its least one.\<close>

definition minimal_elements :: "'a rel \<Rightarrow> 'a set \<Rightarrow> 'a set" where
  "minimal_elements r S = {x\<in>S. \<forall>y\<in>S. (y,x) \<notin> r}"

lemma choose_minimal_mem:
  assumes "wf r" "S \<noteq> {}"
  shows "some_elem (minimal_elements r S) \<in> minimal_elements r S"
proof (rule some_elem_nonempty)
  from wf_iff_ex_minimal[THEN iffD1, OF assms(1), rule_format, OF assms(2)]
  show "minimal_elements r S \<noteq> {}" unfolding minimal_elements_def by blast
qed

lemma minimal_element_iff:
  assumes "wf r" "S \<noteq> {}" "total_on D r" "S \<subseteq> D"
  shows "x \<in> minimal_elements r S \<longleftrightarrow> x = some_elem (minimal_elements r S)"
  using choose_minimal_mem[OF assms(1,2)] assms(3,4)
  unfolding minimal_elements_def total_on_def by blast

definition least_description where
  "least_description x = some_elem (minimal_elements description_order {c. describes c x})"

lemma least_description:
  assumes "x\<in>L_class"
  shows "describes (least_description x) x"
    "\<And>d. describes d x \<Longrightarrow> (d,least_description x)\<notin>description_order"
proof -
  have "{c. describes c x} \<noteq> {}" using description_exists[OF assms] by blast
  from choose_minimal_mem[OF wf_descriptions this]
  show "describes (least_description x) x"
    "\<And>d. describes d x \<Longrightarrow> (d,least_description x)\<notin>description_order"
    unfolding least_description_def minimal_elements_def by auto
qed

lemma least_description_inject:
  assumes "x\<in>L_class" "y\<in>L_class" "least_description x=least_description y"
  shows "x=y"
  using least_description(1)[OF assms(1)] least_description(1)[OF assms(2)] assms describes_unique by metis

lemma least_description_unique:
  assumes "x\<in>L_class" "describes c x"
  shows "(\<forall>d. describes d x \<longrightarrow> (d,c)\<notin>description_order) \<longleftrightarrow> c=least_description x"
proof -
  have "{d. describes d x} \<noteq> {}" using assms(2) by blast
  from minimal_element_iff[OF wf_descriptions this total_descriptions subset_UNIV, of c]
  show ?thesis using assms(2) by (simp add: least_description_def minimal_elements_def)
qed

definition least_code where
  "least_code M C x \<longleftrightarrow> describes_in M C x \<and> (\<forall>D\<in>M. describes_in M D x \<longrightarrow> \<not>code_less M D C)"

lemma fo_least_code [first_order_intros]: "first_order (\<lambda>M e. least_code M (e c) (e x))"
  unfolding least_code_def by synthesize_formula

lemma described_order:
  assumes "describes c x" "describes d y"
  shows "code_less L_class (encode_description c) (encode_description d) \<longleftrightarrow> (c,d)\<in>description_order"
  using assms unfolding describes_def by (cases c; cases d) (simp add: code_less_iff)

lemma least_code_iff:
  assumes "x\<in>L_class"
  shows "least_code L_class C x \<longleftrightarrow> C=encode_description (least_description x)"
proof -
  have min: "(\<forall>D\<in>L_class. describes_in L_class D x \<longrightarrow> \<not> code_less L_class D (encode_description c)) \<longleftrightarrow> c=least_description x"
    if "describes c x" for c unfolding least_description_unique[OF assms that, symmetric] describes_in_iff
    using describes_closed described_order[OF _ that] by metis
  show ?thesis
    unfolding least_code_def using describes_in_iff least_description(1)[OF assms] min by metis
qed

definition constructible_less where
  "constructible_less M x y \<longleftrightarrow> (\<exists>C\<in>M. least_code M C x \<and> (\<exists>D\<in>M. least_code M D y \<and> code_less M C D))"

lemma fo_constructible_less [first_order_intros]: "first_order (\<lambda>M e. constructible_less M (e i) (e j))"
  unfolding constructible_less_def by synthesize_formula

lemma constructible_less_iff:
  assumes "x\<in>L_class" "y\<in>L_class"
  shows "constructible_less L_class x y \<longleftrightarrow> (least_description x,least_description y)\<in>description_order"
  unfolding constructible_less_def
  using least_description(1)[OF assms(1)] least_description(1)[OF assms(2)] described_order
    describes_closed least_code_iff[OF assms(1)] least_code_iff[OF assms(2)] by metis

definition L_order where
  "L_order = {(x,y). x\<in>L_class \<and> y\<in>L_class \<and> constructible_less L_class x y}"

theorem L_wellorder: "wf L_order" "trans L_order" "total_on L_class L_order"
proof -
  have "L_order \<subseteq> inv_image description_order least_description"
    unfolding L_order_def inv_image_def using constructible_less_iff by blast
  then show "wf L_order" by (rule wf_subset[OF wf_inv_image[OF wf_descriptions]])
  show "trans L_order"
    unfolding trans_def L_order_def using constructible_less_iff transD[OF trans_descriptions] by blast
  from least_description_inject
  show "total_on L_class L_order" unfolding total_on_def L_order_def using constructible_less_iff total_descriptions[unfolded total_on_def] by blast
qed

lemma L_order_set_like:
  assumes "y\<in>L_class"
  shows "small {x. (x,y)\<in>L_order}"
proof -
  obtain a ds where b: "least_description y=(a,ds)" by (cases "least_description y")
  have ad: "admissible (a,ds)" using least_description(1)[OF assms] unfolding b describes_def by blast
  have bound: "least_description x \<in> elts (succ a) \<times> lists (elts a)" if "(x,y)\<in>L_order" for x
  proof -
    from that
    have "x\<in>L_class" "(least_description x,(a,ds))\<in>description_order" using assms constructible_less_iff b unfolding L_order_def by auto
    moreover obtain c es where xx: "least_description x=(c,es)" by (cases "least_description x")
    ultimately have "admissible (c,es)" "c=a \<or> (c,a)\<in>VWF"
      using least_description(1)[OF \<open>x\<in>L_class\<close>] unfolding describes_def by auto
    with ad have "list.set es \<subseteq> elts a" "c \<in> elts (succ a)"
      unfolding admissible_def by (auto simp: Ord_mem_iff_lt less_eq_V_def intro: order.strict_implies_order) (meson less_imp_le vsubsetD subsetD)
    then show ?thesis by (simp add: xx lists_eq_set)
  qed
  have "small (least_description ` {x. (x,y)\<in>L_order})"
    by (rule smaller_than_small[where A="elts (succ a) \<times> lists (elts a)"])
       (rule small_Times[OF small_elts small_lists_over[OF small_elts]], use bound in blast)
  moreover have "inj_on least_description {x. (x,y)\<in>L_order}" unfolding inj_on_def
    using least_description_inject unfolding L_order_def by blast
  ultimately show ?thesis by simp
qed

end
