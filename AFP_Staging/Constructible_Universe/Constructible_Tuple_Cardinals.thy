section \<open>Cardinality of finite sequences inside the constructible universe\<close>

theory Constructible_Tuple_Cardinals
  imports Constructible_Functions
begin

abbreviation words where "words A \<equiv> transitive_ZF.tuple_space A"

lemma elts_words: "elts (words A) = tuple_code ` lists (elts A)"
  unfolding transitive_ZF.tuple_space_def[OF constructible.transitive_ZF_axioms]
  by (auto simp: elts_tuple_power tuples_def in_lists_conv_set)

lemma words_closed: "A \<in> L_class \<Longrightarrow> words A \<in> L_class"
  by (rule transitive_ZF.tuple_space_closed[OF constructible.transitive_ZF_axioms])

definition maps_word where
  "maps_word M F A B x y \<longleftrightarrow> (\<exists>n \<in> M. tuple_over M A n x \<and> tuple_over M B n y \<and>
     (\<exists>w \<in> M. w=\<omega> \<and> n \<in> elts w) \<and> (\<forall>i \<in> M. i \<in> elts n \<longrightarrow>
     (\<exists>u \<in> M. \<exists>v \<in> M. formula_test lookup_fm M [x,i,u] \<and> formula_test lookup_fm M [y,i,v] \<and> \<langle>u,v\<rangle> \<in> elts F)))"

lemma fo_maps_word [first_order_intros]:
  "first_order (\<lambda>M e. maps_word M (e f) (e a) (e b) (e x) (e y))"
  unfolding maps_word_def by synthesize_formula

lemma maps_word_iff:
  assumes "A \<in> L_class" "B \<in> L_class" "xs \<in> lists (elts A)" "ys \<in> lists (elts B)"
  shows "maps_word L_class F A B (tuple_code xs) (tuple_code ys) \<longleftrightarrow>
    length xs=length ys \<and> (\<forall>i<length xs. \<langle>xs!i,ys!i\<rangle> \<in> elts F)"
proof -
  have xdom: "list.set xs \<subseteq> L_class" and ydom: "list.set ys \<subseteq> L_class"
    using assms L_transitive by auto
  have arity: "tuple_over L_class C (ord_of_nat k) (tuple_code zs) \<longleftrightarrow> length zs=k"
    if "C \<in> L_class" "zs \<in> lists (elts C)" for C zs k
  proof -
    have "tuple_code zs \<in> L_class" by (rule constructible.tuple_code_closed) (use that L_transitive in auto)
    then show ?thesis using that by (auto simp: transitive_ZF.tuple_over_iff[OF constructible.transitive_ZF_axioms] elts_tuple_power tuples_def image_iff in_lists_conv_set)
  qed
  have at: "(\<exists>u \<in> L_class. \<exists>v \<in> L_class. formula_test lookup_fm L_class [tuple_code xs,ord_of_nat i,u] \<and>
     formula_test lookup_fm L_class [tuple_code ys,ord_of_nat i,v] \<and> \<langle>u,v\<rangle> \<in> elts F)
      \<longleftrightarrow> \<langle>xs!i,ys!i\<rangle> \<in> elts F" if "i<length xs" "i<length ys" for i
    using transitive_ZF.row_lookup[OF constructible.transitive_ZF_axioms xdom that(1)] transitive_ZF.row_lookup[OF constructible.transitive_ZF_axioms ydom that(2)]
      subsetD[OF xdom nth_mem[OF that(1)]] subsetD[OF ydom nth_mem[OF that(2)]] by blast
  have nat: "(\<exists>n \<in> L_class. P n \<and> Q n \<and> (\<exists>w \<in> L_class. w=\<omega> \<and> n \<in> elts w) \<and> S n)
           \<longleftrightarrow> (\<exists>k. P (ord_of_nat k) \<and> Q (ord_of_nat k) \<and> S (ord_of_nat k))" for P Q S
    using constructible.omega_closed constructible.nat_closed by (auto simp: elts_\<omega>)
  show ?thesis unfolding maps_word_def nat constructible.all_below_nat
    using at by (auto simp only: arity[OF assms(1,3)] arity[OF assms(2,4)])
qed

lemma L_lepoll_words_mono:
  assumes "A \<in> L_class" "B \<in> L_class" "L_lepoll A B"
  shows "L_lepoll (words A) (words B)"
proof -
  obtain f where f: "inj_on f (elts A)" "f ` elts A \<subseteq> elts B" "VLambda A f \<in> L_class"
    using assms L_lepoll_iff_injection by blast
  let ?P = "\<lambda>M x y g. maps_word M (g 0) (g 1) (g 2) x y"
  let ?g = "prefix_env [VLambda A f,A,B] (\<lambda>_. A)"
  have fo: "first_order (\<lambda>M e. \<exists>x \<in> M. \<exists>y \<in> M. e 0=\<langle>x,y\<rangle> \<and> ?P M x y (e \<circ> Suc))"
    by (simp only: comp_apply; synthesize_formula)
  have closed: "relation_set (words A) (words B) (\<lambda>x y. ?P L_class x y ?g) \<in> L_class"
    by (rule constructible.relation_set_closed[OF fo words_closed[OF assms(1)] words_closed[OF assms(2)] range_prefix_env])
       (use assms f in auto)
  have eq: "?P L_class (tuple_code xs) (tuple_code ys) ?g \<longleftrightarrow> ys=map f xs"
    if "xs \<in> lists (elts A)" "ys \<in> lists (elts B)" for xs ys
  proof -
    have "xs!i \<in> elts A" if "i<length xs" for i using that \<open>xs\<in>lists (elts A)\<close> by (auto dest: nth_mem)
    then have row: "\<langle>xs!i,ys!i\<rangle> \<in> elts (VLambda A f) \<longleftrightarrow> ys!i=f (xs!i)" if "i<length xs" for i
      using that by (auto simp: VLambda_row)
    have "ys=map f xs \<longleftrightarrow> length xs=length ys \<and> (\<forall>i<length xs. ys!i=f (xs!i))"
      by (auto intro: nth_equalityI)
    with maps_word_iff[OF assms(1,2) that, where F="VLambda A f"] row show ?thesis by simp
  qed
  have onto: "map f xs \<in> lists (elts B)" if "xs \<in> lists (elts A)" for xs using f(2) that by (auto simp: image_subset_iff)
  have inj: "inj_on (map f) (lists (elts A))" by (rule inj_on_map_lists[OF f(1)])
  have "labels (words A) (words B) (\<lambda>x y. ?P L_class x y ?g)"
  proof (unfold labels_def elts_words, intro conjI)
    show "\<forall>x \<in> tuple_code ` lists (elts A). \<exists>y \<in> tuple_code ` lists (elts B). ?P L_class x y ?g"
    proof (intro ballI)
      fix x assume "x \<in> tuple_code ` lists (elts A)"
      then obtain xs where xs: "xs \<in> lists (elts A)" "x=tuple_code xs" by blast
      show "\<exists>y \<in> tuple_code ` lists (elts B). ?P L_class x y ?g"
        by (intro bexI[of _ "tuple_code (map f xs)"]) (simp_all only: xs eq[OF xs(1) onto[OF xs(1)]] imageI[OF onto[OF xs(1)]])
    qed
    show "\<forall>i \<in> tuple_code ` lists (elts B). \<forall>x \<in> tuple_code ` lists (elts A). \<forall>y \<in> tuple_code ` lists (elts A).
       ?P L_class x i ?g \<and> ?P L_class y i ?g \<longrightarrow> x=y"
      by (intro ballI, elim imageE, simp only: eq, use inj[unfolded inj_on_def] in blast)
  qed
  with closed show ?thesis by (rule L_lepollI)
qed

subsection \<open>Ordering words by their ordinal bounds\<close>

text \<open>To enumerate the words below a limit ordinal, attach an ordinal
  bound to each word and order the descriptions by bound, length and
  lexicographic order. The bound exceeds both the digits and the length.
  Thus a description with a finite bound has only finitely many predecessors,
  including at the first infinite ordinal.\<close>

definition short_descriptions where
  "short_descriptions k = {(a,ds). a \<in> elts k \<and> admissible (a,ds) \<and> ord_of_nat (length ds) \<in> elts a}"

definition description_space where
  "description_space k = ZFC_in_HOL.set (encode_description ` short_descriptions k)"

lemma description_space_small: "small (short_descriptions k)"
  by (rule smaller_than_small[where A="Sigma (elts k) (\<lambda>a. lists (elts a))"])
     (simp add: small_lists_over, auto simp: short_descriptions_def admissible_def lists_eq_set)

lemma elts_description_space [simp]:
  "elts (description_space k) = encode_description ` short_descriptions k"
  by (simp add: description_space_def description_space_small)

lemma description_space_closed:
  assumes "Ord k"
  shows "description_space k \<in> L_class"
proof -
  let ?P = "\<lambda>M a p (g::nat\<Rightarrow>V). \<exists>z \<in> M. z=\<langle>a,p\<rangle> \<and> (\<exists>n \<in> M. \<exists>d \<in> M. p=\<langle>n,d\<rangle> \<and> n \<in> elts a \<and> code_parts M z a n d)"
  let ?B = "vtimes \<omega> (words k)"
  have fo: "first_order (\<lambda>M e. \<exists>x \<in> M. \<exists>y \<in> M. e 0=\<langle>x,y\<rangle> \<and> ?P M x y (e \<circ> Suc))"
    by synthesize_formula
  have k: "k \<in> L_class" by (rule ordinal_in_L[OF assms])
  have B: "?B \<in> L_class" by (rule transitive_ZF.product_closed[OF constructible.transitive_ZF_axioms constructible.omega_closed words_closed[OF k]])
  have closed: "relation_set k ?B (\<lambda>a p. ?P L_class a p (\<lambda>_.k)) \<in> L_class"
    by (rule constructible.relation_set_closed[OF fo k B]) (use k in auto)
  have "description_space k = relation_set k ?B (\<lambda>a p. ?P L_class a p (\<lambda>_.k))"
  proof (rule V_equalityI, rule iffI)
    fix z assume "z \<in> elts (description_space k)"
    then obtain a ds where ad: "admissible (a,ds)" and a: "a \<in> elts k" and len: "ord_of_nat (length ds) \<in> elts a"
      and z: "z=encode_description (a,ds)" by (auto simp: short_descriptions_def)
    have "elts a \<subseteq> elts k" using Ord_trans[OF _ a assms] by blast
    with ad have "tuple_code ds \<in> elts (words k)" by (auto simp: elts_words admissible_def lists_eq_set)
    moreover have "code_parts L_class z a (ord_of_nat (length ds)) (tuple_code ds)"
      using constructible.code_parts_iff[OF code_parameters(1-3)[OF ad]] ad z by blast
    ultimately show "z \<in> elts (relation_set k ?B (\<lambda>a p. ?P L_class a p (\<lambda>_.k)))"
      using code_parameters[OF ad] a len unfolding z by (simp add: encode_description_def elts_VSigma) blast
  next
    fix z assume "z \<in> elts (relation_set k ?B (\<lambda>a p. ?P L_class a p (\<lambda>_.k)))"
    then obtain a p n d where "z=\<langle>a,p\<rangle>" "a \<in> elts k" "n \<in> L_class" "d \<in> L_class" "n \<in> elts a" "code_parts L_class z a n d"
      unfolding relation_set_def by (auto simp: elts_VSigma)
    moreover have "a \<in> L_class" using L_transitive[OF k] \<open>a\<in>elts k\<close> by blast
    ultimately show "z \<in> elts (description_space k)"
      using constructible.code_parts_iff[OF \<open>a\<in>L_class\<close> \<open>n\<in>L_class\<close> \<open>d\<in>L_class\<close>]
      by (auto simp only: elts_description_space short_descriptions_def image_iff)
  qed
  with closed show ?thesis by simp
qed

definition description_relation where
  "description_relation k = relation_set (description_space k) (description_space k) (code_less L_class)"

locale ordered_descriptions =
  fixes k :: V assumes ordinal: "Ord k"
begin

abbreviation D where "D \<equiv> description_space k"
abbreviation R where "R \<equiv> description_relation k"

lemma domainE:
  assumes "c \<in> elts D"
  obtains a ds where "c=encode_description (a,ds)" "a \<in> elts k" "admissible (a,ds)" "ord_of_nat (length ds) \<in> elts a"
  using assms by (auto simp: short_descriptions_def)

lemma domainI:
  "\<lbrakk>a \<in> elts k; admissible (a,ds); ord_of_nat (length ds) \<in> elts a\<rbrakk> \<Longrightarrow> encode_description (a,ds) \<in> elts D"
  by (auto simp: short_descriptions_def)

lemma relation_closed: "R \<in> L_class"
proof -
  have fo: "first_order (\<lambda>M e. \<exists>x \<in> M. \<exists>y \<in> M. e 0=\<langle>x,y\<rangle> \<and> code_less M x y)" by synthesize_formula
  show ?thesis unfolding description_relation_def
    by (rule constructible.relation_set_closed[where P="\<lambda>M x y _. code_less M x y" and g="\<lambda>_. k", OF fo description_space_closed[OF ordinal] description_space_closed[OF ordinal]])
       (use ordinal_in_L[OF ordinal] in auto)
qed

lemma relation_iff:
  "(s,t) \<in> coded_rel R \<longleftrightarrow> s \<in> elts D \<and> t \<in> elts D \<and> (inv encode_description s,inv encode_description t) \<in> description_order"
proof -
  have inv: "inv encode_description (encode_description c) = c" for c
    by (rule inv_f_f) (simp add: inj_def)
  have "code_less L_class s t = ((inv encode_description s,inv encode_description t) \<in> description_order)"
    if "s \<in> elts D" "t \<in> elts D"
    by (rule domainE[OF that(1)], rule domainE[OF that(2)]) (simp add: code_less_iff inv)
  then show ?thesis by (auto simp: description_relation_def)
qed

lemma wellorder: "wf (coded_rel R)" "trans (coded_rel R)" "total_on (elts D) (coded_rel R)"
proof -
  show "wf (coded_rel R)" by (rule wf_subset[OF wf_inv_image[OF wf_descriptions, where f="inv encode_description"]])
    (rule subrelI, subst (asm) relation_iff, simp add: in_inv_image)
  show "trans (coded_rel R)" by (rule transI) (simp only: relation_iff, meson transD[OF trans_descriptions])
  have "inj_on (inv encode_description) (elts D)" by (subst elts_description_space, rule inj_on_subset[OF inj_on_inv_into]) auto
  then show "total_on (elts D) (coded_rel R)" unfolding total_on_def
    using total_descriptions[unfolded total_on_def] by (simp only: relation_iff inj_on_def) blast
qed

sublocale C: constructible_wf_relation D R
  by (unfold_locales; fact description_space_closed[OF ordinal] relation_closed wellorder)

abbreviation type_of where "type_of \<equiv> ordertype (elts D) (coded_rel R)"
lemmas type_ordinal = wf_Ord_ordertype[OF wellorder(1,2)]
lemmas ranks = ordermap_bij[OF wellorder(1,3) small_elts]
lemmas graph = C.ordermap_constructible[OF wellorder(2)]

lemma space_le_type: "L_lepoll D type_of"
  unfolding L_lepoll_iff_injection[OF description_space_closed[OF ordinal] ordinal_in_L[OF type_ordinal]]
  by (intro exI[of _ C.collapse]) (use ranks[unfolded bij_betw_def] graph in auto)

end

lemma list_below_limit:
  assumes "Limit k" "list.set xs \<subseteq> elts k"
  obtains a where "a \<in> elts k" "list.set xs \<subseteq> elts a"
proof -
  have "\<exists>a \<in> elts k. list.set xs \<subseteq> elts a" using assms(2)
  proof (induction xs)
    case Nil then show ?case using assms(1) unfolding Limit_def by auto
  next
    case (Cons x xs)
    then obtain a where a: "a \<in> elts k" "list.set xs \<subseteq> elts a" and x: "x \<in> elts k" by auto
    have s: "succ x \<in> elts k" using x succ_in_Limit_iff[OF assms(1)] by blast
    show ?case
    proof (cases rule: Ord_linear_le[OF Ord_in_Ord[OF Limit_is_Ord[OF assms(1)] a(1)] Ord_in_Ord[OF Limit_is_Ord[OF assms(1)] s]])
      assume "a \<le> succ x" with a s show ?thesis by (intro bexI[of _ "succ x"]) (auto simp: less_eq_V_def)
    next
      assume "succ x \<le> a" with a show ?thesis by (intro bexI[of _ a]) (auto simp: less_eq_V_def)
    qed
  qed
  with that show thesis by blast
qed

context ordered_descriptions
begin

lemma words_le_space:
  assumes "Limit k" "\<omega> \<le> k"
  shows "L_lepoll (words k) D"
proof -
  let ?P = "\<lambda>M t z (g::nat\<Rightarrow>V). \<exists>a \<in> M. \<exists>n \<in> M. code_parts M z a n t"
  have fo: "first_order (\<lambda>M e. \<exists>x \<in> M. \<exists>y \<in> M. e 0=\<langle>x,y\<rangle> \<and> ?P M x y (e \<circ> Suc))" by synthesize_formula
  have cl: "relation_set (words k) D (\<lambda>x y. ?P L_class x y (\<lambda>_.k)) \<in> L_class"
    by (rule constructible.relation_set_closed[OF fo words_closed[OF ordinal_in_L[OF ordinal]] description_space_closed[OF ordinal]])
       (use ordinal_in_L[OF ordinal] in auto)
  show ?thesis
  proof (rule L_lepollI[OF cl], unfold labels_def, intro conjI)
    show "\<forall>t \<in> elts (words k). \<exists>z \<in> elts D. ?P L_class t z (\<lambda>_.k)"
    proof
      fix t assume "t \<in> elts (words k)"
      then obtain ds where ds: "list.set ds \<subseteq> elts k" "t=tuple_code ds" by (auto simp: elts_words)
      have "list.set (ord_of_nat (length ds)#ds) \<subseteq> elts k" using ds(1) assms(2) by (auto intro: vsubsetD)
      then obtain a where a: "a \<in> elts k" "list.set (ord_of_nat (length ds)#ds) \<subseteq> elts a" by (rule list_below_limit[OF assms(1)])
      have ad: "admissible (a,ds)" using a Ord_in_Ord[OF ordinal] by (auto simp: admissible_def)
      let ?z = "encode_description (a,ds)"
      have "?z \<in> elts D" by (rule domainI[OF a(1) ad]) (use a(2) in simp)
      moreover have "?P L_class t ?z (\<lambda>_.k)" using code_parameters[OF ad] constructible.code_parts_iff[OF code_parameters(1-3)[OF ad]] ad ds(2)
        by (intro bexI[of _ a] bexI[of _ "ord_of_nat (length ds)"]) auto
      ultimately show "\<exists>z \<in> elts D. ?P L_class t z (\<lambda>_.k)" by blast
    qed
    show "\<forall>z \<in> elts D. \<forall>x \<in> elts (words k). \<forall>y \<in> elts (words k).
       ?P L_class x z (\<lambda>_.k) \<and> ?P L_class y z (\<lambda>_.k) \<longrightarrow> x=y"
      unfolding code_parts_def by (intro ballI impI, elim conjE bexE, hypsubst, simp_all)
  qed
qed

lemma predecessorE:
  assumes "z \<in> elts D" "z=encode_description (a,ds)" "\<langle>u,z\<rangle> \<in> elts R"
  obtains b es where "u=encode_description (b,es)" "b \<in> elts (succ a)"
    "list.set es \<subseteq> elts b" "ord_of_nat (length es) \<in> elts b" "Ord b" "b \<le> a"
proof -
  have "u \<in> elts D" "code_less L_class u z" using assms(3) unfolding description_relation_def by simp_all
  then obtain b es where u: "u=encode_description (b,es)" and b: "admissible (b,es)" "ord_of_nat (length es) \<in> elts b"
    by (elim domainE) blast
  have a: "admissible (a,ds)" using assms(1,2) by (auto simp: short_descriptions_def)
  from code_less_iff[OF b(1) a] \<open>code_less L_class u z\<close> u assms(2)
  have "b=a \<or> b<a" using a b(1) by (auto simp: admissible_def Ord_mem_iff_lt)
  with b a have "b \<in> elts (succ a)" "b \<le> a" by (auto simp: admissible_def Ord_mem_iff_lt intro: vsubsetD[OF less_imp_le])
  then show thesis using that[OF u _ _ b(2)] b(1) by (simp add: admissible_def)
qed

lemma rank_le_words:
  assumes "z \<in> elts D" "z=encode_description (a,ds)" "Ord a"
  shows "L_lepoll (C.collapse z) (words (succ a))"
proof -
  let ?A = "C.collapse z" and ?B = "words (succ a)" and ?G = "VLambda D C.collapse"
  let ?P = "\<lambda>M i w g. \<exists>u \<in> M. \<exists>b \<in> M. \<exists>n \<in> M. \<exists>t \<in> M.
     code_parts M u b n t \<and> w=\<langle>b,t\<rangle> \<and> \<langle>u,i\<rangle> \<in> elts (g 0)"
  have fo: "first_order (\<lambda>M e. \<exists>x \<in> M. \<exists>y \<in> M. e 0=\<langle>x,y\<rangle> \<and> ?P M x y (e \<circ> Suc))"
    by (simp only: comp_apply; synthesize_formula)
  have rk: "Ord ?A" by (rule wf_Ord_ordermap[OF wellorder(1,2)])
  have cl: "relation_set ?A ?B (\<lambda>x y. ?P L_class x y (\<lambda>_.?G)) \<in> L_class"
    by (rule constructible.relation_set_closed[OF fo ordinal_in_L[OF rk] words_closed[OF ordinal_in_L[OF Ord_succ[OF assms(3)]]]])
       (use graph in auto)
  have covers: "\<exists>w \<in> elts ?B. ?P L_class i w (\<lambda>_.?G)" if "i \<in> elts ?A" for i
  proof -
    from that[unfolded C.collapse_elts] obtain u where u: "u \<in> elts D" "\<langle>u,z\<rangle> \<in> elts R" "i=C.collapse u" by blast
    obtain b es where e: "u=encode_description (b,es)" "b \<in> elts (succ a)" "list.set es \<subseteq> elts b" "Ord b" "b \<le> a"
      by (rule predecessorE[OF assms(1,2) u(2)]) blast
    have ad: "admissible (b,es)" using e by (simp add: admissible_def)
    have "tuple_code (b#es) \<in> elts ?B" unfolding elts_words by (rule imageI) (use e in \<open>auto simp: lists_eq_set less_eq_V_def\<close>)
    moreover have "?P L_class i (tuple_code (b#es)) (\<lambda>_.?G)"
    proof (rule bexI[of _ u], rule bexI[of _ b], rule bexI[of _ "ord_of_nat (length es)"], rule bexI[of _ "tuple_code es"])
      show "code_parts L_class u b (ord_of_nat (length es)) (tuple_code es) \<and>
         tuple_code (b#es)=\<langle>b,tuple_code es\<rangle> \<and> \<langle>u,i\<rangle> \<in> elts ?G"
        using u e(1) ad constructible.code_parts_iff[OF code_parameters(1-3)[OF ad]] by (auto simp: VLambda_row)
    qed (use code_parameters[OF ad] e(1) in auto)
    ultimately show ?thesis by blast
  qed
  have unique: "i=j" if "?P L_class i w (\<lambda>_.?G)" "?P L_class j w (\<lambda>_.?G)" for i j w
  proof -
    have part: "\<exists>es. t=tuple_code es \<and> u=encode_description (b,es)"
      if "code_parts L_class u b n t" "b \<in> L_class" "n \<in> L_class" "t \<in> L_class" for u b n t
      using constructible.code_parts_iff[OF that(2-4)] that(1) by blast
    have row: "i=C.collapse u" if "\<langle>u,i\<rangle> \<in> elts ?G" for u i
      using that by (auto simp: VLambda_row)
    have "\<exists>b es. w=\<langle>b,tuple_code es\<rangle> \<and> i=C.collapse (encode_description (b,es))"
      if pred: "?P L_class i w (\<lambda>_.?G)" for i
    proof -
      obtain u b n t where p: "code_parts L_class u b n t" "b \<in> L_class" "n \<in> L_class" "t \<in> L_class"
        "w=\<langle>b,t\<rangle>" "\<langle>u,i\<rangle> \<in> elts ?G" using pred by blast
      from part[OF p(1-4)] p(5) row[OF p(6)] show ?thesis by blast
    qed
    from this[OF that(1)] this[OF that(2)] show ?thesis by auto
  qed
  show ?thesis by (rule L_lepollI[OF cl]) (use covers unique in \<open>unfold labels_def, blast\<close>)
qed

end

lemma (in ordered_descriptions) finite_rank:
  assumes "z \<in> elts D" "z=encode_description (a,ds)" "a \<in> elts \<omega>"
  shows "finite (elts (C.collapse z))"
proof -
  obtain n where a: "a = ord_of_nat n" using assms(3) by (auto simp: elts_\<omega>)
  let ?S = "elts (succ a) \<times> {es. list.set es \<subseteq> elts a \<and> length es \<le> n}"
  have fin: "finite ?S" using finite_Ord_omega[OF assms(3)] by (simp add: finite_lists_length_le)
  have "{u \<in> elts D. \<langle>u,z\<rangle> \<in> elts R} \<subseteq> encode_description ` ?S"
  proof
    fix u assume "u \<in> {u \<in> elts D. \<langle>u,z\<rangle> \<in> elts R}"
    then have "\<langle>u,z\<rangle> \<in> elts R" by simp
    obtain b es where e: "u=encode_description (b,es)" "b \<in> elts (succ a)" "list.set es \<subseteq> elts b"
      "ord_of_nat (length es) \<in> elts b" "Ord b" "b \<le> a" by (rule predecessorE[OF assms(1,2) \<open>\<langle>u,z\<rangle>\<in>elts R\<close>])
    have "ord_of_nat (length es) \<le> a" by (rule order_trans[OF less_imp_le[OF OrdmemD[OF e(5,4)]] e(6)])
    then have "length es \<le> n" by (simp only: a ord_of_nat_mono_iff)
    then have "(b,es) \<in> ?S" using e(2,3) e(6)[unfolded less_eq_V_def] by blast
    then show "u \<in> encode_description ` ?S" unfolding e(1) by (rule imageI)
  qed
  then show ?thesis unfolding C.collapse_elts by (intro finite_imageI finite_subset[OF _ finite_imageI[OF fin]])
qed

text \<open>If the order type exceeds the given ordinal, take the description
  at that rank. Its predecessors have bounds at most its own bound, so
  prefixing each predecessor word by its bound codes all those predecessors
  over a smaller alphabet. This gives the decrease for ordinal induction.\<close>

theorem words_le_infinite_ordinal:
  assumes "Ord k" "\<omega> \<le> k"
  shows "L_lepoll (words k) k"
  using assms
proof (induction k rule: eps_induct)
  case (step k)
  interpret W: ordered_descriptions k by unfold_locales fact
  have k: "k \<in> L_class" by (rule ordinal_in_L[OF step.prems(1)])
  show ?case
  proof (cases rule: Ord_cases[OF step.prems(1)])
    assume "k=0" with step.prems(2) show ?thesis by simp
  next
    fix a assume a: "Ord a" "succ a=k"
    have ak: "a \<in> elts k" using a(2) by auto
    have inf: "\<omega> \<le> a" using step.prems(2) a succ_in_Limit_iff[OF Limit_omega, of a]
      by (metis Ord_not_le Ord_\<omega> Ord_mem_iff_lt Ord_succ)
    have A: "a \<in> L_class" by (rule ordinal_in_L[OF a(1)])
    have "L_lepoll k a" using L_lepoll_succ[OF a(1) inf] a(2) by simp
    then have w: "L_lepoll (words k) (words a)" by (rule L_lepoll_words_mono[OF k A])
    have "L_lepoll (words k) a" by (rule L_lepoll_trans[OF words_closed[OF k] words_closed[OF A] A w step.IH[OF ak a(1) inf]])
    then show ?thesis by (rule L_lepoll_trans[OF words_closed[OF k] A k _ L_lepoll_subset[OF A k]])
      (use ak step.prems(1) in \<open>auto intro: Ord_trans\<close>)
  next
    assume lim: "Limit k"
    have D: "W.D \<in> L_class" by (rule description_space_closed[OF step.prems(1)])
    have T: "W.type_of \<in> L_class" by (rule ordinal_in_L[OF W.type_ordinal])
    show ?thesis
    proof (cases "W.type_of \<le> k")
      case True
      have "L_lepoll W.D k" by (rule L_lepoll_trans[OF D T k W.space_le_type L_lepoll_subset[OF T k True]])
      then show ?thesis by (rule L_lepoll_trans[OF words_closed[OF k] D k W.words_le_space[OF lim step.prems(2)]])
    next
      case False
      then have "k \<in> elts W.type_of" using Ord_not_le[OF W.type_ordinal step.prems(1)] Ord_mem_iff_lt[OF step.prems(1) W.type_ordinal] by simp
      then obtain z where z: "z \<in> elts W.D" "k=W.C.collapse z" using ordermap_surj by blast
      obtain a ds where d: "z=encode_description (a,ds)" "a \<in> elts k" "admissible (a,ds)" by (rule W.domainE[OF z(1)]) blast
      have oa: "Ord a" by (rule Ord_in_Ord[OF step.prems(1) d(2)])
      have sa: "succ a \<in> elts k" by (simp add: succ_in_Limit_iff[OF lim] d)
      have inf: "\<omega> \<le> a"
      proof (rule ccontr)
        assume "\<not> \<omega> \<le> a"
        then have "a \<in> elts \<omega>" by (simp add: Ord_mem_iff_lt oa Ord_not_le)
        from W.finite_rank[OF z(1) d(1) this] z(2) have "finite (elts k)" by simp
        then have "finite (elts \<omega>)" by (rule finite_subset[rotated]) (use step.prems(2) in \<open>simp add: less_eq_V_def\<close>)
        with infinite_\<omega> show False by contradiction
      qed
      have s: "succ a \<in> L_class" by (rule ordinal_in_L[OF Ord_succ[OF oa]])
      have ins: "\<omega> \<le> succ a" using inf by (auto simp: less_eq_V_def)
      have w: "L_lepoll (words (succ a)) (succ a)" by (rule step.IH[OF sa Ord_succ[OF oa] ins])
      have "L_lepoll k (words (succ a))" using W.rank_le_words[OF z(1) d(1) oa] z(2) by simp
      then have "L_lepoll k (succ a)" by (rule L_lepoll_trans[OF k words_closed[OF s] s _ w])
      then have "L_lepoll (words k) (words (succ a))" by (rule L_lepoll_words_mono[OF k s])
      then have "L_lepoll (words k) (succ a)" by (rule L_lepoll_trans[OF words_closed[OF k] words_closed[OF s] s _ w])
      then show ?thesis by (rule L_lepoll_trans[OF words_closed[OF k] s k _ L_lepoll_subset[OF s k less_imp_le[OF OrdmemD[OF step.prems(1) sa]]]])
    qed
  qed
qed

end
