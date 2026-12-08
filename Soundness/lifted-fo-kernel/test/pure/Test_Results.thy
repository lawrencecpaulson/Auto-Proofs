(*
 * Copyright (c) 2026 Apple Inc. All rights reserved.
 *
 * See LICENSE_BSD3 for license information.
 *
 * SPDX-License-Identifier: BSD-3-Clause
 *)

theory Test_Results
  imports Pure
begin

text \<open>
  Calls of \<^ML>\<open>Thm.biresolution\<close>, \<^ML>\<open>Thm.bicompose\<close>,
  \<^ML>\<open>Thm.assumption\<close> and \<^ML>\<open>Thm.flexflex_rule\<close> whose unifiers
  do not come from the trusted lifted first-order unifier: Huet's algorithm with
  several unifiers, flex-flex pairs, unifiers below parameters, renaming of bound
  variables, flattening, match mode, beta redexes in the state.  Every case prints
  its results in full (raw proposition with bound names, raw flex-flex pairs in
  order, maxidx, sort hypotheses, number of hypotheses and premises).  The output
  should agree with the unpatched results, apart from beta redexes that the
  trusted theorem normalizer may contract.
\<close>

typedecl i
axiomatization a b c :: i and H :: "i \<Rightarrow> prop" and K :: "i \<Rightarrow> i \<Rightarrow> prop"
  where gax: "PROP F b"
    and kax: "\<And>x. PROP K x x"
axiomatization f :: "i \<Rightarrow> i"

axiomatization M :: "(i \<Rightarrow> i) \<Rightarrow> i \<Rightarrow> prop" and N :: "(i \<Rightarrow> i) \<Rightarrow> (i \<Rightarrow> i) \<Rightarrow> prop"
  where etl: "PROP M (\<lambda>y. f y) (F b)"
    and etr: "PROP M f (F b)"
    and same: "PROP N g g"

axiomatization J :: "(i \<Rightarrow> i) \<Rightarrow> prop" and P :: "'a \<Rightarrow> prop" and L :: "i \<Rightarrow> i \<Rightarrow> i \<Rightarrow> prop"
  where eho: "PROP Q a \<Longrightarrow> PROP K a a"
    and ffr: "PROP F (x::i) \<Longrightarrow> PROP K x c"
    and rn: "PROP H y \<Longrightarrow> PROP J (\<lambda>y. c)"
    and eqi: "(PROP A \<Longrightarrow> PROP B) \<Longrightarrow> (PROP B \<Longrightarrow> PROP A) \<Longrightarrow> (PROP A \<equiv> PROP B)"
    and pol: "PROP G (z::'a) b"
    and lft: "PROP R b \<Longrightarrow> PROP L u v u"
    and rb: "(\<And>y. PROP H y) \<Longrightarrow> PROP J (\<lambda>y. gg (hh y))"
    and rv: "PROP H y \<Longrightarrow> PROP J (\<lambda>y. gg (hh y))"

ML \<open>
local
  val ctxt = Proof_Context.set_mode Proof_Context.mode_schematic @{context};
  fun out s =
    (case getenv "LFO_TEST_OUT" of "" => writeln s | f => File.append (Path.explode f) (s ^ "\n"));
  val raw = ML_Syntax.print_term;
  fun show th =
    "  prop " ^ raw (Thm.prop_of th) ^
    "\n  tpairs [" ^ commas (map (fn (t, u) => raw t ^ " =?= " ^ raw u) (Thm.tpairs_of th)) ^ "]" ^
    "\n  maxidx " ^ string_of_int (Thm.maxidx_of th) ^ " shyps " ^
    commas (map (Syntax.string_of_sort ctxt #> YXML.parse_body #> XML.content_of) (Thm.shyps_of th)) ^
    " hyps " ^ string_of_int (length (Thm.hyps_of th)) ^
    " prems " ^ string_of_int (Thm.nprems_of th);
in
fun sprop s = Thm.cterm_of ctxt (Syntax.read_prop ctxt s);
fun results name ths =
  let val ths = Seq.list_of (Seq.take 6 ths) in
    out ("case " ^ name ^ ": " ^ string_of_int (length ths) ^ " results");
    List.app (out o show) ths;
    ths
  end;
end;

val res = fn rl => fn st => Thm.biresolution NONE false [(false, rl)] 1 st;
val eres = fn rl => fn st => Thm.biresolution NONE false [(true, rl)] 1 st;

(*Huet, several unifiers*)
val _ = results "res HO multi" (res @{thm gax} (Goal.init @{cprop "PROP K a b"}));
(*flex-flex residual*)
val r_ff = results "res flexflex" (res @{thm gax} (Goal.init (sprop "PROP ?H a")));
(*below parameters: ?F x b against K x b is no pattern*)
val _ = results "res HO below params" (res @{thm gax} (Goal.init @{cprop "\<And>x. PROP K x b"}));
val _ = results "res HO below params and assumptions"
  (res @{thm ffr} (Goal.init @{cprop "\<And>x. PROP H x \<Longrightarrow> PROP K (f x) c"}));
(*eres: HO major premise, several unifiers; flex-flex*)
val _ = results "eres HO multi" (eres @{thm eho} (Goal.init @{cprop "PROP K b a \<Longrightarrow> PROP K a a"}));
val _ = results "eres flexflex" (eres @{thm eho} (Goal.init (sprop "PROP ?A b \<Longrightarrow> PROP K a a")));
val _ = results "eres HO below params, deletes the assumption"
  (eres @{thm eho} (Goal.init @{cprop "\<And>x. PROP H x \<Longrightarrow> PROP K b a \<Longrightarrow> PROP H a \<Longrightarrow> PROP K a a"}));
(*assumption: HO unifier, several; flex-flex*)
val _ = results "assumption HO multi" (Thm.assumption NONE 1 (Goal.init (sprop "PROP K a b \<Longrightarrow> PROP ?F b")));
val _ = results "assumption HO below params"
  (Thm.assumption NONE 1 (Goal.init (sprop "\<And>x. PROP K x b \<Longrightarrow> PROP ?F x b")));
val _ = results "assumption flexflex" (Thm.assumption NONE 1 (Goal.init (sprop "PROP ?A a \<Longrightarrow> PROP ?B b")));
(*flexflex_rule: smashing; a second pair that becomes trivial*)
val _ = results "flexflex_rule" (Thm.flexflex_rule NONE (hd r_ff));
val st2 = res @{thm eqi} (Goal.init (sprop "PROP ?H a \<equiv> PROP ?H c")) |> Seq.hd;
val r2 = results "assumption flexflex, a subgoal left" (Thm.assumption NONE 1 st2) |> hd;
val r3 = results "assumption, inherited tpairs" (Thm.assumption NONE 1 r2);
val _ = results "flexflex_rule, inherited" (Seq.maps (Thm.flexflex_rule NONE) (Seq.of_list r3));
(*rename_bvars renames the rule Var ?y, which occurs only in the new premise, after the
  bound y*)
val _ = results "res rename_bvars" (res @{thm rn} (Goal.init @{cprop "PROP J (\<lambda>z. c)"}));
(*the same, in a call outside the fast path (Huet): bound names and a rule Var that occurs
  only in the new premise*)
val _ = results "res HO rename_bvars, bound names" (res @{thm rb} (Goal.init @{cprop "PROP J (\<lambda>z. f z)"}));
val _ = results "res HO rename_bvars, isolated Var" (res @{thm rv} (Goal.init @{cprop "PROP J (\<lambda>z. f z)"}));
(*the instantiation puts parameters at the end of a premise (the unpatched kernel flattens first)*)
val _ = results "res flatten before instantiation"
  (res @{thm eqi} (Goal.init @{cprop "(\<And>x. PROP H x) \<equiv> PROP K a a"}));
(*type instantiation and HO*)
val _ = results "res polymorphic HO" (res @{thm pol} (Goal.init @{cprop "PROP K a b"}));
(*lifted HO with several Vars*)
val _ = results "res lifted HO" (res @{thm lft} (Goal.init @{cprop "\<And>x y. PROP L x y x"}));
(*non-lifted bicompose (as in Drule.compose), match mode*)
val _ = results "bicompose non-lifted"
  (Thm.bicompose NONE {flatten = true, match = false, incremented = false}
    (false, @{thm gax}, 0) 1 (Goal.init @{cprop "PROP K a b"}));
val _ = results "res match HO" (Thm.biresolution NONE true [(false, @{thm gax})] 1 (Goal.init @{cprop "PROP K a b"}));
val _ = results "res match, state instantiated (dropped)"
  (Thm.biresolution NONE true [(false, @{thm kax})] 1 (Goal.init (sprop "PROP K ?u a")));
(*beta redexes in the state: in the composed subgoal and in another one*)
val st_beta =
  Thm.instantiate (TVars.empty, Vars.make [((("Z", 0), @{typ "i \<Rightarrow> prop"}), @{cterm "\<lambda>x. PROP K x b"})])
    (Goal.init (sprop "PROP ?Z a \<Longrightarrow> PROP ?Z c"));
val _ = results "res beta redex in state" (res @{thm gax} st_beta);
(*eta: the instantiated rule has an abstraction where the state has none, and vice versa;
  the flex-flex pair makes the two sides differ beyond eta*)
val _ = results "res eta, abstraction in the rule" (res @{thm etl} (Goal.init (sprop "PROP M f (?H a)")));
val _ = results "res eta, abstraction in the state"
  (res @{thm etr} (Goal.init (sprop "PROP M (\<lambda>y. f y) (?H a)")));
(*duplicate flex-flex pairs: two inherited pairs become equal when ?P := ?O; the
  instantiated state keeps both*)
val st_dup =
  Goal.init (sprop "PROP K (?P a) (?Q b) &&& PROP K (?O a) (?Q b) &&& PROP N ?P ?O")
  |> Goal.conjunction_tac 1 |> Seq.hd |> res @{thm kax} |> Seq.hd |> res @{thm kax} |> Seq.hd;
val _ = results "res duplicate flex-flex pairs" (res @{thm same} st_dup);
\<close>

end
