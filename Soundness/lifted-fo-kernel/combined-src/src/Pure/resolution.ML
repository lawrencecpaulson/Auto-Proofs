(*
 * Copyright (c) 2026 Apple Inc. All rights reserved.
 * Copyright (c) 1986-2026 University of Cambridge,
 *   Technische Universitaet Muenchen, and contributors.
 *
 * Parts of this file are derived from src/Pure/thm.ML.
 *
 * SPDX-License-Identifier: BSD-3-Clause
 *)

(*  Title:      Pure/resolution.ML

Higher-order resolution outside the theorem kernel.  The kernel returns
prepared unification problems; it checks higher-order candidates and
constructs the resolvents itself.
*)

structure Kernel_Thm = Thm;

structure Thm =
struct
open Kernel_Thm;

(*A failed derivation simply rejects that untrusted candidate.  Interrupts
  must retain their ordinary meaning.*)
fun derive args =
  SOME (Derived_Resolution.derive args)
  handle exn => if Exn.is_interrupt exn then Exn.reraise exn else NONE;

fun run_attempt (Proven th) = Seq.single th
  | run_attempt (Needs_HO {context, env, pairs, resume}) =
      let
        fun result candidate =
          resume candidate
          handle exn =>
            if Exn.is_interrupt exn then Exn.reraise exn
            else NONE;
      in Seq.map_filter result (Unify.unifiers (context, env, pairs)) end
  | run_attempt (Needs_HO_Derived {context, env, pairs, make_args}) =
      let
        fun result candidate = derive (make_args candidate);
      in Seq.map_filter result (Unify.unifiers (context, env, pairs)) end;

fun assumption opt_ctxt i state =
  Seq.maps run_attempt (Kernel_Thm.assumption_attempt opt_ctxt i state);

fun bicompose opt_ctxt flags arg i state =
  Seq.maps run_attempt (Kernel_Thm.bicompose_attempt opt_ctxt flags arg i state);

fun biresolution opt_ctxt match brules i state =
  Seq.maps run_attempt (Kernel_Thm.biresolution_attempt opt_ctxt match brules i state);

fun flexflex_rule opt_ctxt th =
  let
    val th' = solve_constraints th;
    val tpairs = tpairs_of th';
    val context =
      (case opt_ctxt of
        SOME ctxt => Context.Proof ctxt
      | NONE => Context.Theory (theory_of_thm th'));
    fun result env =
      if Envir.is_empty env andalso not (exists (op aconv) tpairs) then SOME th'
      else derive (Flexflex {context = context, th = th', env = env});
  in
    Seq.map_filter result
      (Unify.smash_unifiers context tpairs (Envir.empty (maxidx_of th')))
  end;

fun tha RSN (i, thb) =
  (case Seq.chop 2 (biresolution NONE false [(false, tha)] i thb) of
    ([th], _) => solve_constraints th
  | ([], _) => raise THM ("RSN: no unifiers", i, [tha, thb])
  | _ => raise THM ("RSN: multiple unifiers", i, [tha, thb]));

fun tha RS thb = tha RSN (1, thb);

end;

structure Basic_Thm: BASIC_THM = Thm;
open Basic_Thm;
