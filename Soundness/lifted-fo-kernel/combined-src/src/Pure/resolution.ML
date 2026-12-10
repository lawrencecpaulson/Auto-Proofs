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

fun run_attempt (Proven th) = Seq.single th
  | run_attempt (Needs_HO {context, env, pairs, resume}) =
      let
        fun result candidate =
          resume candidate
          handle exn =>
            if Exn.is_interrupt exn then Exn.reraise exn
            else NONE;
      in Seq.map_filter result (Unify.unifiers (context, env, pairs)) end
  | run_attempt (Needs_Smash {context, env, pairs, resume}) =
      let
        fun result candidate =
          resume candidate
          handle exn =>
            if Exn.is_interrupt exn then Exn.reraise exn
            else NONE;
      in Seq.map_filter result (Unify.smash_unifiers context pairs env) end;

fun assumption opt_ctxt i state =
  Seq.maps run_attempt (Kernel_Thm.assumption_attempt opt_ctxt i state);

fun bicompose opt_ctxt flags arg i state =
  Seq.maps run_attempt (Kernel_Thm.bicompose_attempt opt_ctxt flags arg i state);

fun biresolution opt_ctxt match brules i state =
  Seq.maps run_attempt (Kernel_Thm.biresolution_attempt opt_ctxt match brules i state);

fun flexflex_rule opt_ctxt th =
  Seq.maps run_attempt (Kernel_Thm.flexflex_attempt opt_ctxt th);

fun tha RSN (i, thb) =
  (case Seq.chop 2 (biresolution NONE false [(false, tha)] i thb) of
    ([th], _) => solve_constraints th
  | ([], _) => raise THM ("RSN: no unifiers", i, [tha, thb])
  | _ => raise THM ("RSN: multiple unifiers", i, [tha, thb]));

fun tha RS thb = tha RSN (1, thb);

end;

local structure Pervasive: PERVASIVE_THM = Thm in open Pervasive end;
