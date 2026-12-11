module

public import Silmaril.Logic.Lem.Shallow.Batch
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Original recursive clause and the library operations it uses

Lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd, Bool 35–43,
List 317–327 and 395–401, Cmm 174–298. The import
lines are fixtures. See NOTICES/Lem/LICENSE.
-/

/- Cmm excerpt

Mark Batty
Scott Owens
Jean Pichon
Susmit Sarkar
Peter Sewell

This file is copyright 2011, 2012 by the above authors.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions
are met:
1. Redistributions of source code must retain the above copyright
notice, this list of conditions and the following disclaimer.
2. Redistributions in binary form must reproduce the above copyright
notice, this list of conditions and the following disclaimer in the
documentation and/or other materials provided with the distribution.
3. The names of the authors may not be used to endorse or promote
products derived from this software without specific prior written
permission.

THIS SOFTWARE IS PROVIDED BY THE AUTHORS ``AS IS'' AND ANY EXPRESS
OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED
WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
ARE DISCLAIMED. IN NO EVENT SHALL THE AUTHORS BE LIABLE FOR ANY
DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE
GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS
INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHE
IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR
OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN
IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Cmm
open scoped Shallow
set_option maxRecDepth 65000

def inputs := lem_files% [
  "bool.lem" => "val (&&) [`and`] : bool -> bool -> bool
let (&&) b1 b2 = match (b1, b2) with
  | (true, true) -> true
  | _ -> false
end

declare hol      target_rep function (&&) = infix right_assoc 0 `/\\`\x20
declare ocaml    target_rep function (&&) = infix `&&`
declare isabelle target_rep function (&&) = infix `\\<and>`
",
  "list.lem" => "open import Bool
val foldl : forall 'a 'b. ('a -> 'b -> 'a) -> 'a -> list 'b -> 'a (* originally foldl *)

let rec foldl f b l = match l with
  | []      -> b
  | x :: xs -> foldl f (f b x) xs
end
declare termination_argument foldl = automatic

declare hol      target_rep function foldl = `FOLDL`
declare ocaml    target_rep function foldl = `List.fold_left`
declare isabelle target_rep function foldl = `List.foldl`
val all : forall 'a. ('a -> bool) -> list 'a -> bool (* originally for_all *)
let all P l = foldl (fun r e -> P e && r) true l

declare hol      target_rep function all = `EVERY`
declare ocaml    target_rep function all = `List.for_all`
declare isabelle target_rep function all P l = (forall (x IN (`set` l)). P x)
declare coq      target_rep function all = `List.forallb`\x20
",
  "cmm.lem" => "open import List
type aid = string
type program = nat

type tid_ocaml 't = Tid_ocaml of 't
type location_ocaml 'l = Loc_ocaml of 'l
type cvalue_ocaml 'c = Cvalue_ocaml of 'c


type tid_hol = Tid_hol of nat
type location_hol = Loc_hol of nat
type cvalue_hol = Cvalue_hol of nat


type tid
declare ocaml target_rep type tid = tid_ocaml string
declare hol target_rep type tid = tid_hol

type location
declare ocaml target_rep type location = location_ocaml string
declare hol target_rep type location = location_hol

type cvalue
declare ocaml target_rep type cvalue = location_ocaml string
declare hol target_rep type cvalue = location_hol



type memory_order =
  | NA
  | Seq_cst
  | Relaxed
  | Release
  | Acquire
  | Consume
  | Acq_rel

type lock_outcome =
    Locked
  | Blocked

type action =
  | Lock of aid * tid * location * lock_outcome
  | Unlock of aid * tid * location
  | Load of aid * tid * memory_order * location * cvalue
  | Store of aid * tid * memory_order * location * cvalue
  | RMW of aid * tid * memory_order * location * cvalue * cvalue
  | Fence of aid * tid * memory_order
  | Blocked_rmw of aid * tid * location
(*
  | Create of aid * tid * location
  | Kill of aid * tid * location
*)

(*********************************************** *)
(*  - 2.2 - Execution records *)
(*********************************************** *)

type location_kind =
    Mutex
  | Non_Atomic
  | Atomic

type pre_execution =
  <|  actions : set (action);
      threads : set (tid);
      lk      : location -> location_kind;
      sb      : set (action * action) ;
      asw     : set (action * action) ;
      dd      : set (action * action) ;
  |>

type order_kind =
     Global_order
   | Per_location_order

type relation_usage_flags =
  <|  rf_flag  : bool;
      mo_flag  : bool;
      sc_flag  : bool;
      lo_flag  : bool;
      ao_flag  : bool;
      tot_flag : bool;  |>

type execution_witness =
  <|  rf      : set (action * action);
      mo      : set (action * action);
      sc      : set (action * action);
      lo      : set (action * action);
      ao      : set (action * action);
      tot     : set (action * action);
 |>

type relation_list = list (string * set (action * action))

type complete_execution = (pre_execution * execution_witness * relation_list)

type observable_execution = (pre_execution * execution_witness)

type program_behaviours =
    Defined of set (observable_execution)
  | Undefined

type rf_observable_execution = (pre_execution * set (action * action))

type rf_program_behaviours =
    rf_Defined of set (rf_observable_execution)
  | rf_Undefined

type named_predicate_tree =
    Leaf of (complete_execution -> bool)
  | Node of list (string * named_predicate_tree)


val named_predicate_tree_measure : forall. named_predicate_tree -> nat
let {coq} named_predicate_tree_measure t =
  match t with
    | Leaf _ -> 0
    | Node l -> 1 + length l
  end

let rec apply_tree pred_tree X =
  match pred_tree with
    | Leaf p -> p X
    | Node l -> List.all (fun (name, branch) -> apply_tree branch X) l
  end
"]

end Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Cmm
