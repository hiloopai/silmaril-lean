module

public import Silmaril.Logic.Lem.Shallow.Batch
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Original recursive clause and the library operations it uses

Lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd, Bool 35–40,
List 317–327 and 395–401, Cmm 266–268 and 282–298. The import
lines and three nominal wrappers are fixtures. See NOTICES/Lem/LICENSE.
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
set_option maxRecDepth 20000

def inputs := lem_files% [
  "bool.lem" => "val (&&) [`and`] : bool -> bool -> bool
let (&&) b1 b2 = match (b1, b2) with
  | (true, true) -> true
  | _ -> false
end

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
type action = Action of bool
type pre_execution = Pre of bool
type execution_witness = Witness of bool
type relation_list = list (string * set (action * action))

type complete_execution = (pre_execution * execution_witness * relation_list)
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
