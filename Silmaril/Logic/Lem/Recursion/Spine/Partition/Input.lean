module

public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # The recursive partition and its nominal datatype from Either -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Partition
open scoped Shallow
set_option maxRecDepth 40000

/-- Excerpts from list.lem line 34 and either.lem lines 13–32 and
128–143 at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. The only
source import used here is List. See NOTICES/Lem/LICENSE. -/
def inputs := lem_files% [
  "list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a",
  "either.lem" => "open import List
open import {hol} `sumTheory`
open import {ocaml} `Either`

type either 'a 'b
  = Left  of 'a
  | Right of 'b

declare ocaml    target_rep type either = `Either.either`
declare isabelle target_rep type either = `sum`
declare hol      target_rep type either = `sum`
declare coq      target_rep type either = `sum`

declare isabelle target_rep function Left  = `Inl`
declare isabelle target_rep function Right = `Inr`
declare ocaml    target_rep function Left  = `Either.Left`
declare ocaml    target_rep function Right = `Either.Right`
declare hol      target_rep function Left  = `INL`
declare hol      target_rep function Right = `INR`
declare coq      target_rep function Left  = `inl`
declare coq      target_rep function Right = `inr`
val partitionEither : forall 'a 'b. list (either 'a 'b) -> (list 'a * list 'b)
let rec partitionEither l = match l with
  | [] -> ([], [])
  | x :: xs -> begin
      let (ll, rl) = partitionEither xs in
      match x with\x20
        | Left l -> (l::ll, rl)
        | Right r -> (ll, r::rl)
      end
    end
end
declare termination_argument partitionEither = automatic
declare {hol} rename function partitionEither = SUM_PARTITION

declare isabelle target_rep function partitionEither = `sum_partition`
declare ocaml    target_rep function partitionEither = `Either.either_partition`"]

def sources : Elaboration.Sources := (fun {ss} (_ : Shallow.Parsed ss) => ss) inputs

def excerpt := (sources[1]'(by decide +kernel)).2

end Silmaril.Logic.Lem.Recursion.Spine.Partition
