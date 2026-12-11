module

public import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Source.Linked
public import Silmaril.Logic.Lem.Shallow.Batch
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Replay

/-! # Kernel replay of both predicates from the literal source

The entire tests/backends/indreln2.lem and the conjunction from
library/bool.lem at rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
See NOTICES/Lem/LICENSE. The import facade is local.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Literal

open Shallow
set_option maxRecDepth 16384
set_option Elab.async false

lem_file original "indreln2.lem" => "open import Pervasives_extra

type nat = Z | S of nat

indreln\x20
[add : nat -> nat -> nat -> bool]
add0 : forall n. true ==> add n Z n
and
addN : forall m n p. add m n p ==> add m (S n) (S p)

indreln
[mul : nat -> nat -> nat -> bool]
mul0 : forall n. true ==> mul n Z Z
and
mulN : forall m n p q. mul m n p && add p m q ==> mul m (S n) q\x20"

lem_file prelude "pervasives_extra.lem" => "include import Bool"

lem_file conjunction "bool.lem" => "val (&&) [`and`] : bool -> bool -> bool
let (&&) b1 b2 = match (b1, b2) with
  | (true, true) -> true
  | _ -> false
end"

def inputs := (original.append prelude).append conjunction

/-- Assert success of the original source entry point and identify the
predicates in the returned world. No compiler or comparison hypothesis. -/
def Verified {ss} (_ : Parsed ss) (t : Surface.Target) : Prop :=
  ∃ d, Standard.linkSources t ss (some Standard.fullPredicates) = .ok d ∧ Outputs d.development.world

def Accepted {ss} (f : Parsed ss) (t : Surface.Target) : Prop :=
  (Standard.linkFiles t f.val (some Standard.fullPredicates)).toOption.isSome

def Compared {ss} (f : Parsed ss) (t : Surface.Target) (acc : Accepted f t) : Prop :=
  (linked? (f.standardWith_ok acc)).isSome

/-- The comparison and the parse may be checked separately, including
when the release's complete Bool file replaces the excerpt. -/
theorem verified {ss} (f : Parsed ss) (t : Surface.Target) (acc : Accepted f t)
    (checked : Compared f t acc) : Verified f t :=
  ⟨_, f.standardWith_ok acc, linked_outputs (f.standardWith_ok acc) checked⟩

theorem hol : Verified inputs .hol := verified inputs .hol (by lem_rfl) (by lem_rfl)
theorem isabelle : Verified inputs .isabelle := verified inputs .isabelle (by lem_rfl) (by lem_rfl)

end Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Literal
