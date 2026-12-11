module

public import Silmaril.Logic.Lem.Recursion.Iteration.Sets.Defs
public import Silmaril.Logic.Lem.Shallow.Focused
public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.Development.Source.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Four empty-set assertions and both polymorphic choice laws

Excerpts from rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
with reduced imports (NOTICES/Lem/LICENSE).
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Choice
open Core Elaboration Recursion.Iteration.Sets
open scoped Shallow
set_option maxRecDepth 60000

def booleans := lem_files% [
  "bool.lem" => "val not : bool -> bool
let not b = match b with
  | true -> false
  | false -> true
end
val (-->) [`imp`] : bool -> bool -> bool
let (-->) b1 b2 = match (b1, b2) with
  | (true, false) -> false
  | _ -> true
end"]

def files := booleans.append (lem_files% [
  "basic_classes.lem" => "open import Bool
class ( Eq 'a )\x20
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
val unsafe_structural_inequality : forall 'a. 'a -> 'a -> bool
let unsafe_structural_inequality x y = not (unsafe_structural_equality x y)
default_instance forall 'a. (Eq 'a)\x20
  let (=) = unsafe_structural_equality
  let (<>) = unsafe_structural_inequality
end
let inline {hol;isabelle} (=)  = unsafe_structural_equality
let inline {hol;isabelle} (<>) = unsafe_structural_inequality
type ordering = LT | EQ | GT
val defaultCompare   : forall 'a. 'a -> 'a -> ordering
declare hol      target_rep function defaultCompare =\x20
declare isabelle target_rep function defaultCompare =\x20
class ( SetType 'a )\x20
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end
default_instance forall 'a. ( SetType 'a )\x20
  let setElemCompare = defaultCompare
end",
  "set.lem" => "open import Basic_classes
val empty : forall 'a. SetType 'a => set 'a\x20
declare hol      target_rep function empty = `EMPTY`
declare isabelle target_rep function empty = `{}`
assert empty_0: (empty : set bool) = {}
assert empty_1: (empty : set nat) = {}
assert empty_2: (empty : set (list nat)) = {}
assert empty_3: (empty : set (set nat)) = {}
val (IN) [`member`] : forall 'a. SetType 'a => 'a -> set 'a -> bool\x20
declare isabelle target_rep function member = infix `\\<in>`
declare hol      target_rep function member = infix `IN`
val null : forall 'a. SetType 'a => set 'a -> bool (* before is_empty *)
let inline null s = (s = {})",
  "set_extra.lem" => "open import Bool Basic_classes Set
val choose : forall 'a. SetType 'a => set 'a -> 'a
declare compile_message choose = \"choose is non-deterministic and only defined for non-empty sets. Its result may differ between different backends. It may even not be a logical function, because the result may depend on the low-level representation of sets and be different for two representations of the same set.\"
declare hol      target_rep function choose = `CHOICE`
declare isabelle target_rep function choose = `set_choose`
declare ocaml    target_rep function choose = `Pset.choose`
lemma ~{coq} choose_sing: (forall x. choose {x} = x)
lemma ~{coq} choose_in: (forall s. not (null s) --> ((choose s) IN s))"])

noncomputable section

variable (isa : Bool)

def prepared := Shallow.success (Standard.prepare (target isa) files.val (profile := Standard.mathematical (target isa)))
  (by cases isa <;> lem_rfl)
def linked := files.start (prepared isa).val (by cases isa <;> lem_rfl)

theorem linked_ok : Standard.linkSources (target isa) _ (profile := Standard.mathematical (target isa)) =
    .ok (linked isa) :=
  files.start_standard_ok (prepared isa).property _

attribute [local irreducible] linked prepared

def views := Shallow.views (linked isa).development (fun _ => true)

/-- Line numbers within the reduced sources, in declaration order. -/
def sites (b n l s one member : Prop) : List Shallow.ClaimView :=
  [⟨["Set", "empty_0"], 5, 0, 0, b⟩,
   ⟨["Set", "empty_1"], 6, 0, 0, n⟩,
   ⟨["Set", "empty_2"], 7, 0, 0, l⟩,
   ⟨["Set", "empty_3"], 8, 0, 0, s⟩,
   ⟨["Set_extra", "choose_sing"], 7, 1, 2, one⟩,
   ⟨["Set_extra", "choose_in"], 8, 1, 2, member⟩]

def keys := (sites True True True True True True).map Shallow.ClaimView.key

end
end Silmaril.Logic.Lem.Library.Collections.Client.Choice
