module

public import Silmaril.Logic.Lem.Library.Basic.Thms
public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Shallow.Thms
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Checking the Isabelle equality overrides in a linked Lem development -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToIsabelle.Basic.Example

open scoped Silmaril.Logic.Lem.Shallow
open Elaboration (Rules Basis)
open Library.Basic (Op)

/-- Selected declarations from Basic_classes.lem at Lem revision
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. The small Bool dependency
spells the two rows of `not` as a conditional. -/
def library := lem_files% ["bool.lem" =>
"val not : bool -> bool
let not b = if b then false else true
", "basic_classes.lem" =>
"open import Bool
class ( Eq 'a )
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
declare isabelle target_rep function unsafe_structural_equality = infix `=`
val unsafe_structural_inequality : forall 'a. 'a -> 'a -> bool
let unsafe_structural_inequality x y = not (unsafe_structural_equality x y)
declare isabelle target_rep function unsafe_structural_inequality = infix `\\<noteq>`
let inline {hol;isabelle} (=)  = unsafe_structural_equality
let inline {hol;isabelle} (<>) = unsafe_structural_inequality
val pairEqualBy : forall 'a 'b. ('a -> 'a -> bool) -> ('b -> 'b -> bool) -> ('a * 'b) -> ('a * 'b) -> bool
"]

def client := lem_files% ["products.lem" =>
"open import Basic_classes
val sameRight : forall 'a 'b. 'a -> 'b -> 'b -> bool
let sameRight x y z = unsafe_structural_equality (x,y) (x,z)
assert pair_test : sameRight false true true
assert ext_test : sameRight false (fun (b : bool) -> if b then true else false) (fun (b : bool) -> b)
"]

/-- The last assertion is deliberately false. -/
def qualified := lem_files% ["qualified.lem" =>
"open import Basic_classes
val viaEq : forall 'a. Eq 'a => 'a -> 'a -> bool
let viaEq x y = isEqual x y
val viaNe : forall 'a. Eq 'a => 'a -> 'a -> bool
let viaNe x y = isInequal x y
assert counter : unsafe_structural_equality (false, true) (false, false)
"]

abbrev scheme : Core.Scheme := ⟨2, .arr (.param 0) (.arr (.param 1) (.arr (.param 1) .bool))⟩

abbrev fn : Core.Ty 1 := Op.structural.scheme.body

/-- The leading product stores the two methods and the dictionary terminator. -/
abbrev viaScheme : Core.Scheme := ⟨1, .arr (.prod fn (.prod fn .bool)) fn⟩

/-! Check both clients before choosing the interpretation of the unnamed
primitives. Only the symbol map of `full` is used to build the equality
body. Its agreement proof is erased by the compiler. -/

namespace Checked
variable (b : (D : Core.TypeModel) → Basis D) {D : Core.TypeModel}
  (full : @Sugar.Full D _ (b D).reference)

def logic : Rules := { Library.Basic.rules .isabelle with basis := b }

def logical : Elaboration.Adapter (logic b) D := fun _ i =>
  Library.Basic.hooks (t := .isabelle) i.rules
    (some ⟨full.hom.comp i.primitives.hom, (Elaboration.includeThrough i.primitives full).agrees⟩)

def policy := (logic b).union (Classes.Adapter.rules .isabelle) rfl

def hooks : Elaboration.Hooks (some (policy b)) D :=
  ((logical b full).combine (Classes.Adapter.adapter .isabelle D 48) rfl).hooks

def imported := library.link (policy b) D (hooks b full) (by lem_rfl)
def products := client.after (imported b full) (hooks b full) (by lem_rfl)
def via := qualified.after (imported b full) (hooks b full) (by lem_rfl)

end Checked

abbrev table := Core.TypeModel.unit

noncomputable abbrev basis := Basis.on (@Indreln.Compile.quantifierModel table)
noncomputable abbrev full := Basis.onSelf (@Indreln.Compile.quantifierModel table)

noncomputable def logic := Checked.logic basis
noncomputable def logical : Elaboration.Adapter logic table := Checked.logical basis full
noncomputable def policy := Checked.policy basis
noncomputable def hooks : Elaboration.Hooks (some policy) table := Checked.hooks basis full

noncomputable def imported := Checked.imported basis full
noncomputable def products := Checked.products basis full
noncomputable def via := Checked.via basis full

noncomputable def eqRef := lem_export% imported.development Op.structural.key Op.structural.scheme
noncomputable def pairRef := lem_export% products.development ["Products", "sameRight"] scheme
noncomputable def classRef := lem_export% via.development ["Qualified", "viaEq"] viaScheme
noncomputable def neRef := lem_export% via.development ["Qualified", "viaNe"] viaScheme
noncomputable def notRef := lem_export% imported.development ["Bool", "not"] ⟨0, .arr .bool .bool⟩

noncomputable def sameRight (A B : HOL.Pointed) : A.carrier → B.carrier → B.carrier → Bool :=
  lem_at% pairRef [A, B]

noncomputable def viaEq (A : HOL.Pointed) (f g : A.carrier → A.carrier → Bool) (tag : Bool) :
    A.carrier → A.carrier → Bool :=
  (lem_at% classRef [A]) (f, g, tag)

noncomputable def viaNe (A : HOL.Pointed) (f g : A.carrier → A.carrier → Bool) (tag : Bool) :
    A.carrier → A.carrier → Bool :=
  (lem_at% neRef [A]) (f, g, tag)

variable (A B : HOL.Pointed) (x : A.carrier) (y z : B.carrier)

theorem sameRight_eq :
    sameRight A B x y z = (lem_at% eqRef [Core.prodCarrier A B]) (x, y) (x, z) := by lem_rfl

theorem viaEq_eq (f g : A.carrier → A.carrier → Bool) (tag : Bool) :
    viaEq A f g tag = (lem_at% eqRef [A]) := by lem_rfl

theorem not_eq (b : Bool) : (lem_at% notRef []) b = Library.Boolean.Op.neg.result b b := by
  have h : (lem_at% notRef []) b = (if b then false else true) := by lem_rfl
  rw [h]; cases b <;> rfl

theorem viaNe_eq (f g : A.carrier → A.carrier → Bool) (tag : Bool) (w : A.carrier) :
    viaNe A f g tag x w = !(viaEq A f g tag x w) := by
  have h : viaNe A f g tag x w = (lem_at% notRef []) (viaEq A f g tag x w) := by lem_rfl
  exact h.trans (not_eq _)

theorem eq_key : eqRef.key = Op.structural.key := by lem_rfl

theorem pair_unavailable : imported.development.world.lookup Op.pairBy.key = none := by lem_rfl

end Silmaril.Logic.Lem.ToIsabelle.Basic.Example
