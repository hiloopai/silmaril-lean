module

public import Silmaril.Logic.HOL4.FromLem.Basic.Library
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation

@[expose] public section

/-! # A checked import and two comparisons at a product of a function and a Boolean -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Source

open Lem
open scoped Lem.Shallow
open Lem.Library.Basic (Op)
open Elaboration (Rules)
attribute [local instance] Core.TypeModel.unit

/-- Use the existing interpretation of full quantification, including in the
abstract model. The linker does not evaluate it during installation. -/
noncomputable def policy : Rules :=
  {Lem.Library.Basic.rules .hol with
    basis := fun D => {frag := ⟨Indreln.Compile.Quantifier⟩,
                       reference := @Indreln.Compile.quantifierModel D,
                       abstractModel := fun [T : Core.TypeModel] => @Indreln.Compile.quantifierModel T}}

noncomputable def hooks := Lem.Library.Basic.hooks (D := Core.TypeModel.unit) (t := .hol) (r := policy)
  ⟨rfl, by intros; assumption, by intros; assumption, by intros; assumption⟩ (some ⟨Core.Hom.id _, rfl⟩)

/-- The specification and HOL directive from basic_classes.lem, followed
by a separate client. Both labels survive linking. -/
def files := lem_files% ["basic_classes.lem" =>
"val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
declare hol      target_rep function unsafe_structural_equality = infix `=`",
"observe.lem" => "open import Basic_classes
assert yes : unsafe_structural_equality ((fun (x : bool) -> x), true) ((fun b -> (fun z -> z) b), true)
assert no : unsafe_structural_equality ((fun (x : bool) -> x), false) ((fun b -> (fun z -> z) b), true)"]

noncomputable def linked := lem_link% files with policy Core.TypeModel.unit hooks
noncomputable def eqRef := lem_export% linked.development Op.structural.key Op.structural.scheme
noncomputable def yes := lem_claim% linked.development ["Observe", "yes"]
noncomputable def no := lem_claim% linked.development ["Observe", "no"]

noncomputable def claim (b : Bool) : Elaboration.Claim linked.development.world :=
  if b then yes.claim else no.claim

def expected {r D fs} {b : Elaboration.DevelopmentWith r D fs}
    (s : Shallow.Value b Op.structural.key Op.structural.scheme) (v : Bool) :
    Elaboration.ClosedBool b.world.frag :=
  pairs (a := .arr .bool .bool) b.world.frame s.symbol
    (.lam (.var 0)) (.lam (.app (.lam (.var 0)) (.var 0))) (.bool v) (.bool true)

def native {O : TypeOps} (L : Library O) (v : Bool) : Sentence (Product.sig L) :=
  let mk := Product.mkT L (.arr .bool .bool) .bool
  hol4%[[mk] (fun x => x) [.bool v] = [mk] (fun b => (fun z => z) b) [.bool true]]

end Silmaril.Logic.HOL4.FromLem.Basic.Source
