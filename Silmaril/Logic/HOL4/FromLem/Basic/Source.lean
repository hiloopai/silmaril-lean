module

public import Silmaril.Logic.HOL4.FromLem.Basic.Library
public import Silmaril.Logic.Lem.Shallow.Thms
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation

@[expose] public section

/-! # Check polymorphic comparisons before interpreting the imported symbols -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Source

open Lem
open scoped Lem.Shallow
open Lem.Library.Basic (Op)
open Elaboration (Rules Basis)

/-- HOL declarations from basic_classes.lem, followed by a client.
Only the equality specification has a HOL implementation. -/
def files := lem_files% ["basic_classes.lem" =>
"val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
declare hol      target_rep function unsafe_structural_equality = infix `=`
val pairEqualBy : forall 'a 'b. ('a -> 'a -> bool) -> ('b -> 'b -> bool) -> ('a * 'b) -> ('a * 'b) -> bool",
"observe.lem" => "open import Basic_classes
val sameFunction : forall 'a 'b. ('a -> 'b) -> ('a -> 'b) -> bool
let sameFunction f g = unsafe_structural_equality f g
assert yes : unsafe_structural_equality ((fun (x : bool) -> x), true) ((fun b -> (fun z -> z) b), true)
assert no : unsafe_structural_equality ((fun (x : bool) -> x), false) ((fun b -> (fun z -> z) b), true)"]

def usePairBy := lem_files% ["reject.lem" => "open import Basic_classes
let test (x : bool) = pairEqualBy unsafe_structural_equality unsafe_structural_equality (x,x) (x,x)"]

def functionType : Core.Ty 2 := .arr (.param 0) (.param 1)

def functionScheme : Core.Scheme := ⟨2, Lem.Library.Basic.cmpTy functionType⟩

def functionKey : Elaboration.Key := ["Observe", "sameFunction"]

/-- Unlike equality itself, the client wrapper gets a fresh HOL4 declaration. -/
def functionDecl {O : TypeOps} (L : Library O) : Definition (Product.sig L) where
  key := ⟨"observe", "sameFunction"⟩
  external := by decide
  fresh := rfl
  scheme := FromLem.scheme L functionScheme (by change ∀ i : Fin 2, i ∈ [0, 1, 0, 1]; decide)
  rhs := eqT (ty L functionType)

namespace Checked

variable (B : (D : Core.TypeModel) → Basis D) {D : Core.TypeModel} (q : @Sugar.Full D _ (B D).reference)

def policy : Rules := {Lem.Library.Basic.rules .hol with basis := B}

def hooks := Lem.Library.Basic.hooks (D := D) (t := .hol) (r := policy B)
  ⟨rfl, by intros; assumption, by intros; assumption, by intros; assumption⟩ (some q)

/-- The linker reduces with the carriers, interpreter and certified symbol map all abstract. -/
def linked := files.link (policy B) D (hooks B q) (by lem_rfl)

theorem linked_ok : Elaboration.linkSourcesWith (policy B) D (hooks B q) _ = .ok (linked B q) :=
  files.link_ok _

def eqRef := (Shallow.value? (linked B q).development Op.structural.key Op.structural.scheme).get (by lem_rfl)

def same := (Shallow.value? (linked B q).development functionKey functionScheme).get (by lem_rfl)

def yes := Shallow.namedClaim (linked B q).development ["Observe", "yes"] (by lem_rfl)
def no := Shallow.namedClaim (linked B q).development ["Observe", "no"] (by lem_rfl)

def claim (b : Bool) : Elaboration.Claim (linked B q).development.world :=
  if b then (yes B q).claim else (no B q).claim

theorem eqRef_key : (eqRef B q).key = Op.structural.key := by lem_rfl

theorem same_key : (same B q).key = functionKey := by lem_rfl

/-- Both sides reduce to the same open comparison without interpreting the quantifier. -/
theorem same_eq (δ : Core.TyEnv 2) :
    (same B q).apply δ = (eqRef B q).apply (fun _ => @Core.Ty.denote _ D δ functionType) := by lem_rfl

theorem unavailable : (linked B q).development.world.lookup Op.pairBy.key = none := by lem_rfl

theorem rejected : (Elaboration.linkAfter (hooks B q) (linked B q).development usePairBy.val).isOk = false := by
  lem_rfl

end Checked

/-- Instantiate only after checking. Both the runtime and abstract interpretation
use full quantification over the instantiated carrier. -/
noncomputable def basis (D : Core.TypeModel) : Basis D where
  frag := ⟨Indreln.Compile.Quantifier⟩
  reference := @Indreln.Compile.quantifierModel D
  abstractModel := fun [T : Core.TypeModel] => @Indreln.Compile.quantifierModel T

def full (D : Core.TypeModel) : @Sugar.Full D _ (basis D).reference :=
  letI := D
  ⟨Core.Hom.id _, rfl⟩

noncomputable def policy := Checked.policy basis
noncomputable def hooks := Checked.hooks basis (full .unit)
noncomputable def linked := Checked.linked basis (full .unit)
noncomputable def eqRef := Checked.eqRef basis (full .unit)
noncomputable def yes := Checked.yes basis (full .unit)
noncomputable def no := Checked.no basis (full .unit)
noncomputable def claim (b : Bool) := Checked.claim basis (full .unit) b

def expected {r D fs} {b : Elaboration.DevelopmentWith r D fs}
    (s : Shallow.Value b Op.structural.key Op.structural.scheme) (v : Bool) :
    Elaboration.ClosedBool b.world.frag :=
  pairs (a := .arr .bool .bool) b.world.frame s.symbol
    (.lam (.var 0)) (.lam (.app (.lam (.var 0)) (.var 0))) (.bool v) (.bool true)

def native {O : TypeOps} (L : Library O) (v : Bool) : Sentence (Product.sig L) :=
  let mk := Product.mkT L (.arr .bool .bool) .bool
  hol4%[[mk] (fun x => x) [.bool v] = [mk] (fun b => (fun z => z) b) [.bool true]]

end Silmaril.Logic.HOL4.FromLem.Basic.Source
