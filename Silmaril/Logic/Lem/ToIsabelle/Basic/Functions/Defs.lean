module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Sites
public import Silmaril.Logic.Lem.ToIsabelle.Basic.Parsed
public import Silmaril.Logic.Lem.ToIsabelle.Basic.Slots
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # A checked polymorphic client of the Isabelle equality printer -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Basic.Functions

open Core Standard.VerifiedTargets
open Library.Basic (Op)
open scoped Shallow

/-- The specification and selected representation from basic_classes.lem
at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. The second assertion is
deliberately false. -/
def files := lem_files% ["basic_classes.lem" =>
"val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
declare isabelle target_rep function unsafe_structural_equality = infix `=`
", "eta.lem" =>
"open import Basic_classes
val coincides : forall 'a 'b. ('a -> 'b) -> ('a -> 'b) -> bool
let coincides f g = unsafe_structural_equality (fun x -> f x) (fun y -> g y)
assert diagonal : coincides (fun (b : bool) -> if b then (true,b) else (false,b)) (fun (b : bool) -> (b,b))
assert fails : coincides (fun (b : bool) -> (b,false)) (fun (b : bool) -> (b,b))
"]

variable {D : TypeModel} (b : (T : TypeModel) → Elaboration.Basis T)
  (q : @Sugar.Full D _ (b D).reference)

/-- The same code checks all bases and certified full quantifier maps. -/
def linked := files.link (Example.Checked.logic b) D (Example.Checked.logical b q).hooks (by lem_rfl)

theorem linked_ok : Elaboration.linkSourcesWith (Example.Checked.logic b) D (Example.Checked.logical b q).hooks _ =
    .ok (linked b q) := files.link_ok _

attribute [local irreducible] linked

abbrev world := (linked b q).development.world

def cmp := (Shallow.value? (linked b q).development Op.structural.key Op.structural.scheme).get (by lem_rfl)
abbrev arrow : Ty 2 := .arr (.param 0) (.param 1)
abbrev scheme : Scheme := ⟨2, Library.Basic.cmpTy arrow⟩

def coincides := (Shallow.value? (linked b q).development ["Eta", "coincides"] scheme).get (by lem_rfl)
def body : Elaboration.Body (world b q).frag scheme :=
  .global ⟨scheme, (coincides b q).symbol, Ty.param⟩

/-- Unfold the wrapper, stopping at foreign sites resolved in their saved scopes. -/
def target : Elaboration.Body (world b q).frag scheme :=
  let d := (linked b q).development
  unfoldTerm d.files.extension (retainSites (d.files.jobs.filter Standard.foreignSite)) (body b q)

def ref : Ref (world b q).frag 2 := ⟨Op.structural.scheme, (cmp b q).symbol, fun _ => arrow⟩

def expected : Elaboration.Body (world b q).frag scheme :=
  .lam (.lam (.app (.app (.global (ref b q)) (.lam (.app (.var 2) (.var 0))))
    (.lam (.app (.var 1) (.var 0)))))

/-- Compare the typed syntax before instantiating the interpretation. -/
theorem syntax_eq : target b q = expected b q :=
  ((Directives.Linker.sameSyntaxWith_iff (world b q).symbolEq (target b q) (expected b q)).mp
    (by lem_rfl)).1

theorem retained : (frame (target b q)).binding.refs = [ref b q] :=
  congrArg Lem.ToHOL.refs (syntax_eq b q)

end Silmaril.Logic.Lem.ToIsabelle.Basic.Functions
