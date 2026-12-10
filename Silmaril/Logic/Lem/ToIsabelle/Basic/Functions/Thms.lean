module

public import Silmaril.Logic.Lem.ToIsabelle.Basic.Functions.Defs
public import Silmaril.Logic.Lem.Development.Targets.Instances
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Transferring the extensionality rule to the linked client -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Basic.Functions

open Core
open Library.Basic (Op)
open scoped Shallow

variable {D : TypeModel} (b : (T : TypeModel) → Elaboration.Basis T)
  (q : @Sugar.Full D _ (b D).reference)
attribute [local irreducible] linked

private theorem cmp_key : (cmp b q).key = Op.structural.key := by lem_rfl

theorem found : (world b q).lookup Op.structural.key = some ⟨_, (cmp b q).symbol⟩ :=
  (congrArg _ (cmp_key b q).symm).trans (cmp b q).found

private def published : Elaboration.Job → Bool
  | .install _ _ p => decide (p = Library.Basic.structuralSite)
  | _ => false

private theorem present {js : List Elaboration.Job} (hit : js.any published) :
    ∃ s d, Elaboration.Job.install s d Library.Basic.structuralSite ∈ js := by
  obtain ⟨j, mem, yes⟩ := List.any_eq_true.mp hit
  cases j with
  | install s d p => exact ⟨s, d, (of_decide_eq_true yes : p = _) ▸ mem⟩
  | definition | claim => cases yes

/-- Recover the full law from the checked installation, including its continuation. -/
theorem realized : Op.structural.Realized (world b q).frame := by
  obtain ⟨_, _, job⟩ := present (js := (linked b q).development.files.jobs) (by lem_rfl)
  exact (Library.Basic.installed (linked b q).development (fun _ _ h => h.resolve_right fun ⟨_, bad⟩ => bad)
    job).2.2

theorem slot : (frame (target b q)).binding.refs[0]? = some (ref b q) := by rw [retained]; rfl

theorem apply_eq (δ : TyEnv 2) : (coincides b q).apply δ =
    (world b q).runtime _ (cmp b q).symbol (fun _ => @Ty.denote _ D δ arrow) := by lem_rfl

def diagonal := Shallow.namedClaim (linked b q).development ["Eta", "diagonal"] (by lem_rfl)
def fails := Shallow.namedClaim (linked b q).development ["Eta", "fails"] (by lem_rfl)
private abbrev bit : HOL.Pointed := ⟨Bool, false⟩
private abbrev args := #v[bit, Core.prodCarrier bit bit].get
private def rows (x : Bool) : Bool × Bool := if x then (true,x) else (false,x)
private def both (x : Bool) := (x,x)
private def one (x : Bool) := (x,false)

private theorem good : (diagonal b q).claim.run = (coincides b q).apply args rows both := by lem_rfl
private theorem bad : (fails b q).claim.run = (coincides b q).apply args one both := by lem_rfl

attribute [local irreducible] diagonal fails

theorem emitted :
    let t := target b q
    let a := ty (frame t).types (.param 0)
    let z := ty (frame t).types (.param 1)
    (fits t).checked.term =
      .lam (.arr a z) (.lam (.arr a z)
        (.app (.app (.const (.user 0 [])) (.lam a (.app (.bvar 2) (.bvar 0))))
          (.lam a (.app (.bvar 1) (.bvar 0))))) := by
  rw [syntax_eq]; rfl

/-- Reflection uses the linked full-space equality law. Preservation
uses the Pure proof at the single retained slot of this definition. -/
theorem coincides_iff (δ : TyEnv 2) (f g : (δ 0).carrier → (δ 1).carrier) :
    (coincides b q).apply δ f g = true ↔ ∀ x, f x = g x := by
  rw [apply_eq]
  exact ⟨fun h => congrFun ((atSymbol (realized b q) (found b q) (fun _ => @Ty.denote _ D δ arrow) f g).mp h),
    of_pointwise (realized b q) (found b q) (slot b q) δ f g⟩

theorem diagonal_holds : (diagonal b q).Holds :=
  (good b q).trans ((coincides_iff b q args rows both).mpr (fun x => by cases x <;> rfl))

theorem fails_false : ¬(fails b q).Holds := fun h =>
  Bool.false_ne_true (congrArg Prod.snd ((coincides_iff b q args one both).mp ((bad b q).symm.trans h) true))

private theorem transfer {r T fs k} {d : Elaboration.DevelopmentWith r T fs} (n : Shallow.NamedClaim d k) :
    n.Holds ↔ (Development.isabelle.I.obj (Development.adapted d)).Entails ∅
      (translate (Development.assertion n.claim)) :=
  Development.native_target_iff n (Development.toIsabelle.ρ.app _) (Development.isabelle_expansive _)

theorem outcomes :
    (Development.isabelle.I.obj (Development.adapted (linked b q).development)).Entails ∅
      (translate (Development.assertion (diagonal b q).claim)) ∧
      ¬(Development.isabelle.I.obj (Development.adapted (linked b q).development)).Entails ∅
        (translate (Development.assertion (fails b q).claim)) :=
  ⟨(transfer (diagonal b q)).mp (diagonal_holds b q), mt (transfer (fails b q)).mpr (fails_false b q)⟩

universe u
/-- The full client definition needs only this equation and the
bijections at the indicated assignment in an independent model. -/
theorem independent {δ : TyEnv 2} {Q : Isabelle.Pure.Model.{u} (frame (target b q)).sig}
    (e : Lem.ToHOL.AtomEquiv (world b q).types (frame (target b q)).layout δ Q.object) :
    Nonempty (Lem.ToHOL.Representation (frame (target b q)).binding (world b q).runtime δ Q.object) ↔
      Isabelle.Pure.Valid Q (equation (slotType (v := (world b q).frame) (slot b q))) :=
  representation_iff (realized b q) (found b q) (retained b q) e

end Silmaril.Logic.Lem.ToIsabelle.Basic.Functions
