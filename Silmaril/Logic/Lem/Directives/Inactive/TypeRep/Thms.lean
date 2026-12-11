module

public import Silmaril.Logic.Lem.CrossTarget.Private.Thms
public import Silmaril.Logic.Lem.Directives.Readback.Sites
public import Silmaril.Logic.Lem.Directives.Linker.Carriers.Hooks

/-! # Recovering type substitutions and checking their carriers -/

@[expose] public section
namespace Silmaril.Logic.Lem

open Directives.Inactive CrossTarget Elaboration in
theorem CrossTarget.Spine.Strict.excludedType {ss} {h : Spine .hol ss} {i : Spine .isabelle ss}
    {manual k l dst id xs rhs} (ok : h.Strict i manual)
    (src : (k, ⟨l, .directive (.typeRep dst id xs rhs)⟩) ∈ declarations h.source.inputs)
    (off : [Surface.Target.hol, .isabelle].contains dst = false) :
    (k, ⟨l, .directive (.typeRep dst id xs rhs)⟩) ∈
        Directives.Readback.sites h.source.inputs (fun t => ![Surface.Target.hol, .isabelle].contains t) ∨
      Nonempty (TypeRep.Pair h i k l dst id xs rhs) := by
  have c := ok.coverage _ src
  simp only [Spine.Accounted, Replacement.Joint, TypeRep.Covered, off, Bool.false_eq_true, false_or] at c
  exact c.imp_left fun q => Directives.Readback.type_iff.mpr ⟨src, by simp [off], q⟩

namespace Directives.Inactive.TypeRep
open Numeric Linker.Carriers
variable {D : Core.TypeModel} {n m k l : Nat} {x y z : Ty n k}

/-- Every assignment, including lengths absent from the result. -/
def Agrees (D : Core.TypeModel) (x y : Ty n k) : Prop :=
  ∀ ν, EqualAt D (x.erase ν) (y.erase ν)

theorem Agrees.trans (a : Agrees D x y) (b : Agrees D y z) : Agrees D x z :=
  fun ν δ => (a ν δ).trans (b ν δ)

theorem Agrees.subst (a : Agrees D x y) (τ : Fin n → Ty m l) (σ : Fin k → Core.NumExpr l) :
    Agrees D (x.subst τ σ) (y.subst τ σ) := by
  intro ν
  rw [Ty.erase_subst, Ty.erase_subst]
  exact (a _).subst _

variable {ss t path loc dst id xs rhs} {d : CrossTarget.Spine t ss} (b : Body d path loc dst id xs rhs)

/-- A failed comparison is inconclusive. At a particular size a
selected carrier allocation may justify a non-identity substitution. -/
def Body.agreement? {heads} (bs : List (Binding d.types heads)) (ν : Assignment (Numeric.Source.partition xs).sizes.length) :
    Option (PLift (EqualAt d.types (b.a.erase ν) (b.b.erase ν))) :=
  if h : b.a.erase ν = b.b.erase ν then some ⟨fun δ => congrArg (@Core.Ty.denote _ d.types δ) h⟩
  else bs.findSome? fun entry => entry.verify _ _

def Body.identity? : Option (PLift (Agrees d.types b.a b.b)) :=
  if h : b.a = b.b then some ⟨by rw [h]; exact fun _ _ => rfl⟩ else none

end Directives.Inactive.TypeRep
end Silmaril.Logic.Lem
