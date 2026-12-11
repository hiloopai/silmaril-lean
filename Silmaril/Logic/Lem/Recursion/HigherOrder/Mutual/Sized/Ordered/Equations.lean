module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Reading

/-! # First match with arbitrary peer functions and hidden inputs -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered
open Core
open Pattern.Expression (pack)

variable {k : Nat} {qualified : Bool} {h : Header k qualified} {w notes s P} (o : Group h w notes s P)

abbrev matrix : Matrix (h := h) w notes s P o.binding := o.row

variable {T : TypeModel} (hd : w.types = Numeric.Vector.types T) (v : h.Index)
    (δ : TyEnv h.params.types.length) (f g : @Table w.types _ _ (h.sig v) δ Id) (i : Fin k)

abbrev Inputs := Clauses.inputs ((matrix o).layout.args v) i

variable (ds : @Env _ _ w.types δ (h.domains i v)) (xs : @Env _ _ w.types δ (Inputs o v i))

def peers := Clauses.Body.pull (telescope v.val (h.initial i)) δ (h.locals i v (o.route i) f ds)

def observed := letI := w.types
  Clauses.Body.observe (Clauses.arrow ((matrix o).layout.args v) i) δ (h.observe i v f ds) xs

/-- The input peers come from f. The output g agrees with the first
satisfied pattern. A miss requires explicit permission for completion. -/
def Unfolds : Prop :=
  letI := w.types
  ∀ i ds xs,
    let m := matrix o
    let A := m.arms v i
    let ρ := peers o v δ f i ds
    let x := pack δ (Inputs o v i) xs
    let y := observed o v δ g i ds xs
    (∃ j σ, A.Priority δ ρ x j σ ∧
      m.answer v i j hd w.runtime δ (Pattern.Source.toScope (Pattern.Linker.scope _).property δ σ) = y) ∨
    (¬ A.Hits δ ρ x ∧ (∃ r base, w.rules = some r ∧ (Pattern.Partial.Parameter.rules P base).Included r) ∧
      ((m.layout.result i).erase v.val |>.denote δ).point = y)

def Solves (Y : @Model w.types h.fragment) : Prop :=
  ∀ v δ, Unfolds o hd v δ (h.tables Y v δ) (h.tables Y v δ)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered
