module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Thms
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Structural

/-! # Reuse solutions across presentations of the same open functional -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized
open Core
variable {k : Nat} {qualified : Bool} {h : Header k qualified} {w notes s P} {T : TypeModel}

namespace Ordered
variable (o : Group h w notes s P) (hd : w.types = Numeric.Vector.types T)
    (V : Hom Numeric.Vector.fragment w.frag)
    (faithful : @Model.reduct (Numeric.Vector.types T) _ _ V (w.runtimeAt hd) = Numeric.Vector.model T)
    (v : h.Index) (δ : TyEnv h.params.types.length)

include faithful in
/-- Use with a previous body, or with a demand group and a separate
totality or descent proof. Agreement is tested on arbitrary peers. -/
theorem agreement_iff (next : @Table w.types _ _ (h.sig v) δ Id → @Table w.types _ _ (h.sig v) δ Id) :
    letI := w.types
    (∀ f, Unfolds o hd v δ f (next f)) ↔ step (o.bodies V v) w.runtime δ = next :=
  (forall_congr' fun f => unfolds_iff o hd V faithful v δ f _).trans funext_iff.symm

def ofStructural (g : Recursion.Group w.frag (h.sig v)) (dec : g.structural = true)
    (same : letI := w.types; ∀ f, Unfolds o hd v δ f (g.step w.runtime f)) :
    letI := w.types; Solution (o.bodies V v) w.runtime δ :=
  letI := w.types
  Clauses.structuralInstance g dec ((agreement_iff o hd V faithful v δ _).mp same)

/-- Agreement of the open functionals preserves all models of the
single-binding equations, even if neither presentation has a program. -/
theorem single_iff {h : Header k} {s'} (o : Group h w notes s P) (u : Origin h w notes s')
    (hd : w.types = Numeric.Vector.types T) (V : Hom Numeric.Vector.fragment w.frag)
    (faithful : @Model.reduct (Numeric.Vector.types T) _ _ V (w.runtimeAt hd) = Numeric.Vector.model T)
    (on : w.rules.isSome) (ys : Forest u hd)
    (same : letI := w.types; ∀ v δ, step (o.bodies V v) w.runtime δ = step (u.bodies V v) w.runtime δ)
    (Y : @Model w.types h.fragment) :
    Solves o hd Y ↔ (letI := Numeric.Vector.types T
      ∀ v δ, Equations u hd ys w.runtime v δ (h.tables (hd ▸ Y) v δ)) := by
  rw [solves_iff o hd V faithful, u.runtime_source_iff hd V faithful on]
  simp only [Origin.solutions, Family.solutions, same]

end Ordered

variable {A B : Format h w} {u : Origin h w notes s A} (p : Program u T) {s' : Elaboration.Scope} (o : Origin h w notes s' B)
  (runtime : letI := w.types; ∀ v δ, step (o.bodies p.vectors v) w.runtime δ = step (u.bodies p.vectors v) w.runtime δ)
  (generic : ∀ [TypeModel] v δ, step (o.bodies p.vectors v) w.model δ = step (u.bodies p.vectors v) w.model δ)

/-- Change bodies without reallocating any public cells. -/
def Program.transfer : Program o T where
  types := p.types
  vectors := p.vectors
  faithful := p.faithful
  impl v := {
    runtime := letI := w.types; fun δ => ⟨((p.impl v).runtime δ).eval,
      fun f => by rw [runtime v δ]; exact ((p.impl v).runtime δ).solves_iff f⟩
    generic := fun [_] δ => ⟨((p.impl v).generic δ).eval,
      fun f => by rw [generic v δ]; exact ((p.impl v).generic δ).solves_iff f⟩ }

theorem Program.transfer_reference :
    (o.primitives (p.transfer o runtime generic)).reference = (u.primitives p).reference := rfl

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized
