module

public import Silmaril.Logic.Lem.Numeric.Adapter.Numeral
import Silmaril.Logic.Lem.Indreln.Binders.Thms

/-! # Evidence retained from the common numeral hook -/

public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Proofs
open Elaboration (World Namespace Component Recur)
variable {w : World} {ns : Namespace} {t : Surface.Target} {r : Elaboration.Rules} {D base : Core.TypeModel}

theorem certified (cls : Component (Classes.Adapter.rules t) r D)
    (scalar : Component (Library.Adapter.rules t base) r D) (eq : D = Library.Scalar.types base)
    (hr : w.rules = some r) (hd : w.types = D) {ps} (go : Recur w ns ps) {sp raw k a fuel v}
    (h : (Classes.Adapter.numerals cls scalar eq fuel).expression w hr hd ns ps go [] Fin.elim0
      ⟨sp, .lit (.num raw k)⟩ (some a) = some (.ok v)) :
    v.1 = a ∧ Numeral w.frame ns ps raw k v.1 v.2.term := by
  simp only [Classes.Adapter.numerals, bind, Except.bind, Option.some.injEq] at h
  split at h
  · cases h
  · cases h
    let lib := Elaboration.includeThrough ((eq ▸ scalar).includes hr (hd.trans eq)) (Library.Adapter.ownBasis t base)
    refine ⟨rfl, .mk w hr cls.notes lib (Elaboration.Checked.lowers _) ?_⟩
    simp only [Elaboration.Checked.adapt, Core.Term.map_id]
    exact ‹Subtype _›.property

open Core (TypeModel Model Fragment TyEnv Env Term)
variable {T : TypeModel} {F : Fragment} {s : Source.Signature} {a : s.params.Ty} {b : Core.Ty s.params.types.length}

private theorem term_cast {I : TypeModel} {d n : Nat} {a b : Core.Ty n} {Γ : Core.Ctx n d}
    (M : @Model I F) (δ : TyEnv n) (t : Term F Γ a) (ρ : @Env _ _ I δ Γ) (h : a = b) :
    letI := I
    HEq ((h ▸ t : Term F Γ b).eval M δ ρ) (t.eval M δ ρ) := by cases h; rfl

theorem eval_liftClosed (M : @Model (Vector.types T) F) (ls : Source.Locals s)
    (u : Term F Fin.elim0 b) (same : ∀ ν, Satisfies s.scheme.ranges ν → b = a.erase ν)
    (ν : Assignment _) (ok : Satisfies s.scheme.ranges ν) (δ : TyEnv _)
    (ρ : @Env _ _ (Vector.types T) δ (Source.ctx ls ν)) :
    letI := Vector.types T
    HEq ((liftClosed ls u same).eval M ν ok δ ρ) (u.value M δ) := by
  let _ := Vector.types T
  refine (term_cast M δ _ ρ (same ν ok)).trans (heq_of_eq ?_)
  rw [Indreln.Binders.eval_rename, Term.value]
  exact congrArg _ (funext fun i => i.elim0)

end Silmaril.Logic.Lem.Numeric.Adapter.Proofs
