module

public import Silmaril.Logic.Lem.Directives.Linker.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Proofs
open Core Elaboration
variable {w u v : World} {k : Key} {sig : Signature}

theorem denotes_map {b : Body w.frag sig.scheme} (e : Extension w u) (f : Extension u v)
    (h : Denotes w.frame u.frame k sig b) :
    Denotes v.frame v.frame k sig (b.map (e.comp f).hom) := by
  obtain ⟨hd, c, hc, hv⟩ := h
  refine ⟨rfl, f.hom _ c, f.lookup hc, ?_⟩
  have g (D : TypeModel) (hd' : w.types = D) :
      v.runtimeAt ((e.comp f).types_eq.trans hd') _ (f.hom _ c) =
        @Term.value _ D _ _ (v.runtimeAt ((e.comp f).types_eq.trans hd')) (b.map (e.comp f).hom) := by
    cases hd'
    let _ := w.types
    change Model.reduct f.hom (v.runtimeAt (f.types_eq.trans e.types_eq)) _ c = _
    rw [f.runtimeAt_reduct e.types_eq]
    change u.runtimeAt e.types_eq _ c = _ at hv
    rw [hv]
    funext δ
    simp only [Term.value, Term.eval_map, Extension.runtime_reduct]
    rfl
  exact g v.types (e.comp f).types_eq.symm

theorem same_map {n d : Nat} {Γ : Ctx n d} {a : Ty n} {t u : Term w.frag Γ a}
    (e : Extension w v) (eq : Same w.frame t u) : Same v.frame (t.map e.hom) (u.map e.hom) := by
  have g (D : TypeModel) (h : w.types = D) :
      letI := D
      ∀ δ ρ, (t.map e.hom).eval (v.runtimeAt (e.types_eq.trans h)) δ ρ =
        (u.map e.hom).eval (v.runtimeAt (e.types_eq.trans h)) δ ρ := by
    cases h
    intro δ ρ
    simp only [Term.eval_map, Extension.runtime_reduct]
    exact eq δ ρ
  exact g v.types e.types_eq.symm

end Silmaril.Logic.Lem.Directives.Linker.Proofs
