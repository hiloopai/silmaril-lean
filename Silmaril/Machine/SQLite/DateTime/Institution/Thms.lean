module

public import Silmaril.Machine.SQLite.DateTime.Institution.Defs

@[expose] public section

namespace Silmaril.Machine.SQLite.DateTime.Institution

open CategoryTheory Silmaril.Logic.Institution Silmaril.Logic.Fragments

universe u

variable {S T U : Signature} {Context Outcome : Type u} {Call : FunctionName → Type u}

@[simp] theorem Signature.inclusion_id (f : S.Symbol) :
    inclusion (le_refl S) f = f := rfl

theorem Signature.inclusion_comp (h : S ⊆ T) (k : T ⊆ U) (f : S.Symbol) :
    inclusion (h.trans k) f = inclusion k (inclusion h f) := rfl

@[simp] theorem Model.reduct_id (M : Model S Context Call Outcome) :
    M.reduct (le_refl S) = M := rfl

theorem Model.reduct_comp (h : S ⊆ T) (k : T ⊆ U) (M : Model U Context Call Outcome) :
    M.reduct (h.trans k) = (M.reduct k).reduct h := rfl

@[simp] theorem Model.reduct_eval (h : S ⊆ T) (M : Model T Context Call Outcome)
    (f : S.Symbol) (context : Context) (call : Call f.val) (outcome : Outcome) :
    (M.reduct h).eval f context call outcome ↔
      M.eval (Signature.inclusion h f) context call outcome := Iff.rfl

/-- Restriction preserves the supplied evaluator, even when it uses hidden functions internally. -/
@[simp] theorem Model.reduct_ofEvaluator (h : S ⊆ T)
    (eval : (f : FunctionName) → Context → Call f → Outcome → Prop) :
    (ofEvaluator T eval).reduct h = ofEvaluator S eval := rfl

@[simp] theorem Sentence.translate_id (φ : Sentence S Context Call Outcome) :
    φ.translate (le_refl S) = φ := neg_map_id φ

theorem Sentence.translate_comp (h : S ⊆ T) (k : T ⊆ U) (φ : Sentence S Context Call Outcome) :
    φ.translate (h.trans k) = (φ.translate h).translate k :=
  neg_map_comp (Atom.translate h) (Atom.translate k) φ

theorem corridor_translate (h : S ⊆ T) (φ : Sentence S Context Call Outcome) :
    (corridor Context Call Outcome h).sen φ = φ.translate h := rfl

theorem corridor_id (S : Signature) :
    corridor Context Call Outcome (le_refl S) = 𝟙 (room S Context Call Outcome) :=
  (institution Context Call Outcome).map_id S

theorem corridor_comp (h : S ⊆ T) (k : T ⊆ U) :
    corridor Context Call Outcome (h.trans k) =
      corridor Context Call Outcome h ≫ corridor Context Call Outcome k :=
  (institution Context Call Outcome).map_comp (homOfLE h) (homOfLE k)

theorem corridor_reduct (h : S ⊆ T) (M : Model T Context Call Outcome) :
    (corridor Context Call Outcome h).mod.obj (Discrete.mk M) = Discrete.mk (M.reduct h) := rfl

theorem Sentence.holds_translate_iff (h : S ⊆ T) (M : Model T Context Call Outcome)
    (φ : Sentence S Context Call Outcome) :
    (φ.translate h).Holds M ↔ φ.Holds (M.reduct h) :=
  (corridor Context Call Outcome h).sat (Discrete.mk M) φ

end Silmaril.Machine.SQLite.DateTime.Institution
