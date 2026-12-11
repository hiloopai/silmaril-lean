module

public import Silmaril.Logic.Isabelle.Logics.LCF.FirstOrder.Defs

public section
namespace Silmaril.Proofs.Logic.Isabelle.Logics.LCF.Lower

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.LCF Computational

variable (M : Model) {g a b : Ty} {k : ℕ} (η : Fin k → (firstOrder M).carrier)

private theorem eval_act (t : Tm a b) (x : FOL.Term k) :
    FOL.eval (firstOrder M) η (act t x) = put M b (denote M t (FOL.eval (firstOrder M) η x a)) :=
  eval_unary (algebra M) η _ _

private theorem eval_constant (t : Tm .void a) :
    FOL.eval (firstOrder M) η (constant t) = put M a (denote M t ⊥) :=
  eval_con (algebra M) η _

private theorem eval_pack (a b : Ty) (x y : FOL.Term k) :
    FOL.eval (firstOrder M) η (pack a b x y) =
      put M (.prod a b) (FOL.eval (firstOrder M) η x a, FOL.eval (firstOrder M) η y b) :=
  eval_binary (algebra M) η _ _ _

private theorem get_pair (x : M.D a) (y : M.D b) : put M (.prod a b) (x, y) (.prod a b) = (x, y) :=
  get_put M (.prod a b) (x, y)

theorem eval_lower (t : Tm g a) (x : FOL.Term k) :
    FOL.eval (firstOrder M) η (lowerTm t x) = put M a (denote M t (FOL.eval (firstOrder M) η x g)) := by
  induction t generalizing x <;> simp only [lowerTm, eval_act, eval_constant, eval_pack, *, get_pair, get_put]
  all_goals first | rfl | (erw [get_put]; rfl)

private theorem put_inj (x y : M.D a) : put M a x = put M a y ↔ x = y :=
  ⟨fun h => (get_put M a x).symm.trans ((congrFun h a).trans (get_put M a y)), congrArg _⟩

private theorem eval_binder (x : FOL.Term k) (y : (firstOrder M).carrier) :
    FOL.eval (firstOrder M) (Fin.cons y η) (pack g a x.shift (.var 0)) (.prod g a) =
      (FOL.eval (firstOrder M) η x g, y a) := by
  erw [eval_pack, get_pair, FOL.eval_shift]
  rfl

theorem holds_lower (p : Form g) (x : FOL.Term k) :
    FOL.holds (firstOrder M) η (lower p x) ↔ holds M p (FOL.eval (firstOrder M) η x g) := by
  induction p generalizing k with
  | bot => rfl
  | pred | adm => exact holds_pred (algebra M) η _ _
  | eq => simp only [lower, FOL.holds, eval_lower, holds]; exact put_inj M _ _
  | @less g a t u =>
    change FOL.holds (firstOrder M) η (rel _ _ _) ↔ _
    refine (holds_rel (algebra M) η _ _ _).trans ?_
    change FOL.eval (firstOrder M) η (lowerTm t x) a ≤ FOL.eval (firstOrder M) η (lowerTm u x) a ↔ _
    rw [eval_lower, eval_lower, get_put, get_put]
    rfl
  | conj _ _ h j => exact and_congr (h η x) (j η x)
  | disj _ _ h j => exact or_congr (h η x) (j η x)
  | imp _ _ h j => exact imp_congr (h η x) (j η x)
  | sub _ _ h => simp only [lower, h, eval_lower, get_put, holds]
  | @all g a p h =>
    simp only [lower, FOL.holds, h, eval_binder, holds]
    exact ⟨fun k y => by simpa only [get_put] using k (put M a y), fun k y => k (y a)⟩
  | @ex g a p h =>
    simp only [lower, FOL.holds, h, eval_binder, holds]
    exact ⟨fun ⟨y, h⟩ => ⟨y a, h⟩, fun ⟨y, h⟩ => ⟨put M a y, by rwa [get_put]⟩⟩

theorem valid_iff (p : Form g) : sat M (judgment p) ↔ ∀ ρ, holds M p ρ := by
  constructor
  · intro h ρ
    have k := (holds_lower M (fun _ : Fin 1 => put M g ρ) p (.var 0)).mp (h _ (fun _ h => (List.not_mem_nil h).elim))
    change holds M p (put M g ρ g) at k
    rwa [get_put] at k
  · exact fun h η _ => (holds_lower M η _ _).mpr (h _)

theorem locallySound : system.LocallySound sat := by
  intro M r ps j h k
  cases h with
  | fol h => exact FOL.locallySound _ _ _ _ h k
  | extra h =>
    cases h with
    | law h x => exact fun η _ => (holds_lower M η _ x).mpr (law_sound M _ h)

end Silmaril.Proofs.Logic.Isabelle.Logics.LCF.Lower
