module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Witness.Defs

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.Proofs

open Core Generation

private theorem uniform_value (D : TypeModel) (δ : TyEnv 0) (a : Ty 0) (h : uniform a) :
    @Val 0 D δ a = @Val 0 TypeModel.unit Fin.elim0 a := by
  induction a with
  | param _ | named _ _ _ _ => cases h
  | bool | nat => rfl
  | list _ ih => exact congrArg List (ih h)
  | prod _ _ l r => exact congrArg₂ Prod (l (Bool.and_eq_true_iff.mp h).1) (r (Bool.and_eq_true_iff.mp h).2)
  | arr _ _ l r =>
    exact congrArg₂ (fun x y : Type => x → y) (l (Bool.and_eq_true_iff.mp h).1) (r (Bool.and_eq_true_iff.mp h).2)

variable (ls : Layouts) (base : TypeModel) (path : Elaboration.Key) (x : String)
  {m : Nat} {s : Shape 0 m} {i : Fin m} {r : Registered}

theorem layout_value (hl : ls.lookup (nullary path x) = some r)
    (hs : r.layout = ⟨m, s, i⟩) (hu : nullary path x ≠ unitHead)
    (hf : ∀ k j, uniform ((s.ctor k).locals.types j)) (δ : TyEnv 0) :
    s.value (ls.types base) δ i = @Val 0 (ls.types base) δ (named path x) := by
  have hm : maybeHead ≠ nullary path x := fun e => by cases congrArg TypeCtor.arity e
  have hc : @Val 0 (ls.types base) δ (named path x) = r.layout.value := by
    rw [nullary_val, Layouts.types, TypeModel.bind_other _ hm, TypeModel.bind_other _ hu.symm]
    simp only [hl]
  rw [hc, hs]
  apply congrArg (fun fields => Tree s fields i)
  funext k
  exact congrArg (fun f : Fin (s.ctor k).locals.arity → Type => ∀ j, f j)
    (funext fun j => uniform_value (ls.types base) δ _ (hf k j))

end Silmaril.Logic.Lem.Indreln.Source.Adapter.Proofs
