module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Result.Defs

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.Proofs

open Core Generation
variable {T : TypeModel} {n d m : Nat} {δ : TyEnv n}

theorem bundle_injective (r : Results T) (δ : TyEnv n) (ts : Ctx n d) :
    Function.Injective (bundle r δ ts) := by
  intro xs ys h
  induction d with
  | zero => exact funext fun j => j.elim0
  | succ d ih =>
    cases d with
    | zero => exact funext (Fin.cases h fun j => j.elim0)
    | succ d =>
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      exact funext (Fin.cases h₁ (congrFun (ih _ h₂)))

theorem append_injective {a : Ty n} (δ : TyEnv n) (ts : Ctx n d) (xs ys : Env δ ts)
    (u v : Val δ a) (h : appendValue δ u ts xs = appendValue δ v ts ys) : xs = ys ∧ u = v := by
  induction d with
  | zero => exact ⟨funext fun j => j.elim0, h⟩
  | succ d ih =>
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain ⟨ht, he⟩ := ih _ _ _ h₂
    exact ⟨funext (Fin.cases h₁ (congrFun ht)), he⟩

theorem expand_pack {σ : Signature n m} {i : Fin m} (mode : Mode (σ i).arity) (dir : Bool)
    (xs : mode.Tuple T δ dir) : Positions.expand mode dir (Positions.pack mode dir xs) = xs := by
  funext j hj
  have move (k : Positions.Index mode dir) (e : k.val = j) :
      e ▸ xs k.val k.property = xs j hj := by subst j; rfl
  unfold Positions.expand Positions.pack
  exact move _ _

end Silmaril.Logic.Lem.Indreln.Source.Adapter.Proofs
