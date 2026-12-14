module

public import Silmaril.Calculi.Forth.ToSSA.Defs
public import Silmaril.Calculi.Forth.Typed.Framing

public section
namespace Silmaril.Calculi.Forth.ToSSA.Proofs

open Typed Isotope Isotope.LambdaSSA

variable {A N P T Φ : Type} {S : Spec A P T} [HasTy Φ (Ty T)]

theorem split_typed (i t : Shape T) (Γ : VCtx (Ty T)) :
    Tm.HasType (stackTy (i ++ t) :: Γ) (split (Φ := Φ) i.length)
      (.product (stackTy i) (stackTy t)) := by
  induction i generalizing Γ with
  | nil => exact .pair .unit (.var rfl)
  | cons x i ih =>
    exact .let₂ (.var rfl) (.let₂ (ih _) (.pair (.pair (.var rfl) (.var rfl)) (.var rfl)))

theorem join_typed (i t : Shape T) (Γ : VCtx (Ty T)) (k : Nat)
    (hk : At (stackTy i :: Γ) k (stackTy t)) :
    Tm.HasType (stackTy i :: Γ) (join (Φ := Φ) i.length k) (stackTy (i ++ t)) := by
  induction i generalizing Γ k with
  | nil => exact .var hk
  | cons x i ih => exact .let₂ (.var rfl) (.pair (.var rfl) (ih _ _ hk))

variable {d : Dictionary A N P} {ws : Code A N P} {i o : Shape T}

theorem compile_typed (f : Finite S d ws i o) (Γ : VCtx (Ty T)) :
    Tm.HasType (stackTy i :: Γ) (compile f) (stackTy o) := by
  induction f generalizing Γ with
  | skip => exact .var rfl
  | lit => exact .pair (.op .unit) (.var rfl)
  | call _ _ ih => exact ih _
  | seq _ _ ih ig => exact .let₁ (ih _) (ig _)
  | prim hp =>
    obtain ⟨e, ok, t, rfl, rfl⟩ := hp
    exact .let₂ (split_typed e.input t Γ)
      (.let₁ (.op (.var rfl)) (join_typed e.output t _ 1 rfl))
  | branch _ _ _ ih ig =>
    exact .let₂ (.var rfl) (.case (.op (.var rfl)) (.let₁ (.var rfl) (ih _))
      (.let₁ (.var rfl) (ig _)))

theorem compile_frame (f : Finite S d ws i o) (s : Shape T) :
    compile (f.frame s) = compile f := by
  induction f with
  | skip | lit | prim => rfl
  | call _ _ ih => exact ih
  | seq _ _ ih ig => exact congr (congrArg Tm.let₁ ih) ig
  | branch ok _ _ ih ig => exact congr (congrArg (branch ok) ih) ig

end Silmaril.Calculi.Forth.ToSSA.Proofs
