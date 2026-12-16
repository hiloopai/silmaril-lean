module

public import Silmaril.SSA.Krishnaswami.Seg.Quot.Thms

/-! Uniqueness in Neel Krishnaswami's uniform quotient construction. -/

public section

universe a u v w

namespace SSA.ElgotMonad.Hom.TraceProofs

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] {M : ElgotMonad.{a, u, v} 𝔸}
  {N : ElgotMonad.{a, u, w} 𝔸}

private theorem eq_of_app {F G : Hom M N}
    (h : ∀ {X : Type u} [Nominal 𝔸 X] (m : M.T X), F.app m = G.app m) : F = G := by
  have e : @F.app = @G.app := by
    funext X i m
    exact @h X i m
  cases F
  cases G
  cases e
  rfl

theorem factor_iff (C : M.Congr) (F : Hom M N) :
    (∃! G : Hom (M.quot C) N, G.comp (mk' M C) = F) ↔
      ∀ {X : Type u} [Nominal 𝔸 X] (m m' : M.T X), C.r m m' → F.app m = F.app m' := by
  constructor
  · rintro ⟨G, rfl, _⟩ X i m m' hr
    exact congrArg G.app (qmk_eq.mpr hr)
  · intro h
    refine ⟨lift F h, eq_of_app (fun _ => rfl), ?_⟩
    intro G e
    apply eq_of_app
    intro X i q
    obtain ⟨m, rfl⟩ := Quotient.exists_rep q
    exact congrArg (fun H : Hom M N => H.app m) e

end SSA.ElgotMonad.Hom.TraceProofs
