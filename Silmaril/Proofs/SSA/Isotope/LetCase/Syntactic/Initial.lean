module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Defs

/-! # Proofs: the empty type is initial in the native LetCase syntactic category -/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.InitialProofs

open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- Instantiating a weakened term gives the term back. -/
theorem instantiate_lift {n : Nat} (t a : Tm Empty Φ n) : Tm.instantiate (Tm.lift t) a = t := by
  rw [Tm.instantiate, Tm.lift, Tm.bsubst_rename]
  conv_rhs => rw [← Tm.bsubst_id t]
  exact Tm.bsubst_congr (fun _ => rfl) t

/-- **Every native one-variable arrow out of `empty` is `abort` of the
variable.** It uses only existing exact LetCase rules: pure `letBeta` (the
term `abort x` is pure) twice and `emptyInitial` once. Abort sequencing is
not used. -/
theorem eq_abort {A : τ} {t : Tm Empty Φ 1}
    (ht : HasType Φ Γ₀ (.snoc .nil (empty : τ)) t A) :
    Equiv pe Γ₀ (.snoc .nil (empty : τ)) t (.abort (.bv 0)) A := by
  have hx : HasType Φ Γ₀ (.snoc .nil (empty : τ)) (.abort (.bv 0)) (empty : τ) := .abort .bv
  have e1 : Equiv pe Γ₀ (.snoc .nil (empty : τ)) (.let₁ (.abort (.bv 0)) (Tm.lift t))
      (Tm.instantiate (Tm.lift t) (.abort (.bv 0))) A :=
    .ax (.structural (.letBeta (.abort .bv))) (.let₁ hx (HasType.lift ht))
      (HasType.instantiate (HasType.lift ht) hx)
  rw [instantiate_lift] at e1
  have hb : HasType Φ Γ₀ (.snoc (.snoc .nil (empty : τ)) (empty : τ)) (.abort (.bv 1)) A :=
    .abort (.bv (ι := 1))
  have e2 : Equiv pe Γ₀ (.snoc .nil (empty : τ)) (.let₁ (.abort (.bv 0)) (Tm.lift t))
      (.let₁ (.abort (.bv 0)) (.abort (.bv 1))) A :=
    .ax (.structural (.emptyInitial (.bv 0) (Tm.lift t) (.abort (.bv 1))))
      (.let₁ hx (HasType.lift ht)) (.let₁ hx hb)
  have e3 : Equiv pe Γ₀ (.snoc .nil (empty : τ)) (.let₁ (.abort (.bv 0)) (.abort (.bv 1)))
      (Tm.instantiate (.abort (.bv 1)) (.abort (.bv 0))) A :=
    .ax (.structural (.letBeta (.abort .bv))) (.let₁ hx hb) (HasType.instantiate hb hx)
  exact (LocallyNameless.Equiv.symm e1).trans (e2.trans e3)

end Silmaril.Isotope.LetCase.Syntactic.InitialProofs
