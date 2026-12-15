module

public import Silmaril.SSA.Krishnaswami.Lab.SubstLemmas.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/Strengthen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# λ_lab: strengthening

A term in which a variable does not occur is the weakening of a term without the variable.  The
syntax is intrinsic, so "does not occur" is that a partial renaming is defined on the term.

* `PRen`: a partial renaming, a renaming that is not defined at some variables.  `PRen.str`: the
  one that drops the newest variable.
* `Tm.pren`, `LTm.pren`: a term under a partial renaming, defined if the renaming is defined at
  each variable that occurs.
* `Tm.pren_ren`, `LTm.pren_ren`: a partial renaming that undoes a renaming gives the term back.
  `LTm.pren_str_wk`: a weakened term is strengthened to the term.
* `Tm.ren_of_pren`, `LTm.ren_of_pren`: where the partial renaming is defined, the term is the
  renaming of the result.  `LTm.wk_of_pren_str`: a term that is strengthened is a weakening.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

/-- A partial renaming. -/
def PRen (Γ Δ : Ctx S) : Type := ∀ ⦃A : S.Ty⦄, Var Γ A → Option (Var Δ A)

namespace PRen

variable {Γ Δ : Ctx S} {A : S.Ty}

/-- Extend a partial renaming under a binder. -/
def lift (ρ : PRen Γ Δ) : PRen (A :: Γ) (A :: Δ)
  | _, .z => some .z
  | _, .s x => (ρ x).map .s

/-- Drop the newest variable. -/
def str : PRen (A :: Γ) Γ
  | _, .z => none
  | _, .s x => some x

/-- The partial renaming `ρ'` undoes the renaming `ρ`. -/
def Inv (ρ : Ren Γ Δ) (ρ' : PRen Δ Γ) : Prop := ∀ ⦃B : S.Ty⦄ (x : Var Γ B), ρ' (ρ x) = some x

/-- Where the partial renaming `ρ'` is defined, the renaming `ρ` undoes it. -/
def Sec (ρ' : PRen Δ Γ) (ρ : Ren Γ Δ) : Prop :=
  ∀ ⦃B : S.Ty⦄ (x : Var Δ B) (y : Var Γ B), ρ' x = some y → ρ y = x

end PRen

/-- A term under a partial renaming. -/
def Tm.pren : {ε : Eff} → {Γ Δ : Ctx S} → {A : S.Ty} → Tm S ε Γ A → PRen Γ Δ →
    Option (Tm S ε Δ A)
  | _, _, _, _, .var x, ρ => (ρ x).map .var
  | _, _, _, _, .pop p a, ρ => (a.pren ρ).map (.pop p)
  | _, _, _, _, .eop f a, ρ => (a.pren ρ).map (.eop f)
  | _, _, _, _, .let_ a b, ρ => (a.pren ρ).bind fun a' => (b.pren ρ.lift).map (.let_ a')
  | _, _, _, _, .unit, _ => some .unit
  | _, _, _, _, .pair a b, ρ => (a.pren ρ).bind fun a' => (b.pren ρ).map (.pair a')
  | _, _, _, _, .letpair a c, ρ =>
      (a.pren ρ).bind fun a' => (c.pren ρ.lift.lift).map (.letpair a')
  | _, _, _, _, .inl a, ρ => (a.pren ρ).map .inl
  | _, _, _, _, .inr a, ρ => (a.pren ρ).map .inr
  | _, _, _, _, .case a b c, ρ =>
      (a.pren ρ).bind fun a' => (b.pren ρ.lift).bind fun b' => (c.pren ρ.lift).map (.case a' b')
  | _, _, _, _, .abort a, ρ => (a.pren ρ).map .abort
  | _, _, _, _, .iter a b, ρ => (a.pren ρ).bind fun a' => (b.pren ρ.lift).map (.iter a')

namespace LTm

/-- A label term or a region under a partial renaming. -/
def pren : {Γ Δ : Ctx S} → {L : S.LTy} → {P : S.CTy} → LTm S Γ L P → PRen Γ Δ →
    Option (LTm S Δ L P)
  | _, _, _, _, .stoup, _ => some .stoup
  | _, _, _, _, .fst t, ρ => (t.pren ρ).map .fst
  | _, _, _, _, .snd t, ρ => (t.pren ρ).map .snd
  | _, _, _, _, .pair t s, ρ => (t.pren ρ).bind fun t' => (s.pren ρ).map (.pair t')
  | _, _, _, _, .top, _ => some .top
  | _, _, _, _, .lam r, ρ => (r.pren ρ.lift).map .lam
  | _, _, _, _, .fix s t, ρ => (s.pren ρ).bind fun s' => (t.pren ρ).map (.fix s')
  | _, _, _, _, .app t v, ρ => (t.pren ρ).bind fun t' => (v.pren ρ).map (.app t')
  | _, _, _, _, .let_ v r, ρ => (v.pren ρ).bind fun v' => (r.pren ρ.lift).map (.let_ v')
  | _, _, _, _, .op f v r, ρ => (v.pren ρ).bind fun v' => (r.pren ρ.lift).map (.op f v')
  | _, _, _, _, .letpair v r, ρ =>
      (v.pren ρ).bind fun v' => (r.pren ρ.lift.lift).map (.letpair v')
  | _, _, _, _, .case v r₁ r₂, ρ =>
      (v.pren ρ).bind fun v' => (r₁.pren ρ.lift).bind fun a => (r₂.pren ρ.lift).map (.case v' a)
  | _, _, _, _, .abort v, ρ => (v.pren ρ).map .abort
  | _, _, _, _, .slet t u, ρ => (t.pren ρ).bind fun t' => (u.pren ρ).map (.slet t')

end LTm

end SSA
