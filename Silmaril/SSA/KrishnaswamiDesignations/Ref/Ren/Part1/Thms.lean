module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Ren.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Ref.Ren.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Ren.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]

namespace Interpretation

variable (I : Interpretation 𝔸 𝒟 W)

/-- Environments are equal when they agree at every variable. -/
theorem env_ext : {Γ : Ctx S} → {γ γ' : I.env Γ} →
    (∀ (A : S.Ty) (x : Var Γ A), I.var x γ = I.var x γ') → γ = γ' :=
  @proof_env_ext 𝔸 _ _ S 𝒟 W _ I

theorem var_renEnv {Δ : Ctx S} : {Γ : Ctx S} → (ρ : Ren Γ Δ) → (δ : I.env Δ) → {A : S.Ty} →
    (x : Var Γ A) → I.var x (I.renEnv ρ δ) = I.var (ρ x) δ :=
  @proof_var_renEnv 𝔸 _ _ S 𝒟 W _ I Δ

theorem renEnv_smul {Γ Δ : Ctx S} (ρ : Ren Γ Δ) (π : FinPerm 𝔸) (δ : I.env Δ) :
    I.renEnv ρ (π • δ) = π • I.renEnv ρ δ :=
  I.env_ext fun A x => by rw [var_renEnv, var_smul, var_smul, var_renEnv]

theorem renEnv_lift {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (δ : I.env Δ) (a : I.ty A) :
    I.renEnv (ρ.lift (A := A)) ((δ, a) : I.env (A :: Δ)) = (I.renEnv ρ δ, a) :=
  proof_renEnv_lift I ρ δ a

theorem renEnv_wk {Γ : Ctx S} {A : S.Ty} (γ : I.env Γ) (a : I.ty A) :
    I.renEnv (Ren.wk (A := A)) ((γ, a) : I.env (A :: Γ)) = γ :=
  I.env_ext fun B x => by
    rw [var_renEnv]
    rfl

theorem val_ren : {Γ Δ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) → (ρ : Ren Γ Δ) →
    (δ : I.env Δ) → I.val (v.ren ρ) δ = I.val v (I.renEnv ρ δ) :=
  @proof_val_ren 𝔸 _ _ S 𝒟 W _ I

end Interpretation

variable {I : Interpretation 𝔸 𝒟 W}

/-- Renaming of an assertion. -/
def Assn.ren {Γ Δ : Ctx S} (P : Assn I Γ) (ρ : Ren Γ Δ) : Assn I Δ :=
  P.map (I.renEnv ρ) (I.renEnv_smul ρ)

namespace RTm

/-- Rename the value variables. -/
def ren : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} → RTm I Γ l P → Ren Γ Δ → RTm I Δ l P
  | _, _, _, _, .stoup, _ => .stoup
  | _, _, _, _, .fst t, ρ => .fst (t.ren ρ)
  | _, _, _, _, .snd t, ρ => .snd (t.ren ρ)
  | _, _, _, _, .pair t s, ρ => .pair (t.ren ρ) (s.ren ρ)
  | _, _, _, _, .top, _ => .top
  | _, _, _, _, .lam r, ρ => .lam (r.ren ρ.lift)
  | _, _, _, _, .fix s t, ρ => .fix (s.ren ρ) (t.ren ρ)
  | _, _, _, _, .app t v, ρ => .app (t.ren ρ) (v.ren ρ)
  | _, _, _, _, .let_ v r, ρ => .let_ (v.ren ρ) (r.ren ρ.lift)
  | _, _, _, _, .op f v r, ρ => .op f (v.ren ρ) (r.ren ρ.lift)
  | _, _, _, _, .letpair v r, ρ => .letpair (v.ren ρ) (r.ren ρ.lift.lift)
  | _, _, _, _, .case v r₁ r₂, ρ => .case (v.ren ρ) (r₁.ren ρ.lift) (r₂.ren ρ.lift)
  | _, _, _, _, .abort v, ρ => .abort (v.ren ρ)
  | _, _, _, _, .slet t u, ρ => .slet (t.ren ρ) (u.ren ρ)
  | _, _, _, _, .inhale A P r, ρ => .inhale A (P.ren ρ.lift) (r.ren ρ.lift)
  | _, _, _, _, .exhale A P r, ρ => .exhale A (P.ren ρ.lift) (r.ren ρ.lift)
  | _, _, _, _, .observe A P r, ρ => .observe A (P.ren ρ.lift) (r.ren ρ.lift)
  | _, _, _, _, .new r, ρ => .new (r.ren ρ.lift)
  | _, _, _, _, .par r₁ r₂ r, ρ => .par (r₁.ren ρ) (r₂.ren ρ) (r.ren ρ.lift.lift)

theorem fam_ren {Γ Δ : Ctx S} {A : S.Ty} (P : Assn I (A :: Γ)) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    (P.ren ρ.lift).fam δ = P.fam (I.renEnv ρ δ) := by
  ext a : 2
  show P.sat (I.renEnv ρ.lift (δ, a)) = P.sat (I.renEnv ρ δ, a)
  rw [I.renEnv_lift]

variable {I : Model 𝔸 𝒟 W}

/-- Weaken by one variable. -/
abbrev wk {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : RTm I♭ Γ l P) : RTm I♭ (A :: Γ) l P :=
  t.ren Ren.wk

end RTm

variable {I : Model 𝔸 𝒟 W}

/-! ### The rule `∃` -/

theorem LTyR.at_smul {Γ : Ctx S} {l : S.LTy} (L : LTyR I♭ Γ l) (π : FinPerm 𝔸) (γ : I.env Γ)
    (e : I.lab l) : L.at (π • γ) (π • e) = π • L.at γ e :=
  LTyR.proof_at_smul L π γ e

section Ex

variable (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hI hW1

/-- A precondition that is a union over a ghost.  4.2 (b) and (e). -/
theorem holdsL_ex {m : Mode} {ε : Fx} {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {c : I.T X}
    (D : Finset 𝔸) (hc : Supports (↑D : Set 𝔸) c) {Pf : Y → Set W}
    (hPf : ∀ π : FinPerm 𝔸, (∀ b ∈ D, π b = b) → ∀ a, π • Pf a = Pf (π • a))
    {Q : Set (X × W)} {e : X → Fx} (h : ∀ a, I.M.HoldsL m ε (D ∪ supp a) c (Pf a) Q e) :
    I.M.HoldsL m ε D c {w | ∃ a, w ∈ Pf a} Q e :=
  Machine.HoldsL.union fun a =>
    Machine.HoldsL.shrink (Machine.withGhost_noInvent hI hW1) hW1 hc hPf (Qf := fun _ => Q) h a

end Ex

end Ref

end SSA.Designated
