module

public import Silmaril.SSA.WitnessPackets.Defs
public import Silmaril.SSA.BaseRecordEquality.Meet.Thms

/-! A packet reader in Neel Krishnaswami's original refined SSA. -/

@[expose] public noncomputable section

namespace SSA.WitnessPackets.Proofs

open Ref Nom SSA.Std HeapTypicality SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B Z : sig.Ty}
local notation "D" => Der (specs N) (effects N)

def shift (P : Assn (model N) (A :: Γ)) (B : sig.Ty) : Assn (model N) (A :: B :: Γ) :=
  P.map (fun δ => (δ.1.1, δ.2)) (fun _ _ => rfl)

def insert (P : Assn (model N) (A :: Z :: Γ)) (B : sig.Ty) : Assn (model N) (A :: Z :: B :: Γ) :=
  P.map (fun δ => ((δ.1.1.1, δ.1.2), δ.2)) (fun _ _ => rfl)

def entry (Q : Assn (model N) (A :: Z :: Γ)) (P : Assn (model N) (A :: Γ)) : Assn (model N) (Z :: Γ) :=
  (Q.star (shift P Z)).ex

def release (Q : Assn (model N) Γ) (v : Var Γ A) : RTm (model N) Γ (.arr A) .reg :=
  .exhale .unit Q.wk (.app .stoup (.var (.s v)))

def reader (Q : Assn (model N) (A :: Γ)) : RTm (model N) Γ (.arr A) .reg :=
  .observe A Q (release Q .z)

def receive (Q : Assn (model N) (A :: Z :: Γ)) : RTm (model N) Γ (.arr A) (.lab (.arr Z)) :=
  .lam (reader Q)

private theorem ren_wk {Δ : Ctx sig} (Q : Assn (model N) Γ) (ρ : Ren Γ Δ) :
    (Q.wk (A := B)).ren ρ.lift = (Q.ren ρ).wk := by
  apply Assn.ext
  rintro ⟨γ, x⟩
  change Q.sat ((model N).renEnv ρ.lift (γ, x)).1 = _
  rw [Model.renEnv_lift]
  rfl

theorem receive_wk (Q : Assn (model N) (A :: Z :: Γ)) :
    (receive Q).wk (A := B) = receive (insert Q B) := by
  have h : Q.ren (Ren.wk (A := B)).lift.lift = insert Q B := by
    apply Assn.ext
    rintro ⟨⟨⟨γ, b⟩, z⟩, a⟩
    change Q.sat ((model N).renEnv Ren.wk.lift.lift (((γ, b), z), a)) = _
    rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk]
    rfl
  simp [receive, reader, release, RTm.wk, RTm.ren, Tm.ren, Ren.lift, ren_wk, h]

private theorem reader_wk (Q : Assn (model N) (A :: Γ)) :
    (reader Q).wk (A := B) = reader (shift Q B) := by
  have h : Q.ren (Ren.wk (A := B)).lift = shift Q B := by
    apply Assn.ext
    rintro ⟨⟨γ, b⟩, a⟩
    change Q.sat ((model N).renEnv Ren.wk.lift ((γ, b), a)) = _
    rw [Model.renEnv_lift, Model.renEnv_wk]
    rfl
  simp [reader, release, RTm.wk, RTm.ren, Tm.ren, Ren.lift, ren_wk, h]

theorem precise {Q : Assn (model N) (A :: Γ)} (hq : ∀ δ, (Q.fam δ).Determinate)
    (δ : (model N).env (A :: Γ)) : ((Q.wk (A := .unit)).fam δ).Determinate :=
  fun _ _ _ _ _ _ _ j k h g => ⟨rfl, (hq δ.1 j k (a₁ := δ.2) (a₂ := δ.2) h g).2⟩

theorem var_call (P : Assn (model N) (A :: Γ)) (v : Var Γ A) :
    D (.reg .part (.arr A P .none) (.app .stoup (.var v)) (P.subst (.var v)) Fx.none) :=
  .app .stoup (.var v) (Fx.le_refl _)

private theorem release_type {Q : Assn (model N) Γ}
    (h : ∀ δ, ((Q.wk (A := .unit)).fam δ).Determinate) (P : Assn (model N) (A :: Γ)) (v : Var Γ A) :
    D (.reg .part (.arr A P .none) (release Q v) (Q.star (P.subst (.var v))) Fx.none) := by
  have a := var_call (shift P .unit) (.s v)
  refine .subEffectReg (.exhale (P := Q.wk) (F := P.subst (.var v)) (𝓔 := effects N) (ε := (effects N).inhale)
    .unit h (.conseq a ?_)) (Fx.le_none _)
  rintro ⟨γ, z⟩ w ⟨hw, _⟩
  change w ∈ P.sat (γ, (model N).val (.var (.s v)) (γ, z))
  rw [Model.val_var]
  change w ∈ P.sat (γ, (model N).val (.var v) γ) at hw
  rwa [Model.val_var] at hw

theorem shift_var (P : Assn (model N) (A :: Γ)) : (shift P A).subst (.var .z) = P := by
  apply Assn.ext
  rintro ⟨γ, x⟩
  change P.sat (γ, (model N).val (.var .z) (γ, x)) = _
  rw [Model.val_var]
  rfl

private theorem release_subst (Q : Assn (model N) (A :: Γ)) (v : Var Γ A) :
    (release Q .z).subst₁ (.var v) = release (Q.subst (.var v)) v := by
  have h : Q.substS ((Subst.id Γ).cons (.var v)) = Q.subst (.var v) := by
    apply Assn.ext
    intro γ
    change Q.sat ((model N).substEnv _ γ) = _
    rw [Model.substEnv_cons, Model.substEnv_id]
    rfl
  simp [release, RTm.subst₁, RTm.subst, Assn.substS_wk, h, Tm.subst, Subst.lift, Subst.cons, Tm.ren, Ren.wk]

/-- With a known payload, remove the observation and retain the exhale. -/
theorem read_at {Q : Assn (model N) (A :: Γ)} (hq : ∀ γ, (Q.fam γ).Determinate)
    (P : Assn (model N) (A :: Γ)) (v : Var Γ A) :
    let R := (Q.subst (.var v)).star (P.subst (.var v))
    D (.reg .part (.arr A P .none) (reader Q) R Fx.none) ∧
    D (.reg .part (.arr A P .none) (release (Q.subst (.var v)) v) R Fx.none) ∧
    D (.eqReg (.arr A P .none) (reader Q) (release (Q.subst (.var v)) v) R) := by
  let R := (Q.subst (.var v)).star (P.subst (.var v))
  let L := LTyR.arr A P .none
  have f : ∀ γ, (Q.fam γ).Functional := fun γ => (hq γ).functional
  have g := release_type (precise hq) (shift P A) .z
  rw [shift_var] at g
  have a : D (.reg .part L (reader Q) R Fx.none) := by
    refine .subEffectReg (.observe (𝓔 := effects N) (ε := (effects N).inhale)
      (.var v) f (.conseq g ?_)) (Fx.le_none _)
    rintro ⟨γ, x⟩ w ⟨hw, eq⟩
    change x = (model N).val (.var v) γ at eq
    subst x
    exact hw
  have b := release_type (Q := Q.subst (.var v))
    (fun γ => precise hq (γ, (model N).val (.var v) γ)) P v
  have e := Der.observeLaw (.var v) (release Q .z) f (by
    rintro γ w ⟨p, s, hp, _, j⟩
    exact ⟨p, s, hp, trivial, j⟩) a ((release_subst Q v).symm ▸ b)
  rw [release_subst] at e
  exact ⟨a, b, e⟩

private theorem reader_type {Q : Assn (model N) (A :: Γ)} (hq : ∀ γ, (Q.fam γ).Determinate)
    (P : Assn (model N) (A :: Γ)) :
    D (.reg .part (.arr A P .none) (reader Q) (Q.star P).ex Fx.none) := by
  apply Der.exReg
  rw [reader_wk]
  have h := (read_at (Q := shift Q A) (fun δ => hq δ.1) (shift P A) .z).1
  rwa [shift_var, shift_var] at h

theorem receive_type {Q : Assn (model N) (A :: Z :: Γ)} (hq : ∀ δ, (Q.fam δ).Determinate)
    (P : Assn (model N) (A :: Γ)) :
    D (.lab .part (.arr A P .none) (receive Q) (.arr Z (entry Q P) .none)) :=
  Der.lam (𝓔 := effects N) (L := .arr A P .none) (reader_type hq (shift P Z))

end SSA.WitnessPackets.Proofs
