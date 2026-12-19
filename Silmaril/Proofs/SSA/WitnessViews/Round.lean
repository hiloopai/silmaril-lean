module

public import Silmaril.Proofs.SSA.WitnessViews.Observe

/-! # The two observations compose to the identity

Independent extension of **Neel Krishnaswami**’s *ssa-v2* base label equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/witness-views.md`.
-/

@[expose] public noncomputable section

namespace SSA.WitnessViews.Proofs

open Ref Nom SSA.Std SepAlg HeapTypicality RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Z B : sig.Ty}
open SSA.BasePreservation.Escape (Proven)

private def readAt (R : Assn (model N) (A :: Z :: Γ)) (v : Tm sig .pure Γ Z) :
    Assn (model N) (A :: Γ) :=
  R.map (fun δ => ((δ.1, (model N).val v δ.1), δ.2)) (by
    intro π γ
    change (((π • γ.1), (model N).val v (π • γ.1)), π • γ.2) = _
    rw [Model.val_smul]
    rfl)

private theorem look_subst (R : Assn (model N) (A :: Z :: Γ)) (v : Tm sig .pure Γ Z) :
    (look R).subst₁ v = look (readAt R v) := by
  have e : R.substS ((Subst.id Γ).cons v).lift = readAt R v := by
    apply Assn.ext
    rintro ⟨γ, a⟩
    change R.sat ((model N).substEnv ((Subst.id Γ).cons v).lift (γ, a)) = _
    rw [Model.substEnv_lift, Model.substEnv_cons, Model.substEnv_id]
    rfl
  change RTm.observe A _ (.app .stoup (Tm.subst ((Subst.id Γ).cons v).lift (.var .z))) = _
  rw [e]
  simp only [Tm.subst, Tm.up_pure]
  rfl

/-- When the reply can be named, remove the observation by the original law. -/
theorem view_at {R : Assn (model N) (A :: Z :: Γ)} (f : Reads R)
    {T : Assn (model N) (A :: Γ)} {K : Assn (model N) (Z :: Γ)}
    {P : Assn (model N) Γ} (v : Tm sig .pure Γ Z) (u : Tm sig .pure Γ A)
    (tv : Proven (.lab .part (arr T) (view R) (arr K)))
    (hk : P.Entails (K.subst v)) (ht : P.Entails (T.subst u))
    (hr : ∀ γ, P.sat γ ⊆ R.sat ((γ, (model N).val v γ), (model N).val u γ)) :
    Proven (.eqReg (arr T) (.app (view R) v) (.app .stoup u) P) := by
  have a : Proven (.reg .part (arr T) (.app (view R) v) P Fx.none) :=
    .conseq (.app tv v (Fx.le_refl _)) hk
  obtain ⟨b, e⟩ := look_at (Q := readAt R v) (fun δ => f (δ, (model N).val v δ)) u hr ht
  rw [← look_subst] at b e
  exact (Der.arrBeta a b).transReg e

theorem send_lab {R : Assn (model N) (A :: Z :: Γ)} (f : Reads (WitnessPackets.swap R)) :
    Proven (.lab .part (arr R.ex) (send R) (arr (hidden R))) := by
  have d : Proven (.reg .part (arr R.ex).wk (look (WitnessPackets.swap R)) (hidden R) Fx.none) :=
    look_reg f (fun ⟨_, x⟩ _ ⟨z, p⟩ => ⟨z, p, x, p⟩)
  exact .lam (.sletReg .stoup d)

theorem view_type {R : Assn (model N) (A :: Z :: Γ)} (f : Reads R) :
    Proven (.lab .part (arr (hidden R)) (view R) (arr R.ex)) :=
  view_lab f (fun ⟨_, z⟩ _ ⟨x, p⟩ => ⟨x, p, z, p⟩)

private theorem round_body {R : Assn (model N) (A :: Z :: Γ)}
    (f : Reads R) (g : Reads (WitnessPackets.swap R)) :
    Proven (.eqReg (arr (hidden R)).wk (.slet (view R).wk (look (WitnessPackets.swap R)))
      (.app .stoup (.var .z)) (hidden R)) := by
  let W := liftView (liftView R A) Z
  let p := WitnessPackets.swap R
  let key : Tm sig .pure (Z :: A :: Γ) Z := .var .z
  let arg : Tm sig .pure (Z :: A :: Γ) A := .var (.s .z)
  have a : p.Entails ((skip p Z).subst key) := by
    rintro ⟨δ, z⟩ w h
    change w ∈ p.sat (δ, (model N).val (.var .z) (δ, z))
    rw [Model.val_var]
    exact h
  have k : p.Entails (W.ex.subst key) := by
    rintro ⟨⟨γ, x⟩, z⟩ w h
    refine ⟨x, ?_⟩
    change w ∈ R.sat ((γ, (model N).val key ((γ, x), z)), x)
    simp only [key, Model.val_var]
    exact h
  have t : p.Entails ((hidden W).subst arg) := by
    rintro ⟨⟨γ, x⟩, z⟩ w h
    refine ⟨z, ?_⟩
    change w ∈ R.sat ((γ, z), (model N).val arg ((γ, x), z))
    simp only [arg, Model.val_var]
    exact h
  have wf : Reads W := fun δ => f (δ.1.1.1, δ.2)
  have tv := view_type wf
  have e := (look_at (Q := skip p Z) (fun δ => g δ.1) key a k).2
  have j : Proven (.reg .part (arr W.ex) (.app .stoup key) p Fx.none) :=
    .conseq (.app .stoup key (Fx.le_refl _)) k
  have b : Proven (.reg .part (arr (hidden W)) (.app (view W) key) p Fx.none) :=
    .conseq (.app tv key (Fx.le_refl _)) k
  have c := view_at wf key arg tv k t (by
    rintro ⟨⟨γ, x⟩, z⟩ w h
    simp only [key, arg, Model.val_var]
    exact h)
  have d := ((tv.reflLab.congSletReg e).transReg (Der.stoupBetaReg (.sletReg tv j) b)).transReg c
  apply Der.exEq (P := p)
  change Proven (.eqReg (arr (hidden W)) (.slet (view R).wk.wk (look p).wk) (.app .stoup arg) p)
  rw [view_wk, view_wk, look_wk]
  exact d

/-- The composition preserves the whole heap and the argument by derivation. -/
theorem restore {R : Assn (model N) (A :: Z :: Γ)}
    (f : Reads R) (g : Reads (WitnessPackets.swap R)) :
    Proven (.eqLab (arr (hidden R)) (.slet (.slet .stoup (view R)) (send R)) .stoup (arr (hidden R))) := by
  let T := arr (hidden R)
  have first := view_type f
  have last := send_lab g
  have st : Proven (.lab .part T .stoup T) := .stoup
  have first' : Proven (.lab .part (T.wk (A := A)) (view R).wk (arr R.ex).wk) := by
    rw [view_wk]
    exact view_type (R := liftView R A) (fun δ => f (δ.1.1, δ.2))
  have read : Proven (.reg .part (arr R.ex).wk (look (WitnessPackets.swap R)) (hidden R) Fx.none) :=
    look_reg g (fun ⟨_, x⟩ _ ⟨z, p⟩ => ⟨z, p, x, p⟩)
  have inline : Proven (.lab .part T ((send R).ssubst (view R)) T) := .lam (.sletReg first' read)
  have jump : Proven (.reg .part T.wk (.app .stoup (.var .z)) (hidden R) Fx.none) := by
    refine .conseq (.app .stoup (.var .z) (Fx.le_refl _)) ?_
    rintro ⟨γ, x⟩ w h
    change w ∈ (hidden R).sat (γ, (model N).val (.var .z) (γ, x))
    rw [Model.val_var]
    exact h
  have init := (Der.stoupBetaLab (.sletLab st first) first).congSletLab last.reflLab
  have beta := Der.stoupBetaLab (.sletLab first last) inline
  have e : Proven (.eqLab T ((send R).ssubst (view R)) (.lam (.app .stoup (.var .z))) T) :=
    .congLam (round_body f g)
  have eta : Proven (.eqLab T (.lam (.app .stoup (.var .z))) .stoup T) :=
    Der.arrEta (Sg := specs N) (𝓔 := effects N) (M := T) (L := T) (t := .stoup) (.lam jump) st
  exact ((init.transLab beta).transLab e).transLab eta

end SSA.WitnessViews.Proofs
