module

public import Silmaril.SSA.ThreadS7.Defs

/-! # Postponing detach in Neel Krishnaswami's threaded calculus

New proofs for the standard grade algebra. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.ThreadS7.Arguments

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l : sig.LTy}
  {Sg : Specs (model 𝔸)} {Ax : CAx (thr 𝔸)} {μ : Mode}
  {L : LTyR (thr 𝔸).parts Γ l} {P : CAssn (thr 𝔸) Γ} {ε : Fx}
  {v : Tm sig .pure Γ (.base .tid)} {s t : CTm (thr 𝔸) Γ l .reg}

private theorem weaken {A : sig.Ty} (i : Delay v s t) : Delay (v.wk (B := A)) s.wk t.wk := by
  cases i with
  | fork P Q c r =>
    simp only [CTm.wk, CTm.ren, Tm.ren_wk]
    exact .fork _ _ _ _
  | newlock R r =>
    simp only [CTm.wk, CTm.ren, Tm.ren_wk]
    exact .newlock _ _
  | join => exact .join _ _
  | detach => exact .detach _ _
  | acquire => exact .acquire _ _
  | release => exact .release _ _
  | destroy => exact .destroy _ _

private theorem wk_handle {A : sig.Ty} (Q : FmlIn (thr 𝔸) Γ) :
    (handle v Q).wk (A := A) = handle v.wk Q.wk := by
  apply Assn.ext
  rintro ⟨γ, a⟩
  unfold handle
  dsimp only [Assn.wk]
  rw [Ref.Model.val_wk']
  rfl

private theorem interchange (X Y F : CAssn (thr 𝔸) Γ) :
    X.star (Y.star F) = Y.star (X.star F) := by
  rw [← star_assoc, star_comm X Y, star_assoc]

private theorem commute (b e : Fx) :
    (b.both (Fx.nbOnly.both e)).le (Fx.nbOnly.both (b.both e)) :=
  ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩,
    fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

private theorem inside {Q : FmlIn (thr 𝔸) Γ} {F : CAssn (thr 𝔸) Γ}
    (he : ∀ γ, ∀ p ∈ (thr 𝔸).sem (Q.at γ), p = emp)
    (d : CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg μ L s (P.star F) ε)) :
    CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv
      (.reg μ L (.detach v s) (P.star ((handle v Q).star F)) (Fx.nbOnly.both ε)) := by
  rw [interchange]
  exact .detach (by simp [CRule.NoRoInv]) μ he d

private theorem outside {Y F : CAssn (thr 𝔸) Γ} {b : Fx}
    (d : CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg μ L t (P.star (Y.star F)) (b.both (Fx.nbOnly.both ε)))) :
    CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg μ L t (Y.star (P.star F)) (Fx.nbOnly.both (b.both ε))) := by
  rw [interchange]
  exact .subEffectReg (CRule.noRoInv_of_isGen _ rfl) _ d (commute b ε)

private theorem throughRule {Q : FmlIn (thr 𝔸) Γ} {c : CRule}
    (he : ∀ γ, ∀ p ∈ (thr 𝔸).sem (Q.at γ), p = emp) (i : Delay v s t) (hc : c.isStr = false)
    (d : CStep Sg (eff 𝔸) Ax (CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv) c (.reg μ L s P ε)) :
    CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg μ L t ((handle v Q).star P) (Fx.nbOnly.both ε)) := by
  cases i with
  | join =>
    obtain ⟨R, F, a, rfl, h | h⟩ := d.join_inv hc
    · obtain ⟨rfl, rfl, g⟩ := h
      exact outside (.join (by simp [CRule.NoRoInv]) (inside he g))
    · obtain ⟨rfl, m, O, hb, rfl, g⟩ := h
      exact outside (.joinTotal (by simp [CRule.NoRoInv]) hb (inside he g))
  | detach w r =>
    obtain ⟨R, F, a, rfl, rfl, hr, g⟩ := d.detach_inv hc
    rw [interchange]
    exact .detach (by simp [CRule.NoRoInv]) μ hr (.detach (by simp [CRule.NoRoInv]) μ he g)
  | acquire =>
    obtain ⟨R, F, m, O, a, x, hx, hx', hb, rfl, g, h | ⟨_, h⟩⟩ := d.acquire_inv hc
    all_goals
      subst ε
      exact outside (.acquire (by simp [CRule.NoRoInv]) μ hb (inside he g))
  | release =>
    obtain ⟨R, F, m, O, a, x, hx, hx', rfl, rfl, hh, g⟩ := d.release_inv hc
    exact outside (.release (by simp [CRule.NoRoInv]) μ hh (inside he g))
  | destroy =>
    obtain ⟨R, F, a, rfl, rfl, g⟩ := d.destroy_inv hc
    exact outside (.destroy (by simp [CRule.NoRoInv]) μ (inside he g))
  | newlock =>
    obtain ⟨F, a, rfl, rfl, hp, hh, g⟩ := d.newlock_inv hc
    have k := inside (v := v.wk) (Q := Q.wk) (fun γ => he γ.1) g
    rw [← wk_handle, ← wk_star] at k
    exact outside (.newlock (by simp [CRule.NoRoInv]) μ hp hh k)
  | fork =>
    obtain ⟨F, φ, a, b, rfl, rfl, hp, g, child⟩ := d.fork_inv hc
    have k := inside (v := v.wk) (Q := Q.wk) (fun γ => he γ.1) g
    rw [← wk_handle, ← wk_star] at k
    rw [interchange]
    refine .subEffectReg (CRule.noRoInv_of_isGen _ rfl) μ ?_
      (Fx.both_mono (Fx.le_refl Fx.nbOnly) (commute a b))
    rcases child with ⟨rfl, h⟩ | ⟨rfl, hh, h⟩
    · exact .fork (by simp [CRule.NoRoInv]) hp h k
    · exact .forkTotal (by simp [CRule.NoRoInv]) hp hh h k

private theorem adm (c : CRule) (hc : c.isGen = true) : CRule.NoRoInv c :=
  CRule.noRoInv_of_isGen c hc

private theorem throughGen {ε : (eff 𝔸).E Γ}
    (d : GenReg Sg Ax CRule.NoRoInv (CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv) μ L s P ε) :
    ∀ {v t} (Q : FmlIn (thr 𝔸) Γ), Delay v s t → (∀ γ, ∀ p ∈ (thr 𝔸).sem (Q.at γ), p = emp) →
      CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg μ L t ((handle v Q).star P) (Fx.nbOnly.both ε)) := by
  induction d with
  | rule _ _ hc d hm hl hp he =>
    intro v t Q i empty
    have g := (throughRule empty i hc d).toMode_reg (adm _ rfl) hm
    exact .subEffectReg (adm _ rfl) _ (.conseq (adm _ rfl) _ (.narrowReg (adm _ rfl) _ g hl)
      (star_mono (.refl _) hp)) (Fx.both_mono (Fx.le_refl _) he)
  | or _ _ hp a b =>
    intro v t Q i empty
    refine .conseq (adm _ rfl) _ (.or (adm _ rfl) _ (a Q i empty) (b Q i empty)) ?_
    intro γ w hw
    obtain ⟨p, q, h₁, h₂, hj⟩ := hw
    rcases hp γ h₂ with h | h
    · exact .inl ⟨p, q, h₁, h, hj⟩
    · exact .inr ⟨p, q, h₁, h, hj⟩
  | ex _ hp ih =>
    intro v t Q i empty
    have g := ih Q.wk (weaken i) (fun γ => empty γ.1)
    rw [← wk_handle] at g
    refine .conseq (adm _ rfl) _ (.exReg (adm _ rfl) _ g) ?_
    rw [← star_ex]
    exact star_mono (.refl _) hp
  | bot hp =>
    intro v t Q _ _
    exact .subEffectReg (adm _ rfl) _ (.conseq (adm _ rfl) _ (.bot (adm _ rfl) _)
      (fun γ _ ⟨_, _, _, h, _⟩ => (hp γ h).elim)) (Fx.one_le _)

private theorem fromDetach {ε : (eff 𝔸).E Γ} {r : CTm (thr 𝔸) Γ l .reg}
    (d : GenReg Sg Ax CRule.NoRoInv (CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv) μ L r P ε) :
    ∀ {v s t}, r = .detach v s → Delay v s t →
      CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg μ L t P ε) := by
  induction d with
  | rule _ _ hc d hm hl hp he =>
    rintro v s t rfl i
    obtain ⟨Q, F, a, rfl, rfl, empty, g⟩ := d.detach_inv hc
    have d' := throughGen (g.gen_reg adm CRule.not_noRoInv
      (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)) Q i empty
    exact .subEffectReg (adm _ rfl) _ (.conseq (adm _ rfl) _
      (.narrowReg (adm _ rfl) _ (d'.toMode_reg (adm _ rfl) hm) hl) hp) he
  | or _ _ hp a b =>
    exact fun e i => .conseq (adm _ rfl) _ (.or (adm _ rfl) _ (a e i) (b e i)) hp
  | ex _ hp ih =>
    rintro v s t rfl i
    exact .conseq (adm _ rfl) _ (.exReg (adm _ rfl) _ (ih rfl (weaken i))) hp
  | bot hp =>
    exact fun _ _ => .subEffectReg (adm _ rfl) _ (.conseq (adm _ rfl) _ (.bot (adm _ rfl) _) hp)
      (Fx.one_le _)

/-- Postpone a detach past any of the seven prefixes at the original
mode, grade and rule selection. Only the left endpoint is needed. -/
theorem delay (i : Delay v s t) (d : CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg μ L (.detach v s) P ε)) :
    CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg μ L t P ε) :=
  fromDetach (d.gen_reg adm CRule.not_noRoInv (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)) rfl i

/-- The exchange is precisely a permitted pinned outer law. -/
theorem delay_law (i : Delay v s t) :
    CLaw (eff 𝔸) Ax (CDer Sg (eff 𝔸) Ax) true L (.detach v s) t P := by
  cases i with
  | fork => exact .detachFork _ _ _ _ _
  | join => exact .detachJoin _ _ _
  | detach => exact .detachDetach _ _ _
  | newlock => exact .detachNewlock _ _ _
  | acquire => exact .detachAcquire _ _ _
  | release => exact .detachRelease _ _ _
  | destroy => exact .detachDestroy _ _ _

/-- A single typing also suffices to derive the outer equation. -/
theorem delay_eq (i : Delay v s t) (d : CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg μ L (.detach v s) P ε)) :
    CDer Sg (eff 𝔸) Ax (.eqReg true L (.detach v s) t P) :=
  .law (delay_law i) (fun _ h => h) (d.toCDer.toMode_reg (.part μ))
    ((delay i d).toCDer.toMode_reg (.part μ))

end SSA.ThreadS7.Arguments
