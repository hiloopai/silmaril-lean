module

public import Silmaril.Proofs.SSA.BasePreservation.GhostKeyTransfer.Uniform

/-! Build certificates from arbitrary derivations. Discard the old
grades so the transfer cases need no induction hypothesis for donors.
For partial code with no inhale or parallel, build a nonblocking grade. -/

public section
namespace SSA.BasePreservation.GhostKeyTransfer.Proofs
open Nom Ref SSA.Std BaseStructure Standard Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}
  {i : sig.CTy} {b : Bool} {r : RTm (model N) Γ l i} {A : sig.Ty}

theorem substitute (h : Fixed b r) (σ : Subst Γ Δ) : Fixed b (r.subst σ) := by
  induction r generalizing Δ with
  | stoup | top | abort | par => exact h
  | fst _ a | snd _ a | app _ _ a | lam _ a | let_ _ _ a | letpair _ _ a
  | op _ _ _ a | exhale _ _ _ a | new _ a => exact a h _
  | pair _ _ a c | slet _ _ a c | fix _ _ a c | case _ _ _ a c => exact ⟨a h.1 _, c h.2 _⟩
  | observe _ _ _ a =>
    rcases h with relay | ⟨keys, h⟩
    · cases relay with
      | exit v => exact .inl (.exit (v.subst σ.lift))
    · exact .inr ⟨fun _ => keys _, a h _⟩
  | inhale _ P _ a =>
    refine ⟨h.1, ?_, a h.2.2 _⟩
    rintro γ p q ⟨u, hu⟩ ⟨v, hv⟩
    change p ∈ P.sat ((model N).substEnv σ.lift (γ, u)) at hu
    change q ∈ P.sat ((model N).substEnv σ.lift (γ, v)) at hv
    rw [Model.substEnv_lift] at hu hv
    exact h.2.1 _ p q ⟨u, hu⟩ ⟨v, hv⟩

private theorem weakened (h : Fixed b r) (A : sig.Ty) : Fixed b (r.wk (A := A)) := by
  rw [wk_eq_subst]
  exact substitute h _

private def grade (b : Bool) : Fx := ⟨False, False, b = true⟩

private theorem bound {φ : Fx} (ok : b = true → φ.nb) : (φ.both (grade b)).le (grade b) :=
  ⟨False.elim, False.elim, fun h => ⟨ok h, h⟩⟩

private theorem action_bound (f : SEOp) : ((actFx f).both (grade b)).le (grade b) :=
  bound (by cases f <;> exact fun _ => trivial)

section
variable (L M : LTyR (model N) Γ l) (X : LTyR (model N) (A :: Γ) l) (φ : Fx)

private theorem setWk : (L.wk (A := A)).set φ = (L.set φ).wk := by
  induction L <;> simp_all [LTyR.wk, LTyR.map, LTyR.set]

private theorem setEx : X.ex.set φ = (X.set φ).ex := by
  induction X <;> simp_all [LTyR.ex, LTyR.set]

private theorem setLower (ρ : (model N).ty A → (model N).ty A → Prop)
    (e : ∀ (π : FinPerm N) x y, ρ x y → ρ (π • x) (π • y)) :
    (X.lower ρ e).set φ = (X.set φ).lower ρ e := by
  induction X <;> simp_all [LTyR.lower, LTyR.set]

private theorem setMeet : (L.meet M).set φ = (L.set φ).meet (M.set φ) := by
  induction L <;> cases M <;> simp_all [LTyR.meet, LTyR.set, Fx.both]

private theorem setOne : (L.set .one).seq φ = L.set φ := by
  induction L <;> simp_all [LTyR.seq, LTyR.set, Fx.both, Fx.one]

private theorem setMono {L M : LTyR (model N) Γ l} (d : SubD L M) : SubD (L.set φ) (M.set φ) := by
  induction d with
  | top => exact .top
  | prod _ _ a c => exact .prod a c
  | arr h _ => exact .arr h (Fx.le_refl _)
end

variable {G : Assn (model N) Δ} {j : Site.J N}
local notation "E" => HeapTypicality.effects N

private theorem put (g : Reservation G) {c : Rule} (hs : Step (specs N) E (Checked G) c j)
    (ok : Uniform G c j := by trivial) : Checked G j :=
  .infer (uniform g hs ok) hs (fun _ a => a)

private theorem jump {m : Mode} {L : LTyR (model N) Γ l} {t : RTm (model N) Γ l .reg}
    {P : Assn (model N) Γ} {ε : Fx} (r : Relay t) (d : Proven (.reg m L t P ε)) :
    Proven (.reg m (L.set .one) t P Fx.one) := by
  cases r with
  | exit v =>
    cases L with
    | arr _ Q φ =>
      let K := LTyR.arr _ Q φ
      have h := Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid (fun _ _ _ _ k => k.elim) d
      refine .conseq (.app .stoup v (Fx.le_refl _)) ?_
      intro γ w hw
      have a := (h γ).triple
      rw [RTm.den_exit] at a
      obtain ⟨p, j, hp⟩ := a.exits (K.supports_post γ) hw (SepAlg.join_emp w)
        (.ret _ _) (Finset.disjoint_empty_left _)
      rw [SepAlg.join_func j (SepAlg.join_emp p)]
      exact hp

private def Build (G : Assn (model N) Δ) (b : Bool) : Site.J N → Prop
  | .reg m L r P _ => (m = .tot ∨ b = true) → Fixed b r →
      Checked G (.reg m (L.set (grade b)) r P (grade b))
  | .lab m L t M => (m = .tot ∨ b = true) → Fixed b t →
      Checked G (.lab m (L.set (grade b)) t (M.set (grade b)))
  | .eqReg .. | .eqLab .. => True

private theorem build (g : Reservation G) (d : Proven j) : Build G b j := by
  induction d with
  | eqEffectReg _ _ _ a _ _ | subEffectReg _ _ a => exact a
  | eqEffectLab _ e _ _ a _ _ =>
    have k := congrArg (fun X => X.set (grade b)) e
    simp only [LTyR.set_set] at k
    exact fun m h => k ▸ a m h
  | thenLab _ _ a | thenReg _ _ a => simpa only [Build, LTyR.set_seq] using a
  | roInv d ro X F δ _ =>
    intro _ _
    have a := Checked.readOnly (G := G) (ProtectedNames.readOnly d ro) trivial
    have c := put g (.roInv a trivial X F (grade b))
    rw [set, ← LTyR.set_star, setOne] at c
    rw [LTyR.set_seq]
    exact put g (.subEffectReg c (bound (fun _ => trivial)))
  | subLab _ e a => exact fun m h => put g (.subLab (a m h) (setMono _ e))
  | narrowLab _ e a => exact fun m h => put g (.narrowLab (a m h) (setMono _ e))
  | narrowReg _ e a => exact fun m h => put g (.narrowReg (a m h) (setMono _ e))
  | conseq _ e a => exact fun m h => put g (.conseq (a m h) e)
  | meet _ _ a c => intro m h; rw [setMeet]; exact put g (.meet (a m h) (c m h))
  | or _ _ a c => exact fun m h => put g (.or (a m h) (c m h))
  | frameReg _ F a => intro m h; rw [LTyR.set_star]; exact put g (.frameReg (a m h) F)
  | frameLab _ F a => intro m h; rw [LTyR.set_star, LTyR.set_star]; exact put g (.frameLab (a m h) F)
  | forgetReg _ a => exact fun _ h => put g (.forgetReg (a (.inl rfl) h))
  | forgetLab _ a => exact fun _ h => put g (.forgetLab (a (.inl rfl) h))
  | stoup => exact fun _ _ => put g .stoup
  | top => exact fun _ _ => put g .top
  | fst _ a => exact fun m h => put g (.fst (a m h))
  | snd _ a => exact fun m h => put g (.snd (a m h))
  | pair _ _ a c => exact fun m h => put g (.pair (a m h.1) (c m h.2))
  | sletReg _ _ a c => exact fun m h => put g (.sletReg (a m h.1) (c m h.2))
  | sletLab _ _ a c => exact fun m h => put g (.sletLab (a m h.1) (c m h.2))
  | fix _ _ a c => exact fun m h => put g (.fix (a m h.1) (c m h.2))
  | fixTotal ρ e wf _ _ a c =>
    intro m h
    have u := c m (weakened h.2 _)
    simp only [LTyR.set, setWk, setLower] at u
    rw [setEx]
    exact put g (.fixTotal ρ e wf (a m h.1) u)
  | exLab _ a =>
    intro m h
    have u := a m (weakened h _)
    rw [setWk] at u
    rw [setEx]
    exact put g (.exLab u)
  | exReg _ a =>
    intro m h
    have u := a m (weakened h _)
    rw [setWk] at u
    exact put g (.exReg (𝓔 := E) (ε := grade b) u)
  | lam _ a =>
    intro m h
    have u := a m h
    rw [setWk] at u
    exact put g (.lam (𝓔 := E) (ε := grade b) u)
  | app _ v _ a => exact fun m h => put g (.app (a m h) v (Fx.le_refl _))
  | bot => exact fun _ _ => put g (.subEffectReg (put g .bot) (Fx.one_le _))
  | abort v => exact fun _ _ => put g (.subEffectReg (put g (.abort v)) (Fx.one_le _))
  | let_ _ a =>
    intro m h
    have u := a m h
    rw [setWk] at u
    exact put g (.let_ u)
  | letpair _ a =>
    intro m h
    have u := a m h
    rw [setWk, setWk] at u
    exact put g (.letpair u)
  | case _ _ a c =>
    intro m h
    have u := a m h.1
    have v := c m h.2
    rw [setWk] at u v
    exact put g (.subEffectReg (put g (.case (𝓔 := E) (ε := grade b) (ε' := grade b) u v)) (bound id))
  | op v e _ a =>
    intro m h
    have u := a m h
    rw [setWk] at u
    exact put g (.subEffectReg (put g (.op (𝓔 := E) (ε := grade b) v e u)) (action_bound _))
  | opFresh v e hf _ a =>
    intro m h
    have u := a m h
    rw [setWk] at u
    exact put g (.subEffectReg (put g (.opFresh (𝓔 := E) (ε := grade b) v e hf u)) (action_bound _))
  | new _ a =>
    intro m h
    have u := a m h
    rw [setWk] at u
    exact put g (.subEffectReg (put g (.new (𝓔 := E) (ε := grade b) u)) (bound (fun _ => trivial)))
  | exhale e hd _ a =>
    intro m h
    have u := a m h
    rw [setWk] at u
    exact put g (.subEffectReg (put g (.exhale (𝓔 := E) (ε := grade b) e hd u)) (bound (fun _ => trivial)))
  | observe e hf d a =>
    rintro m (relay | ⟨keys, h⟩)
    · have u := jump relay d
      rw [setWk] at u
      have t := Der.observe (𝓔 := E) (ε := Fx.one) e hf u
      have v := put g (.thenReg (Checked.readOnly t ⟨trivial, trivial⟩) (grade b))
      rw [setOne] at v
      exact put g (.subEffectReg v (bound (fun _ => ⟨trivial, trivial⟩)))
    · have u := a m h
      rw [setWk] at u
      have t := put g (.observe (𝓔 := E) (ε := grade b) e hf u) (fun _ k => fixed (lift g (.next k)) keys)
      exact put g (.subEffectReg t (bound (fun _ => trivial)))
  | inhaleTotal hv _ a =>
    rintro m ⟨rfl, keys, h⟩
    have u := a m h
    rw [setWk] at u
    have t := put g (.inhaleTotal (𝓔 := E) (ε := grade false) hv u) (fun _ k => fixed (lift g k) keys)
    exact put g (.subEffectReg t ⟨False.elim, False.elim, Bool.noConfusion⟩)
  | refillTotal e hd hv _ a =>
    rintro m ⟨rfl, keys, h⟩
    have u := a m h
    rw [setWk, setWk] at u
    have t := put g (.refillTotal (𝓔 := E) (ε := grade false) e hd hv u) (fun _ k => fixed (lift g (.next k)) keys)
    exact put g (.subEffectReg t ⟨False.elim, False.elim, Bool.noConfusion⟩)
  | newInhaleTotal hv _ a =>
    rintro m ⟨rfl, keys, h⟩
    have u := a m h
    rw [setWk, setWk] at u
    have t := put g (.newInhaleTotal (𝓔 := E) (ε := grade false) hv u) (fun _ k => fixed (lift g (.next k)) keys)
    exact put g (.subEffectReg t ⟨False.elim, False.elim, Bool.noConfusion⟩)
  | par => rintro (e | rfl) h; cases e; cases h
  | inhale => rintro (e | rfl) h; cases e; cases h.1
  | _ => exact trivial

variable {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {m : Mode} {t : RTm (model N) Γ l .reg} {ε : Fx}

theorem receiver (g : Reservation G) (h : Fixed false t) (d : Proven (.reg .tot L t P ε)) :
    Checked G (.reg .tot (L.set .one) t P Fx.none) := by
  have u := build g d (.inl rfl) h
  have v := put g (.narrowReg u (SubD.set_one _))
  rw [LTyR.set_set] at v
  exact put g (.subEffectReg v (Fx.le_none _))

theorem provider (g : Reservation G) (h : Fixed true t) (d : Proven (.reg m L t P ε)) :
    Checked G (.reg m (L.set .one) t P Fx.nbOnly) := by
  have u := build g d (.inr rfl) h
  have v := put g (.narrowReg u (SubD.set_one _))
  rw [LTyR.set_set] at v
  exact put g (.subEffectReg v ⟨False.elim, False.elim, fun _ => rfl⟩)

end SSA.BasePreservation.GhostKeyTransfer.Proofs
