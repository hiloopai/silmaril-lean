module

public import Silmaril.Proofs.SSA.RestrictiveExits.Terminating.Naturality
public import Silmaril.Proofs.SSA.RestrictiveExits.Terminating.Restoration

/-! # From the full typing rules to an inductive domain -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Terminating.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m n : S.LTy} {p : S.CTy}

open RestrictiveExits.Proofs (Large cover_env wk_at)

variable {Sg : Specs I} {B : S.Ty} {E : CEffAlg T} {Ax : CAx T}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}

private def Holds (Sg : Specs I) (B : S.Ty) : CJudg T E → Prop
  | .reg μ L r P _ => μ = .tot → ∀ γ, P.sat γ ⊆ twp Sg B r γ (L.at γ) ()
  | .lab μ L t M => μ = .tot → ∀ γ, M.at γ ≤ twp Sg B t γ (L.at γ)
  | _ => True

private theorem variant {O : S.Ty} {M : LTyR T.parts (O :: Γ) m} {s : CTm T Γ l (.lab k)}
    {t : CTm T Γ (.prod k m) (.lab m)} {ρ : T.parts.ty O → T.parts.ty O → Prop} {equi}
    (wf : WellFounded ρ) (hs : Holds (E := E) Sg B (.lab .tot L s K))
    (ht : Holds (E := E) Sg B (.lab .tot (.prod K.wk (M.lower ρ equi)) t.wk M)) :
    Holds (E := E) Sg B (.lab .tot L (.fix s t) M.ex) := by
  intro _ γ x w h N pref
  rw [LTyR.at_ex] at h
  obtain ⟨i, hi⟩ := h
  suffices a : ∀ i, M.at (γ, i) ≤ N from a i x hi
  intro i
  induction i using wf.induction with
  | h i ih =>
    have e := ht rfl (γ, i)
    rw [twp_wk, Proofs.prod_at, wk_at] at e
    exact e.trans ((mono t γ (Proofs.sum_le (hs rfl γ) (by
      intro y v hv
      rw [LTyR.at_lower] at hv
      obtain ⟨j, sm, hj⟩ := hv
      exact ih j sm y hj))).trans pref)

private theorem action_rule {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {e : Tm S .pure Γ (Sg.sp f).G} {D : CAssn T Γ} {r : CTm T (S.etrg f :: Γ) l .reg}
    (γ : I.env Γ) (z : I.ty B) (hz : supp (𝔸 := 𝔸) γ ⊆ supp z) (w : Owned T)
    (hw : w ∈ ((liftA T ((Sg.sp f).preAt v e)).star D).sat γ)
    (ih : ∀ x u, u ∈ ((liftA T ((Sg.sp f).postAt v e)).star D.wk).sat (γ, x) →
      (Sg.fresh f → Disjoint (supp (𝔸 := 𝔸) x) (supp γ)) →
      u ∈ twp Sg B r (γ, x) (L.wk.at (γ, x)) ()) :
    w ∈ twp Sg B (.op f v r) γ (L.at γ) () := by
  obtain ⟨q, d, hq, hd, j⟩ := hw
  refine ⟨I.val e γ, z, q, d, hq, ?_, j⟩
  intro x hx q' hq' u hu
  have h := ih x u ⟨q', d, hq', hd, hu⟩ (fun hf => (hx hf).mono_right hz)
  rwa [wk_at] at h

private theorem frame {r : CTm T Γ l p} {F : CAssn T Γ} {γ : I.env Γ} {x w d u}
    (h : w ∈ twp Sg B r γ (L.at γ) x) (hd : d ∈ F.sat γ) (j : Join w d u) :
    u ∈ twp Sg B r γ ((L.star F).at γ) x :=
  framed r γ (fun y a b ha k => by rw [LTyR.at_star]; exact ⟨_, _, ha, hd, k⟩) x w u h j

private theorem weaken {r : CTm T Γ l .reg} {γ : I.env Γ} {Q R : Family T (I.lab l)} {w}
    (h : w ∈ twp Sg B r γ Q ()) (le : Q ≤ R) : w ∈ twp Sg B r γ R () :=
  mono r γ le () h

private theorem extend {r : CTm T Γ l p} {γ : I.env Γ} {x w δ}
    (h : w ∈ twp Sg B r γ (L.at γ) x) : w ∈ twp Sg B r γ ((L.seq δ).at γ) x :=
  mono r γ (fun y => (LTyR.at_seq L δ γ y).ge) x h

-- Equations themselves impose no condition here. In the effect
-- transfer rules the first typing supplies the entire mode guarantee.
private theorem extract
    (roExit : ∀ {Γ l μ B} {r : CTm T Γ l .reg} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {ε : E.E Γ} {γ : I.env Γ} {w : Owned T},
      CDer Sg E Ax (.reg μ L r P ε) → E.pred .ro ε → w ∈ P.sat γ →
      w ∈ twp Sg B r γ (L.at γ) () → w ∈ twp Sg B r γ (fun y => L.at γ y ∩ {w}) ())
    {j : CJudg T E} (d : CDer Sg E Ax j) : Large I fun B => Holds Sg B j := by
  induction d with
  | stoup => exact .all fun _ _ _ => le_rfl
  | top => exact .all fun _ _ _ e => e.elim
  | fst _ _ ih => exact ih.map fun _ s a γ x => s a γ (.inl x)
  | snd _ _ ih => exact ih.map fun _ s a γ x => s a γ (.inr x)
  | pair _ _ _ ih ik =>
    refine ih.two ik fun _ s t a γ x => ?_
    cases x with
    | inl y => exact s a γ y
    | inr y => exact t a γ y
  | lam _ _ ih =>
    refine ih.map fun _ s a γ x => ?_
    have h := s a (γ, x)
    rwa [wk_at] at h
  | fixTotal _ _ wf _ _ ih ik => exact ih.two ik fun _ s t => variant wf s t
  | sletLab _ _ _ ih ik =>
    exact ih.two ik fun _ s t a γ => (t a γ).trans (mono (T := T) (Sg := Sg) _ γ (s a γ))
  | sletReg _ _ _ ih ik =>
    refine ih.two ik fun _ s t a γ _ h => ?_
    simp only [twp]
    exact weaken (t a γ h) (s a γ)
  | subLab _ _ k ih => exact ih.map fun _ s a γ x => (k.sound.1 γ x).trans (s a γ x)
  | narrowLab _ _ k ih => exact ih.map fun _ s a γ => (s a γ).trans (mono (T := T) (Sg := Sg) _ γ (k.sound.1 γ))
  | narrowReg _ _ k ih => exact ih.map fun _ s a γ _ h => weaken (s a γ h) (k.sound.1 γ)
  | meet _ _ _ ih ik =>
    refine ih.two ik fun _ s t a γ x w h => ?_
    rw [LTyR.at_meet] at h
    exact h.elim (fun p => s a γ x p) (fun p => t a γ x p)
  | frameLab _ _ _ ih =>
    refine ih.map fun _ s a γ x w h => ?_
    rw [LTyR.at_star] at h
    obtain ⟨u, d, hu, hd, j⟩ := h
    exact frame (s a γ x hu) hd j
  | frameReg _ _ _ ih =>
    refine ih.map fun _ s a γ w h => ?_
    obtain ⟨u, d, hu, hd, j⟩ := h
    exact frame (s a γ hu) hd j
  | exLab _ _ ih =>
    refine ih.map fun _ s a γ x w h => ?_
    rw [LTyR.at_ex] at h
    obtain ⟨i, h⟩ := h
    have e := s a (γ, i) x h
    rwa [twp_wk, wk_at] at e
  | exReg _ _ ih =>
    refine ih.map fun _ s a γ w h => ?_
    obtain ⟨i, h⟩ := h
    have e := s a (γ, i) h
    rwa [twp_wk, wk_at] at e
  | app _ _ v _ ih =>
    exact ih.map fun _ s a γ w h => s a γ (I.val v γ) (by rw [← T.val_eq]; exact h)
  | @let_ _ _ _ _ _ _ v _ _ _ ih =>
    refine ih.map fun _ s a γ w h => ?_
    have e := s a (γ, I.val v γ) ⟨h, (T.val_eq v γ).symm⟩
    rwa [wk_at] at e
  | @letpair _ _ _ _ _ _ _ v _ _ _ ih =>
    refine ih.map fun _ s a γ w h => ?_
    have e := s a ((γ, (I.val v γ).1), (I.val v γ).2) ⟨h, T.val_eq v γ⟩
    rwa [wk_at, wk_at] at e
  | @case _ _ _ _ _ _ _ v _ _ _ _ _ _ ih ik =>
    refine ih.two ik fun _ s t a γ w h => ?_
    simp only [twp]
    cases ev : I.val v γ with
    | inl x =>
      have e := s a (γ, x) ⟨h, (T.val_eq v γ).trans ev⟩
      rwa [wk_at] at e
    | inr x =>
      have e := t a (γ, x) ⟨h, (T.val_eq v γ).trans ev⟩
      rwa [wk_at] at e
  | abort _ v => exact .all fun _ _ γ => (I.val v γ).elim
  | conseq _ _ k ih => exact ih.map fun _ s a γ => (k γ).trans (s a γ)
  | or _ _ _ ih ik => exact ih.two ik fun _ s t a γ w h => h.elim (fun p => s a γ p) (fun p => t a γ p)
  | bot => exact .all fun _ _ _ _ h => h.elim
  | @op _ Γ _ _ f v e _ _ _ _ ih =>
    refine ih.two (cover_env Γ) fun _ s cover a γ w hw => ?_
    obtain ⟨z, hz⟩ := cover γ
    exact action_rule (T := T) (Sg := Sg) γ z hz w hw fun x _ h _ => s a (γ, x) h
  | @opFresh _ Γ _ _ f v e _ _ _ fr _ ih =>
    refine ih.two (cover_env Γ) fun _ s cover a γ w hw => ?_
    obtain ⟨z, hz⟩ := cover γ
    exact action_rule (T := T) (Sg := Sg) γ z hz w hw fun x _ h hx => s a (γ, x) ⟨h, hx fr⟩
  | subEffectReg _ _ _ ih | eqEffectReg _ _ _ _ ih _ _ => exact ih
  | thenReg _ _ _ ih =>
    exact ih.map fun _ s a γ _ h => extend (s a γ h)
  | thenLab _ _ _ ih =>
    refine ih.map fun _ s a γ x => ?_
    rw [LTyR.at_seq]
    exact fun _ h => extend (s a γ x h)
  | roInv _ der ro H F δ ih =>
    refine ih.map fun _ s a γ w h => ?_
    obtain ⟨u, d, ⟨hu, hf⟩, hd, hj⟩ := h
    have g := roExit der ro hu (s a γ hu)
    refine extend (frame (weaken g ?_) hd hj)
    rintro x p ⟨hx, rfl⟩
    rw [LTyR.at_and]
    exact ⟨hx, hf⟩
  | eqEffectLab _ _ k _ _ ih _ _ =>
    exact ih.map fun _ s a γ x w h => s a γ x (by rwa [LTyR.at_eq_of_set_eq k])
  | _ => exact .all fun _ => by first | exact trivial | exact fun _ _ _ _ => trivial | exact fun h => by cases h

open _root_.SSA.Std

theorem heap_admission {Γ : Ctx sig} {l : sig.LTy} {p : sig.CTy} {u : LTm sig Γ l p}
    {L : LTyR (thr 𝔸).parts Γ l} {M : Refinement (thr 𝔸) Γ p}
    (h : TypedOn (specs 𝔸) (eff 𝔸) (ax 𝔸) (fun _ => True) .tot L u M) :
    ∃ B, Admitted (specs 𝔸) B L u M := by
  cases p with
  | reg =>
    obtain ⟨B, e⟩ := (extract (fun d ro hp ht => twp_read_only d ro hp ht) h.choose_spec.toCDer).get
    exact ⟨B, fun γ _ => e rfl γ⟩
  | lab k =>
    obtain ⟨B, e⟩ := (extract (fun d ro hp ht => twp_read_only d ro hp ht) h.toCDer).get
    exact ⟨B, e rfl⟩

end Silmaril.SSA.RestrictiveExits.Terminating.Arguments
