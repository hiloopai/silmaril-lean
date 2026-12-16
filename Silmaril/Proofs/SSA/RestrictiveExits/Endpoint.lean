module

public import Silmaril.Proofs.SSA.RestrictiveExits.Guard

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}
  {Sg : Specs I} {B : S.Ty} {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool}

variable {F : S.EOp → Prop} {c : Check} {R : CRule → Prop}

def Holds (Sg : Specs I) (c : Check) (F : S.EOp → Prop) (B : S.Ty) : CJudg T 𝓔 → Prop
  | .reg _ L r P ε => enabled F r → ∀ γ w, w ∈ P.sat γ →
      w ∈ wp Sg B r γ (gate c L γ w (𝓔.pred .ro ε)) ()
  | .lab _ L t M => enabled F t → Valid c Sg B L t M
  | _ => True

variable {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)} {e : Tm S .pure Γ (Sg.sp f).G}
  {D : CAssn T Γ} {r : CTm T (S.etrg f :: Γ) l .reg} {ε : 𝓔.E Γ} {L : LTyR T.parts Γ l}

private theorem action_rule (hc : c.need (𝓔.pred .ro (𝓔.act f v)) → Unchanged Sg f)
    (γ : I.env Γ) (z : I.ty B) (hz : supp (𝔸 := 𝔸) γ ⊆ supp z) (w : Owned T)
    (hw : w ∈ ((liftA T ((Sg.sp f).preAt v e)).star D).sat γ)
    (ih : ∀ x u, u ∈ ((liftA T ((Sg.sp f).postAt v e)).star D.wk).sat (γ, x) →
      (Sg.fresh f → Disjoint (supp (𝔸 := 𝔸) x) (supp γ)) →
      u ∈ wp Sg B r (γ, x) (gate c L.wk (γ, x) u (𝓔.pred .ro (𝓔.wk (A := S.etrg f) ε))) ()) :
    w ∈ wp Sg B (.op f v r) γ (gate c L γ w (𝓔.pred .ro (𝓔.seq (𝓔.act f v) ε))) () := by
  obtain ⟨q, d, hq, hd, hj⟩ := hw
  refine ⟨I.val e γ, z, q, d, hq, ?_, hj⟩
  intro x hx q' hq' u hu
  have h := ih x u ⟨q', d, hq', hd, hu⟩ (fun hf => (hx hf).mono_right hz)
  rw [gate_drop] at h
  refine mono r _ (gate_comp ?_) () h
  intro n
  have read := hc (c.map (fun h => (𝓔.pred_seq _ _ _ h).1) n)
  have he : q' = q := Prod.ext
    (Prod.ext (read _ _ _ _ _ hq.1 hq'.1) (hq'.2.1.trans hq.2.1.symm)) (hq'.2.2.trans hq.2.2.symm)
  subst q'
  exact ⟨join_func hu hj, c.map (fun h => 𝓔.pred_wk _ _ (𝓔.pred_seq _ _ _ h).2) n⟩

private theorem weaken {t : CTm T Γ l p} {γ : I.env Γ} {Q R : Family T (I.lab l)} {x} {w}
    (h : w ∈ wp Sg B t γ Q x) (k : Q ≤ R) : w ∈ wp Sg B t γ R x := mono t γ k x h

private theorem addFrame {t : CTm T Γ l p} {γ : I.env Γ} {Q R : Family T (I.lab l)} {x} {w d u}
    (h : w ∈ wp Sg B t γ Q x) (k : Framed d Q R) (j : Join w d u) : u ∈ wp Sg B t γ R x :=
  framed t γ k x w u h j

/-- Isolate the one step where a typing can strengthen the exit without an
equational counterpart. The ordinary guard or concrete machine returns can
justify this step. -/
def Reinforce (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (R : CRule → Prop)
    (c : Check) (F : S.EOp → Prop) :=
  ∀ {Γ l μ B} {r : CTm T Γ l .reg} {L : LTyR T.parts Γ l} {P H : CAssn T Γ}
    {ε : 𝓔.E Γ} {γ : I.env Γ} {w : Owned T},
    R .roInv → CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) → 𝓔.pred .ro ε → enabled F r →
    w ∈ P.sat γ → w ∈ H.sat γ →
    w ∈ wp Sg B r γ (gate c L γ w (𝓔.pred .ro ε)) () →
    w ∈ wp Sg B r γ (gate c (L.and H) γ w (𝓔.pred .ro ε)) ()

theorem by_gate (inv : R .roInv → ∀ {a : Prop}, a → c.need a) : Reinforce Sg 𝓔 Ax R c F := by
  intro _ _ _ _ _ _ _ _ _ _ _ rule _ ro _ _ hf hw
  exact weaken hw (gate_and (inv rule ro) hf)

set_option maxHeartbeats 1600000 in
theorem endpoint (inv : Reinforce Sg 𝓔 Ax R c F)
    (eff : R .eqEffectReg ∨ R .eqEffectLab → ∀ {a d : Prop}, c.need a → c.need d)
    (keep : ∀ {Γ} f (v : Tm S .pure Γ (S.esrc f)), F f → c.need (𝓔.pred .ro (𝓔.act f v)) → Unchanged Sg f)
    {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) : Large I fun B => Holds Sg c F B j := by
  induction h with
  | stoup => exact .all fun _ _ _ _ _ h => ⟨h, fun n => ⟨rfl, n⟩⟩
  | top => exact .all fun _ _ _ e => e.elim
  | fst _ _ _ ih => exact ih.map fun _ s ok γ x => s ok γ (.inl x)
  | snd _ _ _ ih => exact ih.map fun _ s ok γ x => s ok γ (.inr x)
  | pair _ _ _ _ ih ik =>
    refine ih.two ik fun _ s t ok γ x => ?_
    cases x with
    | inl x => exact s ok.1 γ x
    | inr x => exact t ok.2 γ x
  | lam _ _ _ ih =>
    refine ih.map fun _ s ok γ x w h => ?_
    have u := s ok (γ, x) w h
    rw [gate_drop] at u
    exact u
  | fix _ _ _ ih ik => exact ih.two ik fun _ s t ok => (s ok.1).loop (t ok.2)
  | fixTotal _ _ _ _ _ _ ih ik =>
    refine ih.two ik fun _ s t ok => (s ok.1).loop (Valid.variant (t ?_))
    rw [CTm.wk, enabled_ren]; exact ok.2
  | forgetLab _ _ ih | forgetReg _ _ ih => exact ih
  | sletLab _ _ _ _ ih ik =>
    refine ih.two ik fun _ s t ok γ x w h => ?_
    simp only [wp]
    exact weaken (t ok.2 γ x w h) (s ok.1).compose
  | sletReg _ _ _ _ ih ik =>
    refine ih.two ik fun _ s t ok γ w h => ?_
    simp only [wp]
    exact weaken (t ok.2 γ w h) (s ok.1).compose
  | subLab _ _ _ k ih =>
    exact ih.map fun _ s ok γ x w h => weaken (s ok γ x w (k.sound.1 γ x h)) (gate_down (c.map (k.sound.2 x).1))
  | narrowLab _ _ _ k ih =>
    exact ih.map fun _ s ok γ x w h => weaken (s ok γ x w h) (gate_narrow k)
  | narrowReg _ _ _ k ih =>
    exact ih.map fun _ s ok γ w h => weaken (s ok γ w h) (gate_narrow k)
  | meet _ _ _ _ ih ik =>
    refine ih.two ik fun _ s t ok γ x w h => ?_
    rw [LTyR.at_meet] at h
    rw [LTyR.fx_meet]
    exact h.elim (fun p => weaken (s ok γ x w p) (gate_down (c.map And.left)))
      (fun p => weaken (t ok γ x w p) (gate_down (c.map And.right)))
  | frameLab _ _ _ _ ih =>
    refine ih.map fun _ s ok γ x w h => ?_
    rw [LTyR.at_star] at h
    obtain ⟨u, d, hu, hd, hj⟩ := h
    rw [LTyR.fx_star]
    exact addFrame (s ok γ x u hu) (gate_frame hd hj) hj
  | frameReg _ _ _ _ ih =>
    refine ih.map fun _ s ok γ w h => ?_
    obtain ⟨u, d, hu, hd, hj⟩ := h
    exact addFrame (s ok γ u hu) (gate_frame hd hj) hj
  | exLab _ _ _ ih =>
    refine ih.map fun _ s ok γ x w h => ?_
    rw [LTyR.at_ex] at h
    obtain ⟨a, h⟩ := h
    have u := s (by rw [CTm.wk, enabled_ren]; exact ok) (γ, a) x w h
    rw [wp_wk, gate_drop] at u
    rw [LTyR.fx_ex]; exact u
  | exReg _ _ _ ih =>
    refine ih.map fun _ s ok γ w h => ?_
    obtain ⟨a, h⟩ := h
    have u := s (by rw [CTm.wk, enabled_ren]; exact ok) (γ, a) w h
    rw [wp_wk, gate_drop] at u
    exact weaken u (gate_down (c.map (𝓔.pred_wk _ _)))
  | app _ _ _ v hv ih =>
    refine ih.map fun _ s ok γ w h => ?_
    have u := s ok γ (I.val v γ) w (by rw [← T.val_eq]; exact h)
    exact weaken u (gate_down (c.map hv.1))
  | @let_ _ _ _ _ _ _ _ v _ _ _ ih =>
    refine ih.map fun _ s ok γ w h => ?_
    have u := s ok (γ, I.val v γ) w ⟨h, (T.val_eq v γ).symm⟩
    rw [gate_drop] at u
    exact weaken u (gate_down (c.map (𝓔.pred_wk _ _)))
  | @letpair _ _ _ _ _ _ _ _ v _ _ _ ih =>
    refine ih.map fun _ s ok γ w h => ?_
    have u := s ok ((γ, (I.val v γ).1), (I.val v γ).2) w ⟨h, T.val_eq v γ⟩
    rw [gate_drop, gate_drop] at u
    exact weaken u (gate_down (c.map (fun n => 𝓔.pred_wk _ _ (𝓔.pred_wk _ _ n))))
  | @case _ _ _ _ _ _ _ _ v _ _ _ _ _ _ ih ik =>
    refine ih.two ik fun _ s t ok γ w h => ?_
    simp only [wp]
    cases ev : I.val v γ with
    | inl x =>
      have u := s ok.1 (γ, x) w ⟨h, (T.val_eq v γ).trans ev⟩
      rw [gate_drop] at u
      exact weaken u (gate_down (c.map (fun n => 𝓔.pred_wk _ _ (𝓔.pred_join _ _ _ n).1)))
    | inr x =>
      have u := t ok.2 (γ, x) w ⟨h, (T.val_eq v γ).trans ev⟩
      rw [gate_drop] at u
      exact weaken u (gate_down (c.map (fun n => 𝓔.pred_wk _ _ (𝓔.pred_join _ _ _ n).2)))
  | abort _ _ v => exact .all fun _ _ γ => (I.val v γ).elim
  | conseq _ _ _ k ih => exact ih.map fun _ s ok γ w h => s ok γ w (k γ h)
  | or _ _ _ _ ih ik => exact ih.two ik fun _ s t ok γ w h => h.elim (s ok γ w) (t ok γ w)
  | bot => exact .all fun _ _ _ _ h => h.elim
  | @op _ _ Γ _ _ f v e _ _ _ _ ih =>
    refine ih.two (cover_env Γ) fun _ s cover ok γ w hw => ?_
    obtain ⟨z, hz⟩ := cover γ
    exact action_rule (keep f v ok.1) γ z hz w hw fun x u h _ => s ok.2 (γ, x) u h
  | @opFresh _ _ Γ _ _ f v e _ _ _ fr _ ih =>
    refine ih.two (cover_env Γ) fun _ s cover ok γ w hw => ?_
    obtain ⟨z, hz⟩ := cover γ
    exact action_rule (keep f v ok.1) γ z hz w hw fun x u h hx => s ok.2 (γ, x) u ⟨h, hx fr⟩
  | subEffectReg _ _ _ k ih =>
    exact ih.map fun _ s ok γ w h => weaken (s ok γ w h) (gate_down (c.map (𝓔.pred_le _ _ _ _ k)))
  | thenReg _ _ _ δ ih =>
    exact ih.map fun _ s ok γ w h => weaken (s ok γ w h) (gate_seq _ (𝓔.pred_seq _ _ _))
  | thenLab _ _ _ δ ih =>
    refine ih.map fun _ s ok γ x w h => ?_
    rw [LTyR.at_seq] at h
    rw [LTyR.fx_seq_apply]
    exact weaken (s ok γ x w h) (gate_seq _ id)
  | roInv rule _ der ro _ _ δ ih =>
    refine ih.map fun _ s ok γ w h => ?_
    obtain ⟨u, d, ⟨hu, hf⟩, hd, hj⟩ := h
    have g := inv rule der ro ok hu hf (s ok γ u hu)
    have v := addFrame g (gate_frame hd hj) hj
    exact weaken v (gate_seq _ (𝓔.pred_seq _ _ _))
  | eqEffectReg rule _ _ _ _ ih _ _ =>
    exact ih.map fun _ s ok γ w h => weaken (s ok γ w h) (gate_down (eff (.inl rule)))
  | eqEffectLab rule _ _ k _ _ ih _ _ =>
    refine ih.map fun _ s ok γ x w h => ?_
    exact weaken (s ok γ x w (by rwa [LTyR.at_eq_of_set_eq k])) (gate_down (eff (.inr rule)))
  | _ => exact .all fun _ => by first | exact trivial | exact fun _ _ _ _ => trivial

end Silmaril.SSA.RestrictiveExits.Proofs
