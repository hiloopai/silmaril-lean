module

public import Silmaril.SSA.SpawnLaws.Image.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Image.Parallel
import Silmaril.Proofs.SSA.SpawnLaws.Image.Rename

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

variable {Sg : Specs I} {𝓔 : EffAlg I} {j : Judg I 𝓔}

private theorem serial_wk {A : S.Ty} (t : RTm I Γ l T) (γ : I.env Γ) (a : I.ty A) :
    (serial (t.wk (A := A))).den (γ, a) = (serial t).den γ := by
  rw [RTm.wk, serial_ren, Model.renEnv_wk]

private theorem ex_label {A : S.Ty} {k : S.LTy} {M : LTyR I (A :: Γ) k}
    {t : RTm I Γ l (.lab k)} (h : AgreeLab t.wk (serial t.wk) M) :
    AgreeLab t (serial t) M.ex := by
  intro γ e w hw
  rw [LTyR.at_ex] at hw
  obtain ⟨a, ha⟩ := hw
  have hh := h (γ, a) e w ha
  rwa [RTm.den_wk, serial_wk] at hh

-- Forget the decreasing measure of a total body when using partial loop congruence.
private theorem body_typ (hE : I.mach.Equivariant)
    {k k' : S.LTy} {O : S.Ty} {K : LTyR I Γ k} {M : LTyR I (O :: Γ) k'}
    {t : RTm I Γ (.prod k k') (.lab k')}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (ht : TypLab (.prod K.wk (M.lower ρ hρ)) t.wk M) :
    TypLab (.prod K M.ex) t M.ex := by
  intro γ e w hw
  rw [LTyR.at_ex] at hw
  obtain ⟨a, ha⟩ := hw
  have hh := ht (γ, a) e
  rw [RTm.den_wk] at hh
  apply Machine.Triple.conseq (Machine.withGhost_equivariant hE)
    ((LTyR.prod K.wk (M.lower ρ hρ)).supports_post (γ, a))
    ((LTyR.prod K M.ex).supports_post γ) hh (le_refl _) ?_ w ha
  rw [LTyR.post_prod, LTyR.post_prod, LTyR.post_wk, LTyR.post_lower, LTyR.post_ex]
  rintro ⟨x | y, v⟩ hv
  · exact hv
  · obtain ⟨n, _, hn⟩ := hv
    exact ⟨n, hn⟩

private theorem fresh_op (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {f : S.EOp} (sp : Spec I f) (hsp : sp.Valid True)
    (v : Tm S .pure Γ (S.esrc f)) (u : Tm S .pure Γ sp.G) {F : Assn I Γ}
    {r r' : RTm I (S.etrg f :: Γ) l .reg}
    (hr : AgreeReg r r' (((sp.postAt v u).star F.wk).and Assn.fresh)) :
    AgreeReg (.op f v r) (.op f v r') ((sp.preAt v u).star F) := by
  intro γ
  have ht := (holds_act_frame hE hI hW (m := .part) sp hsp (ro := False) (det := False)
    False.elim False.elim v u F γ).1
  simp only [true_implies] at ht
  exact agree_step hE hI hW (P' := ((sp.postAt v u).star F.wk).and Assn.fresh) γ id (fun _ _ => rfl) (supports_act v γ) ht hr

-- Der is mutually inductive over typing and equality. Only typing is needed
-- here. Where an effect is changed by equality we keep the original typing.
private def ImageClaim : Judg I 𝓔 → Prop
  | .reg _ _ r P _ => NoInhale r → AgreeReg r (serial r) P
  | .lab _ _ t M => NoInhale t → AgreeLab t (serial t) M
  | .eqReg .. | .eqLab .. => True

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (progress : Progress I)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
    Sg.ax L r r' P → EqReg L r r' P)

include hE hI hW hW2 progress hSg hAx

private theorem image (h : Der Sg 𝓔 j) : ImageClaim j := by
  have sound : ∀ {j : Judg I 𝓔}, Der Sg 𝓔 j → j.Valid := Der.sound hE hI hW hW2 hSg hAx
  induction h with
  | stoup | top => exact fun _ => AgreeLab.refl _ _
  | fst _ ih => exact fun n => AgreeLab.fst (ih n)
  | snd _ ih => exact fun n => AgreeLab.snd (ih n)
  | pair _ _ ih is => exact fun n => AgreeLab.pair (ih n.1) (is n.2)
  | lam _ ih => exact fun n => AgreeLab.lam (ih n)
  | fix _ ht ih it =>
    exact fun n => AgreeLab.fix hE hI hW (ValidLab.typ (sound ht)) (ih n.1) (it n.2)
  | sletLab _ hs ih is =>
    exact fun n => AgreeLab.slet hE hI hW (ValidLab.typ (sound hs)) (ih n.1) (is n.2)
  | subLab _ sub ih => exact fun n => AgreeLab.sub (ih n) sub.sound
  | narrowLab _ _ ih | forgetLab _ ih => exact ih
  | meet _ _ ih ih' =>
    intro n γ e w hw
    rw [LTyR.at_meet] at hw
    exact hw.elim (ih n γ e w) (ih' n γ e w)
  | exLab _ ih => exact fun n => ex_label (ih ((noInhale_ren _ Ren.wk).mpr n))
  | frameLab _ F ih => exact fun n => AgreeLab.frame (ih n) F
  | eqEffectLab _ eq _ _ ih _ _ => exact fun n => (agreeLab_congr eq).mp (ih n)
  | thenLab _ φ ih => exact fun n => AgreeLab.sub (ih n) (LTyR.sub_seq _ φ)
  | fixTotal ρ hρ _ _ ht ih it =>
    exact fun n => AgreeLab.fix hE hI hW (body_typ hE ρ hρ (ValidLab.typ (sound ht)))
      (ih n.1) (ex_label (it ((noInhale_ren _ Ren.wk).mpr n.2)))
  | app _ _ _ ih => exact fun n => AgreeReg.app (ih n) (fun _ => rfl)
  | let_ _ ih => exact fun n => AgreeReg.let_ (fun _ => rfl) (ih n)
  | letpair _ ih => exact fun n => AgreeReg.letpair (fun _ => rfl) (ih n)
  | @op _ _ _ _ f v u _ _ _ _ ih =>
    exact fun n => AgreeReg.op hE hI hW (Sg.sp f) (hSg f) u (fun _ => rfl) (ih n)
  | @opFresh _ _ _ _ f v u _ _ _ hf _ ih =>
    exact fun n => fresh_op hE hI hW (Sg.sp f) (by simpa [hf] using hSg f) v u (ih n)
  | case _ _ ih ih' => exact fun n => AgreeReg.case (fun _ => rfl) (ih n.1) (ih' n.2)
  | abort _ => exact fun _ => AgreeReg.refl _ _
  | sletReg _ hr ih ir =>
    exact fun n => AgreeReg.slet hE hI hW (ValidReg.typ (sound hr)) (ih n.1) (ir n.2)
  | conseq _ hp ih => exact fun n => AgreeReg.conseq (ih n) hp
  | narrowReg _ _ ih | subEffectReg _ _ ih | thenReg _ _ ih | forgetReg _ ih => exact ih
  | or _ _ ih ih' => exact fun n => AgreeReg.or (ih n) (ih' n)
  | exReg _ ih =>
    rintro n γ w ⟨x, hx⟩
    have hh := ih ((noInhale_ren _ Ren.wk).mpr n) (γ, x) w hx
    rwa [RTm.den_wk, serial_wk] at hh
  | bot => exact fun _ => AgreeReg.bot _ _
  | frameReg _ F ih => exact fun n => AgreeReg.frame (ih n) F
  | inhale | inhaleTotal | newInhaleTotal | refillTotal => exact fun n => False.elim n
  | exhale u hd _ ih => exact fun n => AgreeReg.exhale hE hI hW u hd (ih n)
  | observe u hf _ ih => exact fun n => AgreeReg.observe hE hI hW u hf (ih n)
  | new _ ih => exact fun n => AgreeReg.new hE hI hW (ih n)
  | par da db ta tb _ ia ib ik =>
    exact fun n => agree_ordered hE hI hW progress (sound da) (sound db)
      n.1 ta tb (ia n.1) (ib n.2.1) (ik n.2.2)
  | eqEffectReg _ _ _ ih _ _ => exact ih
  | @roInv _ _ _ _ P _ _ _ _ F' F _ ih =>
    exact fun n => AgreeReg.frame (AgreeReg.conseq (P' := P.and F') (ih n) (fun _ _ h => h.1)) F
  | _ => exact trivial

theorem serial_reg {m : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P : Assn I Γ}
    {ε : 𝓔.E Γ} (h : Der Sg 𝓔 (.reg m L r P ε)) (hn : NoInhale r) :
    AgreeReg r (serial r) P :=
  image hE hI hW hW2 progress hSg hAx h hn

theorem serial_lab {m : Mode} {k : S.LTy} {L : LTyR I Γ l} {t : RTm I Γ l (.lab k)}
    {M : LTyR I Γ k} (h : Der Sg 𝓔 (.lab m L t M)) (hn : NoInhale t) :
    AgreeLab t (serial t) M :=
  image hE hI hW hW2 progress hSg hAx h hn

end Silmaril.SSA.SpawnLaws.Proofs
