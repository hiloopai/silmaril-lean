module

public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Loop
public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Represent
public import Silmaril.Proofs.SSA.RestrictiveExits.Structural

/-! Extract one ghost bound from a sequential typing, including total loop premises. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open _root_.SSA.Conservativity.Sequential (embed)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

open _root_.SSA.BaseStructure
open _root_.SSA.Conservativity.Sequential (Grades)
variable {Sg : Specs I} {B : S.Ty} {E : EffAlg I} {L : LTyR I Γ l}
  {P : Assn I Γ} {M : LTyR I Γ k}
open RestrictiveExits.Proofs (Large cover_env)

private def Holds (Sg : Specs I) (B : S.Ty) : Judg I E → Prop
  | .reg _ L r P _ => Admits Sg B L r P
  | .lab _ L t M => Admits Sg B L t M
  | _ => True

private theorem loop {m : S.LTy} {N : LTyR I Γ m} {s : RTm I Γ l (.lab k)}
    {t : RTm I Γ (.prod k m) (.lab m)}
    (h : Admits Sg B L s M) (i : Admits Sg B (.prod M N) t N) : Admits Sg B L (.fix s t) N := by
  intro γ x w hw
  refine ⟨N.at γ, (i γ).trans (mono t γ ?_), hw⟩
  rintro (x|x)
  · exact h γ x
  · exact le_rfl

private theorem variant {m : S.LTy} {O : S.Ty} {N : LTyR I (O :: Γ) m}
    {t : RTm I Γ (.prod k m) (.lab m)} {ρ : I.ty O → I.ty O → Prop} {equi}
    (h : Admits Sg B (.prod M.wk (N.lower ρ equi)) t.wk N) :
    Admits Sg B (.prod M N.ex) t N.ex := by
  intro γ e w hw
  rw [entries, LTyR.at_ex] at hw
  obtain ⟨n, hn⟩ := hw
  have v := h (γ, n) e hn
  rw [wp_wk] at v
  refine mono t γ ?_ e v
  rintro (x|x) w hw
  · change w ∈ M.wk.at _ _ at hw
    rwa [LTyR.at_wk] at hw
  · change w ∈ (N.lower ρ equi).at (γ, n) x at hw
    rw [LTyR.at_lower] at hw
    obtain ⟨j, _, hj⟩ := hw
    change w ∈ N.ex.at γ x
    rw [LTyR.at_ex]
    exact ⟨j, hj⟩

private theorem add_frame {t : RTm I Γ l p} {F : Assn I Γ} {γ} {w d u : W} {x}
    (h : w ∈ wp Sg B t γ (L.at γ) x) (hd : d ∈ F.sat γ) (j : Join w d u) :
    u ∈ wp Sg B t γ ((L.star F).at γ) x :=
  framed t γ (fun e _ _ he hj => by rw [LTyR.at_star]; exact ⟨_, _, he, hd, hj⟩) x w u h j

private theorem seq_at (L : LTyR I Γ l) (φ : Fx) (γ) : (L.seq φ).at γ = L.at γ :=
  funext (LTyR.at_seq L φ γ)

private def pick (R : Rule → Prop) (B : S.Ty) : S.Ty := by
  classical
  exact if R .opFresh then B else .unit

private theorem ghost {R : Rule → Prop} (Γ : Ctx S) :
    Large I fun B => ∀ γ : I.env Γ, ∃ z : I.ty (pick R B), R .opFresh → supp (𝔸 := 𝔸) γ ⊆ supp z := by
  by_cases h : R .opFresh
  · refine (cover_env Γ).map fun B k γ => ?_
    rw [show pick R B = B by simp [pick, h]]
    obtain ⟨z, hz⟩ := k γ
    exact ⟨z, fun _ => hz⟩
  · refine .all fun B γ => ?_
    rw [show pick R B = .unit by simp [pick, h]]
    exact ⟨(), fun r => (h r).elim⟩

private def Restore (Sg : Specs I) (E : EffAlg I) :=
  ∀ {Γ l μ B} {r : RTm I Γ l .reg} {L : LTyR I Γ l} {P : Assn I Γ} {ε γ w},
    Der Sg E (.reg μ L r P ε) → E.pred .ro ε → w ∈ P.sat γ →
    w ∈ wp Sg B r γ (L.at γ) () → w ∈ wp Sg B r γ (fun x => L.at γ x ∩ {w}) ()

set_option maxHeartbeats 1800000 in
private theorem endpoint {R : Rule → Prop} (inv : Restore Sg E) {j : Judg I E} (h : On Sg E R j) :
    Large I fun B => Holds Sg (pick R B) j := by
  induction h with
  | stoup => exact .all fun _ _ => le_rfl
  | top => exact .all fun _ _ e => e.elim
  | fst _ _ ih => exact ih.map fun _ s γ x => s γ (.inl x)
  | snd _ _ ih => exact ih.map fun _ s γ x => s γ (.inr x)
  | pair _ _ _ ih ik =>
    refine ih.two ik fun _ s t γ x => ?_
    cases x with
    | inl x => exact s γ x
    | inr x => exact t γ x
  | lam _ _ ih =>
    refine ih.map fun _ s γ x w h => ?_
    have u := s (γ, x) () h
    rwa [wk_at] at u
  | fix _ _ _ ih ik => exact ih.two ik fun _ s t => loop s t
  | fixTotal _ _ _ _ _ _ ih ik => exact ih.two ik fun _ s t => loop s (variant t)
  | forgetLab _ _ ih | forgetReg _ _ ih | subEffectReg _ _ _ ih => exact ih
  | sletLab _ _ _ ih ik | sletReg _ _ _ ih ik =>
    exact ih.two ik fun _ s t γ => (t γ).trans (mono _ γ (s γ))
  | subLab _ _ k ih => exact ih.map fun _ s γ x w h => s γ x (k.sound.1 γ x h)
  | narrowLab _ _ k ih | narrowReg _ _ k ih =>
    exact ih.map fun _ s γ => (s γ).trans (mono _ γ (k.sound.1 γ))
  | meet _ _ _ ih ik =>
    refine ih.two ik fun _ s t γ x w h => ?_
    rw [entries, LTyR.at_meet] at h
    exact h.elim (fun a => s γ x a) (fun b => t γ x b)
  | frameLab _ _ _ ih =>
    refine ih.map fun _ s γ x w h => ?_
    rw [entries, LTyR.at_star] at h
    obtain ⟨_, _, hu, hd, hj⟩ := h
    exact add_frame (s γ x hu) hd hj
  | frameReg _ _ _ ih =>
    refine ih.map fun _ s γ _ w h => ?_
    obtain ⟨_, _, hu, hd, hj⟩ := h
    exact add_frame (s γ () hu) hd hj
  | exLab _ _ ih =>
    refine ih.map fun _ s γ x w h => ?_
    rw [entries, LTyR.at_ex] at h
    obtain ⟨a, h⟩ := h
    have u := s (γ, a) x h
    rwa [wp_wk, wk_at] at u
  | exReg _ _ ih =>
    refine ih.map fun _ s γ _ w h => ?_
    obtain ⟨a, h⟩ := h
    have u := s (γ, a) () h
    rwa [wp_wk, wk_at] at u
  | app _ _ v _ ih => exact ih.map fun _ s γ _ => s γ (I.val v γ)
  | @let_ _ _ _ _ _ _ _ v _ _ _ ih =>
    refine ih.map fun _ s γ _ w h => ?_
    have u := s (γ, I.val v γ) () ⟨h, rfl⟩
    rwa [wk_at] at u
  | @letpair _ _ _ _ _ _ _ _ v _ _ _ ih =>
    refine ih.map fun _ s γ _ w h => ?_
    have u := s ((γ, (I.val v γ).1), (I.val v γ).2) () ⟨h, rfl⟩
    rwa [wk_at, wk_at] at u
  | @case _ _ _ _ _ _ _ _ v _ _ _ _ _ _ ih ik =>
    refine ih.two ik fun _ s t γ _ w h => ?_
    simp only [wp]
    cases ev : I.val v γ with
    | inl x =>
      have u := s (γ, x) () ⟨h, ev⟩
      rwa [wk_at] at u
    | inr x =>
      have u := t (γ, x) () ⟨h, ev⟩
      rwa [wk_at] at u
  | abort _ v => exact .all fun _ γ => (I.val v γ).elim
  | conseq _ _ k ih => exact ih.map fun _ s γ _ w h => s γ () (k γ h)
  | or _ _ _ ih ik => exact ih.two ik fun _ s t γ _ w h => h.elim (fun a => s γ () a) (fun b => t γ () b)
  | bot => exact .all fun _ _ _ _ h => h.elim
  | @op _ _ Γ _ _ f v e _ _ _ _ ih =>
    refine ih.two (ghost (R := R) Γ) fun _ s cover γ _ w hw => ?_
    obtain ⟨z, _⟩ := cover γ
    obtain ⟨q, d, hq, hd, j⟩ := hw
    refine ⟨I.val e γ, z, q, d, hq, ?_, j⟩
    intro x _ q' hq' u hu
    have t := s (γ, x) () ⟨q', d, hq', hd, hu⟩
    rwa [wk_at] at t
  | @opFresh rule _ Γ _ _ f v e _ _ _ fr _ ih =>
    refine ih.two (ghost (R := R) Γ) fun _ s cover γ _ w hw => ?_
    obtain ⟨z, hz⟩ := cover γ
    obtain ⟨q, d, hq, hd, j⟩ := hw
    refine ⟨I.val e γ, z, q, d, hq, ?_, j⟩
    intro x hx q' hq' u hu
    have t := s (γ, x) () ⟨⟨q', d, hq', hd, hu⟩, (hx fr).mono_right (hz rule)⟩
    rwa [wk_at] at t
  | thenReg _ _ _ ih => exact ih.map fun _ s γ => by rw [seq_at]; exact s γ
  | thenLab _ _ _ ih => exact ih.map fun _ s γ => by rw [entries, seq_at, seq_at]; exact s γ
  | @roInv _ _ _ _ L _ r _ der ro H _ _ ih =>
    refine ih.map fun _ s γ _ w h => ?_
    obtain ⟨u, d, ⟨hu, hf⟩, hd, hj⟩ := h
    have v := inv (toDer der) ro hu (s γ () hu)
    rw [seq_at]
    refine add_frame (t := r) (x := ()) (L := L.and H) (mono r γ ?_ () v) hd hj
    rintro x g ⟨hx, eq⟩
    rw [LTyR.at_and]
    exact ⟨hx, (show g = u from eq).symm ▸ hf⟩
  | eqEffectReg _ _ _ _ ih _ _ => exact ih
  | eqEffectLab _ _ k _ _ ih _ _ =>
    exact ih.map fun _ s γ x w h => s γ x (by rwa [entries, LTyR.at_eq_of_set_eq k])
  | _ => exact .all fun _ => by first | exact trivial | exact fun _ _ _ _ => trivial

open _root_.SSA.Std
variable {E : EffAlg (model 𝔸)} {μ : Mode} {R : Rule → Prop}
  {Γ : Ctx sig} {l k : sig.LTy} {p : sig.CTy}
  {L : LTyR (model 𝔸) Γ l} {M : Entry (model 𝔸) Γ p} {u : LTm sig Γ l p}

private theorem restore : Restore (specs 𝔸) E :=
  fun h ro hp hw => read_only h ro hp hw

theorem admits (d : Typed (specs 𝔸) E μ L u M) :
    ∃ B, Admits (specs 𝔸) B L (embed (model 𝔸) u) M := by
  cases p with
  | reg =>
    obtain ⟨_, dh⟩ := d
    obtain ⟨B, h⟩ := (endpoint restore (toOn dh)).get
    exact ⟨_, h⟩
  | lab _ =>
    obtain ⟨B, h⟩ := (endpoint restore (toOn d)).get
    exact ⟨_, h⟩

theorem unit_reg {r : Reg sig Γ l} {P : Assn (model 𝔸) Γ} {ε : E.E Γ} (no : ¬ R .opFresh)
    (d : On (specs 𝔸) E R (.reg μ L (embed (model 𝔸) r) P ε)) :
    Admits (specs 𝔸) .unit L (embed (model 𝔸) r) P := by
  obtain ⟨B, h⟩ := (endpoint restore d).get
  rwa [show pick R B = .unit by simp [pick, no]] at h

theorem unit_lab {s : Lbl sig Γ l k} {N : LTyR (model 𝔸) Γ k} (no : ¬ R .opFresh)
    (d : On (specs 𝔸) E R (.lab μ L (embed (model 𝔸) s) N)) :
    Admits (specs 𝔸) .unit L (embed (model 𝔸) s) N := by
  obtain ⟨B, h⟩ := (endpoint restore d).get
  rwa [show pick R B = .unit by simp [pick, no]] at h

end Silmaril.SSA.RestrictiveExits.Sequential.Proofs
