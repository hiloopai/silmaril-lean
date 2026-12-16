module

public import Silmaril.SSA.RefinedConcurrent.Defs
import Silmaril.Proofs.SSA.RefinedConcurrent.Sub
import Silmaril.Proofs.SSA.RefinedConcurrent.Fork

/-!
# Local value replacement

Extends Neel Krishnaswami's *ssa-v2*, §6.1 of `notes/concurrent/theorems.md`.
Local proofs by restriction of the stoup. Compare Krishnaswami’s
proof by framing in `Conc/MetaSimAt` at `c046b5a`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-refined-concurrent.md`.
-/

public section

namespace SSA.RefinedConcurrent.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}

/-! Restrict all entry and exit domains to environments admitted by D. -/

private theorem domain_wk (D : CAssn T Γ) (L : LTyR T.parts Γ l) (A : S.Ty) :
    (L.and (ceil D)).wk (A := A) = L.wk.and (ceil D.wk) := by
  induction L <;> try rfl
  case prod a b => exact congrArg₂ LTyR.prod a b

private theorem domain_seq (D : CAssn T Γ) (L : LTyR T.parts Γ l) (φ : Fx) :
    (L.seq φ).and (ceil D) = (L.and (ceil D)).seq φ := by
  induction L <;> simp [LTyR.and, LTyR.seq, *]

private theorem domain_star (D F : CAssn T Γ) (L : LTyR T.parts Γ l) :
    (L.star F).and (ceil D) = (L.and (ceil D)).star F := by
  induction L with
  | top => rfl
  | prod _ _ h g => simp [LTyR.and, LTyR.star, h, g]
  | arr A U φ =>
    simp only [LTyR.and, LTyR.star]
    rw [Assn.and_pure_star_eq (Φ := (ceil D).wk) (fun _ _ _ h => h)]

private theorem domain_and (D F : CAssn T Γ) (L : LTyR T.parts Γ l) :
    (L.and F).and (ceil D) = (L.and (ceil D)).and F := by
  induction L with
  | top => rfl
  | prod _ _ h g => simp [LTyR.and, h, g]
  | arr A U φ =>
    apply congrArg (fun U => LTyR.arr A U φ)
    exact Assn.ext fun _ => Set.ext fun _ => ⟨fun ⟨⟨p, q⟩, t⟩ => ⟨⟨p, t⟩, q⟩,
      fun ⟨⟨p, t⟩, q⟩ => ⟨⟨p, q⟩, t⟩⟩

private theorem domain_ex {A : S.Ty} (D : CAssn T Γ) (M : LTyR T.parts (A :: Γ) l) :
    M.ex.and (ceil D) = (M.and (ceil D.wk)).ex := by
  induction M with
  | top => rfl
  | prod _ _ h g => simp [LTyR.and, LTyR.ex, h, g]
  | arr A U φ =>
    apply congrArg (fun U => LTyR.arr A U φ)
    exact Assn.ext fun _ => Set.ext fun _ =>
      ⟨fun ⟨⟨x, p⟩, q⟩ => ⟨x, p, q⟩, fun ⟨x, p, q⟩ => ⟨⟨x, p⟩, q⟩⟩

private theorem domain_lower {O : S.Ty} (D : CAssn T Γ) (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (M : LTyR T.parts (O :: Γ) l) :
    (M.lower ρ hρ).and (ceil D.wk) = (M.and (ceil D.wk)).lower ρ hρ := by
  induction M with
  | top => rfl
  | prod _ _ h g => simp [LTyR.and, LTyR.lower, h, g]
  | arr A U φ =>
    apply congrArg (fun U => LTyR.arr A U φ)
    exact Assn.ext fun _ => Set.ext fun _ =>
      ⟨fun ⟨⟨x, e, p⟩, q⟩ => ⟨x, e, p, q⟩, fun ⟨x, e, p, q⟩ => ⟨⟨x, e, p⟩, q⟩⟩

private theorem domain_meet (D : CAssn T Γ) (M N : LTyR T.parts Γ l) :
    (M.meet N).and (ceil D) = (M.and (ceil D)).meet (N.and (ceil D)) := by
  induction M <;> cases N
  case top.top => rfl
  case prod.prod => simp [LTyR.meet, LTyR.and, *]
  case arr.arr =>
    simp only [LTyR.meet, LTyR.and, LTyR.arr.injEq, and_true]
    exact Assn.ext fun _ => Set.ext fun _ => or_and_right

private theorem domain_mono {L M : LTyR T.parts Γ l} (h : SubDRev L M) (D : CAssn T Γ) :
    SubDRev (L.and (ceil D)) (M.and (ceil D)) := by
  induction h with
  | top => exact .top
  | prod _ _ a b => exact .prod a b
  | arr e f => exact .arr (fun γ w p => ⟨e γ p.1, p.2⟩) f
  | bot e => exact .bot (fun γ w p => e γ p.1)

private theorem domain_drop (D : CAssn T Γ) (L : LTyR T.parts Γ l) : SubDRev L (L.and (ceil D)) := by
  induction L with
  | top => exact .top
  | prod _ _ a b => exact .prod a b
  | arr => exact .arr (fun _ _ h => h.1) (Fx.le_refl _)

private theorem domain_pin {L M : LTyR T.parts Γ l} (h : SubD L M) : SubDRev L M := by
  induction h with
  | top => exact .top
  | prod _ _ a b => exact .prod a b
  | arr e f => exact .arr e f

/-- Restrict intermediate judgments too, including the stoup in a loop. -/
private def Transfer (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (ν : Mode) :
    CJudg T 𝓔 → Prop
  | .reg μ L r U ε => (ν = .tot → μ = .tot) → ∀ {D s}, Agree ν D r s →
      Updated Sg 𝓔 Ax true false (.reg ν (L.and (ceil D)) s (U.and (ceil D)) ε)
  | .lab μ L t M => (ν = .tot → μ = .tot) → ∀ {D u}, Agree ν D t u →
      Updated Sg 𝓔 Ax true false (.lab ν (L.and (ceil D)) u (M.and (ceil D)))
  | .eqReg .. | .eqLab .. => True

variable {D : CAssn T Γ} {ν : Mode}

private theorem subfx {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {U : CAssn T Γ} {ε ε' δ : 𝓔.E Γ}
    (h : Updated Sg 𝓔 Ax true false (.reg ν L r U (𝓔.seq ε δ))) (e : 𝓔.le U ε ε') :
    Updated Sg 𝓔 Ax true false (.reg ν L r U (𝓔.seq ε' δ)) :=
  sub_effect h (𝓔.seq_mono e (𝓔.le_refl _ _))

private theorem valueParts {A : S.Ty} {v w : Tm S .pure Γ A} (e : EqualAt D v w)
    {γ : T.parts.env Γ} (h : (D.sat γ).Nonempty) : T.parts.val v γ = T.parts.val w γ := by
  rw [T.val_eq, T.val_eq]
  exact e γ h

private theorem val_order {A : S.Ty} {v w : Tm S .pure Γ A} (e : EqualAt D v w)
    (U : CAssn T Γ) : EqualAt (U.and (ceil D)) w v :=
  fun γ ⟨_, _, hd⟩ => (e γ hd).symm

private theorem switched {U V : CAssn T Γ} (F : CAssn T Γ)
    (h : ∀ γ, (D.sat γ).Nonempty → U.sat γ = V.sat γ) :
    (U.star F).and (ceil D) = V.star (F.and (ceil D)) := by
  apply Assn.ext
  intro γ
  ext w
  constructor
  · rintro ⟨⟨a, b, p, q, j⟩, d⟩
    exact ⟨a, b, h γ d ▸ p, ⟨q, d⟩, j⟩
  · rintro ⟨a, b, p, ⟨q, d⟩, j⟩
    exact ⟨⟨a, b,(h γ d).symm ▸ p, q, j⟩, d⟩

private theorem right_guard (D U F : CAssn T Γ) :
    (U.star F).and (ceil D) = U.star (F.and (ceil D)) :=
  switched F (fun _ _ => rfl)

private theorem guard_switch {U V X : CAssn T Γ}
    (h : ∀ γ, (D.sat γ).Nonempty → U.sat γ = V.sat γ) :
    (X.and U).and (ceil D) = (X.and (ceil D)).and V :=
  Assn.ext fun γ => Set.ext fun _ =>
    ⟨fun ⟨⟨x, p⟩, d⟩ => ⟨⟨x, d⟩, h γ d ▸ p⟩, fun ⟨⟨x, d⟩, p⟩ => ⟨⟨x,(h γ d).symm ▸ p⟩, d⟩⟩

private theorem guard_swap (D X U : CAssn T Γ) :
    (X.and U).and (ceil D) = (X.and (ceil D)).and U :=
  guard_switch (fun _ _ => rfl)

private def SameAt (D U V : CAssn T Γ) : Prop := ∀ γ, (D.sat γ).Nonempty → U.sat γ = V.sat γ

private theorem SameAt.left {U V : CAssn T Γ} (h : SameAt D U V) (B : CAssn T Γ) :
    SameAt D (B.star U) (B.star V) := fun γ hd => by simp only [Assn.star, h γ hd]

private theorem same_handle {v w : Tm S .pure Γ (.base T.tid)} (hv : EqualAt D v w)
    (Q : FmlIn T Γ) : SameAt D (handle v Q) (handle w Q) :=
  fun γ h => by simp only [handle, hv γ h]

private theorem same_pre {f : S.EOp} (sp : Spec I f) (e : Tm S .pure Γ sp.G)
    {v w : Tm S .pure Γ (S.esrc f)} (hv : EqualAt D v w) :
    SameAt D (liftA T (sp.preAt v e)) (liftA T (sp.preAt w e)) :=
  fun γ h => by simp only [liftA, Spec.preAt, hv γ h]

private theorem same_post {f : S.EOp} (sp : Spec I f) (e : Tm S .pure Γ sp.G)
    {v w : Tm S .pure Γ (S.esrc f)} (hv : EqualAt D v w) :
    SameAt D.wk (liftA T (sp.postAt v e)) (liftA T (sp.postAt w e)) :=
  fun γ h => by simp only [liftA, Spec.postAt, hv γ.1 h]

private theorem same_ghost {A : S.Ty} {U V : Assn I (A :: Γ)} (hv : FamilyAt D U V) :
    SameAt D.wk (liftA T U) (liftA T V) :=
  fun ⟨γ, a⟩ h => by simp only [liftA, hv γ h a]

private theorem swap_front (X Y F : CAssn T Γ) : (X.star Y).star F = Y.star (X.star F) := by
  rw [Std.star_comm X Y, Std.star_assoc]

set_option maxHeartbeats 1600000 in
private theorem transfer_step (hC : 𝓔.ThreadCongr) {j : CJudg T 𝓔} {c : CRule}
    (st : CStep Sg 𝓔 Ax (Transfer Sg 𝓔 Ax ν) c j) (hc : inherited false c) :
    Transfer Sg 𝓔 Ax ν j := by
  cases st
  all_goals try exact True.intro
  all_goals cases hc
  all_goals intro hm D s a
  case stoup => cases a; exact inherit_step (.stoup _) rfl
  case top => cases a; exact inherit_step (.top _) rfl
  case fst ih => cases a; exact inherit_step (.fst _ (ih hm ‹_›)) rfl
  case snd ih => cases a; exact inherit_step (.snd _ (ih hm ‹_›)) rfl
  case pair ih ih' => cases a; exact inherit_step (.pair _ (ih hm ‹_›) (ih' hm ‹_›)) rfl
  case sletLab ih ih' => cases a; exact inherit_step (.sletLab _ (ih hm ‹_›) (ih' hm ‹_›)) rfl
  case sletReg ih ih' => cases a; exact inherit_step (.sletReg _ (ih hm ‹_›) (ih' hm ‹_›)) rfl
  case forgetReg ih => exact ih (fun _ => rfl) a
  case forgetLab ih => exact ih (fun _ => rfl) a
  case lam ih =>
    cases a with
    | lam ar =>
      have h := ih hm ar
      rw [← domain_wk] at h
      exact inherit_step (.lam _ h) rfl
  case fix ih ih' =>
    cases ν
    · cases a; exact inherit_step (.fix (ih hm ‹_›) (ih' hm ‹_›)) rfl
    · cases hm rfl
  case fixTotal ρ hρ hw ih ih' =>
    cases a with
    | fix ac at' =>
      have hs := ih hm ac
      have ht := ih' hm (agree_wk at' _)
      simp only [LTyR.and, domain_lower, ← domain_wk] at ht
      rw [domain_ex]
      cases ν with
      | tot => exact inherit_step (.fixTotal ρ hρ hw hs ht) rfl
      | part =>
        have ht' := Updated.narrowLab _ ht
          (.prod (SubDRev.refl _) (domain_pin (SubD.ex_wk_lower ρ hρ _)))
        exact inherit_step (.fix hs (inherit_step (.exLab _ ht') rfl)) rfl
  case meet ih ih' =>
    rw [domain_meet]
    exact inherit_step (.meet _ (ih hm a) (ih' hm a)) rfl
  case frameLab ih F =>
    rw [domain_star, domain_star]
    exact inherit_step (.frameLab _ (ih hm a) F) rfl
  case frameReg ih F =>
    rw [domain_star, Assn.and_pure_star_eq (ceil_pure D)]
    exact inherit_step (.frameReg _ (ih hm a) F) rfl
  case thenLab ih f =>
    rw [domain_seq, domain_seq]
    exact inherit_step (.thenLab _ (ih hm a) f) rfl
  case thenReg ih f =>
    rw [domain_seq]
    exact inherit_step (.thenReg _ (ih hm a) f) rfl
  case roInv ih p A F δ =>
    rw [domain_seq, domain_star, domain_and, Assn.and_pure_star_eq (ceil_pure D), guard_swap]
    exact inherit_step (.roInv _ (ih hm a) p A F δ) rfl
  case exLab ih =>
    have h := ih hm (agree_wk a _)
    rw [← domain_wk] at h
    rw [domain_ex]
    exact inherit_step (.exLab _ h) rfl
  case exReg ih =>
    have h := ih hm (agree_wk a _)
    rw [← domain_wk] at h
    exact consequence (inherit_step (.exReg _ h) rfl) (fun _ _ ⟨⟨x, p⟩, d⟩ => ⟨x, p, d⟩)
  case subEffectReg ih e => exact sub_effect (ih hm a) (𝓔.le_conseq e (fun _ _ h => h.1))
  case conseq ih e => exact consequence (ih hm a) (fun γ _ h => ⟨e γ h.1, h.2⟩)
  case or ih ih' =>
    exact consequence (inherit_step (.or _ (ih hm a) (ih' hm a)) rfl)
      (fun _ _ h => or_and_right.mp h)
  case bot => exact consequence (inherit_step (.bot _) rfl) (fun _ _ h => h.1)
  case abort => cases a; exact inherit_step (.abort _ _) rfl
  case app ih v e =>
    cases a with
    | app at' hv =>
      refine consequence (inherit_step (.app _ (ih hm at') _ e) rfl) ?_
      intro γ w hw
      exact ⟨valueParts hv hw.2 ▸ hw.1, hw.2⟩
  case new ih =>
    cases a with
    | new ar =>
      have h := ih hm ar
      rw [← domain_wk, guard_swap] at h
      exact inherit_step (.new _ h) rfl
  case let_ ih =>
    cases a with
    | let_ hv ar =>
      have h := ih hm ar
      rw [← domain_wk] at h
      refine inherit_step (.let_ _ (consequence h ?_)) rfl
      exact fun _ _ ⟨⟨p, d⟩, e⟩ => ⟨⟨p, e.trans (valueParts hv d).symm⟩, d⟩
  case letpair ih =>
    cases a with
    | letpair hv ar =>
      have h := ih hm ar
      rw [← domain_wk, ← domain_wk] at h
      refine inherit_step (.letpair _ (consequence h ?_)) rfl
      exact fun _ _ ⟨⟨p, d⟩, e⟩ => ⟨⟨p,(valueParts hv d).trans e⟩, d⟩
  case case ih ih' =>
    cases a with
    | case hv ar as' =>
      have h := ih hm ar
      have g := ih' hm as'
      rw [← domain_wk] at h g
      refine inherit_step (.case _ (consequence h ?_) (consequence g ?_)) rfl
      all_goals exact fun _ _ ⟨⟨p, d⟩, e⟩ => ⟨⟨p,(valueParts hv d).trans e⟩, d⟩
  case op f v e F r ε ih =>
    cases a with
    | op _ hv ar =>
      have h := ih hm ar
      refine subfx ?_ (𝓔.act_congr _ f _ _ (val_order hv _))
      rw [← domain_wk, switched _ (same_post (Sg.sp f) e hv)] at h
      rw [switched _ (same_pre (Sg.sp f) e hv)]
      exact inherit_step (.op _ _ e h) rfl
  case opFresh f v e F r ε hf ih =>
    cases a with
    | op _ hv ar =>
      have h := ih hm ar
      refine subfx ?_ (𝓔.act_congr _ f _ _ (val_order hv _))
      rw [← domain_wk, guard_swap, switched _ (same_post (Sg.sp f) e hv)] at h
      rw [switched _ (same_pre (Sg.sp f) e hv)]
      exact inherit_step (.opFresh _ _ e hf h) rfl
  case inhale ih =>
    cases ν
    · cases a with
      | inhale _ hu _ ar =>
        have h := ih hm ar
        rw [← domain_wk, switched _ (same_ghost hu)] at h
        exact inherit_step (.inhale h) rfl
    · cases hm rfl
  case inhaleTotal hav ih =>
    cases a with
    | inhale _ hu ha ar =>
      have h := ih hm ar
      rw [← domain_wk, switched _ (same_ghost hu)] at h
      cases ν with
      | part => exact inherit_step (.inhale h) rfl
      | tot => exact inherit_step (.inhaleTotal ((ha rfl).elim (fun he => he ▸ hav) id) h) rfl
  case join Q F v r ε ih =>
    cases ν
    · cases a with
      | join hv ar =>
        have h := ih hm ar
        rw [right_guard] at h
        refine subfx ?_ (hC.joinT _ _ _ (val_order hv _))
        rw [switched _ (same_handle hv Q)]
        exact inherit_step (.join h) rfl
    · cases hm rfl
  case joinTotal Q F v r m O ε he ih =>
    cases a with
    | join hv ar =>
      have h := ih hm ar
      rw [right_guard] at h
      refine subfx ?_ (hC.joinT _ _ _ (val_order hv _))
      rw [switched _ ((same_handle hv Q).left _)]
      cases ν with
      | tot => exact inherit_step (.joinTotal he h) rfl
      | part =>
        rw [swap_front] at h ⊢
        exact inherit_step (.join h) rfl
  case detach Q F v r ε he ih =>
    cases a with
    | detach hv ar =>
      refine subfx ?_ (hC.detach _ _ _ (val_order hv _))
      rw [switched _ (same_handle hv Q)]
      exact inherit_step (.detach _ he (ih hm ar)) rfl

private theorem same_family {A : S.Ty} {U V : Assn I (A :: Γ)} (hv : FamilyAt D U V)
    {γ : I.env Γ} (hd : (D.sat γ).Nonempty) : U.fam γ = V.fam γ := by
  ext a : 2
  exact hv γ hd a

private theorem same_witness {A : S.Ty} {U V : Assn I (A :: Γ)} (hv : FamilyAt D U V)
    (e : Tm S .pure Γ A) : SameAt D (liftA T (U.subst e)) (liftA T (V.subst e)) :=
  fun γ h => by simp only [liftA, Assn.subst, hv γ h]

private theorem same_formula {U V : FmlIn T Γ} (h : FormulaAt D U V) : SameAt D U.assn V.assn :=
  fun γ d => by simp only [FmlIn.assn, h.2 γ d]

private theorem same_newlock {U V : FmlIn T Γ} (h : FormulaAt D U V) :
    SameAt D.wk (lockARev 1 one_pos (le_refl 1) (.var .z) U.wk) (lockARev 1 one_pos (le_refl 1) (.var .z) V.wk) :=
  fun γ d => by simp only [lockARev, cellARev, cellAt, FmlIn.wk, FmlIn.map, h.2 γ.1 d]

private theorem same_parent {U V : FmlIn T Γ} (h : FormulaAt D U V) :
    SameAt D.wk (handle (.var .z) U.wk) (handle (.var .z) V.wk) :=
  fun γ d => by simp only [handle, FmlIn.wk, FmlIn.map, h.2 γ.1 d]

private theorem same_lock {v w : Tm S .pure Γ (.base T.lck)} (h : EqualAt D v w)
    (R : FmlIn T Γ) {x : ℚ} (hx : 0 < x) (hy : x ≤ 1) :
    SameAt D (lockARev x hx hy v R) (lockARev x hx hy w R) :=
  fun γ d => by simp only [lockARev, cellARev, cellAt, h γ d]

private theorem same_held {v w : Tm S .pure Γ (.base T.lck)} (h : EqualAt D v w)
    (R : FmlIn T Γ) {x : ℚ} (hx : 0 < x) (hy : x ≤ 1) :
    SameAt D (heldARev x hx hy v R) (heldARev x hx hy w R) :=
  fun γ d => by simp only [heldARev, cellARev, cellAt, h γ d]

private theorem transfer_test {U V : FmlIn T Γ} {F : CAssn T Γ} (h : FormulaAt D U V)
    {B : T.Fml → Prop} (hp : ∀ γ, ((U.assn.star F).sat γ).Nonempty → B (U.at γ)) :
    ∀ γ, ((V.assn.star (F.and (ceil D))).sat γ).Nonempty → B (V.at γ) := by
  rw [← switched F (same_formula h)]
  rintro γ ⟨w, p, d⟩
  rw [← h.2 γ d]
  exact hp γ ⟨w, p⟩

private theorem child_entry {B B' Q Q' : FmlIn T Γ} (b : FormulaAt D B B') (q : FormulaAt D Q Q')
    (F : CAssn T Γ) :
    (child true B' Q' (F.and (ceil D))).Entails ((child true B Q F).and (ceil D)) := by
  rintro γ w ⟨h, hf⟩
  change ((B'.assn.star (F.and (ceil D))).sat γ).Nonempty at hf
  rw [← switched F (same_formula b)] at hf
  obtain ⟨z, hz, hd⟩ := hf
  refine ⟨⟨?_, ⟨z, hz⟩⟩, hd⟩
  rw [q.1,(same_formula b).left (Ref.obsA T Γ Q'.lv ∅) γ hd]
  exact h

private theorem child_exit {Q Q' : FmlIn T Γ} (q : FormulaAt D Q Q')
    {O O' : CAssn T (.unit :: Γ)} (ho : O.Entails O') (φ : Fx) :
    SubDRev (.arr .unit (O'.star Q'.wk.assn) φ)
      ((LTyR.arr .unit (O.star Q.wk.assn) φ).and (ceil D)) := by
  refine .arr ?_ (Fx.le_refl _)
  rintro ⟨γ, a⟩ _ ⟨⟨x, y, hx, hy, j⟩, hd⟩
  exact ⟨x, y, ho _ hx, same_formula q γ hd ▸ hy, j⟩

private theorem forget_obs (n : ℕ) : (Ref.obsA T Γ n ∅).Entails (obsAny T Γ) :=
  fun _ _ h => ⟨h.1, by rw [h.2]; exact nofun⟩

private theorem transfer (hC : 𝓔.ThreadCongr) {j : CJudg T 𝓔} (h : Updated Sg 𝓔 Ax true false j) :
    Transfer Sg 𝓔 Ax ν j := by
  induction h
  case step hc st _ ih => exact transfer_step hC (st.mono ih) hc
  all_goals try exact True.intro
  all_goals intro hm D s a
  case narrowReg e ih => exact .narrowReg _ (ih hm a) (domain_mono e D)
  case narrowLab e ih => exact .narrowLab _ (ih hm a) (domain_mono e D)
  case subLab e ih => exact .subLab _ (ih hm a) (domain_mono e D)
  case exhale F r ε e hu _ ih =>
    cases a with
    | exhale _ hv ar =>
      have h := ih hm ar
      have he := switched F (same_witness hv e)
      rw [← domain_wk, guard_swap] at h
      rw [he]
      refine .exhale _ e ?_ h
      rw [← he]
      rintro γ ⟨w, p, d⟩
      rw [← same_family hv d]
      exact hu γ ⟨w, p⟩
  case observe F r ε e hu _ ih =>
    cases a with
    | observe _ hv ar =>
      have h := ih hm ar
      have he := switched F (same_witness hv e)
      rw [← domain_wk, guard_swap] at h
      rw [he]
      refine .observe _ e ?_ ?_
      · rw [← he]
        rintro γ ⟨w, p, d⟩
        rw [← same_family hv d]
        exact hu γ ⟨w, p⟩
      · rw [← he]; exact h
  case newlock hp hh _ ih =>
    cases a with
    | newlock hq ar =>
      have h := ih hm ar
      rw [← domain_wk, switched _ (same_newlock hq)] at h
      rw [switched _ (same_formula hq)]
      exact .newlock _ (transfer_test hq hp) (fun hn => transfer_test (B := fun R => ∀ p ∈ T.sem R, NoHeld p) hq (hh (hm hn))) h
  case fork φ c r εc ε hp _ _ ih ih' =>
    cases ν
    · cases a with
      | fork hb hq ac ar =>
        have h := ih' hm ar
        rw [← domain_wk, switched _ (same_parent hq)] at h
        rw [switched _ (same_formula hb)]
        refine .fork (φ := φ) (transfer_test hb hp) ?_ h
        exact .narrowReg _ (consequence (ih hm ac) (child_entry hb hq _)) (child_exit hq (fun _ _ p => p) _)
    · cases hm rfl
  case forkTotal φ c r εc ε hp hh _ _ ih ih' =>
    cases a with
    | fork hb hq ac ar =>
      have h := ih' hm ar
      have g := consequence (ih hm ac) (child_entry hb hq _)
      rw [← domain_wk, switched _ (same_parent hq)] at h
      rw [switched _ (same_formula hb)]
      cases ν with
      | part =>
        refine .fork (φ := φ) (transfer_test hb hp) ?_ h
        exact .narrowReg _ g (child_exit hq (forget_obs _) _)
      | tot =>
        refine .forkTotal (φ := φ) (transfer_test hb hp) (transfer_test (B := fun R => ∀ p ∈ T.sem R, NoHeld p) hb hh) ?_ h
        refine .narrowReg _ g (child_exit hq ?_ _)
        rw [hq.1]
        exact fun _ _ p => p
  case acquire R F v r m O x hx hy ε hl _ ih =>
    cases a with
    | acquire hv ar =>
      have h := ih hm ar
      rw [switched _ ((same_held hv R hx hy).left _)] at h
      refine subfx ?_ (hC.acquire _ _ _ (val_order hv _))
      rw [switched _ ((same_lock hv R hx hy).left _)]
      exact .acquire _ (fun hn => hl (hm hn)) h
  case acquire1 R F v r m O ε hl _ ih =>
    cases a with
    | acquire hv ar =>
      have h := ih hm ar
      rw [switched _ ((same_held hv R one_pos (le_refl 1)).left _)] at h
      refine subfx ?_ (hC.acquire1 _ _ _ (val_order hv _))
      rw [switched _ ((same_lock hv R one_pos (le_refl 1)).left _)]
      exact .acquire1 _ (fun hn => hl (hm hn)) h
  case release R F v r m O x hx hy ε hl _ ih =>
    cases a with
    | release hv ar =>
      have h := ih hm ar
      rw [switched _ ((same_lock hv R hx hy).left _)] at h
      refine subfx ?_ (hC.release _ _ _ (val_order hv _))
      rw [switched _ ((same_held hv R hx hy).left _)]
      exact .release _ (fun hn => hl (hm hn)) h
  case destroy R F v r ε _ ih =>
    cases a with
    | destroy hv ar =>
      have h := ih hm ar
      rw [right_guard] at h
      refine subfx ?_ (hC.destroy _ _ _ (val_order hv _))
      rw [switched _ (same_lock hv R one_pos (le_refl 1))]
      exact .destroy _ h

variable {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k} {μ : Mode} {U : CAssn T Γ}
  {ε : 𝓔.E Γ} {r s : CTm T Γ l .reg} {t u : CTm T Γ l (.lab k)}

/-- Restrict both ends of a region typing to the environments of agreement. -/
theorem restrict_region (hC : 𝓔.ThreadCongr) (hm : ν = .tot → μ = .tot)
    (h : Updated Sg 𝓔 Ax true false (.reg μ L r U ε)) (a : Agree ν D r s) :
    Updated Sg 𝓔 Ax true false (.reg ν (L.and (ceil D)) s (U.and (ceil D)) ε) :=
  transfer hC h hm a

theorem restrict_label (hC : 𝓔.ThreadCongr) (hm : ν = .tot → μ = .tot)
    (h : Updated Sg 𝓔 Ax true false (.lab μ L t M)) (a : Agree ν D t u) :
    Updated Sg 𝓔 Ax true false (.lab ν (L.and (ceil D)) u (M.and (ceil D))) :=
  transfer hC h hm a

/-- Local agreement in the frame suffices for the framed result. -/
theorem frame_region (hC : 𝓔.ThreadCongr) (hm : ν = .tot → μ = .tot)
    (h : Updated Sg 𝓔 Ax true false (.reg μ L r U ε)) (a : Agree ν D r s) :
    Updated Sg 𝓔 Ax true false (.reg ν (L.star D) s (U.star D) ε) := by
  have hh := Updated.narrowReg _ (restrict_region hC hm h a) (domain_drop D L)
  refine consequence (inherit_step (.frameReg _ hh D) rfl) ?_
  exact fun _ _ ⟨x, y, p, d, j⟩ => ⟨x, y, ⟨p, ⟨y, d⟩⟩, d, j⟩

private theorem domain_frame (D : CAssn T Γ) (M : LTyR T.parts Γ k) :
    SubDRev ((M.and (ceil D)).star D) (M.star D) := by
  induction M with
  | top => exact .top
  | prod _ _ h g => exact .prod h g
  | arr => exact .arr (fun _ _ ⟨x, y, p, d, j⟩ => ⟨x, y, ⟨p, ⟨y, d⟩⟩, d, j⟩) (Fx.le_refl _)

theorem frame_label (hC : 𝓔.ThreadCongr) (hm : ν = .tot → μ = .tot)
    (h : Updated Sg 𝓔 Ax true false (.lab μ L t M)) (a : Agree ν D t u) :
    Updated Sg 𝓔 Ax true false (.lab ν (L.star D) u (M.star D)) := by
  have hh := Updated.narrowLab _ (restrict_label hC hm h a) (domain_drop D L)
  exact .subLab _ (inherit_step (.frameLab _ hh D) rfl) (domain_frame D M)

theorem replace_assuming (hC : 𝓔.ThreadCongr) (hm : ν = .tot → μ = .tot)
    (h : Updated Sg 𝓔 Ax true false (.reg μ L r U ε)) (a : Agree ν D r s) (hd : U.Entails (ceil D)) :
    Updated Sg 𝓔 Ax true false (.reg ν L s U ε) :=
  consequence (.narrowReg _ (restrict_region hC hm h a) (domain_drop D L)) (fun γ _ p => ⟨p, hd γ p⟩)

theorem replace_region (hC : 𝓔.ThreadCongr) (hm : ν = .tot → μ = .tot)
    (h : Updated Sg 𝓔 Ax true false (.reg μ L r U ε)) (a : Agree ν U r s) :
    Updated Sg 𝓔 Ax true false (.reg ν L s U ε) :=
  replace_assuming hC hm h a (fun _ w p => ⟨w, p⟩)

private theorem domain_add (hd : Promises M (ceil D)) : SubDRev (M.and (ceil D)) M := by
  induction M with
  | top => exact .top
  | prod _ _ a b => exact .prod (a (fun γ x => hd γ (.inl x))) (b (fun γ x => hd γ (.inr x)))
  | arr => exact .arr (fun γ _ h => ⟨h, hd γ.1 γ.2 h⟩) (Fx.le_refl _)

theorem replace_label (hC : 𝓔.ThreadCongr) (hm : ν = .tot → μ = .tot)
    (h : Updated Sg 𝓔 Ax true false (.lab μ L t M)) (a : Agree ν D t u) (hd : Promises M (ceil D)) :
    Updated Sg 𝓔 Ax true false (.lab ν L u M) :=
  .subLab _ (.narrowLab _ (restrict_label hC hm h a) (domain_drop D L)) (domain_add hd)

variable {A : S.Ty} {v w : Tm S .pure Γ A} {b : Bool}

/-- Local replacement keeps the exact effect. Partial mode never needs
    availability, even when the input contains total subderivations. -/
theorem rewrite_typing (hC : 𝓔.ThreadCongr) (body : CTm T (A :: Γ) l .reg)
    (ha : μ = .tot → Available body) (hv : EqualAt U v w)
    (h : Updated Sg 𝓔 Ax true false (.reg μ L (body.subst₁ v) U ε)) :
    Updated Sg 𝓔 Ax true false (.reg μ L (body.subst₁ w) U ε) :=
  replace_region hC id h (agree_values body ha hv)

theorem rewrite_label (hC : 𝓔.ThreadCongr) (body : CTm T (A :: Γ) l (.lab k))
    (ha : μ = .tot → Available body) (hv : EqualAt D v w) (hd : Promises M (ceil D))
    (h : Updated Sg 𝓔 Ax true false (.lab μ L (body.subst₁ v) M)) :
    Updated Sg 𝓔 Ax true false (.lab μ L (body.subst₁ w) M) :=
  replace_label hC id h (agree_values body ha hv) hd

/-- Derive the equation from the left typing alone. -/
theorem rewrite_left (hC : 𝓔.ThreadCongr) (body : CTm T (A :: Γ) l .reg) (hv : EqualAt U v w)
    (h : Updated Sg 𝓔 Ax true false (.reg .part L (body.subst₁ v) U ε)) :
    Updated Sg 𝓔 Ax true false (.eqReg b L (body.subst₁ v) (body.subst₁ w) U) :=
  inherit_step (.rewrite body hv h (rewrite_typing hC body nofun hv h)) rfl

theorem rewrite_framed_label (hC : 𝓔.ThreadCongr) (body : CTm T (A :: Γ) l (.lab k))
    (ha : μ = .tot → Available body) (hv : EqualAt D v w)
    (h : Updated Sg 𝓔 Ax true false (.lab μ L (body.subst₁ v) M)) :
    Updated Sg 𝓔 Ax true false (.lab μ (L.star D) (body.subst₁ w) (M.star D)) :=
  frame_label hC id h (agree_values body ha hv)

end SSA.RefinedConcurrent.Proofs
