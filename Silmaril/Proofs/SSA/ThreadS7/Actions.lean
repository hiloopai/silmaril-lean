module

public import Silmaril.SSA.ThreadS7.Defs
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms

/-! # Replacing standard heap prefixes under all pinned rules

New S7 proofs about Neel Krishnaswami's standard heap.
See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.ThreadS7.Arguments

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l : sig.LTy}
  {μ : Mode} {L : LTyR (thr 𝔸).parts Γ l} {P : CAssn (thr 𝔸) Γ} {ε : Fx}

private theorem footprint (a : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val)) :
    (pt (𝔸 := 𝔸) a.wk (.var .z)).subst w = pt a w := by
  apply Assn.ext
  intro γ
  change (pt (𝔸 := 𝔸) a.wk (.var .z)).sat (γ, (model 𝔸).val w γ) = _
  ext h
  rw [mem_pt, mem_pt, Ref.Model.val_wk', SSA.Std.val_var_z]

private theorem read_post (a : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
    (F : CAssn (thr 𝔸) Γ) :
    (liftA (thr 𝔸) (((specs 𝔸).sp SEOp.read).postAt a w)).star F.wk =
      ((liftA (thr 𝔸) (pt a w)).star F).wk.and (Assn.eqTop w) := by
  rw [read_postAt]
  apply Assn.ext
  rintro ⟨γ, x⟩
  ext z
  constructor
  · rintro ⟨p, q, ⟨⟨he, hp⟩, h, g⟩, hf, hj⟩
    change x = (model 𝔸).val w γ at he
    exact ⟨⟨p, q, ⟨hp, h, g⟩, hf, hj⟩, he.trans ((thr 𝔸).val_eq w γ).symm⟩
  · rintro ⟨⟨p, q, ⟨hp, h, g⟩, hf, hj⟩, he⟩
    change x = (thr 𝔸).parts.val w γ at he
    exact ⟨p, q, ⟨⟨he.trans ((thr 𝔸).val_eq w γ), hp⟩, h, g⟩, hf, hj⟩

private theorem free_post (a : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ .unit)
    (F : CAssn (thr 𝔸) Γ) :
    (liftA (thr 𝔸) (((specs 𝔸).sp SEOp.free).postAt a w)).star F.wk =
      F.wk.and (Assn.eqTop w) := by
  rw [free_postAt, liftA_emp, emp_star]
  apply Assn.ext
  intro γ
  ext z
  exact ⟨fun h => ⟨h, (show (γ.2 : PUnit) = _ from Subsingleton.elim _ _)⟩, And.left⟩

private inductive Change : CTm (thr 𝔸) Γ l .reg → CTm (thr 𝔸) Γ l .reg → Prop
  | read a r : Change (.op SEOp.read a r) (.observe (.base .val) (pt a.wk (.var .z)) r)
  | observe a r : Change (.observe (.base .val) (pt a.wk (.var .z)) r) (.op SEOp.read a r)
  | free a r : Change (.op SEOp.free a r) (.exhale .unit (ptAny a).wk r)
  | exhale a r : Change (.exhale .unit (ptAny a).wk r) (.op SEOp.free a r)

private theorem weakenChange {B : sig.Ty} {s t : CTm (thr 𝔸) Γ l .reg} (i : Change s t) :
    Change (s.wk (A := B)) t.wk := by
  have rd (a : Tm sig .pure Γ (.base .loc)) :
      (pt (𝔸 := 𝔸) a.wk (.var .z)).ren (Ren.wk (A := B)).lift =
        pt ((a.wk (B := B)).wk (B := (.base SBase.val : sig.Ty))) (.var .z) := by
    apply Assn.ext
    rintro ⟨⟨γ, b⟩, v⟩
    dsimp only [Assn.ren, Assn.map]
    erw [(model 𝔸).renEnv_lift, (model 𝔸).renEnv_wk]
    ext h
    erw [mem_pt, mem_pt, Ref.Model.val_wk', Ref.Model.val_wk', Ref.Model.val_wk', SSA.Std.val_var_z, SSA.Std.val_var_z]
  have fr (a : Tm sig .pure Γ (.base .loc)) :
      ((ptAny (𝔸 := 𝔸) a).wk (A := .unit)).ren (Ren.wk (A := B)).lift = (ptAny a.wk).wk := by
    apply Assn.ext
    rintro ⟨⟨γ, b⟩, v⟩
    dsimp only [Assn.ren, Assn.map, Assn.wk, ptAny]
    erw [(model 𝔸).renEnv_lift, (model 𝔸).renEnv_wk, Ref.Model.val_wk']
  cases i <;> simp only [CTm.wk, CTm.ren, rd, fr] <;> constructor

private theorem regrade {s t : CTm (thr 𝔸) Γ l .reg} {δ : Fx} (i : Change s t)
    (ds : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L s P ε))
    (dt : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L t P δ)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L t P ε) := by
  have h := ds.toMode_reg (.part μ)
  have g := dt.toMode_reg (.part μ)
  refine .eqEffectReg μ dt ?_ h
  cases i with
  | read => exact .symmReg (.law (.ax (.readObserve _ _)) (fun _ x => x) h g)
  | observe => exact .law (.ax (.readObserve _ _)) (fun _ x => x) g h
  | free => exact .symmReg (.law (.ax (.freeExhale _ _)) (fun _ x => x) h g)
  | exhale => exact .law (.ax (.freeExhale _ _)) (fun _ x => x) g h

private theorem replacement {j : CJudg (thr 𝔸) (eff 𝔸)} (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) j) :
    ∀ {Γ : Ctx sig} {μ : Mode} {l : sig.LTy} {L : LTyR (thr 𝔸).parts Γ l}
      {s t : CTm (thr 𝔸) Γ l .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ},
      j = .reg μ L s P ε → Change s t → CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L t P ε) := by
  induction d <;> intro Γ μ l L s t P ε eq i <;> cases eq
  case bot => exact .bot _
  case conseq ih => exact .conseq _ (ih rfl i) ‹_›
  case or a b => exact .or _ (a rfl i) (b rfl i)
  case narrowReg ih => exact .narrowReg _ (ih rfl i) ‹_›
  case frameReg ih => exact .frameReg _ (ih rfl i) _
  case exReg ih => exact .exReg _ (ih rfl (weakenChange i))
  case forgetReg ih => exact .forgetReg (ih rfl i)
  case subEffectReg ih => exact .subEffectReg _ (ih rfl i) ‹_›
  case thenReg ih => exact .thenReg _ (ih rfl i) _
  case roInv ih => exact .roInv _ (ih rfl i) ‹_› _ _ _
  case eqEffectReg ih _ _ => exact regrade i (.eqEffectReg _ ‹_› ‹_› ‹_›) (ih rfl i)
  case opFresh => cases i <;> contradiction
  case op v e F r δ g ih =>
    cases i with
    | read a =>
      erw [read_post a e F, ← footprint a e] at g
      erw [read_preAt a e, ← footprint a e]
      exact .observe _ e (fun γ => by erw [fam_pt_val a γ]; exact ptValF_functional _) g
    | free a =>
      erw [free_post a e F] at g
      exact .exhale _ e (fun γ => by erw [fam_ptAny_wk a γ]; exact ptAnyF_determinate _) g
  case observe e hd g ih =>
    cases i with
    | observe a =>
      rw [footprint, ← read_post] at g
      rw [footprint]
      exact CDer.op (Sg := specs 𝔸) (𝓔 := eff 𝔸) (f := SEOp.read) _ a e g
  case exhale e hd g ih =>
    cases i with
    | exhale a =>
      rw [← free_post a] at g
      exact CDer.op (Sg := specs 𝔸) (𝓔 := eff 𝔸) (f := SEOp.free) _ a e g
  all_goals cases i

/-- A standard read and observation of the cell have identical typings,
including both modes, the exact grade and arbitrary threaded continuations. -/
theorem read_observe_iff (a : Tm sig .pure Γ (.base .loc)) (r : CTm (thr 𝔸) (.base .val :: Γ) l .reg) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.op SEOp.read a r) P ε) ↔
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.observe (.base .val) (pt a.wk (.var .z)) r) P ε) :=
  ⟨fun d => replacement d rfl (.read a r), fun d => replacement d rfl (.observe a r)⟩

/-- Standard free and determinate removal of a cell have identical
typings. The unit result may be used by the continuation. -/
theorem free_exhale_iff (a : Tm sig .pure Γ (.base .loc)) (r : CTm (thr 𝔸) (.unit :: Γ) l .reg) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.op SEOp.free a r) P ε) ↔
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.exhale .unit (ptAny a).wk r) P ε) :=
  ⟨fun d => replacement d rfl (.free a r), fun d => replacement d rfl (.exhale a r)⟩

private theorem genChange {s : CTm (thr 𝔸) Γ l .reg} {δ : (eff 𝔸).E Γ}
    (h : GenReg (specs 𝔸) (ax 𝔸) CRule.NoRoInv
      (CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv) μ L s P δ) :
    ∀ {t}, Change s t → CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L t P δ) := by
  induction h with
  | rule _ _ hc d hm hl hp he =>
    intro t i
    refine .subEffectReg (CRule.noRoInv_of_isGen _ rfl) _ (.conseq (CRule.noRoInv_of_isGen _ rfl) _
      (.narrowReg (CRule.noRoInv_of_isGen _ rfl) _ (CDerOn.toMode_reg (CRule.noRoInv_of_isGen _ rfl) ?_ hm) hl) hp) he
    cases i with
    | read a r =>
      obtain ⟨e, F, _, rfl, rfl, g | ⟨bad, _⟩⟩ := d.op_inv hc
      · erw [read_post a e F, ← footprint a e] at g
        erw [read_preAt a e, ← footprint a e]
        exact .observe (by simp [CRule.NoRoInv]) _ e (fun γ => by erw [fam_pt_val a γ]; exact ptValF_functional _) g
      · contradiction
    | free a r =>
      obtain ⟨e, F, _, rfl, rfl, g | ⟨bad, _⟩⟩ := d.op_inv hc
      · erw [free_post a e F] at g
        exact .exhale (by simp [CRule.NoRoInv]) _ e (fun γ => by erw [fam_ptAny_wk a γ]; exact ptAnyF_determinate _) g
      · contradiction
    | observe a r =>
      obtain ⟨e, F, _, rfl, rfl, _, g⟩ := d.observe_inv hc
      rw [footprint, ← read_post] at g
      rw [footprint]
      exact CDerOn.op (Sg := specs 𝔸) (𝓔 := eff 𝔸) (f := SEOp.read) (by simp [CRule.NoRoInv]) _ a e g
    | exhale a r =>
      obtain ⟨e, F, _, rfl, rfl, _, g⟩ := d.exhale_inv hc
      rw [← free_post a] at g
      exact CDerOn.op (Sg := specs 𝔸) (𝓔 := eff 𝔸) (f := SEOp.free) (by simp [CRule.NoRoInv]) _ a e g
  | or _ _ hp a b =>
    exact fun i => .conseq (CRule.noRoInv_of_isGen _ rfl) _
      (.or (CRule.noRoInv_of_isGen _ rfl) _ (a i) (b i)) hp
  | ex _ hp ih =>
    exact fun i => .conseq (CRule.noRoInv_of_isGen _ rfl) _
      (.exReg (CRule.noRoInv_of_isGen _ rfl) _ (ih (weakenChange i))) hp
  | bot hp =>
    exact fun _ => .subEffectReg (CRule.noRoInv_of_isGen _ rfl) _
      (.conseq (CRule.noRoInv_of_isGen _ rfl) _ (.bot (CRule.noRoInv_of_isGen _ rfl) _) hp) (Fx.one_le _)

private theorem onChange {s t : CTm (thr 𝔸) Γ l .reg} (i : Change s t)
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L s P ε)) :
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L t P ε) :=
  genChange (d.gen_reg CRule.noRoInv_of_isGen CRule.not_noRoInv (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)) i

/-- Read and observation can also be exchanged while keeping the S6 rule selection. -/
theorem read_observe_on (a : Tm sig .pure Γ (.base .loc)) (r : CTm (thr 𝔸) (.base .val :: Γ) l .reg) :
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.op SEOp.read a r) P ε) ↔
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.observe (.base .val) (pt a.wk (.var .z)) r) P ε) :=
  ⟨onChange (.read a r), onChange (.observe a r)⟩

/-- The S6 rule selection suffices for both directions of free-exhale. -/
theorem free_exhale_on (a : Tm sig .pure Γ (.base .loc)) (r : CTm (thr 𝔸) (.unit :: Γ) l .reg) :
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.op SEOp.free a r) P ε) ↔
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.exhale .unit (ptAny a).wk r) P ε) :=
  ⟨onChange (.free a r), onChange (.exhale a r)⟩

/-- A justified read folds to a value substitution without losing the S6 restrictions. -/
theorem read_contract {a : Tm sig .pure Γ (.base .loc)} {w : Tm sig .pure Γ (.base .val)}
    {r : CTm (thr 𝔸) (.base .val :: Γ) l .reg} (owns : P.Entails ((liftA (thr 𝔸) (pt a w)).star .top))
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.op SEOp.read a r) P ε)) :
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (r.subst₁ w) P ε) :=
  ((read_observe_on _ _).mp d).observe_beta CRule.noRoInv_of_isGen CRule.not_noRoInv
    (fun h => h.2.1 rfl) (fun h => h.2.2 rfl) w (by rwa [footprint])

end SSA.ThreadS7.Arguments
