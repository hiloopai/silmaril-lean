module

public import Silmaril.SSA.RefinedConcurrent.Defs
import Silmaril.Proofs.SSA.RefinedConcurrent.Fork
import Silmaril.Proofs.SSA.RefinedConcurrent.Transport

/-!
# Counterexamples for fork and inhale

Extends Neel Krishnaswami's *ssa-v2*, §6.1 of `notes/concurrent/theorems.md`.
New counterexamples to the unguarded statements. The two-element
observation is based on Silmaril’s `SSA.ConcurrentSyntax` examples.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-refined-concurrent.md`.
-/

public section

namespace SSA.RefinedConcurrent.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {share eqfx : Bool}

private def observes : {Γ : Ctx S} → {l : S.LTy} → CTm T Γ l .reg → I.env Γ → Prop
  | _, _, .observe _ U _, γ => (U.fam γ).Functional
  | _, _, _, _ => True

private def tests (share : Bool) (μ : Mode) :
    {Γ : Ctx S} → {l : S.LTy} → CTm T Γ l .reg → I.env Γ → Prop
  | _, _, .fork B Q c _, _ => share = false → ∀ δ, ((child false B Q .top).sat δ).Nonempty → observes c δ
  | _, _, .inhale _ U _, _ => μ = .tot → U.Avail
  | _, _, r, γ => observes r γ

private theorem to_observes {μ : Mode} {r : CTm T Γ l .reg} {γ : I.env Γ}
    (h : tests share μ r γ) : observes r γ := by
  cases r <;> first | exact trivial | exact h

private theorem observes_wk {A : S.Ty} (a : I.ty A) (r : CTm T Γ l .reg) (γ : I.env Γ)
    (h : observes r.wk (γ, a)) : observes r γ := by
  cases r <;> try exact trivial
  simpa only [CTm.ren, observes, RTm.fam_ren, I.renEnv_wk] using h

private theorem tests_wk {A : S.Ty} (a : I.ty A) (r : CTm T Γ l .reg) (γ : I.env Γ)
    {μ : Mode} (h : tests share μ r.wk (γ, a)) : tests share μ r γ := by
  cases r <;> try exact trivial
  case observe U B r => exact observes_wk a (.observe U B r) γ h
  case inhale U B r =>
    intro he δ w
    obtain ⟨x, p, hp, j⟩ := h he (δ, a) w
    refine ⟨x, p, ?_, j⟩
    change p ∈ B.sat (I.renEnv Ren.wk.lift ((δ, a), x)) at hp
    simpa only [I.renEnv_lift, I.renEnv_wk] using hp
  case fork B Q c r =>
    intro hs δ hd
    apply observes_wk a c δ
    apply h hs (δ, a)
    change (((Ref.obsA T _ Q.lv ∅).star (B.ren Ren.wk).assn).sat (δ, a)).Nonempty
    have hb : B.ren (Ren.wk (A := A)) = B.wk := by
      unfold FmlIn.ren FmlIn.wk
      congr 1
      funext ⟨γ, a⟩
      exact I.renEnv_wk γ a
    rw [hb]
    exact hd

private def TestJudg (share : Bool) : CJudg T 𝓔 → Prop
  | .reg μ _ r U _ => ∀ γ, (U.sat γ).Nonempty → tests share μ r γ
  | _ => True

set_option maxHeartbeats 800000 in
private theorem test_old {j : CJudg T 𝓔} {c : CRule}
    (st : CStep Sg 𝓔 Ax (TestJudg share) c j) (hc : inherited eqfx c) : TestJudg share j := by
  cases st
  all_goals try exact True.intro
  all_goals try assumption
  all_goals intro γ ⟨w, hw⟩
  all_goals try exact trivial
  case observe => cases hc
  case fork => cases hc
  case forkTotal => cases hc
  case inhale => exact nofun
  case inhaleTotal ha _ => exact fun _ => ha
  case forgetReg r _ ih =>
    have h := ih γ ⟨w, hw⟩
    cases r <;> first | exact h | exact nofun
  case bot => exact hw.elim
  case conseq ih e => exact ih γ ⟨w, e γ hw⟩
  case or h g => exact hw.elim (fun p => h γ ⟨w, p⟩) (fun p => g γ ⟨w, p⟩)
  case frameReg h F =>
    obtain ⟨x, _, p, _⟩ := hw
    exact h γ ⟨x, p⟩
  case roInv h _ _ _ _ =>
    obtain ⟨x, _, p, _⟩ := hw
    exact h γ ⟨x, p.1⟩
  case exReg r _ h =>
    obtain ⟨a, ha⟩ := hw
    exact tests_wk (T := T) (share := share) a r γ (h (γ, a) ⟨w, ha⟩)

private theorem test_all {j : CJudg T 𝓔} (h : Updated Sg 𝓔 Ax share eqfx j) : TestJudg share j := by
  induction h
  case step hc st _ ih => exact test_old (st.mono ih) hc
  all_goals try exact trivial
  all_goals try assumption
  all_goals intro γ hg
  all_goals try exact trivial
  case fork ih _ => rintro rfl δ hd; exact to_observes (ih δ hd)
  case forkTotal ih _ => rintro rfl δ hd; exact to_observes (ih δ hd)

private abbrev Two (S : Sig) : S.Ty := .sum .unit .unit

private def zeroBit : Tm S .pure [Two S] (Two S) := .inl .unit
private def input : Tm S .pure [Two S] (Two S) := .var .z

private noncomputable def atZero (T : ThrModel I) : CAssn T [Two S] := Assn.eq zeroBit input

private theorem atZero_live :
    ((atZero T).sat (PUnit.unit, Sum.inl PUnit.unit)).Nonempty := by
  refine ⟨emp, ?_⟩
  change T.parts.val zeroBit _ = T.parts.val input _
  simp [zeroBit, input, Ref.Model.val, Ref.Model.var]

private theorem atZero_eq : EqualAt (atZero T) zeroBit input := by
  rintro γ ⟨w, h⟩
  change T.parts.val zeroBit γ = T.parts.val input γ at h
  simpa only [T.val_eq] using h

private theorem exit_top {μ : Mode} (U : CAssn T Γ) :
    Updated Sg 𝓔 Ax share eqfx (.reg μ (.arr .unit .top Fx.one) (.app .stoup .unit) U 𝓔.one) :=
  consequence (inherit_step (.app _ (inherit_step (.stoup _) rfl) .unit (Fx.one_le _)) rfl) (fun _ _ _ => trivial)

private noncomputable def takesZero (I : Ref.Model 𝔸 S W) (v : Tm S .pure Γ (Two S)) :
    Assn I (.unit :: Γ) := Assn.emp.and (Assn.eq v (.inl .unit)).wk

private noncomputable def takeBit (T : ThrModel I) (v : Tm S .pure Γ (Two S)) :
    CTm T Γ (.arr .unit) .reg := .inhale .unit (takesZero I v) (.app .stoup .unit)

private theorem take_subst (v : Tm S .pure Γ (Two S)) :
    (takeBit T (.var .z)).subst₁ v = takeBit T v := by
  unfold CTm.subst₁ takeBit
  simp only [CTm.subst, Tm.subst]
  apply congrArg (fun U => CTm.inhale .unit U (.app .stoup .unit))
  apply Assn.ext
  rintro ⟨γ, x⟩
  change (takesZero I (.var .z)).sat (I.substEnv ((Subst.id Γ).cons v).lift (γ, x)) = _
  rw [I.substEnv_lift, I.substEnv_cons]
  simp [takesZero, Assn.and, Assn.wk, Assn.eq, Assn.pure, Assn.emp, Assn.map, Ref.Model.val, Ref.Model.var]

/-- In total mode even the revised rules test inhale availability at
    environments excluded by the precondition. -/
theorem total_rewrite_fails (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) :
    let B : S.Ty := .sum .unit .unit
    ∃ (v w : Tm S .pure [B] B) (r : CTm T [B, B] (.arr .unit) .reg)
      (U : CAssn T [B]) (ε : 𝓔.E [B]),
      (∃ γ, (U.sat γ).Nonempty) ∧ EqualAt U v w ∧
      Updated Sg 𝓔 Ax true false (.reg .tot (.arr .unit .top Fx.one) (r.subst₁ v) U ε) ∧
      ∀ eqfx L δ, ¬ Updated Sg 𝓔 Ax true eqfx (.reg .tot L (r.subst₁ w) U δ) := by
  intro B
  refine ⟨zeroBit, input, takeBit T (.var .z), atZero T, 𝓔.seq 𝓔.inhale 𝓔.one, ⟨_, atZero_live⟩, atZero_eq, ?_, ?_⟩
  · rw [take_subst]
    have h : (takesZero I zeroBit).Avail := fun γ w => ⟨PUnit.unit, emp, ⟨rfl, rfl⟩, w, join_emp w⟩
    refine inherit_step (.inhaleTotal h ?_) rfl
    rw [𝓔.wk_one]
    exact exit_top _
  · intro eqfx L δ h
    rw [take_subst] at h
    have e := test_all h _ atZero_live rfl (PUnit.unit, Sum.inr PUnit.unit) emp
    obtain ⟨_, _, ⟨_, he⟩, _⟩ := e
    change I.val input _ = I.val (.inl .unit) _ at he
    simp [input, Ref.Model.val, Ref.Model.var] at he

private noncomputable def probe (I : Ref.Model 𝔸 S W) (v : Tm S .pure Γ (Two S)) : Assn I (Two S :: Γ) :=
  Assn.emp.and ((Assn.eqTop (.inl .unit)).or (Assn.eq v (.inr .unit)).wk)

private theorem probe_functional (γ : I.env [Two S]) : ((probe I zeroBit).fam γ).Functional := by
  intro _ _ _ _ _ _ _ _ _ p q
  have hn : I.val zeroBit γ ≠ I.val (.inr .unit) γ := by simp [zeroBit, Ref.Model.val]
  exact (p.2.resolve_right hn).trans (q.2.resolve_right hn).symm

private theorem probe_bad : ¬ ((probe I input).fam (PUnit.unit, Sum.inr PUnit.unit)).Functional := by
  intro h
  have e : I.val input (PUnit.unit, Sum.inr PUnit.unit) = I.val (.inr .unit : Tm S .pure [Two S] (Two S)) (PUnit.unit, Sum.inr PUnit.unit) := by
    simp [input, Ref.Model.val, Ref.Model.var]
  have bad : (Sum.inl PUnit.unit : I.ty (Two S)) = Sum.inr PUnit.unit :=
    h (join_emp (emp : W)) (join_emp (emp : W)) ⟨rfl, Or.inr e⟩ ⟨rfl, Or.inr e⟩
  cases bad

variable {Γ₀ : Ctx Std.sig}

private noncomputable def emptyF (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (Γ : Ctx Std.sig) :
    FmlIn (Std.thr 𝔸) Γ := Std.BodyIn.emp.fml 0

private noncomputable def forkBit (v : Tm Std.sig .pure Γ₀ (Two Std.sig)) :
    CTm (Std.thr 𝔸) Γ₀ (.arr .unit) .reg :=
  .fork (emptyF 𝔸 Γ₀) (emptyF 𝔸 Γ₀)
    (.observe _ (probe (Std.model 𝔸) v) (.app .stoup .unit)) (.app .stoup .unit)

private theorem fork_subst (v : Tm Std.sig .pure Γ₀ (Two Std.sig)) :
    (forkBit (𝔸 := 𝔸) (.var .z)).subst₁ v = forkBit v := by
  let I := Std.model 𝔸
  have he : (probe I (.var .z)).substS ((Subst.id Γ₀).cons v).lift = probe I v := by
    apply Assn.ext
    rintro ⟨γ, x⟩
    change (probe I (.var .z)).sat (I.substEnv ((Subst.id Γ₀).cons v).lift (γ, x)) = _
    rw [I.substEnv_lift, I.substEnv_cons]
    simp [probe, Assn.and, Assn.or, Assn.wk, Assn.eqTop, Assn.eq, Assn.pure, Assn.emp, Assn.map, Ref.Model.val, Ref.Model.var]
  unfold CTm.subst₁ forkBit
  simp only [CTm.subst, Tm.subst]
  rw [he]
  rfl

private theorem empty_child {γ : (Std.model 𝔸).env Γ₀} :
    ((child false (emptyF 𝔸 Γ₀) (emptyF 𝔸 Γ₀) .top).sat γ).Nonempty := by
  let p : LPart 𝔸 (Heap 𝔸) (Std.Fml 𝔸) := (emp, Obs.obs 0 ∅)
  exact ⟨p, p, emp, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, join_emp _⟩

private theorem type_fork {𝓔 : CEffAlg (Std.thr 𝔸)} {Sg : Specs (Std.model 𝔸)} {Ax : CAx (Std.thr 𝔸)}
    (share : Bool) :
    Updated Sg 𝓔 Ax share false (.reg .part (.arr .unit .top Fx.one) (forkBit zeroBit)
      (atZero (Std.thr 𝔸)) (𝓔.seq 𝓔.fork (𝓔.par (𝓔.seq 𝓔.observe 𝓔.one) 𝓔.one))) := by
  let B := emptyF 𝔸 [Two Std.sig]
  let F := atZero (Std.thr 𝔸)
  let O := Ref.obsA (Std.thr 𝔸) [Two Std.sig] B.lv ∅
  apply consequence (U := B.assn.star F)
  · refine .fork (φ := Fx.one) (fun _ _ _ _ _ p q _ _ => p.trans q.symm) ?_ ?_
    · apply consequence (U := (liftA _ ((probe _ zeroBit).subst (.inl .unit))).star O)
      · refine .observe _ (.inl .unit) (fun γ _ => probe_functional (I := Std.model 𝔸) γ) ?_
        rw [𝓔.wk_one]
        apply consequence (inherit_step (.app _ (inherit_step (.stoup _) rfl) .unit (Fx.one_le _)) rfl)
        rintro γ z ⟨⟨x, y, ⟨⟨hx, _⟩, h1, h2⟩, hy, j⟩, _⟩
        have e : x = emp := Prod.ext (Prod.ext hx h1) h2
        subst x
        obtain rfl := join_func j (join_comm (join_emp y))
        exact ⟨_, emp, ⟨hy.1, by rw [hy.2]; exact nofun⟩, ⟨rfl, rfl⟩, join_emp _⟩
      · intro γ z h
        have hz : z ∈ (O.star B.assn).sat γ := by cases share <;> first | exact h | exact h.1
        rw [show B.assn = .emp from Std.fml_emp_assn 0, Std.star_emp] at hz
        exact ⟨emp, z, ⟨⟨rfl, Or.inl rfl⟩, rfl, rfl⟩, hz, join_comm (join_emp z)⟩
    · rw [𝓔.wk_one]
      exact exit_top _
  · exact fun _ z h => ⟨emp, z, ⟨rfl, rfl⟩, h, join_comm (join_emp z)⟩

/-- Local checks alone lose the frame's pure facts in a fork.
    Sharing those facts types both instances at exactly the same effect. -/
theorem fork_separates (Sg : Specs (Std.model 𝔸)) (𝓔 : CEffAlg (Std.thr 𝔸)) (Ax : CAx (Std.thr 𝔸))
    (hC : 𝓔.ThreadCongr) :
    let B : Std.sig.Ty := .sum .unit .unit
    let L := LTyR.arr (I := (Std.thr 𝔸).parts) .unit .top Fx.one
    ∃ (v w : Tm Std.sig .pure [B] B) (r : CTm (Std.thr 𝔸) [B, B] (.arr .unit) .reg)
      (U : CAssn (Std.thr 𝔸) [B]) (ε : 𝓔.E [B]),
      (∃ γ, (U.sat γ).Nonempty) ∧ EqualAt U v w ∧
      (∀ share, Updated Sg 𝓔 Ax share false (.reg .part L (r.subst₁ v) U ε)) ∧
      (∀ eqfx μ K δ, ¬ Updated Sg 𝓔 Ax false eqfx (.reg μ K (r.subst₁ w) U δ)) ∧
      Updated Sg 𝓔 Ax true false (.reg .part L (r.subst₁ w) U ε) := by
  intro B L
  let r : CTm (Std.thr 𝔸) [B, B] (.arr .unit) .reg := forkBit (.var .z)
  have h (share : Bool) : Updated Sg 𝓔 Ax share false (.reg .part L (r.subst₁ zeroBit)
      (atZero (Std.thr 𝔸)) (𝓔.seq 𝓔.fork (𝓔.par (𝓔.seq 𝓔.observe 𝓔.one) 𝓔.one))) := by
    rw [show r.subst₁ zeroBit = _ from fork_subst zeroBit]
    exact type_fork share
  refine ⟨zeroBit, input, r, atZero _, _, ⟨_, atZero_live⟩, atZero_eq, h, ?_, rewrite_typing hC r nofun atZero_eq (h true)⟩
  intro eqfx μ K δ hh
  rw [show r.subst₁ input = _ from fork_subst input] at hh
  exact probe_bad (test_all hh _ atZero_live rfl (PUnit.unit, Sum.inr PUnit.unit) empty_child)

end SSA.RefinedConcurrent.Proofs
