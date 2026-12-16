module

public import Silmaril.SSA.ThreadS7.Defs
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms
import Silmaril.Proofs.SSA.ThreadS7.Availability
import Silmaril.Proofs.SSA.ThreadS7.Inner
import Silmaril.Proofs.SSA.ThreadS7.Allocation
import Silmaril.Proofs.SSA.ThreadS7.Actions
import Silmaril.SSA.ResourceLaws.Write.Thms

/-! # Recovering the residual frame of a write

New S7 proofs about Neel Krishnaswami's standard heap.
See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.ThreadS7.Arguments

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l : sig.LTy}
  {μ : Mode} {L : LTyR (thr 𝔸).parts Γ l} {P F : CAssn (thr 𝔸) Γ} {ε : Fx}
  {r : CTm (thr 𝔸) Γ l .reg} {a : Tm sig .pure Γ (.base .loc)} {v w : Tm sig .pure Γ (.base .val)}

private theorem adm (c : CRule) (h : c.isGen = true) : CRule.NoRoInv c := CRule.noRoInv_of_isGen c h

private theorem anyWk {B : sig.Ty} : ptAny (𝔸 := 𝔸) (a.wk (B := B)) = (ptAny a).wk := by
  apply Assn.ext
  rintro ⟨γ, b⟩
  dsimp only [Assn.wk, Assn.map, ptAny]
  erw [Model.val_wk']

private theorem cellWk {B : sig.Ty} : pt (𝔸 := 𝔸) (a.wk (B := B)) v.wk = (pt a v).wk := by
  apply Assn.ext
  rintro ⟨γ, b⟩
  dsimp only [Assn.wk, Assn.map, pt]
  erw [Model.val_wk', Model.val_wk']

private theorem wkWrite {B : sig.Ty} :
    (CTm.op SEOp.write (.pair a v) r.wk).wk (A := B) = .op SEOp.write (.pair a.wk v.wk) r.wk.wk := by
  rw [CTm.wk_eq_subst]
  simp only [CTm.subst, tm_subst_pair, CTm.subst_wk, ← CTm.wk_eq_subst, Tm.subst_ofRen]

private theorem genWrite {s : CTm (thr 𝔸) Γ l .reg} {δ : (eff 𝔸).E Γ}
    (d : GenReg (specs 𝔸) (ax 𝔸) CRule.NoRoInv
      (CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv) μ L s P δ) :
    ∀ (a : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val)) (r : CTm (thr 𝔸) Γ l .reg),
      s = .op SEOp.write (.pair a v) r.wk →
      ∃ F, P.Entails ((liftA (thr 𝔸) (ptAny a)).star F) ∧
        CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L r ((liftA (thr 𝔸) (pt a v)).star F) δ) := by
  induction d with
  | rule _ _ hc d hm hl hp he =>
    rintro a v r rfl
    obtain ⟨e, F, _, rfl, rfl, g | ⟨bad, _⟩⟩ := d.op_inv hc
    · erw [write_preAt a v e] at hp
      erw [write_postAt a v e] at g
      have h := (CDerOn.exReg (adm _ rfl) _ g).toMode_reg (adm _ rfl) hm
      refine ⟨F, hp, .subEffectReg (adm _ rfl) _ (.conseq (adm _ rfl) _ (.narrowReg (adm _ rfl) _ h hl)
        (fun _ _ hw => ⟨PUnit.unit, hw⟩)) ((Fx.both_le_right ..).trans he)⟩
    · contradiction
  | or _ _ hp b c =>
    intro a v r e
    obtain ⟨F, hf, f⟩ := b a v r e
    obtain ⟨G, hg, g⟩ := c a v r e
    refine ⟨F.or G, ?_, .conseq (adm _ rfl) _ (.or (adm _ rfl) _ f g) ?_⟩
    · intro γ w hw
      rcases hp γ hw with h | h
      · obtain ⟨p, q, hc, hr, j⟩ := hf γ h
        exact ⟨p, q, hc, .inl hr, j⟩
      · obtain ⟨p, q, hc, hr, j⟩ := hg γ h
        exact ⟨p, q, hc, .inr hr, j⟩
    · rintro _ _ ⟨p, q, h, g | g, j⟩
      · exact .inl ⟨p, q, h, g, j⟩
      · exact .inr ⟨p, q, h, g, j⟩
  | ex _ hp ih =>
    rintro a v r rfl
    obtain ⟨F, hf, g⟩ := ih _ _ _ wkWrite
    rw [anyWk] at hf
    rw [cellWk] at g
    refine ⟨F.ex, ?_, .conseq (adm _ rfl) _ (.exReg (adm _ rfl) _ g) ?_⟩
    · intro γ w hw
      obtain ⟨x, hx⟩ := hp γ hw
      obtain ⟨p, q, hc, hr, j⟩ := hf (γ, x) hx
      exact ⟨p, q, hc, ⟨x, hr⟩, j⟩
    · rintro _ _ ⟨p, q, hc, ⟨x, hr⟩, j⟩
      exact ⟨x, p, q, hc, hr, j⟩
  | bot hp =>
    exact fun _ _ _ _ => ⟨.bot, fun γ _ hw => (hp γ hw).elim, .subEffectReg (adm _ rfl) _
      (.conseq (adm _ rfl) _ (.bot (adm _ rfl) _) (fun _ _ ⟨_, _, _, h, _⟩ => h.elim)) (Fx.one_le _)⟩

/-- Factor an unused-result write through a residual frame. The
continuation accepts the replacement cell beside every such frame. -/
theorem write_body (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
    (.reg μ L (.op SEOp.write (.pair a v) r.wk) P ε)) :
    ∃ F, P.Entails ((liftA (thr 𝔸) (ptAny a)).star F) ∧
      CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L r ((liftA (thr 𝔸) (pt a v)).star F) ε) :=
  genWrite (d.gen_reg adm CRule.not_noRoInv (fun e => e.2.1 rfl) (fun e => e.2.2 rfl)) a v r rfl

private theorem det (γ : (model 𝔸).env Γ) :
    (((ptAny (𝔸 := 𝔸) a).wk (A := .unit)).fam γ).Determinate := by
  rw [fam_ptAny_wk]
  exact ptAnyF_determinate _

private theorem forgetValue : (liftA (thr 𝔸) (pt a v)).Entails (liftA (thr 𝔸) (ptAny a)) :=
  fun _ _ h => ⟨⟨_, h.1⟩, h.2⟩

private theorem put
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L r ((liftA (thr 𝔸) (pt a v)).star F) ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ L (.op SEOp.write (.pair a v) r.wk) ((liftA (thr 𝔸) (ptAny a)).star F) Fx.none) := by
  erw [← write_preAt a v .unit]
  refine .subEffectReg _ (CDer.op (Sg := specs 𝔸) (𝓔 := eff 𝔸) (f := SEOp.write)
    (ε := ε) μ (.pair a v) .unit ?_) (Fx.le_none _)
  erw [write_postAt]
  exact d.wk_reg (CLaw.substClosed ax_substClosed) .unit

-- A replacement fits every residual frame that the original cell fit.
-- Determinacy then identifies the frame chosen by the next access.
private theorem oldFrame {G : CAssn (thr 𝔸) Γ} (owns : P.Entails ((liftA (thr 𝔸) (ptAny a)).star F))
    (post : ((liftA (thr 𝔸) (pt a v)).star F).Entails ((liftA (thr 𝔸) (ptAny a)).star G)) :
    P.Entails ((liftA (thr 𝔸) (ptAny a)).star G) := by
  intro γ z hz
  obtain ⟨p, f, hp, hf, j⟩ := owns γ hz
  obtain ⟨_, q, hq, y, hj⟩ := ResourceLaws.cell_room a v γ p.1.1 hp.1 _ _ (join_comm j.1.1)
  let m : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml := ((q, emp), .none)
  let n : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml := ((y, f.1.2), f.2)
  have hm : m ∈ (liftA (thr 𝔸) (pt a v)).sat γ := ⟨hq, rfl, rfl⟩
  have k : Join m f n := ⟨⟨join_comm hj, join_comm (join_emp _)⟩, join_comm (join_emp _)⟩
  obtain ⟨s, g, hs, hg, h⟩ := post γ ⟨m, f, hm, hf, k⟩
  have e := frame_eq_of_determinate (b := PUnit.unit) (b' := PUnit.unit) (det (a := a) γ)
    hs (forgetValue γ hm) h k
  exact ⟨p, f, hp, e ▸ hg, j⟩

-- At a given address, these prefixes can all accept arbitrary old contents.
private def Stable (a : Tm sig .pure Γ (.base .loc)) (r : CTm (thr 𝔸) Γ l .reg) : Prop :=
  ∀ {μ L P ε}, CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L r P ε) →
    ∃ F, P.Entails ((liftA (thr 𝔸) (ptAny a)).star F) ∧
      CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L r ((liftA (thr 𝔸) (ptAny a)).star F) Fx.none)

private theorem writes : Stable a (.op SEOp.write (.pair a v) r.wk) := by
  intro μ L P ε d
  obtain ⟨F, hf, g⟩ := write_body d
  exact ⟨F, hf, put g.toCDer⟩

private theorem free_frame
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.op SEOp.free a r.wk) P ε)) :
    ∃ F, P.Entails ((liftA (thr 𝔸) (ptAny a)).star F) ∧
      CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
        (.reg μ L (.op SEOp.free a r.wk) ((liftA (thr 𝔸) (ptAny a)).star F) (Fx.detNb.both ε)) := by
  have h := ((free_exhale_on _ _).mp d).gen_reg adm CRule.not_noRoInv (fun e => e.2.1 rfl) (fun e => e.2.2 rfl)
  have body := h.exhale_frame_aux (fun h _ => h) adm _ r P rfl (.refl _)
  refine ⟨Assn.framesOf ((ptAny a).wk (A := .unit)) P, ?_, ?_⟩
  · intro γ z hz
    obtain ⟨b, q, f, hq, j⟩ := h.exhalable_aux _ _ rfl γ z hz
    exact ⟨q, f, hq, ⟨b, q, z, hq, hz, j⟩, j⟩
  · apply (free_exhale_on _ _).mpr
    refine CDerOn.exhale (𝓔 := eff 𝔸) (ε := ε) (by simp [CRule.NoRoInv]) μ .unit det
      (.conseq (adm _ rfl) _ ?_ (fun _ _ hw => hw.1))
    exact body.wk_typing (adm _ rfl) (fun e => e.2.1 rfl) (fun e => e.2.2 rfl) trivial .unit

private theorem frees : Stable a (.op SEOp.free a r.wk) := by
  intro μ L P ε d
  obtain ⟨F, hf, g⟩ := free_frame d
  exact ⟨F, hf, .subEffectReg _ g.toCDer (Fx.le_none _)⟩

private theorem resets : Stable a (CTm.havoc (ptAny a) r) := by
  intro μ L P ε d
  cases μ with
  | part =>
    obtain ⟨F, hf, g⟩ := havoc_body (fun h _ => h) d
    exact ⟨F, hf, .subEffectReg _ (havoc_frame (μ := .part) det (fun h => nomatch h) g).toCDer (Fx.le_none _)⟩
  | tot =>
    refine ⟨.bot, fun γ z h => (no_total_cell_havoc a r ⟨γ, z, h⟩ d.toCDer).elim, ?_⟩
    exact .subEffectReg _ (.conseq _ (.bot _) (fun _ _ ⟨_, _, _, h, _⟩ => h.elim)) (Fx.le_none _)

private theorem overwrite
    (law : ax 𝔸 L (.op SEOp.write (.pair a v) r.wk) r P) (st : Stable a r)
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.op SEOp.write (.pair a v) r.wk) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L r P ε) := by
  obtain ⟨F, hf, g⟩ := write_body d
  obtain ⟨G, hg, k⟩ := st g
  have t := CDer.conseq μ k (oldFrame hf hg)
  have s := d.toCDer.toMode_reg (.part μ)
  exact .eqEffectReg μ t (.symmReg (.law (.ax law) (fun _ x => x) s (t.toMode_reg (.part μ)))) s

private theorem insertWrite
    (law : ax 𝔸 L (.op SEOp.write (.pair a v) r.wk) r P) (st : Stable a r)
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L r P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.op SEOp.write (.pair a v) r.wk) P ε) := by
  obtain ⟨F, hf, g⟩ := st d
  have t := CDer.conseq μ (put (CDer.conseq μ g (star_mono (forgetValue (v := v)) (.refl _)))) hf
  have s := d.toCDer.toMode_reg (.part μ)
  exact .eqEffectReg μ t (.law (.ax law) (fun _ x => x) (t.toMode_reg (.part μ)) s) s

private theorem wkFree {B : sig.Ty} :
    (CTm.op SEOp.free a r.wk).wk (A := B) = .op SEOp.free a.wk r.wk.wk := by
  rw [CTm.wk_eq_subst]
  simp only [CTm.subst, CTm.subst_wk, ← CTm.wk_eq_subst, Tm.subst_ofRen]

private theorem wkHavoc {B : sig.Ty} :
    (CTm.havoc (ptAny a) r).wk (A := B) = CTm.havoc (ptAny a.wk) r.wk := by
  rw [CTm.wk_eq_subst, CTm.subst_havoc, ptAny_substS, Tm.subst_ofRen, ← CTm.wk_eq_subst]

/-- Remove a write before a second write at the same address. -/
theorem write_write_contract
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
      (.reg μ L (.op SEOp.write (.pair a v) (.op SEOp.write (.pair a.wk w.wk) r.wk.wk)) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ L (.op SEOp.write (.pair a w) r.wk) P ε) := by
  erw [← wkWrite] at d
  exact overwrite (by erw [wkWrite]; exact .writeWrite a v w r) writes d

/-- Insert a write before a second write at the same address. -/
theorem write_write_expand (v : Tm sig .pure Γ (.base .val))
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
      (.reg μ L (.op SEOp.write (.pair a w) r.wk) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ L (.op SEOp.write (.pair a v) (.op SEOp.write (.pair a.wk w.wk) r.wk.wk)) P ε) := by
  erw [← wkWrite]
  exact insertWrite (by erw [wkWrite]; exact .writeWrite a v w r) writes d

/-- Remove a write before free at the same address. -/
theorem write_free_contract
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
      (.reg μ L (.op SEOp.write (.pair a v) (.op SEOp.free a.wk r.wk.wk)) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ L (.op SEOp.free a r.wk) P ε) := by
  erw [← wkFree] at d
  exact overwrite (by erw [wkFree]; exact .writeFree a v r) frees d

/-- Insert a write before free at the same address. -/
theorem write_free_expand (v : Tm sig .pure Γ (.base .val))
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
      (.reg μ L (.op SEOp.free a r.wk) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ L (.op SEOp.write (.pair a v) (.op SEOp.free a.wk r.wk.wk)) P ε) := by
  erw [← wkFree]
  exact insertWrite (by erw [wkFree]; exact .writeFree a v r) frees d

/-- Remove a write before cell havoc at the same address. -/
theorem write_havoc_contract
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
      (.reg μ L (.op SEOp.write (.pair a v) (CTm.havoc (ptAny a.wk) r.wk)) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ L (CTm.havoc (ptAny a) r) P ε) := by
  erw [← wkHavoc] at d
  exact overwrite (by erw [wkHavoc]; exact .writeHavoc a v r) resets d

/-- Insert a write before cell havoc at the same address. -/
theorem write_havoc_expand (v : Tm sig .pure Γ (.base .val))
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
      (.reg μ L (CTm.havoc (ptAny a) r) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ L (.op SEOp.write (.pair a v) (CTm.havoc (ptAny a.wk) r.wk)) P ε) := by
  erw [← wkHavoc]
  exact insertWrite (by erw [wkHavoc]; exact .writeHavoc a v r) resets d

/-- A free tolerates any refill. Inserting the reset keeps the original
effect but only promises partial mode. -/
theorem havoc_free_expand
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.op SEOp.free a r.wk) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .part L (CTm.havoc (ptAny a) (.op SEOp.free a r.wk)) P ε) := by
  obtain ⟨F, hf, g⟩ := free_frame d
  have k := havoc_frame (μ := .part) det (fun h => nomatch h) (g.toMode_reg (adm _ rfl) (.part μ))
  have t := CDer.conseq .part k.toCDer hf
  have s := d.toCDer.toMode_reg (.part μ)
  exact .eqEffectReg _ t (.law (.ax (.havocFree a r)) (fun _ x => x) t s) s

/-- Contract a redundant write without regrading the result. -/
theorem write_same_contract (owns : P.Entails ((liftA (thr 𝔸) (pt a v)).star .top))
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.op SEOp.write (.pair a v) r.wk) P ε)) :
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L r P ε) := by
  obtain ⟨F, hf, g⟩ := write_body d
  refine .conseq (adm _ rfl) μ g ?_
  intro γ z hz
  obtain ⟨p, f, hp, hr, j⟩ := hf γ hz
  obtain ⟨q, b, hq, _, k⟩ := owns γ hz
  have e := frame_eq_of_determinate (b := PUnit.unit) (b' := PUnit.unit) (det (a := a) γ)
    hp (forgetValue γ hq) j k
  exact ⟨q, b, hq, e ▸ hr, k⟩

/-- Introduce a redundant write from an unrestricted typing. The
specified value uniquely determines the part to put back. -/
theorem write_same_expand (owns : P.Entails ((liftA (thr 𝔸) (pt a v)).star .top))
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L r P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.op SEOp.write (.pair a v) r.wk) P ε) := by
  let F := Assn.framesOf ((pt a v).wk (A := .unit)) P
  have pre : P.Entails ((liftA (thr 𝔸) (ptAny a)).star F) := by
    intro γ z hz
    obtain ⟨q, b, hq, _, k⟩ := owns γ hz
    exact ⟨q, b, forgetValue γ hq, ⟨PUnit.unit, q, z, hq, hz, k⟩, k⟩
  have post : ((liftA (thr 𝔸) (pt a v)).star F).Entails P := by
    rintro γ z ⟨p, f, hp, ⟨_, q, y, hq, hy, j⟩, k⟩
    have e : p = q := Prod.ext (Prod.ext (hp.1.trans hq.1.symm) (hp.2.1.trans hq.2.1.symm))
      (hp.2.2.trans hq.2.2.symm)
    subst q
    rwa [join_func k j]
  have t := CDer.conseq μ (put (CDer.conseq μ d post)) pre
  have s := d.toMode_reg (.part μ)
  exact .eqEffectReg μ t (.law (.ax (.writeSame a v r owns)) (fun _ x => x) (t.toMode_reg (.part μ)) s) s

private theorem fresh_frame (v : Tm sig .pure Γ (.base .val)) (e : Tm sig .pure Γ .unit)
    (F : CAssn (thr 𝔸) Γ) :
    (((liftA (thr 𝔸) (((specs 𝔸).sp SEOp.alloc).postAt v e)).star F.wk).and Assn.fresh) =
      (liftA (thr 𝔸) (pt (.var .z) v.wk)).star (F.wk.and Assn.fresh) := by
  erw [alloc_post v e]
  apply Assn.ext
  intro γ
  ext z
  constructor
  · rintro ⟨⟨p, q, hp, hq, j⟩, fresh⟩
    exact ⟨p, q, hp, ⟨hq, fresh⟩, j⟩
  · rintro ⟨p, q, hp, ⟨hq, fresh⟩, j⟩
    exact ⟨⟨p, q, hp, hq, j⟩, fresh⟩

private theorem changeValue {G : CAssn (thr 𝔸) Γ}
    (post : ((liftA (thr 𝔸) (pt a v)).star F).Entails ((liftA (thr 𝔸) (ptAny a)).star G)) :
    ((liftA (thr 𝔸) (pt a w)).star F).Entails ((liftA (thr 𝔸) (pt a w)).star G) := by
  intro γ z hz
  obtain ⟨q, b, hq, hr, k⟩ := oldFrame (star_mono forgetValue (.refl _)) post γ hz
  obtain ⟨p, f, hp, _, j⟩ := hz
  have e := frame_eq_of_determinate (b := PUnit.unit) (b' := PUnit.unit) (det (a := a) γ)
    hq (forgetValue γ hp) k j
  exact ⟨p, f, hp, e ▸ hr, j⟩

private def initialized (b : Bool) (v w : Tm sig .pure Γ (.base .val))
    (s : CTm (thr 𝔸) (.base .loc :: Γ) l .reg) : CTm (thr 𝔸) Γ l .reg :=
  if b then .op SEOp.alloc v (.op SEOp.write (.pair (.var .z) w.wk) s.wk) else .op SEOp.alloc w s

private theorem initWk {B : sig.Ty} (b : Bool) (v w : Tm sig .pure Γ (.base .val))
    (s : CTm (thr 𝔸) (.base .loc :: Γ) l .reg) :
    (initialized b v w s).wk (A := B) = initialized b (v.subst (.ofRen Ren.wk)) (w.subst (.ofRen Ren.wk))
      (s.subst (Subst.ofRen Ren.wk).lift) := by
  rw [CTm.wk_eq_subst]
  cases b <;> simp only [initialized, Bool.false_eq_true, ↓reduceIte, CTm.subst, CTm.subst_wk,
    tm_subst_pair, Tm.subst_wk, Tm.subst_lift_z]

private theorem toFresh {c : CRule} {s : CTm (thr 𝔸) (.base .loc :: Γ) l .reg}
    (hc : c.isStr = false) (d : CStep (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv) c (.reg μ L (.op SEOp.alloc v s) P ε)) :
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L.wk s
      ((liftA (thr 𝔸) (pt (.var .z) v.wk)).star (P.wk.and Assn.fresh)) Fx.none) := by
  obtain ⟨e, F, δ, rfl, _, k⟩ := d.op_inv hc
  erw [alloc_preAt v e, liftA_emp, emp_star, ← fresh_frame v e F]
  rcases k with h | ⟨_, h⟩
  · exact .subEffectReg (adm _ rfl) _ (.conseq (adm _ rfl) _ h (fun _ _ hw => hw.1)) (Fx.le_none _)
  · exact .subEffectReg (adm _ rfl) _ h (Fx.le_none _)

private theorem fromFresh {s : CTm (thr 𝔸) (.base .loc :: Γ) l .reg}
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L.wk s
      ((liftA (thr 𝔸) (pt (.var .z) v.wk)).star (P.wk.and Assn.fresh)) Fx.none)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.op SEOp.alloc v s) P Fx.none) := by
  erw [← fresh_frame v .unit P] at d
  have op := CDer.opFresh (Sg := specs 𝔸) (𝓔 := eff 𝔸) (f := SEOp.alloc)
    (L := L) (F := P) (ε := Fx.none) μ v .unit rfl d
  erw [alloc_preAt v .unit, liftA_emp, emp_star] at op
  exact .subEffectReg _ op (Fx.le_none _)

private theorem initGen {δ : (eff 𝔸).E Γ}
    (d : GenReg (specs 𝔸) (ax 𝔸) CRule.NoRoInv
      (CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv) μ L r P δ) :
    ∀ b v w s, r = initialized b v w s →
      CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (initialized (!b) v w s) P Fx.none) := by
  induction d with
  | rule _ _ hc d hm hl hp _ =>
    rintro b v w s rfl
    refine .conseq _ (.narrowReg _ (CDer.toMode_reg ?_ hm) hl) hp
    cases b with
    | true =>
      obtain ⟨G, post, g⟩ := write_body (toFresh hc d)
      exact fromFresh (.conseq _ g.toCDer (changeValue post))
    | false =>
      have body := put (toFresh hc d).toCDer
      exact fromFresh (.conseq _ body (star_mono forgetValue (.refl _)))
  | or _ _ hp x y =>
    exact fun b v w s e => .conseq _ (.or _ (x b v w s e) (y b v w s e)) hp
  | ex _ hp ih =>
    rintro b v w s rfl
    have g := ih b _ _ _ (initWk b v w s)
    rw [← initWk] at g
    exact .conseq _ (.exReg (𝓔 := eff 𝔸) (ε := Fx.none) _ g) hp
  | bot hp => exact fun _ _ _ _ _ => .subEffectReg _ (.conseq _ (.bot _) hp) (Fx.le_none _)

/-- Initialize a fresh cell to its final value, retaining the bound of an
allocation followed by a write. The continuation may use the address. -/
theorem alloc_write_contract {s : CTm (thr 𝔸) (.base .loc :: Γ) l .reg}
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
      (.reg μ L (.op SEOp.alloc v (.op SEOp.write (.pair (.var .z) w.wk) s.wk)) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.op SEOp.alloc w s) P ε) := by
  have t := initGen (d.gen_reg adm CRule.not_noRoInv (fun e => e.2.1 rfl) (fun e => e.2.2 rfl)) true v w s rfl
  have g := d.toCDer.toMode_reg (.part μ)
  exact .eqEffectReg μ t (.symmReg (.law (.ax (.allocWrite v w s)) (fun _ x => x) g (t.toMode_reg (.part μ)))) g

/-- Separating allocation from initialization also preserves the mode and grade. -/
theorem alloc_write_expand (v : Tm sig .pure Γ (.base .val)) {s : CTm (thr 𝔸) (.base .loc :: Γ) l .reg}
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.op SEOp.alloc w s) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ L (.op SEOp.alloc v (.op SEOp.write (.pair (.var .z) w.wk) s.wk)) P ε) := by
  have t := initGen (d.gen_reg adm CRule.not_noRoInv (fun e => e.2.1 rfl) (fun e => e.2.2 rfl)) false v w s rfl
  have g := d.toCDer.toMode_reg (.part μ)
  exact .eqEffectReg μ t (.law (.ax (.allocWrite v w s)) (fun _ x => x) (t.toMode_reg (.part μ)) g) g

end SSA.ThreadS7.Arguments
