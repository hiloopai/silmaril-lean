module

public import Silmaril.SSA.HavocDerivations.Removal.Thms
import Silmaril.Proofs.SSA.HavocDerivations.Empty
import Silmaril.Proofs.SSA.HavocDerivations.Free
import Silmaril.Proofs.SSA.HavocDerivations.Removal

/-! # Exhale at an entry of at most one cell -/

public section

namespace SSA.HavocDerivations.Proofs

open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
local notation "Loc" => Ty.base SBase.loc

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {Q P : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ}
  {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)} {e : Tm sig .pure Γ ((specs 𝔸).sp f).G}
  {r : CTm (thr 𝔸) (sig.etrg f :: Γ) k .reg} {ε : Fx}

private theorem closed : CLaw.SubstClosed (eff 𝔸) (ax 𝔸) :=
  CLaw.substClosed ax_substClosed

private theorem weaken {s : CTm T Γ k .reg}
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) (sub : P.Entails Q)
    (h : D (.reg .part L s F ε)) :
    D (.eqReg b L (.exhale .unit Q.wk s.wk) (.exhale .unit P.wk s.wk)
      ((liftA T P).star F)) := by
  have hp : ∀ γ, ((P.wk (A := .unit)).fam γ).Determinate :=
    fun γ _ _ _ _ _ _ _ j j' ha hb => hd γ j j' (sub γ ha) (sub γ hb)
  have ht := h.wk_reg closed .unit
  exact .law' (.exhaleWeaken .unit s.wk (fun γ => sub γ.1) hd)
    (.conseq .part (exhale_type hd ht) (star_mono (liftA_mono sub) (entails_refl F))) (exhale_type hp ht)

-- Change only the two *removals*. In particular this step does not
-- restrict the choices made by a subsequent inhale.
private theorem transfer
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) (sub : P.Entails Q)
    (h : D (.reg .part L.wk r ((liftA T ((spec f).postAt v e)).star F.wk) ε)) :
    D (.eqReg b L (.exhale .unit Q.wk (CTm.op f v r).wk)
      (.op f v (.exhale .unit Q.wk.wk r.wk)) (input P ((spec f).preAt v e) F)) ↔
    D (.eqReg b L (.exhale .unit P.wk (CTm.op f v r).wk)
      (.op f v (.exhale .unit P.wk.wk r.wk)) (input P ((spec f).preAt v e) F)) := by
  have a := weaken (b := b) hd sub (op_type h)
  have c := weaken (b := b) (Q := Q.wk (A := sig.etrg f)) (P := P.wk) (fun γ => hd γ.1) (fun γ => sub γ.1) h
  rw [star_left_comm] at c
  have d := CDer.congOp (Sg := specs 𝔸) (L := L) (F := (liftA T P).star F) v e c
  rw [star_left_comm] at d
  exact ⟨fun w => a.symmReg.transReg (w.transReg d), fun w => a.transReg (w.transReg d.symmReg)⟩

private theorem empty_entry (emp : P.Entails .emp)
    (h : D (.reg .part L.wk r ((liftA T ((spec f).postAt v e)).star F.wk) ε)) :
    D (.eqReg b L (.exhale .unit P.wk (CTm.op f v r).wk)
      (.op f v (.exhale .unit P.wk.wk r.wk)) (input P ((spec f).preAt v e) F)) := by
  apply (transfer emp_precise emp h).mp
  have a := erase_ex (b := b) (op_type h)
  have c := CDer.congOp (Sg := specs 𝔸) (L := L) (F := F) v e (erase_ex (b := b) h)
  apply (a.transReg c.symmReg).eqConseq
  have hp := star_mono (liftA_mono emp) (entails_refl ((liftA T ((spec f).preAt v e)).star F))
  rwa [liftA_emp, emp_star] at hp

-- Expose the address as a logical witness. It is not a free variable
-- of either program.
private theorem open_key (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (sub : P.Entails Q)
    (h : D (.reg .part L.wk r ((liftA T ((spec f).postAt v e)).star F.wk) ε)) :
    D (.eqReg b L (.exhale .unit Q.wk (CTm.op f v r).wk)
      (.op f v (.exhale .unit Q.wk.wk r.wk))
      (input (P.wk.and (ptAny (.var .z))) ((spec f).preAt v e).wk (F.wk (A := Loc))).ex) := by
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := Loc))
  have t := h.subst closed (σ.lift (A := sig.etrg f))
  change D (.reg .part (L.wk.substS σ.lift) (r.subst σ.lift)
    (((liftA T ((spec f).postAt v e)).star F.wk).substS σ.lift) ε) at t
  rw [LTyR.substS_wk, Assn.substS_star, liftA_substS, Spec.postAt_substS, Assn.substS_wk] at t
  let B := (P.wk (A := Loc)).and (ptAny (.var .z))
  have hB : B.Entails (ptAny (.var .z)) := fun _ _ hz => hz.2
  have small := cell_exhale (b := b) hB t
  have ent : B.Entails Q.wk := fun γ _ hz => sub γ.1 hz.1
  have m := (transfer (Q := Q.wk (A := Loc)) (fun γ => hd γ.1) ent t).mpr small
  apply CDer.eqEx
  rw [CTm.wk_eq_subst (CTm.exhale ..), CTm.wk_eq_subst (CTm.op f v (.exhale .unit Q.wk.wk r.wk))]
  simp only [CTm.subst, Assn.substS_wk, CTm.subst_wk]
  simpa only [σ, ← Spec.preAt_substS, LTyR.substS_ofRen, ← LTyR.wk_eq_ren,
    Assn.substS_ofRen, ← Assn.wk_eq_ren] using m

omit [Infinite 𝔸] in
private theorem decompose (u : Heap 𝔸) (size : u.dom.card ≤ 1) :
    u = SepAlg.emp ∨ ∃ a w, u = Heap.single a w := by
  rcases Nat.lt_or_eq_of_le size with small | one
  · left
    have d := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp small)
    apply Heap.ext_val
    funext a
    change u.val a = none
    by_contra hn
    have ha := (u.hdom a).mpr hn
    simp [d] at ha
  · right
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp one
    have hval := (u.hdom a).mp (by simp [ha])
    cases hv : u.val a with
    | none => exact (hval hv).elim
    | some w =>
      refine ⟨a, w, Heap.ext_val ?_⟩
      funext z
      by_cases eq : z = a
      · subst z
        rw [single_val_self, hv]
      · have ne : u.val z = none := by
          by_contra hn
          exact eq (Finset.mem_singleton.mp (ha ▸ (u.hdom z).mpr hn))
        simp [Heap.single_val, eq, ne]

/-- At the input, the part to be removed has at most one cell.
No address term is required. Removal can use a weaker precise predicate
whose other instances own arbitrarily many cells. -/
theorem small_exhale
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (sub : P.Entails Q) (size : ∀ γ u, u ∈ P.sat γ → u.dom.card ≤ 1)
    (h : D (.reg .part L.wk r ((liftA T ((spec f).postAt v e)).star F.wk) ε)) :
    D (.eqReg b L (.exhale .unit Q.wk (CTm.op f v r).wk)
      (.op f v (.exhale .unit Q.wk.wk r.wk)) (input P ((spec f).preAt v e) F)) := by
  have ent : (P.and .emp).Entails Q := fun γ _ ha => sub γ ha.1
  have z := (transfer (b := b) hd ent h).mpr (empty_entry (fun _ _ ha => ha.2) h)
  apply (CDer.eqOr z (open_key hd sub h)).eqConseq
  rintro γ _ ⟨a, c, ⟨ha, ht, ho⟩, hc, j⟩
  obtain hz | ⟨l, w, hw⟩ := decompose _ (size γ _ ha)
  · exact .inl ⟨a, c, ⟨⟨ha, hz⟩, ht, ho⟩, hc, j⟩
  · refine .inr ⟨l, a, c, ⟨⟨ha, ?_⟩, ht, ho⟩, hc, j⟩
    refine ⟨w, ?_⟩
    simpa only [Std.val_var_z] using hw

end SSA.HavocDerivations.Proofs
