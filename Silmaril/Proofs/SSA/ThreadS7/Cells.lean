module

public import Silmaril.SSA.ThreadS7.Defs
public import Silmaril.SSA.OuterSoundness.Thms
import Silmaril.SSA.ResourceLaws.Write.Thms
import Silmaril.Proofs.SSA.ThreadS7.Availability

/-! # Live instances of the two guarded expansions

New proofs about Neel Krishnaswami's standard heap.
See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.ThreadS7.Arguments

open Nom SepAlg Ref SSA.Std
open DeterministicRule (unitExit)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

private theorem returnsOn (μ : Mode) (F : CAssn (thr 𝔸) Γ) :
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
      (.reg μ (unitExit (thr 𝔸) Γ) (CTm.retUnit (thr 𝔸) Γ) F Fx.one) :=
  .conseq (by simp [CRule.NoRoInv]) μ
    (.app (by simp [CRule.NoRoInv]) μ (.stoup (by simp [CRule.NoRoInv]) μ) .unit (Fx.le_refl _))
    (fun _ _ _ => trivial)

/-- A precise cell at a fresh name can be introduced and removed in
partial mode at the return grade. Total mode fails at every grade. -/
theorem fresh_cell (v : Tm sig .pure Γ (.base .val)) (γ : (model 𝔸).env Γ) :
    let Q := (pt (𝔸 := 𝔸) (.var .z) v.wk).wk (A := .unit)
    let c := CTm.retUnit (thr 𝔸) Γ
    let s := CTm.new (.inhale .unit Q (.exhale .unit Q.wk c.wk.wk.wk))
    Q.AvailNu ∧ (∀ δ, ((Q.wk (A := .unit)).fam δ).Determinate) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ) c .emp Fx.one) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part (unitExit (thr 𝔸) Γ) s .emp Fx.one) ∧
    ∀ ε, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ) s .emp ε) := by
  intro Q c s
  have hd : ∀ δ, ((Q.wk (A := .unit)).fam δ).Determinate := by
    rintro _ _ _ _ _ _ ⟨⟩ ⟨⟩ j k rfl rfl
    exact ⟨rfl, join_cancel j k⟩
  have ha : Q.AvailNu := ResourceLaws.fresh_room v
  refine ⟨ha, hd, (returnsOn .tot _).toCDer,
    (fresh_cancellation_iff ha hd (returnsOn .part _)).mpr (fun h => nomatch h), ?_⟩
  intro ε d
  have full := fresh_inhale_requires d ⟨γ, emp, rfl⟩
  obtain ⟨a⟩ := (inferInstance : Nonempty 𝔸)
  let h := Heap.single a ((model 𝔸).val v γ)
  obtain ⟨_, p, hp, _, hj⟩ := full (γ, a) h
  change p = Heap.single ((model 𝔸).val (.var .z : Tm sig .pure (.base .loc :: Γ) (.base .loc)) (γ, a))
    ((model 𝔸).val (v.wk (B := (Ty.base SBase.loc : sig.Ty))) (γ, a)) at hp
  rw [SSA.Std.val_var_z, Ref.Model.val_wk'] at hp
  subst p
  exact Finset.disjoint_left.mp (Heap.join_iff.mp hj).1 (mem_dom_single ..) (mem_dom_single ..)

private theorem emp_determinate (γ : (model 𝔸).env Γ) :
    ((Assn.emp : Assn (model 𝔸) (.unit :: Γ)).fam γ).Determinate := by
  rintro _ _ _ _ _ ⟨⟩ ⟨⟩ j k rfl rfl
  exact ⟨rfl, join_cancel j k⟩

/-- Entailment of the weaker footprint is insufficient for reverse
absorption. Bottom entails emp but cannot be removed from a live input. -/
theorem havoc_absorb_fails (γ : (model 𝔸).env Γ) :
    let c := CTm.havoc .emp (CTm.retUnit (thr 𝔸) Γ)
    let L := unitExit (thr 𝔸) Γ
    CLaw (eff 𝔸) (ax 𝔸) (CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)) false L (CTm.havoc .bot c) c .emp ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot L c .emp Fx.none) ∧
    ∀ μ ε, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (CTm.havoc .bot c) .emp ε) := by
  intro c L
  refine ⟨.havocAbsorb _ (fun _ _ h => h.elim) emp_determinate, ?_, ?_⟩
  · have avail : (Assn.emp : Assn (model 𝔸) (.unit :: .unit :: Γ)).Avail :=
      fun _ w => ⟨PUnit.unit, emp, rfl, w, join_emp _⟩
    have d := CDer.inhaleTotal (𝓔 := eff 𝔸) (L := L.wk (A := .unit)) (F := Assn.emp.and (Assn.eqTop .unit))
      (ε := Fx.one) avail (returnsOn (𝔸 := 𝔸) (Γ := .unit :: .unit :: Γ) .tot _).toCDer
    have g := CDer.exhale (𝓔 := eff 𝔸) .tot (L := L) (F := .emp) (ε := Fx.none.both Fx.one)
      .unit emp_determinate d
    change CDer _ _ _ (.reg .tot L c ((liftA (thr 𝔸) .emp).star .emp) _) at g
    rw [liftA_emp, emp_star] at g
    exact .subEffectReg .tot g (Fx.le_none _)
  · intro μ ε d
    obtain ⟨_, _, h, _⟩ := (havoc_requires d).1 γ (show (emp : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) = emp from rfl)
    exact h.1

end SSA.ThreadS7.Arguments
