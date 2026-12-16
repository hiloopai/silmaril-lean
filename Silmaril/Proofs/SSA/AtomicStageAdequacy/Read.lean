module

public import Silmaril.SSA.AtomicStageAdequacy.Read.Defs
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaRules.Thms

public section
namespace Silmaril.Proofs.SSA.AtomicStageAdequacy
open Silmaril.SSA.AtomicStageAdequacy
namespace Read
open _root_.SSA SSA.Nom SSA.RAV.Atomic SSA.SepAlg SSA.Designated.Ref
open SSA.Designated.RAV.Atomic (interp aSpecs)
open Silmaril.SSA.AtomicStageAdequacy.Read
open scoped ProdAlg

variable {𝔸 Fam : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fam]
  {N : sig.ThrDes} (T : ThrModel (interp 𝔸 Fam) N)
  (app : Fam → Val 𝔸 → T.Fml)
  (ha : ∀ (π : FinPerm 𝔸) (q : Fam) (v : Val 𝔸), app (π • q) (π • v) = π • app q v)

/-- The read is derivable with just four rules, for any
effect algebra and even the empty set of user axioms. -/
theorem derived (E : CEffAlg T) (Ax : CAx T) (μ : Mode) :
    SSA.Lockset.Ref.CDerOn (aSpecs T app ha) E Ax rules
      (.reg μ (target T) (program T) (pre T) (E.seq E.observe E.one)) := by
  refine SSA.Lockset.Ref.CDerOn.observe (by unfold rules; decide) μ (.var .z) ?_ ?_ ?_
  · exact fun γ _ => liftW_functional (Fam := Fam) (ptsFam_functional γ.1.2)
  · exact fun γ _ => liftW_noCell (Fam := Fam) (ptsFam γ.1.2)
  · refine SSA.Lockset.Ref.CDerOn.conseq (by unfold rules; decide) μ
      (SSA.Lockset.Ref.CDerOn.app (Sg := aSpecs T app ha) (𝓔 := E) (ξ := inputs.g (A := value))
        (L := (target T).wk) (by unfold rules; decide) μ
        (SSA.Lockset.Ref.CDerOn.stoup (by unfold rules; decide) μ) (.var .z) (Fx.one_le _)) ?_
    rintro γ p ⟨⟨q, _, hq, rfl, hj⟩, _⟩
    have he : p = q := join_func hj (join_emp q)
    subst p
    change q ∈ (liftA T entry).sat (γ.1, T.parts.val (.var (.s .z)) γ)
    simp only [liftA, Assn.subst, Interpretation.val.eq_1, Interpretation.var] at hq ⊢
    exact hq

/-- A concrete bare holding in the precondition. -/
theorem initial (d : 𝔸) (v : Val 𝔸) :
    (((Heap.single d v, emp), emp), Obs.none) ∈ (pre T).sat (((), d), v) := by
  refine ⟨_, emp, ⟨?_, rfl, rfl⟩, rfl, join_emp _⟩
  change Heap.single d v = Heap.single d ((interp 𝔸 Fam).val (.var .z : Tm sig .pure ctx value) (((), d), v))
  rw [Interpretation.val.eq_1]
  rfl

end Read

end Silmaril.Proofs.SSA.AtomicStageAdequacy
