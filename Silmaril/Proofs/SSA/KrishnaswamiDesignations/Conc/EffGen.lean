module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffGen.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/EffGen.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

section Act

variable {f : S.EOp} (sp : Spec I.toInterpretation f) {fr : Prop} (hsp : sp.Valid fr)
    {a : I.ty (S.esrc f)}
  {b : I.ty sp.G} {h : W} (hh : h ∈ sp.pre a b)

include hsp hh

theorem proof_act_step_det (hdet : I.Deterministic f) {g w : W} (hj : Join h g w) :
    ∃ o, I.Mt.step ⟨.inl f, a⟩ w = some {o} := by
  obtain ⟨O, hstep, hne, -⟩ := hsp a b h hh g w hj
  obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hO : O = {o} := Set.eq_singleton_iff_unique_mem.2
    ⟨ho, fun o' ho' => hdet a w O hstep o' ho' o ho⟩
  exact ⟨o, (mt_step_act f a w).trans (hO ▸ hstep)⟩

theorem proof_act_step_ro (hL : ∀ a, I.mach.LocalAct a) (hro : I.ReadOnly f) :
    ∃ x : I.ty (S.etrg f), ∀ g w, Join h g w →
      I.Mt.step ⟨.inl f, a⟩ w = some {Res.mk ∅ (x, w)} := by
  obtain ⟨O₀, hstep₀, -, -⟩ := hsp a b h hh emp h (join_emp h)
  obtain ⟨x, rfl⟩ := hro a h O₀ hstep₀
  refine ⟨x, fun g w hj => ?_⟩
  obtain ⟨O, hstep, -, -⟩ := hsp a b h hh g w hj
  obtain ⟨x', rfl⟩ := hro a w O hstep
  have hne : I.mach.step ⟨f, a⟩ h ≠ none := by rw [hstep₀]; exact Option.some_ne_none _
  obtain ⟨w₂, O₂, -, hstep₂, hmem⟩ := (hL ⟨f, a⟩).move (B := ∅) (b := x) (w' := h) (h' := h)
    hne (join_emp h) hstep₀ rfl (Finset.empty_subset _) (Finset.disjoint_empty_left _)
    (Finset.disjoint_empty_left _) (join_emp h) hj (Finset.disjoint_empty_left _)
  obtain rfl : ({Res.mk ∅ (x', w)} : Set _) = O₂ := Option.some.inj (hstep.symm.trans hstep₂)
  have e : Res.mk (∅ : Finset 𝔸) (x, w₂) = Res.mk ∅ (x', w) := hmem
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Res.mk_empty_eq e.symm)
  exact (mt_step_act f a w).trans hstep

end Act

section Ghost

variable (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} {e : I.ty A} {h g w : W}

include hW1

theorem proof_observe_step (hd : 𝓟.Functional) (hp : h ∈ 𝓟.sat e) (hj : Join h g w) :
    I.Mt.step ⟨.inr (.observe A), 𝓟⟩ w = some {Res.mk ∅ (e, w)} := by
  have h1 : I.Mt.step ⟨.inr (.observe A), 𝓟⟩ w = I.M.step ⟨.inr (.observe A), 𝓟⟩ w :=
    Machine.only_step_of (M := I.M) (a := ⟨.inr (.observe A), 𝓟⟩) hd w
  rw [h1]
  show orFault (observeSet (A := I.ty A) 𝓟 w) = _
  rw [observeSet_eq hd (join_comm hj) hp hW1, orFault_singleton]
  rfl

end Ghost

end Ref

end SSA.Designated
