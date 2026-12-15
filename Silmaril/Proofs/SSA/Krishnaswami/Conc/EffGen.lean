module

public import Silmaril.SSA.Krishnaswami.Conc.Mach.Thms
public import Silmaril.SSA.Krishnaswami.Ref.RulesStep.Thms
public import Silmaril.SSA.Krishnaswami.Par.AlongNom.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffGen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

theorem proof_mt_step_act (f : S.EOp) (a : I.ty (S.esrc f)) (w : W) :
    I.Mt.step ⟨.inl f, a⟩ w = I.mach.step ⟨f, a⟩ w :=
  Machine.only_step_of (M := I.M) (a := ⟨.inl f, a⟩) trivial w

section Act

variable {f : S.EOp} (sp : Spec I f) {fr : Prop} (hsp : sp.Valid fr) {a : I.ty (S.esrc f)}
  {b : I.ty sp.G} {h : W} (hh : h ∈ sp.pre a b)

include hsp hh

theorem proof_act_step_det (hdet : I.Deterministic f) {g w : W} (hj : Join h g w) :
    ∃ o, I.Mt.step ⟨.inl f, a⟩ w = some {o} := by
  obtain ⟨O, hstep, hne, -⟩ := hsp a b h hh g w hj
  obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hO : O = {o} := Set.eq_singleton_iff_unique_mem.2
    ⟨ho, fun o' ho' => hdet a w O hstep o' ho' o ho⟩
  exact ⟨o, (proof_mt_step_act f a w).trans (hO ▸ hstep)⟩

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
  exact (proof_mt_step_act f a w).trans hstep

end Act

section Ghost

variable (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} {e : I.ty A} {h g w : W}

include hW1

theorem proof_exhale_step (hd : 𝓟.Determinate) (hp : h ∈ 𝓟.sat e) (hj : Join h g w) :
    I.Mt.step ⟨.inr (.exhale A), 𝓟⟩ w = some {Res.mk ∅ (e, g)} := by
  have h1 : I.Mt.step ⟨.inr (.exhale A), 𝓟⟩ w = I.M.step ⟨.inr (.exhale A), 𝓟⟩ w :=
    Machine.only_step_of (M := I.M) (a := ⟨.inr (.exhale A), 𝓟⟩) hd w
  rw [h1]
  show orFault (exhaleSet (A := I.ty A) 𝓟 w) = _
  rw [exhaleSet_eq hd (join_comm hj) hp hW1, orFault_singleton]
  rfl

theorem proof_observe_step (hd : 𝓟.Functional) (hp : h ∈ 𝓟.sat e) (hj : Join h g w) :
    I.Mt.step ⟨.inr (.observe A), 𝓟⟩ w = some {Res.mk ∅ (e, w)} := by
  have h1 : I.Mt.step ⟨.inr (.observe A), 𝓟⟩ w = I.M.step ⟨.inr (.observe A), 𝓟⟩ w :=
    Machine.only_step_of (M := I.M) (a := ⟨.inr (.observe A), 𝓟⟩) hd w
  rw [h1]
  show orFault (observeSet (A := I.ty A) 𝓟 w) = _
  rw [observeSet_eq hd (join_comm hj) hp hW1, orFault_singleton]
  rfl

omit hW1 in
theorem proof_new_step {l : 𝔸} (hl : l ∉ supp w) :
    I.Mt.step ⟨.inr .new, PUnit.unit⟩ w = some {Res.mk {l} (l, w)} := by
  have h1 : I.Mt.step ⟨.inr .new, PUnit.unit⟩ w = I.M.step ⟨.inr .new, PUnit.unit⟩ w :=
    Machine.only_step_of (M := I.M) (a := ⟨.inr .new, PUnit.unit⟩) trivial w
  rw [h1]
  show some (newSet w) = _
  rw [newSet_eq hl]
  rfl

end Ghost

end Ref

end SSA
