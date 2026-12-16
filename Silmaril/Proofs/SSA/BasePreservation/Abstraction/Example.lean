module

public import Silmaril.Proofs.SSA.BasePreservation.Abstraction.Constant

/-! Adapt the open read witness of BasePreservation.Grades to the
two ungraded caller typings. Neither one uses replacement. -/

public section

namespace SSA.BasePreservation.Abstraction.Proofs

open Nom Ref SSA.Std SepAlg Escape BaseStructure
open Weakening (code result forward load ptr)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

private abbrev V : sig.Ty := .base .val
private noncomputable abbrev anyExit (N : Type) [DecidableEq N] [Infinite N] :
    LTyR (model N) Γ (.arr V) := .arr V .top Fx.one

local notation "D" => Der (Weakening.specs N) (HeapTypicality.effects N)

private theorem load_any (a : Var Γ Addr) :
    D (.reg .part (anyExit N) (load a) (ptAny (.var a)) Fx.none) := by
  refine .conseq (.exReg (P := pt (.var (.s a)) (.var .z)) ?_) ?_
  rotate_left
  · rintro γ w ⟨v, hv⟩
    refine ⟨v, ?_⟩
    simpa only [pt, Set.mem_ofPred_eq, Model.val, Model.var] using hv
  refine .subEffectReg (.conseq (.op (Sg := Weakening.specs N) (𝓔 := HeapTypicality.effects N)
    (f := SEOp.read) (ε := Fx.detNb.both Fx.one)
    (F := .emp) (.var (.s a)) (.var .z) ?_) ?_) (Fx.le_none _)
  · refine .conseq (.op (Sg := Weakening.specs N) (𝓔 := HeapTypicality.effects N)
      (f := SEOp.free) (ε := Fx.one) (F := .emp) (.var (.s (.s a))) .unit ?_) ?_
    · exact .conseq (.app .stoup (.var (.s .z)) (Fx.one_le _)) (fun _ _ _ => trivial)
    · rintro γ w ⟨p, q, ⟨_, hp⟩, hq, hj⟩
      refine ⟨p, q, ⟨γ.1.2, ?_⟩, hq, hj⟩
      change p = Heap.single ((model N).val (.var (.s a)) γ.1) ((model N).val (.var .z) γ.1) at hp
      simpa only [Model.val, Model.var] using hp
  · exact fun _ w h => ⟨w, emp, h, rfl, join_emp w⟩

private theorem left : D (.reg .part (anyExit N) ((forward (code N)).wk (A := Addr)) .emp Fx.none) := by
  refine .sletReg (M := anyExit N) (.lam (𝓔 := HeapTypicality.effects N) (ε := Fx.one) (.app .stoup _ (Fx.one_le _))) ?_
  refine .subEffectReg (.new (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb.both Fx.none) ?_) (Fx.le_none _)
  refine .conseq (.op (Sg := Weakening.specs N) (𝓔 := HeapTypicality.effects N)
    (f := SEOp.alloc) (ε := Fx.none) (F := .emp) (ptr .z) .unit ?_) ?_
  · refine .conseq (load_any .z) ?_
    rintro γ w ⟨p, _, hp, rfl, hj⟩
    rw [join_func hj (join_emp p)]
    change ∃ v, p = Heap.single ((model N).val (.var .z) γ) v
    simp only [Model.val, Model.var]
    exact hp.elim (fun h => ⟨_, h⟩) (fun ⟨x, h⟩ => ⟨.name x, h⟩)
  · exact fun _ w h => ⟨w, emp, h.1, rfl, join_emp w⟩

private theorem right :
    D (.reg .part (anyExit N) ((RTm.specTm .emp (result N)).wk (A := Addr)) .emp Fx.none) := by
  refine .subEffectReg (.conseq (.exhale (ε := Fx.detNb.both (Fx.none.both Fx.one))
    (F := .emp) .unit ?_ ?_) ?_) (Fx.le_none _)
  · rintro γ w p f q g a b hj hk rfl rfl
    exact ⟨Subsingleton.elim a b, join_cancel hj hk⟩
  · refine .new (𝓔 := HeapTypicality.effects N) (ε := Fx.none.both Fx.one)
      (.inhale (𝓔 := HeapTypicality.effects N) (ε := Fx.one) ?_)
    exact .conseq (.app .stoup (.var .z) (Fx.one_le _)) (fun _ _ _ => trivial)
  · exact fun _ w h => ⟨w, emp, h, rfl, join_emp w⟩

theorem counterexample (N : Type) [DecidableEq N] [Infinite N] (φ : Fx) :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.eqLab (.arr (.base SBase.val) .top .one) (.lam (forward (code N)).wk)
        (.lam (RTm.specTm .emp (result N)).wk) (.arr Addr .emp φ)) ∧
      ¬ Der (Weakening.specs N) (HeapTypicality.effects N) (wk Addr (Weakening.equation N)) := by
  refine ⟨?_, Weakening.open_equation_underivable N⟩
  apply (constant_eq (S := Weakening.specs N) (fun _ _ _ _ h => h) (Weakening.closed_equation N)).mpr
  exact ⟨left, right⟩

end SSA.BasePreservation.Abstraction.Proofs
