module

public import Silmaril.SSA.ClosedPoolSafety.Examples.Defs

/-!
# A partial-mode example using effect transfer

The primitive inhale has no nonblocking effect. Neel Krishnaswami's
new-inhale equation lets this particular inhale inherit the effect of new.
-/

public section

namespace SSA.ClosedPoolSafety.Proofs

open Nom SepAlg Ref SSA.Std Machine
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem inhaleName_der :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .part (.arr (.base SBase.loc) .top Fx.one) inhaleName .top (Fx.detNb.both Fx.one)) := by
  let r : CTm (thr 𝔸) [.base SBase.loc] (.arr (.base SBase.loc)) .reg := .app .stoup (.var .z)
  let L : LTyR (thr 𝔸).parts [] (.arr (.base SBase.loc)) :=
    .arr (Ty.base SBase.loc : sig.Ty) (Assn.top : CAssn (thr 𝔸) [.base SBase.loc]) Fx.one
  have hr (P : CAssn (thr 𝔸) [.base SBase.loc]) :
      CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L.wk r P Fx.one) := by
    exact CDer.conseq .part (CDer.app .part (CDer.stoup .part) (.var .z) (Fx.le_refl _))
      (fun _ _ _ => trivial)
  have hnew : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L (.new r) .top (Fx.detNb.both Fx.one)) :=
    CDer.new (𝓔 := eff 𝔸) .part (L := L) (P := .top) (r := r) (ε := Fx.one) (hr _)
  have hinh : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L inhaleName .top (Fx.none.both Fx.one)) :=
    CDer.inhale (𝓔 := eff 𝔸) (L := L) (F := .top) (P := Assn.emp) (r := r) (ε := Fx.one) (hr _)
  refine CDer.eqEffectReg .part hinh (CDer.symmReg ?_) hnew
  exact CDer.law (Ty := fun _ => False) (.newInhale r (fun a => ⟨a, rfl⟩))
    (fun _ h => h.elim) hnew hinh

theorem inhaleName_runs (w : Heap 𝔸) :
    ¬ (model 𝔸).M.PoolDeadlocks (closedPool (inhaleName (𝔸 := 𝔸))) w := by
  have ha : Acts availableAction ((inhaleName (𝔸 := 𝔸)).den PUnit.unit) := by
    unfold inhaleName
    rw [CTm.den]
    refine Acts.bind ?_ (fun _ => Acts.ret _ _)
    let a : (model 𝔸).sig.Act :=
      ⟨.inr (.inhale (.base SBase.loc)), (Assn.emp (I := model 𝔸) (Γ := [.base SBase.loc])).fam PUnit.unit⟩
    change Acts availableAction (Tree.thrF (Tree.node a Tree.ret))
    rw [Tree.thrF_node]
    refine Acts.node_intro ?_ (fun b => ?_)
    swap
    · exact (Tree.thrF_ret (S := (model 𝔸).sig) (Fml := (thr 𝔸).Fml) (show 𝔸 from b)).symm ▸
        Acts.ret _ _
    intro h
    obtain ⟨x, _⟩ := Infinite.exists_notMem_finset (∅ : Finset 𝔸)
    exact ⟨x, emp, h, rfl, join_emp h⟩
  exact (standard_nonblocking inhaleName_der ⟨trivial, trivial⟩ ha trivial (join_emp w)).2

end SSA.ClosedPoolSafety.Proofs
