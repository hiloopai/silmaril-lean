module

public import Silmaril.SSA.ConcurrentAudit.Fork.Defs

/-! New derivation and effect inversion for Neel Krishnaswami's T4
fork–join example. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.ConcurrentAudit.Fork.Proofs

open Nom SepAlg Ref SSA.Std
open DeterministicRule (unitExit)
open scoped ProdAlg

variable (A : Type) [DecidableEq A] [Infinite A]

private theorem returns {Γ : Ctx sig} (P : CAssn (thr A) Γ) :
    CDer (specs A) (eff A) (ax A)
      (.reg .part (unitExit (thr A) Γ) (CTm.retUnit (thr A) Γ) P Fx.one) :=
  .conseq .part (.app .part (.stoup .part) .unit (Fx.le_refl _)) (fun _ _ _ => trivial)

theorem serial_one :
    CDer (specs A) (eff A) (ax A) (.reg .part (unitExit (thr A) []) (serial A) (pre A) Fx.one) := by
  exact .sletReg .part (.lam .part (returns A _)) (returns A _)

theorem outer :
    CDer (specs A) (eff A) (ax A) (.eqReg true (unitExit (thr A) []) (parallel A) (serial A)
      (pre A)) := by
  have child : CDer (specs A) (eff A) (ax A)
      (.reg .part (.arr .unit ((obsAny (thr A) [.unit]).star (empty A).wk.assn) Fx.one)
        (ret A) ((Ref.obsA (thr A) [] (empty A).lv ∅).star (empty A).assn) Fx.one) := by
    refine .conseq .part (.app .part (.stoup .part) .unit (Fx.le_refl _)) ?_
    rintro γ _ ⟨o, p, ⟨ho, hr⟩, hp, j⟩
    exact ⟨o, p, ⟨ho, by rw [hr]; nofun⟩, hp, j⟩
  have par : CDer (specs A) (eff A) (ax A)
      (.reg .part (unitExit (thr A) []) (parallel A) (pre A)
        ((eff A).seq (eff A).fork ((eff A).par Fx.one (Fx.both Fx.none Fx.one)))) :=
    .fork (fun _ => thr_precise _) child (.join (returns A _))
  exact .law' (.forkJoin _ _ _ _) par (serial_one A)

theorem no_effect (π : Pred) (D : Finset A) :
    ¬ EffAt (effSem A) π (unitExit (thr A) []) PUnit.unit D ((parallel A).den PUnit.unit) emp := by
  unfold parallel
  rw [CTm.den_fork]
  intro h
  have h' := Machine.PiSafe.unfold h
  have n := h'.node D (Tree.fs A _) emp (by erw [Tree.cut_thr]; exact Machine.SegEnd.ret _ _ _)
  obtain ⟨-, pc, pp, hc, j, k⟩ := n.2.fork _ _ _ (Tree.fs_val h'.sup)
  obtain rfl : pc = emp := hc
  obtain rfl : pp = emp := join_func (join_comm (join_emp pp)) j
  obtain ⟨a, ha⟩ := Finset.exists_notMem D
  have parent := (k a ha).2 _ (join_comm (join_emp _))
  erw [Sum.elim_inl, CTm.den_join] at parent
  have p := Machine.PiSafe.unfold parent
  have nd := p.node (insert a D) (Tree.fs A _) _ (by erw [Tree.cut_thr]; exact Machine.SegEnd.ret _ _ _)
  exact nd.1 _ _ (Tree.fs_val p.sup)

theorem no_inner :
    ¬ CDer (specs A) (eff A) (ax A) (.eqReg false (unitExit (thr A) []) (parallel A) (serial A)
      (pre A)) := by
  intro h
  have eq := (DeterministicRule.Der.ofCDer h).std_inner rfl
  let γ : (model A).env [] := PUnit.unit
  let q : LPart A (Heap A) (thr A).Fml := emp
  have mem : q ∈ (pre A).sat γ := ⟨emp, emp, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, join_emp _⟩
  let D : Finset A := supp γ ∪ supp q.1
  have hg : supp γ ⊆ D := Finset.subset_union_left
  have hq : supp q.1 ⊆ D := Finset.subset_union_right
  have nb := (OuterSoundness.standard (serial_one A)).2 .nb trivial γ q mem D hg hq
  exact no_effect A .nb D (EffAt.of_eq_at Heap.w1 keepsEffAt_teqEq_nb
    (supports_mono hg ((parallel A).supports_den γ)) (supports_mono hg ((serial A).supports_den γ))
    hq (eq γ q mem D hg hq) nb)

end SSA.ConcurrentAudit.Fork.Proofs
