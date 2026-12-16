module

public import Silmaril.SSA.Krishnaswami.Model.RAModel.Thms

/-! New tree-level results for Neel Krishnaswami's *ssa-v2*, parallel §9.3.
The fresh-result argument adapts his `Std.alloc_outcome_eq`. See
`NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Proofs
open Nom SepAlg Machine RA
open scoped Pointwise

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 𝕍]

theorem read_effects {τ x : 𝔸} (hne : τ ≠ x) (v : 𝕍) :
    let a : (raSig 𝔸 𝕍).Act := ⟨RKind.read, (τ, x)⟩
    let M := raMachine 𝔸 𝕍
    ∃ w, M.step a w ≠ none ∧ ¬ M.Det (Tree.op a) {w} ∧ ¬ M.Ro (Tree.op a) {w} := by
  intro a M
  obtain ⟨w, O, o, o', eq, ho, ho', ne⟩ := RA.read_not_det hne v
  have one : ¬ M.OneOut (Tree.op a) w := by
    have ex : M.ExitsTo (Tree.op a) w o := exitsTo_op_iff.mpr ⟨_, eq, ho⟩
    have ex' : M.ExitsTo (Tree.op a) w o' := exitsTo_op_iff.mpr ⟨_, eq, ho'⟩
    rintro ⟨_, ⟨_, no⟩ | ⟨_, _, _, uniq⟩⟩
    · exact no _ ex
    · exact ne ((uniq _ ex).trans (uniq _ ex').symm)
  exact ⟨w, fun bad => Option.some_ne_none _ (eq.symm.trans bad),
    fun d => one (d _ rfl _ _ (join_emp w)), fun r => one (r _ rfl _ _ (join_emp w)).oneOut⟩

private theorem fork_unique {w : Store 𝔸 𝕍} {τ : 𝔸} {V : View 𝔸} (e : w.val τ = some (.view V))
    {l l' : 𝔸} (hl : l ∉ supp (𝔸 := 𝔸) w) (hl' : l' ∉ supp (𝔸 := 𝔸) w) :
    Res.mk {l} (l, w.put l (some (.view V))) = Res.mk {l'} (l', w.put l' (some (.view V))) := by
  let π := FinPerm.swap l l'
  have fix : ∀ a ∈ supp w, π a = a := fun _ ha =>
    FinPerm.swap_apply_of_ne_of_ne (fun eq => hl (eq ▸ ha)) (fun eq => hl' (eq ▸ ha))
  have hc := Store.smul_val_fix fix e
  let o := Res.mk {l} (l, w.put l (some (.view V)))
  have eq := newStep_some (s := ∅) (f := forkF) e rfl
  have hsub : supp o ⊆ ∅ ∪ supp w :=
    newStep_supp (fun _ _ _ h hc _ => forkF_fix h hc) subset_rfl eq ⟨l, hl, by simp, rfl⟩
  rw [Finset.empty_union] at hsub
  have ho : π • o = o := smul_eq_of_fixes_supp fun a ha => fix a (hsub ha)
  change o = _
  rw [← ho]
  unfold o
  rw [Res.smul_mk, Finset.map_singleton]
  change Res.mk {π l} (π l, π • w.put l (some (.view V))) = _
  rw [Store.smul_put, smul_eq_of_fixes_supp fix, show π l = l' from FinPerm.swap_apply_left _ _]
  exact congrArg (fun c => Res.mk {l'} (l', w.put l' (some c))) hc

theorem fork_det (τ : 𝔸) :
    let a : (raSig 𝔸 𝕍).Act := ⟨RKind.fork, τ⟩
    (raMachine 𝔸 𝕍).Det (Tree.op a) {h | ∃ V, h.val τ = some (.view V)} := by
  rintro a h ⟨V, hv⟩ g w j
  have ev := Store.join_val j hv
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) w)
  apply oneOut_op (o := Res.mk {l} (l, w.put l (some (.view V))))
  refine (step_fork _ _).trans ((newStep_some (f := forkF) ev rfl).trans ?_)
  congr 1
  ext o
  constructor
  · rintro ⟨_, fresh, _, rfl⟩
    exact fork_unique ev fresh hl
  · rintro rfl
    exact ⟨l, hl, by simp, rfl⟩

theorem join_det {τ τ' : 𝔸} (hn : τ ≠ τ') :
    let a : (raSig 𝔸 𝕍).Act := ⟨RKind.join, (τ, τ')⟩
    (raMachine 𝔸 𝕍).Det (Tree.op a) {h | ∃ V U, h.val τ = some (.view V) ∧ h.val τ' = some (.view U)} := by
  rintro a h ⟨V, U, hv, hu⟩ g w j
  have ev := Store.join_val j hv
  have eu := Store.join_val j hu
  let t := (w.put τ' none).put τ (some (.view (V ⊔ U)))
  have ok : Out τ τ' joinF w () t := ⟨hn, _, _, _, _, ev, eu, ⟨_, _, rfl, rfl, rfl, rfl⟩, rfl⟩
  apply oneOut_op (o := Res.mk ∅ ((), t))
  refine (step_join _ _ _).trans ?_
  rw [relStep, ite_eq_left (show ∃ b z, Out τ τ' joinF w b z from ⟨_, _, ok⟩)]
  congr 1
  ext o
  constructor
  · rintro ⟨_, _, ⟨_, _, _, _, _, e1, e2, ⟨_, _, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩
    obtain rfl := Cell.view.inj (Option.some.inj (ev.symm.trans e1))
    obtain rfl := Cell.view.inj (Option.some.inj (eu.symm.trans e2))
    rfl
  · rintro rfl
    exact ⟨_, _, ok, rfl⟩

end SSA.SeparationComparison.Proofs
