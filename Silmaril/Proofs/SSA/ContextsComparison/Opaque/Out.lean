module

public import Silmaril.Proofs.SSA.ContextsComparison.Opaque.Scheduler
public import Silmaril.Proofs.SSA.ContextsComparison.Opaque.Query

/-! # Non-representability from closed scheduler outcomes alone -/

public section

noncomputable section

namespace SSA.ContextsComparison.Opaque.Proofs

open Nom Ref SepAlg
open scoped ProdAlg

variable {X : Type} [Nominal ℤ X] {c : threads.Tr X} {Φ : Fills → threads.Tr X}
  {Q : Finset ℤ → Set (X × Piece)} {D : Finset ℤ}

private theorem no_fault (hs : I.Mt.SafeD threads.sem Q (fun _ => ∅) D c (piece red)) :
    ¬ I.Mt.withSched.Faults (run (start c)) both :=
  Pool.safeD_not_faults (Model.mt_equivariant equivariant) w1
    (hs.conseq (fun _ => Set.subset_univ _) (fun _ => Set.Subset.rfl))
    (by rw [names]; exact Finset.empty_subset _) joined

private theorem exit_iff (hs : I.Mt.SafeD threads.sem Q (fun _ => ∅) D c (piece red)) :
    HasExit c ↔ ∃ n t x, Trace n (D, both) c t x := by
  have e := Pool.out_eq_some (no_fault hs)
  constructor
  · rintro ⟨O, o, he, ho⟩
    rw [Option.some.inj (he.symm.trans e)] at ho
    rcases ho with ⟨r, h, _⟩ | ⟨_, bad⟩
    · exact to_trace hs joined h
    · cases bad
  · rintro ⟨n, t, x, h⟩
    obtain ⟨B, hB⟩ := of_trace h hs joined
    exact ⟨_, _, e, .inl ⟨_, (Machine.exitsTo_run_iff (Model.mt_equivariant equivariant)).mpr
      ⟨B, x, _, hB, rfl⟩, rfl⟩⟩

theorem one_argument (hc : Safe Φ Q (fun _ => ∅) D (piece red)) (h : HasExit (Φ good)) :
    ∃ γ, ∀ r, Has r → good .unit (γ, on) = r .unit (γ, on) → HasExit (Φ r) := by
  have paths (r : Fills) (hr : Has r) := exit_iff (hc.safe hr (Finset.empty_subset _))
  obtain ⟨n, t, x, k⟩ := (paths good has_good).mp h
  rcases one_query hc joined k with h | ⟨⟨γ, h⟩, _⟩
  · exact ⟨((), .inl ()), fun r hr _ => (paths r hr).mpr ⟨n, t, x, h r hr⟩⟩
  · exact ⟨γ, fun r hr e => (paths r hr).mpr ⟨n, t, x, h r hr e⟩⟩

theorem exit_imp (hc : Safe Φ Q (fun _ => ∅) D (piece red)) (h : HasExit (Φ good)) :
    HasExit (Φ (regFill (region true false))) ∨ HasExit (Φ (regFill (region false true))) := by
  obtain ⟨⟨u, v⟩, f⟩ := one_argument hc h
  cases u
  cases v with
  | inl a =>
    exact .inl (f _ (valid true false).has
      ((den true true (.inl a)).trans (den true false (.inl a)).symm))
  | inr a =>
    exact .inr (f _ (valid false true).has
      ((den true true (.inr a)).trans (den false true (.inr a)).symm))

private theorem bot_out : closed (⊥ : threads.Tr Unit) = some {none} := by
  have hs : I.Mt.SafeD threads.sem (fun _ => Set.univ) (fun _ => ∅) ∅
      (⊥ : threads.Tr Unit) (piece red) := Machine.safeD_bot _ _ _ _
  have hd : I.Mt.withSched.Diverges (run (start (⊥ : threads.Tr Unit))) both := by
    apply Machine.diverges_of_poolDiverges (Model.mt_equivariant equivariant)
    refine ⟨fun σ _ => σ.tree Thr.main = some ⊥, ?_, fun _ _ e => .inl ⟨_, e⟩⟩
    rw [start, Tree.forget_bot]
    exact St.tree_init_main ⟨∅, fun π _ => Tree.smul_bot π⟩
  unfold closed
  rw [Pool.out_eq_some (no_fault hs)]
  congr 1
  ext o
  constructor
  · rintro (⟨r, hr, _⟩ | ⟨_, rfl⟩)
    · obtain ⟨_, _, _, k⟩ := to_trace hs joined hr
      exact (k.ne_bot rfl).elim
    · rfl
  · rintro rfl
    exact .inr ⟨hd, rfl⟩

theorem out_loop (a b : Bool) :
    closed ((loop.plug (region a b)).den ()) =
      if a && b then some {some (Res.mk ∅ ((), both))} else some {none} := by
  rw [den_loop]
  split
  · have h : Supports (↑(∅ : Finset ℤ) : Set ℤ) (Tree.ret () : threads.Tr Unit) :=
      fun π _ => Tree.smul_ret π ()
    unfold closed
    rw [run_done (done_ret h), Machine.out_ret]
  · exact bot_out

end SSA.ContextsComparison.Opaque.Proofs
