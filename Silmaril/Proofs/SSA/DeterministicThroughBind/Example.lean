module

public import Silmaril.SSA.DeterministicThroughBind.Defs
public import Silmaril.SSA.DeterministicThrough.Base.Thms
import Silmaril.Proofs.SSA.DeterministicThroughBind.Release
import Silmaril.Proofs.SSA.DeterministicThroughBind.Safety
import Silmaril.Proofs.SSA.DeterministicThroughBind.Waiting
import Silmaril.Proofs.SSA.DeterministicThroughBind.Completion
import Silmaril.Proofs.SSA.DeterministicThroughBind.Separation
import Silmaril.Proofs.SSA.DeterministicThroughBind.Unfold

/-! The two original composition rules for Neel Krishnaswami's through
predicate fail in his standard heap. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.DeterministicThroughBind.Lock.Proofs

open Nom SepAlg Pool Refinement.OpenLock
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {ℓ t : A} {x : X} {D : Finset A} {p : Resource A}

local notation "mach" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "R" => Standard.emptyInv A

theorem first_through : DetThru mach sem D (first ℓ x) (whole ℓ) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ path empty => (first_live path empty).elim

theorem unlock_through (hl : ℓ ∈ D) (hx : Supports (↑D : Set A) (Tree.ret x : Code A X)) :
    DetThru mach sem D (unlock ℓ x) p := by
  apply DeterministicThroughBind.Proofs.release Heap.w1 hl hx
  intro K sub _ _ v _
  exact DetThru.ret Heap.w1 Std.mt_equivariantD16 (Std.thrD16 A).sem_smul Std.mt_noInventD16
    ((Tree.supports_of_ret hx).mono sub)

theorem not_together : ¬ DetThru mach sem D (together ℓ x) (whole ℓ) := by
  intro through
  let E := Pool.Env.still X (emp : Resource A)
  obtain ⟨t, _⟩ := Infinite.exists_notMem_finset (insert ℓ D)
  let K := insert t (insert ℓ D)
  have sub : D ⊆ K := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  have st := start (X := X) (D := K) (ℓ := ℓ) (t := t) (by simp [K]) (by simp [K])
  have fit : Fits sem (Cfg.one (heldTbl ℓ R) t (together ℓ x) (whole ℓ) none) (E.part PUnit.unit) :=
    ⟨_, fits ℓ t _⟩
  obtain ⟨⟨_, _, path, empty⟩, div⟩ := together_runs (E := E) (D := K) fit
  have order := through E K _ _ _ _ sub st fit _ _ path empty
  exact DeterministicThroughBind.Proofs.no_div (fun _ _ _ _ _ h => h) empty order div

private theorem ret_unit : Supports (↑D : Set A) (Tree.ret () : Code A Unit) :=
  fun π _ => Tree.smul_ret π ()

theorem seq_counterexample (hl : ℓ ∈ D) :
    let u := first ℓ ()
    let k := next ℓ
    let p := whole ℓ
    supp p ⊆ D ∧ FunSupports (↑D : Set A) k ∧
    ValidRuns mach sem (mid ℓ) (fun _ => ∅) D u p ∧ DetThru mach sem D u p ∧
    (∀ K, D ⊆ K → ∀ z r, (z, r) ∈ mid ℓ K →
      ValidRuns mach sem (fun _ => Set.univ) (fun _ => ∅) K (k z) r ∧
      DetThru mach sem K (k z) r) ∧
    ValidRuns mach sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind u k) p ∧
    ¬ DetThru mach sem D (Tree.bind u k) p := by
  have valid := first_safe (Q := mid ℓ) hl ret_unit (fun _ _ _ h => h)
  have cont : FunSupports (↑D : Set A) (next ℓ) :=
    fun π hπ _ => (supports_releaseN hl ret_unit) π hπ
  refine ⟨whole_support hl, cont, valid.validRuns (fun _ _ _ => subset_rfl) monotone_const,
    first_through, ?_, ?_⟩
  · intro K sub z r h
    exact ⟨(unlock_safe (sub hl) ret_unit h (fun _ => Set.mem_univ _)).validRuns
      monotone_const monotone_const, unlock_through (sub hl) ret_unit⟩
  · rw [first_bind]
    exact ⟨(together_safe hl ret_unit).validRuns monotone_const monotone_const, not_together⟩

theorem invariant_mono (ℓ : A) : Monotone (invariant ℓ) :=
  fun _ _ sub _ h => ⟨sub h.1, h.2⟩

private theorem body_safe {b : Bool} (h : (b, p) ∈ invariant ℓ D) :
    (mach).SafeDRev sem (fun K => sumPost Set.univ (invariant ℓ K)) (fun _ => ∅)
      D (body ℓ b) p ∧ DetThru mach sem D (body ℓ b) p := by
  cases b
  · obtain ⟨hl, rfl⟩ := h
    have hx : Supports (↑D : Set A) (Tree.ret (.inr true) : Code A (Unit ⊕ Bool)) :=
      fun π _ => Tree.smul_ret π _
    exact ⟨first_safe hl hx (fun _ sub _ h => ⟨sub hl, h⟩), first_through⟩
  · have hx : Supports (↑D : Set A) (Tree.ret (.inl ()) : Code A (Unit ⊕ Bool)) :=
      fun π _ => Tree.smul_ret π _
    exact ⟨unlock_safe h.1 hx h.2 (fun v => Set.mem_univ ((), v)), unlock_through h.1 hx⟩

theorem loop_counterexample (hl : ℓ ∈ D) :
    let b := body ℓ
    let J := invariant ℓ
    let p := whole ℓ
    supp p ⊆ D ∧ Supports (↑D : Set A) (Tree.ret false : Code A Bool) ∧
    FunSupports (↑D : Set A) b ∧ Monotone J ∧ (false, p) ∈ J D ∧
    (∀ K a r, (a, r) ∈ J K →
      ValidRuns mach sem (fun K' => sumPost Set.univ (J K')) (fun _ => ∅) K (b a) r ∧
      DetThru mach sem K (b a) r) ∧
    ValidRuns mach sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger b false) p ∧
    ¬ DetThru mach sem D (Tree.dagger b false) p := by
  have zero : (false, whole ℓ) ∈ invariant ℓ D := ⟨hl, rfl⟩
  have one : (true, share ℓ true) ∈ invariant ℓ D := ⟨hl, _, join_comm (join_emp _)⟩
  refine ⟨whole_support hl, fun π _ => Tree.smul_ret π _, ?_, invariant_mono ℓ, zero, ?_, ?_⟩
  · intro π hπ b
    cases b
    · exact (body_safe zero).1.supports π hπ
    · exact (body_safe one).1.supports π hπ
  · intro K a r h
    obtain ⟨safe, through⟩ := body_safe h
    refine ⟨safe.validRuns ?_ monotone_const, through⟩
    intro K₁ K₂ sub v hv
    rcases v with ⟨_ | _, _⟩
    · exact hv
    · exact invariant_mono ℓ sub hv
  · rw [dagger_eq]
    exact ⟨(together_safe hl ret_unit).validRuns monotone_const monotone_const, not_together⟩

end SSA.DeterministicThroughBind.Lock.Proofs
