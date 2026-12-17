module

public import Silmaril.SSA.DeterministicThroughBind.Defs
public import Silmaril.SSA.DeterministicThrough.Defs
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms
import Silmaril.Proofs.SSA.DeterministicThroughBind.Example
import Silmaril.Proofs.SSA.DeterministicThroughBind.Waiting
import Silmaril.Proofs.SSA.DeterministicThroughBind.Separation
import Silmaril.Proofs.SSA.DeterministicThroughBind.Completion
import Silmaril.Proofs.SSA.DeterministicThroughBind.Unfold
import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolSeq.Thms
import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidInv.Thms

/-! The continuation as an observer can help the waiting child finish.
This distinguishes the original hypothesis from Neel Krishnaswami's H7
correction. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.DeterministicThroughBind.Lock.Proofs

open Nom SepAlg Pool Refinement.OpenLock
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {ℓ t : A} {x : X} {D : Finset A} {p : Resource A}

local notation "mach" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "R" => Standard.emptyInv A

theorem first_assisted (hl : ℓ ∈ D) (ht : t ∈ D) :
    let E := (Pool.Env.still Unit (emp : Resource A)).resume mach sem (next ℓ) (fun _ => False)
    let T := heldTbl ℓ R
    let σ := Cfg.one T t (first ℓ ()) (whole ℓ) none
    ∃ q, Start E D T t (whole ℓ) none q ∧ Fits sem σ (E.part q) ∧
      ∃ τ q', Ends mach sem E D σ q τ q' := by
  let E := Pool.Env.still Unit (emp : Resource A)
  let T := heldTbl (W := Heap A) ℓ R
  let c := Tree.bind (first ℓ ()) (next ℓ)
  let σ := Cfg.one T t c (whole ℓ) none
  have eq : c = together ℓ () := first_bind ℓ () (next ℓ)
  have fit : Fits sem σ (E.part PUnit.unit) := ⟨_, fits ℓ t c⟩
  have st := start (X := Unit) hl ht
  obtain ⟨_, κ, _, _, _, valid, _⟩ := seq_counterexample hl
  have sound := (valid.valid Heap.w1 (Finset.Subset.refl D) st (fun _ => rfl) fit).sound
  obtain ⟨g, prod, fit', split, _⟩ := seq_start_via_sound (E := E) (c := first ℓ ())
    (d := next ℓ) ht fit
  let aux := ((σ.dropThr t).dropTok t).withTbl Tbl.nil
  have hs : Supports (↑D : Set A) aux :=
    Cfg.supports_withTbl (Cfg.supports_dropTok (Cfg.supports_dropThr (st.known valid.sup).pool ht) ht)
      Tbl.supports_nil
  have hg := Cfg.supports_prod hs (supports_iff_supp.mpr (st.env.supp_part (Finset.Subset.refl D) st.state)) prod
  refine ⟨(aux, g, PUnit.unit), ?_, fit', ?_⟩
  · exact ⟨st.env.resume Heap.w1 (Ref.ModelD16.mt_persAct Std.localActD16 Heap.w1)
      Std.mt_equivariantD16 Std.mt_noInventD16 (Std.thrD16 A).sem_smul κ (Finset.Subset.refl D)
      (fun _ _ _ h => h), ht, st.tbl, st.part, st.tok, supports_pair hs (supports_pair hg st.state)⟩
  · obtain ⟨⟨_, _, path, empty⟩, _⟩ := together_runs (E := E) (q := PUnit.unit) (D := D)
      (show Fits sem (Cfg.one T t (together ℓ ()) (whole ℓ) none) emp from ⟨_, fits ℓ t _⟩)
    rw [← eq] at path
    obtain ⟨⟨K, τ, q'⟩, run, rel⟩ := (resume_split_sound Heap.w1).reach (split _ sound) path.reach
    exact ⟨τ, q', (rel.end_inv empty).1, K, reach_resume_iff.mpr run⟩

theorem first_not_done (hl : ℓ ∈ D) : ¬ DetThruDone mach sem D (first ℓ ()) (whole ℓ) := by
  intro h
  obtain ⟨t, _⟩ := Infinite.exists_notMem_finset D
  obtain ⟨q, st, fit, end'⟩ := first_assisted (Finset.mem_insert_of_mem hl) (Finset.mem_insert_self t D)
  obtain ⟨_, _, _, run⟩ := (h _ _ q _ _ _ (Finset.subset_insert ..) st fit).1 end'
  exact first_live run rfl

end SSA.DeterministicThroughBind.Lock.Proofs
