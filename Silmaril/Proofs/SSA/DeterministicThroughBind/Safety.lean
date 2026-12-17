module

public import Silmaril.SSA.DeterministicThroughBind.Defs

/-! Validity at every fitting start of the lock example in Neel Krishnaswami’s heap.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.DeterministicThroughBind.Lock.Proofs

open Nom SepAlg Pool Refinement.OpenLock
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {ℓ t : A} {x : X} {D : Finset A} {p : Resource A}

local notation "mach" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "R" => Standard.emptyInv A

theorem halves (ℓ : A) : Join (share ℓ false) (share ℓ true) (whole ℓ) := by
  refine part_join_iff.mpr ⟨join_emp _, join_emp _, FMap.join_iff.mpr ?_, join_emp _⟩
  intro a
  by_cases eq : a = ℓ
  · subst a
    simp only [share, whole, cell, FMap.val_single_self, OJoin.some_iff, LCell.cjoin_iff]
    norm_num [half, LCell.full]
  · simp [share, whole, cell, eq, OJoin]

private theorem finish_safe :
    (mach).SafeDRev sem (fun _ => ∅) (fun _ => sem (ticket ℓ)) D (finish A X) (share ℓ false) := by
  apply Machine.Sched.safeD_choice (Std.modelD16 A).flipS (fun _ _ _ => subset_rfl)
    (fun _ _ _ => subset_rfl) _ (Machine.safeD_botRev ..)
  refine Machine.safeD_stopRev ?_ rfl
  exact supports_node_fun (fun _ _ => rfl) (fun π _ _ => Tree.smul_bot π) (Finset.Subset.refl D)

private theorem worker_safe (hl : ℓ ∈ D) :
    (mach).SafeDRev sem (fun _ => ∅) (fun _ => sem (ticket ℓ)) D (worker ℓ : Code A X) (share ℓ false) := by
  have tail := (finish_safe (X := X) (ℓ := ℓ) (D := D)).supports
  have rel := supports_releaseN (s := (↑D : Set A)) hl tail
  refine Machine.safeD_acquireRev (cl := half false R) (supports_acquireN hl rel) rfl
    (join_comm (join_emp _)) ?_
  intro v hv u w ju jw
  obtain rfl : v = emp := hv
  obtain rfl : u = share ℓ true := join_func ju (join_comm (join_emp _))
  obtain rfl : w = share ℓ true := join_func jw (join_emp _)
  rw [supp_emp, Finset.union_empty]
  refine Machine.safeD_releaseRev (cl := half true R) rel rfl (Std.precise _)
    (join_comm (join_emp _)) (pR := emp) rfl (join_emp emp) ?_
  intro v j
  obtain rfl : v = share ℓ false := join_func j (join_comm (join_emp _))
  exact finish_safe

variable {Q : Set (X × Resource A)}

theorem unlock_safe (hl : ℓ ∈ D) (hx : Supports (↑D : Set A) (Tree.ret x : Code A X))
    (h : owns ℓ p) (post : ∀ q, (x, q) ∈ Q) :
    (mach).SafeDRev sem (fun _ => Q) (fun _ => ∅) D (unlock ℓ x) p := by
  obtain ⟨q, hq⟩ := h
  exact Machine.safeD_releaseRev (cl := half true R) (supports_releaseN hl hx) rfl (Std.precise _)
    hq (pR := emp) rfl (join_comm (join_emp _)) fun v _ => Machine.safeD_retRev hx (post v)

private theorem spawn_safe {c : Code A X} (hl : ℓ ∈ D) (hc : Supports (↑D : Set A) c)
    (par : ∀ K, D ⊆ K → ∀ v, owns ℓ v → (mach).SafeDRev sem (fun _ => Q) (fun _ => ∅) K c v) :
    (mach).SafeDRev sem (fun _ => Q) (fun _ => ∅) D (spawn ℓ c) (whole ℓ) := by
  have hs : Supports (↑D : Set A) (spawn ℓ c) := by
    refine supports_node_fun ?_ ?_ (Finset.Subset.refl D)
    · intro π hπ
      change (⟨.inr .fork, (ticket (π ℓ), ticket (π ℓ))⟩ :
        (thrSigF A (Std.Fml A) (Std.modelD16 A).sig).Act) = _
      rw [hπ ℓ hl]
    · intro π hπ b
      cases b with
      | inl _ => exact hc π hπ
      | inr _ => exact (worker_safe hl).supports π hπ
  refine Machine.safeD_forkRev hs (Std.precise _) rfl (halves ℓ) ?_
  intro a _
  exact ⟨worker_safe (Finset.mem_insert_of_mem hl),
    fun v j => par _ (Finset.subset_insert ..) v ⟨_, join_comm j⟩⟩

theorem first_safe (hl : ℓ ∈ D) (hx : Supports (↑D : Set A) (Tree.ret x : Code A X))
    (post : ∀ q, owns ℓ q → (x, q) ∈ Q) :
    (mach).SafeDRev sem (fun _ => Q) (fun _ => ∅) D (first ℓ x) (whole ℓ) :=
  spawn_safe hl hx fun _ sub v h => Machine.safeD_retRev (hx.mono sub) (post v h)

theorem together_safe (hl : ℓ ∈ D) (hx : Supports (↑D : Set A) (Tree.ret x : Code A X)) :
    (mach).SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (together ℓ x) (whole ℓ) :=
  spawn_safe hl (supports_releaseN hl hx) fun _ sub _ h =>
    unlock_safe (sub hl) (hx.mono sub) h (fun _ => Set.mem_univ _)

end SSA.DeterministicThroughBind.Lock.Proofs
