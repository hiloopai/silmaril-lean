module

public import Silmaril.SSA.RunEffectStarts.Lock.Defs

/-! A single free lock in **Neel Krishnaswami**'s SC pool model.
Silmaril's fitting-start criterion for *ssa-v2* §7.10 (L1) at
`9ec707a6a204412aa593cb94d6ebdd81dbcd44e3`. -/

public section

namespace SSA.RunEffects.Starts.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

universe u
variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A X] {sem : F → Set (Part A W F)}
  {D : Finset A} {ℓ : A} {R : F} {w v y : W}

/-- Construct a fitting start with an empty observer and one free table
entry. Other witnesses of the invariant may have tokens. -/
theorem hasStart_withLock (prec : Precise sem R) (mem : (v, emp) ∈ sem R) (join : Join w v y) :
    HasStart S X sem D (withLock w ℓ R) := by
  let p := withLock w ℓ R
  let r : Part A W F := (v, emp)
  let T : Tbl A W F := ⟨FMap.single ℓ (R, .free r), FMap.empty⟩
  let K := insert ℓ (D ∪ supp p ∪ supp r ∪ supp R)
  have cover : D ⊆ K ∧ supp p ⊆ K ∧ supp r ⊆ K ∧ supp R ⊆ K := by
    have sub : D ∪ supp p ∪ supp r ∪ supp R ⊆ K := Finset.subset_insert ℓ _
    simpa only [Finset.union_subset_iff, and_assoc] using sub
  have idK : ℓ ∈ K := Finset.mem_insert_self ..
  have known : Supports (↑K : Set A) T :=
    Tbl.supports_iff.mpr ⟨FMap.supports_single idK
      (supports_pair (supports_iff_supp.mpr cover.2.2.2) (LockE.supports_free cover.2.2.1)), FMap.supports_empty⟩
  let σ := Cfg.one T ℓ (⊥ : Tree (thrSigF A F S).R X) p none
  have st : Start (Env.quiet A W F X) K T ℓ p none (emp : Part A W F) :=
    ⟨Env.quiet_named K, idK, known, cover.2.1, fun _ h => (nomatch h),
      fun π _ => (show π • (emp : Part A W F) = emp from NomSepAlg.smul_emp π)⟩
  refine HasStart.of_start cover.1 st (show Fits sem σ emp from ?_)
  have th : σ.pool.val ℓ = some (⊥, p) := FMap.val_single_self ..
  have lk : σ.lk.val ℓ = some (R, .free r) := FMap.val_single_self ..
  have slots : σ.slots = insert Slot.rest (insert Slot.env (insert (Slot.lock ℓ) {Slot.thr ℓ})) := by
    ext i
    simp [σ, Cfg.slots, Cfg.one, T, tokOne]
    tauto
  have product : BigJoin (σ.part emp) σ.slots (withLock y ℓ R) := by
    rw [slots]
    have a := BigJoin.singleton (σ.part emp) (Slot.thr ℓ)
    rw [Cfg.part_thr_of th] at a
    have j : Join r p (withLock y ℓ R) := join_comm ⟨join, join_emp _⟩
    have b := BigJoin.insert (i := Slot.lock ℓ) (by simp) a (by rw [Cfg.part_lock_of lk]; exact j)
    have c := BigJoin.insert (i := Slot.env) (by simp) b (join_comm (join_emp _))
    exact BigJoin.insert (i := Slot.rest) (by simp) c (join_comm (join_emp _))
  let T₀ : Tbl A W F := ⟨FMap.empty, FMap.empty⟩
  have agree : T₀.Agree (y, emp) := ⟨fun _ => rfl, fun _ => rfl, fun _ _ h => (nomatch h),
    fun _ _ _ h => (nomatch h)⟩
  have good : T₀.Good sem := ⟨fun _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  refine ⟨_, product, ?_, ?_, Finset.disjoint_empty_right _⟩
  · exact agree.lkIns ℓ R (.free r)
  · exact good.lkIns ℓ (R, .free r) prec (fun _ h => (LockE.free.inj h) ▸ mem)

/-- For a state-only invariant, precision and compatibility are sufficient as well as necessary. -/
theorem hasStart_withLock_iff (state : ∀ r ∈ sem R, r.2 = emp) :
    HasStart S X sem D (withLock w ℓ R) ↔ Precise sem R ∧ ∃ v y, (v, emp) ∈ sem R ∧ Join w v y := by
  constructor
  · intro hs
    obtain ⟨prec, r, hr, z, join⟩ := hs.free_compatible (withLock_join w ℓ R)
    exact ⟨prec, r.1, z.1, (state r hr) ▸ hr, join.1⟩
  · rintro ⟨prec, v, y, hv, join⟩
    exact hasStart_withLock prec hv join

end SSA.RunEffects.Starts.Proofs
