module

public import Silmaril.SSA.CoherentUnion.Example.Defs
public import Silmaril.SSA.CoherentUnion.Lock.Thms
public import Silmaril.SSA.UniformTotal.Exit.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril extension to a common ceiling. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.EqualCeiling.Proofs

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open CoherentUnion.Example (T K cycle)
open scoped Pointwise ProdAlg

local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

variable {m : WithTop ℕ} {O : Finset ℕ} {ℓ : ℕ} {D : Finset ℕ} {Post : PostL T K}
  {q : LPart ℕ (Heap ℕ) T.Fml} {f : Part ℕ (Heap ℕ) T.Fml} {cl : LCell T.Fml}

/-- An unheld share protecting emp suffices, even with a frame, if the
lock is below both the ceiling and all recorded levels. -/
theorem framed_bound (key : ℓ ∈ D) (token : q.2 = Obs.obs m O) (mem : q ∈ Post ())
    (j : Join (cell (Heap ℕ) ℓ cl) f q.1) (free : cl.held = false)
    (empty : T.sem cl.fml = {emp}) (low : Below (T.lvl cl.fml) m O) :
    Bounds Post D (cycle ℓ) (cycle ℓ) q := by
  let Q : PostT ℕ (Heap ℕ) T.Fml ((model ℕ).lab K) :=
    fun L _ => {y | L = O ∧ y = ((), cell (Heap ℕ) ℓ cl)}
  have base : (model ℕ).Mt.SafeDTotRev True T.sem T.lvl Q (fun _ _ => ∅) D
      (cycle ℓ) (cell (Heap ℕ) ℓ cl) m O :=
    CoherentUnion.cycle_total free empty key (fun π _ => Tree.smul_ret π ()) low ⟨rfl, rfl⟩
  have total : SafePT Post D (cycle ℓ) q m O := by
    apply (base.frame j).conseq
    · rintro L _ ⟨x, u⟩ ⟨p, jp, rfl, eq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have same : u = q.1 := join_func jp j
      subst u
      change (q.1, q.2.set _) ∈ Post () ∧ _
      have stay : q.2.set L = q.2 := by rw [token]; rfl
      exact ⟨by rw [stay]; exact mem, fun _ => rfl⟩
    · rintro _ _ _ ⟨_, _, h⟩
      exact h.elim
  have valid := (project total).conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)
  refine ⟨LeR.refl valid, fun n L allowed => ?_⟩
  rw [token] at allowed
  obtain ⟨rfl, rfl⟩ := Obs.allows_obs.mp allowed
  exact total

/-- Arbitrarily many holdings share one bound when each admits the
cycle by the level test and can return unchanged. -/
theorem uniform_cycle (s : Finset ℕ) {P : Set (LPart ℕ (Heap ℕ) T.Fml)}
    (mem : P ⊆ Post ())
    (parts : ∀ q ∈ P, ∃ m O cl f, q.2 = Obs.obs m O ∧ Join (cell (Heap ℕ) ℓ cl) f q.1 ∧
      cl.held = false ∧ T.sem cl.fml = {emp} ∧ Below (T.lvl cl.fml) m O) :
    Uniform Post s (cycle ℓ) P := by
  refine ⟨cycle ℓ, fun q h D _ cover => ?_⟩
  obtain ⟨m, O, cl, f, token, j, free, empty, low⟩ := parts q h
  have key : ℓ ∈ supp q.1 := by
    rw [part_W1 Heap.w1 _ _ _ j, supp_cell]
    exact Finset.mem_union_left _ (Finset.mem_insert_self ..)
  exact framed_bound (cover key) token (mem h) j free empty low

end SSA.Pool.EqualCeiling.Proofs
