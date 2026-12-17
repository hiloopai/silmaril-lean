module

public import Silmaril.SSA.LocalDivergence.Runs.Observer.SplitJoin.Defs

/-!
# The two alternating schedules for joining across a backedge

Independent results on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, (O) at
`64f20713c8112010468463a5306e49e4acf802cb`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.SplitJoin

open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.RunLimit
open Nom SepAlg Pool Pool.UniformSwap
open scoped Pointwise ProdAlg

noncomputable section

local instance : Nominal ℕ (thr ℕ).Fml := (thr ℕ).nomF
local instance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml) := inferInstance
local instance : SepAlg Owned := (inferInstance : NomSepAlg ℕ Owned).toSepAlg

namespace Proofs

private theorem awaiting (a i n : ℕ) (B : Finset ℕ) (h : B.erase i = ∅)
    (tail : Joined ∅ (Tree.rounds source n (.inl i))) :
    Joined B (Tree.rounds source (n + 1) (.inr (a, i))) := by
  rw [Tree.rounds, source, body, joinN, Tree.bind_node]
  refine joined_node.mpr ⟨(fun e => by cases e), fun _ => ?_⟩
  simp only [Tree.ret_bind, Sum.elim_inr, id_eq]
  change Joined (B.erase i) (Tree.rounds source n (.inl i))
  rwa [h]

theorem idle (n a : ℕ) : Joined ∅ (Tree.rounds source (2 * n) (.inl a)) := by
  induction n generalizing a with
  | zero => exact joined_ret _
  | succ n ih =>
    erw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Tree.rounds, source, body, Tree.bind_node]
    refine joined_node.mpr ⟨fun _ => rfl, ?_⟩
    rintro (i | _)
    · simp only [Sum.elim_inl, Tree.ret_bind, Sum.elim_inr]
      exact awaiting a i (2 * n) (insert i ∅) (Finset.erase_insert (Finset.notMem_empty i)) (ih i)
    · erw [Sum.elim_inr, Tree.stopT_bind, Tree.stopT_eq]
      exact joined_node.mpr ⟨fun _ => rfl, fun r => r.elim⟩

theorem batches : JoinedBatches (invariant ℕ) source := by
  rintro (a | ⟨a, i⟩) _ _ n
  · exact ⟨2 * n, by omega, idle n a⟩
  · exact ⟨2 * n + 1, by omega, awaiting a i (2 * n) ∅ (Finset.erase_empty _) (idle n i)⟩

theorem not_joined (a : ℕ) : ¬ Joined ∅ (source (.inl a)) := by
  intro h
  have pending := (joined_node.mp h).2 (.inl 0)
  have empty := (pending 1).1 _ rfl
  exact Finset.insert_ne_empty 0 ∅ empty

theorem forgets : ¬ KeepsNames ∅ (invariant ℕ) erase := by
  intro h
  let p := owned (.inr (0, 0) : State ℕ)
  let F := ∅ ∪ supp (𝔸 := ℕ) (erase (.inr (0, 0))) ∪ supp p
  obtain ⟨a, fresh⟩ := Infinite.exists_notMem_finset F
  have mem : supp (.inr (a, 0) : State ℕ) ⊆ F := h (.inr (a, 0)) p rfl
  have left : supp (𝔸 := ℕ) a ⊆ F := supp_subset fun π fix =>
    congrArg Prod.fst (Sum.inr.inj ((supports_iff_supp.mpr mem) π fix))
  rw [supp_name] at left
  exact fresh (left (Finset.mem_singleton_self _))

end Proofs
end
end SSA.Designated.SC.Std.SplitJoin
