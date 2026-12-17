module

public import Silmaril.SSA.LocalDivergence.Runs.ObserverWorld.Payload.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ObserverWorld.Payload.Square

/-!
# The lock decides infinite marking and divergence at the acquired state

Independent work on **Neel Krishnaswami**, *ssa-v2*, concurrent refinement
§4.15 (O-env) at `8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ObserverWorld.Payload

open Nom SepAlg Pool
open _root_.SSA.Designated.Ref.RunLimit
open SplitJoin (Owned)
open LockBudget (names data share holding predicate)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

namespace Proofs

variable {x i j : ℕ} {D : Finset ℕ}

private theorem disabled (ne : i ≠ j) {s} : ¬ system.tr (D, pool x i, .inl j) s := by
  rintro (st | ⟨_, mv⟩)
  · cases st with
    | @mk _ _ _ _ t _ _ _ _ step _ =>
      have h : t ∈ ({2} : Finset ℕ) := step.mem_pool
      obtain rfl := Finset.mem_singleton.mp h
      exact step.ne_bot (FMap.val_single_self _ _) (silent x)
  cases mv with
  | mk _ ev move _ _ =>
    cases ev.2.2
    cases move with
    | node act _ =>
      cases act with
      | node _ take =>
        obtain ⟨cl, _, _, _, _, free, _⟩ := take.acquire_inv
        have h : (table i).lk.val 0 = some (predicate, .free (data (.name i))) := FMap.val_insert_self _ _ _
        have e := (Prod.mk.inj (Option.some.inj (h.symm.trans free))).2
        have a := (_root_.SSA.Std.single_inj (congrArg Prod.fst (LockE.free.inj e))).2
        exact ne (Val.name.inj a)

private theorem stayed (ne : i ≠ j) {s} (walk : system.Reach (D, pool x i, .inl j) s) :
    s = (D, pool x i, .inl j) := by
  induction walk with
  | refl => rfl
  | tail _ edge ih => exact (disabled ne (ih ▸ edge)).elim

/-- Exactly one unmarked acquisition, then quiet marks forever.
The bottom thread can also witness divergence at the acquired state. -/
private theorem enabled (D : Finset ℕ) (x i : ℕ) :
    Infs (model ℕ).Mt (thr ℕ).sem observer D (pool x i) (.inl i) ∧
    DivAt (model ℕ).Mt (thr ℕ).sem observer D (pool x i) (.inl i) (.inr i) := by
  obtain ⟨z, fit⟩ := LockBudget.fits_payload (.name i) (Tree.dagger body x)
  let σ := (pool x i).withTbl ((table i).lkIns 0 (predicate, .held))
  have a := LockBudget.acquire_payload (T := table i) (.name i) (FMap.val_insert_self _ _ _)
  obtain ⟨y, good⟩ := a.fitsAt_env (σ := pool x i) trivial fit
  let V := D ∪ ∅ ∪ supp z.1
  have first : system.move (D, pool x i, .inl i) false (V, σ, .inr i) :=
    .mk fit ⟨rfl, rfl, .take i⟩ (.node (.node trivial a) (by simp [Lbl.new])) ⟨_, good⟩ (by simp)
  constructor
  · apply Sys.Inf.of_reach (.move first)
    refine ⟨fun s => ∃ U, s = (U, σ, .inr i), ⟨V, rfl⟩, ?_⟩
    rintro _ ⟨U, rfl⟩
    let W := U ∪ ∅ ∪ supp y.1
    have next : system.move (U, σ, .inr i) true (W, σ, .inr i) :=
      .mk good ⟨rfl, rfl, .mark i⟩ (.quiet rfl) ⟨_, good⟩ (by simp)
    exact ⟨_, _, .refl _, next, W, rfl⟩
  have bot : σ.pool.val 2 = some (⊥, share false) := by
    rw [← silent x]
    exact FMap.val_single_self _ _
  exact ⟨V, σ, .move first, Sys.Div.of_bot ⟨2, _, bot⟩⟩

theorem infs_iff (D : Finset ℕ) (x i j : ℕ) :
    Infs (model ℕ).Mt (thr ℕ).sem observer D (pool x i) (.inl j) ↔ i = j := by
  refine ⟨?_, fun h => h ▸ (enabled D x i).1⟩
  rintro ⟨P, start, next⟩
  by_contra ne
  obtain ⟨s, u, walk, mark, _⟩ := next _ start
  rw [stayed ne walk] at mark
  exact disabled ne (.inr ⟨_, mark⟩)

theorem divAt_iff (D : Finset ℕ) (x i j : ℕ) :
    DivAt (model ℕ).Mt (thr ℕ).sem observer D (pool x i) (.inl j) (.inr j) ↔ i = j := by
  refine ⟨?_, fun h => h ▸ (enabled D x i).2⟩
  rintro ⟨_, _, walk, _⟩
  by_contra ne
  exact Sum.inr_ne_inl (congrArg (·.2.2) (stayed ne walk))

end Proofs
end
end SSA.Designated.SC.Std.ObserverWorld.Payload
