module

public import Silmaril.SSA.ScriptOffers.Backing.Thms

/-! Dynamic support, including the continuation after feedback. -/

public section

namespace SSA.Designated.SC.Std.ScriptOffers.Proofs

open Nom Pool SepAlg ScriptLimit _root_.SSA.ScriptOffers
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

variable {v : Site E X} {n i : ℕ} (r : Batch v c n)

omit [MulAction (FinPerm A) E.Q] in
/-- In particular, earlier disclosures or the projected return may
already account for all input names. -/
theorem Batch.exposed_of_input (hc : FunSupports (↑sc : Set A) c) (base : sc ⊆ v.names)
    (h : ∀ i t x p o, (r.word.line i).label = .cont t (.inr x) p o →
      supp x ⊆ (r.script τ).seen v.names (i+1)) : r.exposed τ := by
  intro i t x p o eq π fix
  have sc' := base.trans ((r.script τ).seen_mono v.names (Nat.zero_le (i+1)))
  rw [hc.dagger π (fun a ha => fix a (sc' ha)), (supports_iff_supp.mpr (h i t x p o eq)) π fix]

/-- Every peer state, including the source loop reinstalled after
feedback, is supported by the projected cursor. -/
theorem Batch.supported (e : Entry sc J d τ v) (hc : FunSupports (↑sc : Set A) c)
    (hd : FunSupports (↑sc : Set A) d) (publicTree : r.exposed τ) (i : ℕ) :
    Supports (↑((r.script τ).seen v.names i) : Set A) (r.side i) := by
  let w := r.script τ
  have sub (i : ℕ) : v.names ⊆ w.seen v.names i := w.seen_mono v.names (Nat.zero_le _)
  induction i with
  | zero => rw [r.initial]; exact (observer_start e hc r.frame).state
  | succ i ih =>
    by_cases h : r.feedback i
    · obtain ⟨t, x, p, o, eq⟩ := h
      obtain ⟨_, pool, state, join⟩ := r.return_side eq
      let D := w.seen v.names (i+1)
      have given : {t} ∪ (supp (Sum.inr (τ x) : Y ⊕ Z) ∪ (supp p ∪ supp o)) ⊆ D := by
        unfold D PoolScripts.Script.seen
        simp only [w, Batch.script, project, eq, mapLabel, Sum.map_inr, MvLbl.given]
        exact Finset.subset_union_right
      obtain ⟨tid, rest⟩ := Finset.union_subset_iff.mp given
      obtain ⟨part, tok⟩ := Finset.union_subset_iff.mp (Finset.union_subset_iff.mp rest).2
      have id : t ∈ D := tid (Finset.mem_singleton_self t)
      have old : Supports (↑D : Set A) (r.side i) :=
        ih.mono (Finset.coe_subset.mpr (w.seen_mono v.names (Nat.le_succ i)))
      have thread : Supports (↑D : Set A) (r.side (i+1)).1 := by
        rw [pool]
        have threads : Supports (↑D : Set A) (r.side i).1 := fun π fix => congrArg Prod.fst (old π fix)
        exact Cfg.supports_putTok (Cfg.supports_setThr threads id (publicTree i t x p o eq)
          (supports_iff_supp.mpr part)) id (supports_iff_supp.mpr tok)
      have q : Supports (↑D : Set A) (r.side (i+1)).2.2 := by
        rw [state]; exact fun π fix => congrArg (·.2.2) (old π fix)
      have env : Supports (↑D : Set A) (E.part (r.side (i+1)).2.2) := fun π fix => by
        rw [← e.known.env.part π (fun a ha => fix a (sub (i+1) ha)), q π fix]
      exact supports_pair thread (supports_pair (Cfg.supports_prod thread env join) q)
    exact ((observer_named e hd).made _ _ _ _ _ _ _ (sub i) ih (r.next h)).1

/-- The test is visible even if some names of a raw input are
forgotten. Only the post-collection tree requires a support check. -/
theorem Batch.visible (e : Entry sc J d τ v) (hc : FunSupports (↑sc : Set A) c)
    (hd : FunSupports (↑sc : Set A) d) (publicTree : r.exposed τ) :
    PoolScripts.Visible (r.script τ) v.names := by
  have peer := Batch.supported r e hc hd publicTree
  have part (i) : Supports (↑((r.script τ).seen v.names i) : Set A) ((r.script τ).frame i) := by
    change Supports _ (r.word.frame i)
    rw [r.run.frame]
    exact fun π fix => congrArg (·.2.1) (peer i π fix)
  have named := observer_named e hc
  refine ⟨part 0, fun i _ => named.known _ _ _ _ _ _ (r.run.move i), ?_,
    fun i _ => part (i+1), ?_⟩
  · intro i _
    have fresh := named.fresh _ _ _ _ _ _ (r.run.move i)
    change (mapLabel (Sum.map id τ) (r.word.line i).label).made ⊆ _
    cases eq : (r.word.line i).label <;> rw [eq] at fresh <;> exact fresh
  intro i _
  by_cases h : r.feedback i
  · obtain ⟨_, _, _, _, eq⟩ := h
    apply MvLbl.supports_iff.mpr
    simp only [PoolScripts.Script.seen, Batch.script, project, eq, mapLabel, MvLbl.names, MvLbl.given]
    exact Finset.subset_union_right
  exact ((observer_named e hd).made _ _ _ _ _ _ _
    ((r.script τ).seen_mono v.names (Nat.zero_le _)) (peer i) (r.next h)).2

/-- Exact condition for carrying the entire original peer sequence
by cursor agreement. Visibility by itself only tests parts and labels. -/
theorem Batch.exposed_iff (e : Entry sc J d τ v) (hc : FunSupports (↑sc : Set A) c)
    (hd : FunSupports (↑sc : Set A) d) :
    r.exposed τ ↔ ∀ i, Supports (↑((r.script τ).seen v.names i) : Set A) (r.side i) := by
  refine ⟨Batch.supported r e hc hd, ?_⟩
  intro all i t x p o eq
  have peer : Supports (↑((r.script τ).seen v.names (i+1)) : Set A) (r.side (i+1)).1 :=
    fun π fix => congrArg Prod.fst (all (i+1) π fix)
  have head : (r.side (i+1)).1.pool.val t = some (Tree.dagger c x, p) := by
    rw [(r.return_side eq).2.1]
    cases o <;> exact FMap.val_insert_self _ _ _
  exact (Cfg.supports_thr peer head).2.1

end SSA.Designated.SC.Std.ScriptOffers.Proofs
