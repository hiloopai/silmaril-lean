module

public import Silmaril.SSA.Refinement.RunValidity.Bridge.Defs
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, decision 67.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.RunValidity.Bridge

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {Sp : Finset A → Set (Part A W F)} {s D : Finset A} {q q' : E.Q} {t i : A}
  {T : Tbl A W F} {o a : Option F} {p r : Part A W F} {x : X}
  {c c' : Tree (thrSigF A F S).R X} {Post : Finset A → Set (X × Part A W F)}

namespace Proofs

theorem named [MulAction (FinPerm A) E.Q] (he : E.Named D) : (extend E).Named D := by
  refine ⟨he.part, ?_, ?_, ?_, ?_⟩
  · rintro π hπ q B N l b q' (h | ⟨rfl, rfl, rfl, rfl⟩)
    · exact .inl (he.move π hπ _ _ _ _ _ _ h)
    · exact .inr ⟨rfl, rfl, rfl, rfl⟩
  · rintro _ _ _ _ _ _ (h | ⟨rfl, _⟩)
    · exact he.known _ _ _ _ _ _ h
    · exact Finset.Subset.refl _
  · rintro K q B N l b q' hd hq (h | ⟨rfl, rfl, rfl, rfl⟩)
    · exact he.made _ _ _ _ _ _ _ hd hq h
    · exact ⟨hq.mono (Finset.subset_union_left.trans Finset.subset_union_left), fun _ _ => rfl⟩
  · rintro _ _ _ _ _ _ (h | ⟨_, rfl, _⟩)
    · exact he.fresh _ _ _ _ _ _ h
    · exact Finset.empty_subset _

theorem start [MulAction (FinPerm A) E.Q] (he : Start E D T t p o q) :
    Start (extend E) D T t p o q :=
  ⟨named he.env, he.id, he.tbl, he.part, he.tok, he.state⟩

variable {u v : State S E} {σ : Cfg A S W F X} {K L : Finset A} {z : Part A W F}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem lift (hr : (sys M sem E).Reach u v) : (sys M sem (extend E)).Reach u v := by
  induction hr with
  | refl => exact .refl _
  | tail _ h ih =>
    rcases h with step | ⟨b, move⟩
    · exact ih.tail (.inl step)
    · cases move with
      | mk hz he hm hf hd => exact ih.tail (.inr ⟨b, .mk hz (.inl he) hm hf hd⟩)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem enlarge (hz : FitsAt sem σ (E.part q) z) (hk : K ⊆ L) (hw : supp z.1 ⊆ L) :
    (sys M sem (extend E)).move (K, σ, q) false (L, σ, q) := by
  let B := L \ (K ∪ supp z.1)
  have hd : Disjoint B (K ∪ supp z.1) := Finset.sdiff_disjoint
  have eq : K ∪ B ∪ supp z.1 = L := by
    rw [Finset.union_right_comm]
    exact Finset.union_sdiff_of_subset (Finset.union_subset hk hw)
  rw [← eq]
  exact EMove.mk hz (.inr ⟨rfl, rfl, rfl, rfl⟩) (.quiet rfl) ⟨z, hz⟩ hd

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem along (hr : (sys M sem E).Reach u v) (hf : Fits sem u.2.1 (E.part u.2.2)) :
    u.1 ⊆ v.1 ∧ Fits sem v.2.1 (E.part v.2.2) := by
  induction hr with
  | refl => exact ⟨Finset.Subset.refl _, hf⟩
  | tail _ h ih =>
    rcases h with step | ⟨_, move⟩
    · cases step with
      | mk hz hs _ =>
        exact ⟨(ih.1.trans Finset.subset_union_left).trans Finset.subset_union_left, hs.fits ⟨_, hz⟩⟩
    · cases move with
      | mk _ _ _ hf' _ =>
        exact ⟨(ih.1.trans Finset.subset_union_left).trans Finset.subset_union_left, hf'⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem stop_same (hz : FitsAt sem σ (E.part q) z) (hw : supp z.1 ⊆ K)
    (hn : ¬ LocalOutcomes.LocalFault M sem K σ)
    {κ} (ht : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, r)) :
    ∃ τ, StopStep M sem E t r (K, σ, q) (K, τ, q) := by
  obtain ⟨⟨_, τ, _⟩, hy⟩ := can_stop ⟨_, hz⟩ hn ht
  obtain ⟨_, Q, ho, hp, hd⟩ := hy.deposit
  have hs : Step M sem σ (E.part q) t ∅ ∅ τ := by
    rcases hd with ⟨h, rfl⟩ | ⟨h, _, hj, rfl⟩
    · exact .stop ht ho h hp
    · exact .stopRest ht ho hp h hj
  have h := StopStep.mk (D := K) ht hz hs (Finset.disjoint_empty_left _)
  rw [Finset.union_empty, Finset.union_eq_left.mpr hw] at h
  exact ⟨τ, h⟩

theorem outbox_of_event (hw : NomSepAlg.W1 A W) (h : RunValidity.ValidRuns M sem Post Sp s c p) :
    Outbox.Valid M sem Post Sp s c p := by
  refine ⟨h.supports, h.returns, ?_⟩
  intro E inst D q t T o hd he ho hf K σ q' hr
  have fit := (along hr hf).2
  obtain ⟨hn, hl⟩ := (noFault_iff fit).mp (h.prefixes E D q t T o hd he ho hf _ hr).1
  refine ⟨hn, hl, fun κ r ht L hK => ?_⟩
  obtain ⟨z, hz⟩ := fit
  have hk := Known.reach hw hr (he.known (h.supports.mono hd))
  have hzL := (hk.supp_whole hz).trans hK
  have reach := (lift hr).trans (Sys.Reach.move (enlarge (M := M) hz hK hzL))
  obtain ⟨hn', hs⟩ := h.prefixes (extend E) D q t T o hd (start he) ho hf _ reach
  obtain ⟨τ, step⟩ := stop_same (E := extend E) (q := q') hz hzL hn' ht
  exact hs r _ _ step (.refl _)

end Proofs
end SSA.Refinement.RunValidity.Bridge
