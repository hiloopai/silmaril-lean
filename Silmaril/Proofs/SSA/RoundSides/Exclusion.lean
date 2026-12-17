module

public import Silmaril.SSA.RoundSides.Run.Thms

/-! Key exclusions in Neel Krishnaswami's SC pool. -/

public section

namespace SSA.Pool.RoundSides.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {D₀ D B C : Finset A} {m n : Sides A} {sym i : Bool} {sem : F → Set (Part A W F)}
  {σ τ : Cfg A S W F X} {g g' : Part A W F} {M : Machine A S W}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}

variable {t : A} {p : Part A W F} {c : Tree (thrSigF A F S).R X} {x : X}

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]

private theorem run_keys : keys (σ.tokPart t) ⊆ {t} := by
  unfold Cfg.tokPart optTok
  cases σ.tok.val t <;> simp

theorem selected_keys (h : Separated sem D₀ m sym σ g) (ht : t ∈ m.ids)
    (e : σ.pool.val t = some (c, p)) :
    Disjoint (keys p ∪ keys (σ.tokPart t)) m.outside := by
  have k := (h.threads.live _ _ _ e).2
  simp only [Sides.selected, decide_eq_true ht] at k
  refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr k, ?_⟩
  exact h.disjoint.threads.mono_left (run_keys.trans (Finset.singleton_subset_iff.mpr ht))

theorem other_keys (h : Separated sem D₀ m true σ g) (ht : t ∉ m.ids)
    (e : σ.pool.val t = some (c, p)) :
    Disjoint (keys p ∪ keys (σ.tokPart t)) m.inside := by
  obtain ⟨who, k⟩ := h.threads.live _ _ _ e
  simp only [Sides.selected, decide_eq_false ht] at k
  refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr (fun a ha => k a ha rfl), ?_⟩
  exact (Finset.disjoint_singleton_left.mpr (fun v => ht (who v))).mono_left run_keys

theorem result_keys (h : Separated sem D₀ m true σ g) (e : σ.out.val t = some (x, p)) :
    Disjoint (keys p ∪ keys (σ.tokPart t)) m.inside := by
  obtain ⟨who, k⟩ := h.threads.result _ _ _ e
  exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr (fun a ha => k a ha rfl),
    (Finset.disjoint_singleton_left.mpr (who rfl)).mono_left run_keys⟩

end SSA.Pool.RoundSides.Proofs
