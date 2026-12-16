module

public import Silmaril.SSA.Refinement.IndexedPosts.Defs

/-! Knowledge-indexed posts in Neel Krishnaswami's *ssa-v2*,
concurrent/invariant-safety.md §4, (H2) and (H3).
These tests use the four observations of the published pool order. -/

public section
namespace SSA.Refinement.IndexedPosts.Proofs

open Nom SepAlg Pool Machine
open scoped ProdAlg
universe u

section General
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q Q' : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}
  {D : Finset A} {c : Tree (thrSigF A F S).R X} {p : Part A W F}

theorem above (hs : M.SafeDRev sem Q Sp D c p)
    (hQ : ∀ d, D ⊆ d → Q d ⊆ Q' d) : M.SafeDRev sem Q' Sp D c p := by
  let R : SafeRelD A S W F X := fun Q₂ Sp₁ d r v =>
    ∃ Q₁, M.SafeDRev sem Q₁ Sp₁ d r v ∧ ∀ e, d ⊆ e → Q₁ e ⊆ Q₂ e
  refine ⟨R, ⟨Q, hs, hQ⟩, ?_⟩
  rintro Q₂ Sp₁ d r v ⟨Q₁, h, inc⟩
  rcases Tree.cases r with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact safeDF_botRev
  · exact safeDF_retRev h.supports (inc d (Finset.Subset.refl d) (h.unfold.ret x rfl))
  · exact SafeDFRev.node_map h.supports h.unfold id
      (fun _ _ _ de safe => ⟨Q₁, safe, fun f ef => inc f (de.trans ef)⟩)
      (fun _ _ _ _ _ safe => ⟨_, safe, fun _ _ => Set.Subset.rfl⟩)

theorem fork_count {P R : F}
    {κ : (thrSigF A F S).R ⟨.inr .fork, (P, R)⟩ → Tree (thrSigF A F S).R X}
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .fork, (P, R)⟩ κ) p) :
    M.SafeDRev sem (atLeast (D.card + 1)) Sp D (Tree.node ⟨.inr .fork, (P, R)⟩ κ) p := by
  obtain ⟨prec, pc, pp, hp, hj, h⟩ := hs.unfold.fork P R κ rfl
  refine safeD_forkRev hs.supports prec hp hj fun a ha => ⟨(h a ha).1, ?_⟩
  intro pp' hj'
  refine above ((h a ha).2 pp' hj') fun d hd _ _ => ?_
  change D.card + 1 ≤ d.card
  simpa only [Finset.card_insert_of_notMem ha] using Finset.card_le_card hd

theorem returns_of_safe (hs : M.SafeDRev sem Q Sp D c p) (hQ : Monotone Q) :
    Returns M sem Q Sp D c p := by
  intro E _ D₀ q t T o hd _ ho hf D₁ σ q' hr
  have hk : KeptRev M sem t Q D₀ (Cfg.one T t c p o) (E.part q) := by
    refine ⟨⟨hf, ?_⟩, ?_⟩
    · intro s b r h
      by_cases e : s = t
      · subst s
        change (FMap.single t (c, p)).val t = some (b, r) at h
        rw [FMap.val_single_self] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        refine hs.weaken hd (fun _ _ he _ hx => ⟨rfl, hQ he hx⟩) ?_
        intro d _ _ x hx
        cases o with
        | none => rw [ho d] at hx; exact hx.elim
        | some f => exact ⟨f, FMap.val_single_self _ _, ho d hx⟩
      · change (FMap.single t (c, p)).val s = some (b, r) at h
        rw [FMap.val_single_of_ne e _] at h
        cases h
    · intro _ _ _ h
      cases h
  exact (KeptRev.reach (fun _ _ he => hQ he) hr hk).out

end General

end SSA.Refinement.IndexedPosts.Proofs
