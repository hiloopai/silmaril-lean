module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Faults.Thms
public import Silmaril.SSA.Refinement.RunValidity.Defs

/-!
# Return posts for a fault-free pool

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.11–4.12
and `notes/concurrent/invariant-safety.md` §§1.6, 3.2, revision
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f`. See `NOTICES/KrishnaswamiSSA`.
The arbitrary-id proof adapts Krishnaswami's Kept.step and Kept.move
in SC/Thread/PoolLoopCong3.lean. The characterization of (R-f) and (R-r) is new.
-/

public section

namespace SSA.Refinement.NoFault.BridgeProofs

universe u

open Nom Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {s D : Finset A} {c d : Tree (thrSigF A F S).R X} {p : Part A W F} {o : Option F}
  {Sp : Finset A → Set (Part A W F)} {σ τ : Cfg A S W F X} {E : Pool.Env A W F X}
  {q q' : E.Q} {u v : Finset A × Cfg A S W F X × E.Q}

variable {Q : A → Finset A → Set (X × Part A W F)}
  {Post : Finset A → Set (X × Part A W F)}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem coind {I : Finset A × Cfg A S W F X × E.Q → Prop} (hu : I u)
    (now : ∀ v, I v → ¬ LFault M sem v.1 v.2.1 ∧
      ∀ i x r, v.2.1.out.val i = some (x, r) → (x, r) ∈ Q i v.1)
    (next : ∀ v w, I v → (sys M sem E).tr v w → I w) : FreeQ M sem Q E u := by
  intro v hr
  apply now
  induction hr with
  | refl => exact hu
  | tail _ h ih => exact next _ _ ih h

theorem goodQ (hq : ∀ i, Monotone (Q i))
    (hg : GoodQRev M sem Q u.1 u.2.1 (E.part u.2.2))
    (ho : ∀ i x r, u.2.1.out.val i = some (x, r) → (x, r) ∈ Q i u.1) :
    FreeQ M sem Q E u := by
  let I := fun v : Finset A × Cfg A S W F X × E.Q =>
    GoodQRev M sem Q v.1 v.2.1 (E.part v.2.2) ∧
      ∀ i x r, v.2.1.out.val i = some (x, r) → (x, r) ∈ Q i v.1
  apply coind (I := I) ⟨hg, ho⟩ (fun _ h => ⟨h.1.not_lfault, h.2⟩)
  have widen : ∀ (D K : Finset A) (σ : Cfg A S W F X) g, D ⊆ K →
      GoodQRev M sem Q D σ g → GoodQRev M sem Q K σ g :=
    fun _ _ _ _ sub h => ⟨h.fits, fun _ _ _ ht => h.safe_other hq sub ht (fun _ hh => hh)⟩
  rintro v w ⟨good, out⟩ (st | ⟨acc, mv⟩)
  · cases st with
    | @mk D σ τ q t B N z _ step hd =>
      refine ⟨widen _ _ _ _ Finset.subset_union_left
        (good.step hq step (hd.mono_right Finset.subset_union_left)), ?_⟩
      intro i x r hi
      apply hq i (Finset.subset_union_left.trans Finset.subset_union_left)
      by_cases ret : ∃ y p, σ.pool.val t = some (Tree.ret y, p)
      · obtain ⟨y, p, ht⟩ := ret
        obtain ⟨_, _, rfl⟩ := step.ret_inv ht
        by_cases eq : i = t
        · subst i
          have eq : (y, p) = (x, r) := by simpa [Cfg.putOut, Cfg.dropThr] using hi
          rw [← eq]
          exact (good.safe _ _ _ ht).unfold.ret y rfl
        · exact out i x r (by simpa [Cfg.putOut, Cfg.dropThr, FMap.val_insert_of_ne _ eq] using hi)
      · rw [step.out_eq fun y p h => ret ⟨y, p, h⟩] at hi
        exact out i x r hi
  · cases mv with
    | mk _ _ move fit _ =>
      exact ⟨widen _ _ _ _ (Finset.subset_union_left.trans Finset.subset_union_left)
        (good.move hq move fit), fun i x r hi =>
          hq i (Finset.subset_union_left.trans Finset.subset_union_left) (out i x r (move.out_sub hi))⟩

theorem results_iff :
    Domain M sem Sp s c p ∧ Outbox.Returns M sem Post Sp s c p ↔
      Supports (↑s : Set A) c ∧ ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] D q t T o,
        s ⊆ D → Start E D T t p o q → StopOk sem Sp o → Fits sem (Cfg.one T t c p o) (E.part q) →
        FreeQ M sem (only t Post) E (D, Cfg.one T t c p o, q) := by
  constructor
  · rintro ⟨dom, ret⟩
    refine ⟨dom.supports, ?_⟩
    rintro E _ D q t T o hd start tok fit ⟨K, σ, q'⟩ run
    exact ⟨free_iff_no_lFault.mp (dom.free E D q t T o hd start tok fit) _ run,
      ret E D q t T o hd start tok fit K σ q' run⟩
  · rintro ⟨supp, h⟩
    exact ⟨⟨supp, fun E _ D q t T o hd start tok fit => (h E D q t T o hd start tok fit).free⟩,
      fun E _ D q t T o hd start tok fit _ _ _ run => (h E D q t T o hd start tok fit _ run).2⟩

end SSA.Refinement.NoFault.BridgeProofs
