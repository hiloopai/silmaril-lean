module

public import Silmaril.SSA.Refinement.Outbox.Runs
import Silmaril.Proofs.SSA.Refinement.Outbox.Principal

/-! New Silmaril proof for Neel Krishnaswami's *ssa-v2*, concurrent
refinement §4.11, H3. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.Outbox

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
namespace Proofs

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {Sp : Finset A → Set (Part A W F)} {s D : Finset A} {q q' : E.Q} {t i : A}
  {T : Tbl A W F} {o a : Option F} {p r : Part A W F} {x : X}
  {c c' : Tree (thrSigF A F S).R X} {Post : Finset A → Set (X × Part A W F)}

/-- Adapt Krishnaswami's `good_one_of_safeDRev` to the distinguished
thread's exit post. The outbox starts empty. -/
theorem returns_of_safe (hm : Monotone Post) (hs : M.SafeDRev sem Post Sp s c p) :
    Returns M sem Post Sp s c p := by
  intro E inst D q t T o hd _ ho hf K σ q' hr
  have hk : KeptRev M sem t Post D (Cfg.one T t c p o) (E.part q) := by
    refine ⟨⟨hf, fun i c' r hi => ?_⟩, fun _ _ _ h => by cases h⟩
    by_cases eq : i = t
    · subst i
      rw [show (Cfg.one T t c p o).pool.val t = some (c, p) from FMap.val_single_self ..] at hi
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hi)
      refine hs.weaken hd (fun _ _ h _ hx => ⟨rfl, hm h hx⟩) (fun D₁ _ _ _ hx => ?_)
      cases o with
      | none => rw [ho D₁] at hx; exact hx.elim
      | some Q => exact ⟨Q, FMap.val_single_self .., ho D₁ hx⟩
    · rw [show (Cfg.one T t c p o).pool.val i = none from FMap.val_single_of_ne eq _] at hi
      cases hi
  exact (KeptRev.reach (fun _ _ h => hm h) hr hk).out

private theorem local_of_good {K : Finset A} {σ : Pool.Cfg A S W F X} {g : Part A W F}
    (hg : GoodRev M sem K σ g) : Local M K σ := by
  intro i k v κ p hi f w hj
  obtain ⟨hn, hs⟩ := (hg.safe i _ p hi).unfold.base k v κ rfl f w hj
  refine ⟨hn, fun B b w' ha hd => ?_⟩
  obtain ⟨h', hj', _⟩ := hs B b w' ha hd
  exact ⟨h', hj'⟩

theorem valid_of_returns (hm : Monotone Sp) (hs : M.SafeDRev sem (fun _ => Set.univ) Sp s c p)
    (hv : Returns M sem Post Sp s c p) : Valid M sem Post Sp s c p := by
  refine ⟨hs.unfold.sup, hv, ?_⟩
  intro E inst D q t T o hd he ho hf K σ q' hr
  have hg := GoodRev.reach hr (good_one_of_safeDRev hs hd ho hf)
  refine ⟨hg.not_fault, local_of_good hg, fun κ r ht _ hk => ?_⟩
  exact hm hk ((principal hm hs hd he.id hr ht).unfold.stop κ rfl)

theorem valid_of_safe (hm : Monotone Sp) (hp : Monotone Post) (hs : M.SafeDRev sem Post Sp s c p) :
    Valid M sem Post Sp s c p := by
  refine valid_of_returns hm ?_ (returns_of_safe hp hs)
  exact hs.weaken (Finset.Subset.refl _) (fun _ _ _ => Set.subset_univ _) (fun _ _ h => hm h)

omit [Nominal A F] [Nominal A X] in
/-- For persistent actions, also cover outcomes fresh only for the action
and framed heap, without freshness for all of K. -/
theorem local_frame {K : Finset A} {σ : Pool.Cfg A S W F X} (hl : Local M K σ)
    (k : S.Kind) (v : S.Arg k) {κ} (hi : σ.pool.val i = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hp : M.PersAct ⟨k, v⟩) {f w w' : W} (hj : Join p.1 f w) {B b}
    (ha : M.ActStep ⟨k, v⟩ w B b w') (hd : Disjoint B (supp (𝔸 := A) (⟨k, v⟩ : S.Act))) :
    ∃ h', Join h' f w' := by
  obtain ⟨_, he, hy, hb, hw⟩ := ha
  exact hp.frame (hl i k v κ p hi _ _ (join_emp _)).1 hj he hy hb hd hw

end Proofs
end SSA.Refinement.Outbox
