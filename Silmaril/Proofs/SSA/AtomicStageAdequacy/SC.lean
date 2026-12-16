module

public import Silmaril.SSA.AtomicStageAdequacy.Pool.Thms
public import Silmaril.SSA.MixedSCBounds.World.Thms

public section
namespace Silmaril.Proofs.SSA.AtomicStageAdequacy
open Silmaril.SSA.AtomicStageAdequacy
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSCBounds
open scoped Pointwise

variable {𝔸 X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S (Heap 𝔸)} {N : Machine 𝔸 (S.withView 𝔸) (Mem 𝔸)} {σ : St 𝔸 S X}
  {P : Set (Heap 𝔸)} {R : Set (X × RA.View 𝔸 × Mem 𝔸)} {Q : Set (X × Heap 𝔸)}

/-- Transfer a partial pool triple to the actual SC scheduler.
Only the lower bound on steps is used. Every compatible SC heap
frame can be represented by an RA memory. -/
theorem triple_below (low : Below M N) (he : M.Equivariant)
    (ht : RPoolTripleV N σ ((over 𝔸).upPre P) R)
    (hs : ∃ D : Finset 𝔸, Supports (↑D : Set 𝔸) Q)
    (hq : ∀ x V p, (x, V, p) ∈ R → (x, erase p) ∈ Q) :
    M.withSched.Triple (run σ) P Q := by
  intro h hp g w hj
  obtain ⟨D, hD⟩ := hs
  have join : Join (erase (ofHeap h)) (erase (ofHeap g)) w := by rwa [erase_ofHeap, erase_ofHeap]
  obtain ⟨m, hm, rfl⟩ := join_of_erase_join join
  have hv : (vofHeap h, ofHeap h) ∈ (over 𝔸).upPre P :=
    ⟨show erase (ofHeap h) ∈ P by rwa [erase_ofHeap], cur_ofHeap h⟩
  obtain ⟨hn, hx⟩ := ht _ _ _ _ hv hm
  refine ⟨mt (Machine.faults_run_iff he).mp (low.not_faults he hn), ?_⟩
  intro B x h' ex
  obtain ⟨_, _, _, hr, e₁⟩ := Machine.poolExits_of_exits he ex
  obtain ⟨_, _, _, _, ha, e₂⟩ := low.exits he hn hr
  obtain ⟨C, y, U, p, n, e₃, hd, hj', _, hpost⟩ := hx _ _ _ _ ha (supp g ∪ D)
  obtain ⟨hg, hf⟩ := Finset.disjoint_union_right.mp hd
  have eq := e₁.trans (e₂.trans (erase_result e₃))
  have hj'' := erase_join hj'
  rw [erase_ofHeap] at hj''
  exact ⟨C, y, erase p, erase n, eq, hg, ⟨D, hD, hf⟩, hj'', hq y U p hpost⟩

end Silmaril.Proofs.SSA.AtomicStageAdequacy
