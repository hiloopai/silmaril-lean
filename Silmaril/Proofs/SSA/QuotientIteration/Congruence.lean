module

public import Silmaril.SSA.QuotientIteration.Defs
import Silmaril.Proofs.SSA.QuotientIteration.Safety
import Silmaril.SSA.PoolBisim.Thms

public section

namespace Silmaril.SSA.QuotientIteration.Proofs

open _root_.SSA Nom SepAlg PoolBisim
open scoped ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
    {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)}
    {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable (H : Hypotheses M sem) {m n : FsTree 𝔸 (thrSigF 𝔸 F S) X}

include H in
theorem equiv_at (hm : Safe M sem m) (hn : Safe M sem n) (he : toPool M sem m = toPool M sem n)
    {D : Finset 𝔸} (km : Supports (↑D : Set 𝔸) m.val) (kn : Supports (↑D : Set 𝔸) n.val)
    (p : Part 𝔸 W F) : Pool.Equiv M sem D m.val n.val p := by
  obtain ⟨le, ge⟩ := (toPool_eq_iff H.w1 H.equivariant H.formulas km kn).mp he p
  have a := safe_at H hm km p
  have b := safe_at H hn kn p
  exact ⟨⟨a, b, le⟩, ⟨b, a, ge⟩⟩

private theorem eq_of_equiv {D : Finset 𝔸}
    (h : ∀ p, Pool.Equiv M sem D m.val n.val p) : toPool M sem m = toPool M sem n :=
  Quotient.sound ⟨D, fun p => ⟨(h p).1.shows, (h p).2.shows⟩⟩

include H in
theorem eq_of_bisim (hm : Safe M sem m) (hn : Safe M sem n) (hb : M.Bisim m.val n.val) :
    toPool M sem m = toPool M sem n := by
  obtain ⟨d, kd⟩ := m.2
  obtain ⟨e, ke⟩ := n.2
  apply eq_of_equiv (D := d ∪ e)
  intro p
  exact hb.equivS H.w1 H.persistent H.equivariant H.noInvent H.formulas
    (safe_at H hm (kd.mono (by simp)) p) (safe_at H hn (ke.mono (by simp)) p)

-- One finite support for the two families. At a fresh return or a loop
-- boundary the known names may be larger and include the new argument.
omit [Infinite 𝔸] in
private theorem common {f g : X → FsTree 𝔸 (thrSigF 𝔸 F S) Y} (hf : FsTree.Adm f) (hg : FsTree.Adm g) :
    ∃ d : Finset 𝔸, FunSupports (↑d : Set 𝔸) (fun x => (f x).val) ∧
      FunSupports (↑d : Set 𝔸) (fun x => (g x).val) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  exact ⟨s ∪ t, hs.mono (by simp), ht.mono (by simp)⟩

include H in
theorem bind_congr {f g : X → FsTree 𝔸 (thrSigF 𝔸 F S) Y} {k : X → PoolClass M sem Y}
    (hm : Safe M sem m) (hn : Safe M sem n) (he : toPool M sem m = toPool M sem n)
    (hf : Lift k f) (hg : Lift k g) :
    toPool M sem (FsTree.bind m f) = toPool M sem (FsTree.bind n g) := by
  obtain ⟨s, sf, sg⟩ := common hf.1 hg.1
  obtain ⟨a, ha⟩ := m.2
  obtain ⟨b, hb⟩ := n.2
  let D := (a ∪ b) ∪ s
  have sd : s ⊆ D := Finset.subset_union_right
  have next (G : Finset 𝔸) (x : X) (p : Part 𝔸 W F) (hG : D ⊆ G)
      (hx : Supports (↑G : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 F S).R X)) :
      Pool.Equiv M sem G (f x).val (g x).val p :=
    equiv_at H (hf.2 x).1 (hg.2 x).1 ((hf.2 x).2.trans (hg.2 x).2.symm)
      (sf.apply_of (sd.trans hG) (Tree.supports_ret_iff.mp hx))
      (sg.apply_of (sd.trans hG) (Tree.supports_ret_iff.mp hx)) p
  apply eq_of_equiv (D := D)
  intro p
  rw [FsTree.bind_val m hf.1, FsTree.bind_val n hg.1]
  have first := equiv_at H hm hn he (D := D)
    (ha.mono (by simp [D])) (hb.mono (Finset.coe_subset.mpr (Finset.subset_union_right.trans Finset.subset_union_left))) p
  have left := Pool.Equiv.bind_left H.w1 H.persistent H.equivariant H.noInvent H.formulas sf sd first
    (first.1.safe.bind sf sd (fun _ _ _ h hx _ => (next _ _ _ h hx).1.safe))
    (first.1.safe'.bind sf sd (fun _ _ _ h hx _ => (next _ _ _ h hx).1.safe))
  apply left.trans
  constructor
  · exact Pool.LeS.bind_right H.w1 H.persistent H.equivariant H.noInvent H.formulas
      (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) sf sg sd first.1.safe'
      (fun _ _ _ h hx _ => (next _ _ _ h hx).1)
  · exact Pool.LeS.bind_right H.w1 H.persistent H.equivariant H.noInvent H.formulas
      (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) sg sf sd first.1.safe'
      (fun _ _ _ h hx _ => (next _ _ _ h hx).2)

include H in
theorem dagger_congr {f g : X → FsTree 𝔸 (thrSigF 𝔸 F S) (Y ⊕ X)}
    {k : X → PoolClass M sem (Y ⊕ X)} (hf : Lift k f) (hg : Lift k g) (x : X) :
    toPool M sem (FsTree.dagger f x) = toPool M sem (FsTree.dagger g x) := by
  obtain ⟨s, sf, sg⟩ := common hf.1 hg.1
  obtain ⟨d, hd⟩ := (FsTree.ret (𝔸 := 𝔸) (S := thrSigF 𝔸 F S) x).2
  have next (D : Finset 𝔸) (a : X) (p : Part 𝔸 W F) (hs : s ⊆ D)
      (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 F S).R X)) :
      Pool.Equiv M sem D (f a).val (g a).val p :=
    equiv_at H (hf.2 a).1 (hg.2 a).1 ((hf.2 a).2.trans (hg.2 a).2.symm)
      (sf.apply_of hs (Tree.supports_ret_iff.mp ha)) (sg.apply_of hs (Tree.supports_ret_iff.mp ha)) p
  apply eq_of_equiv (D := d ∪ s)
  intro p
  rw [FsTree.dagger_val hf.1, FsTree.dagger_val hg.1]
  exact Pool.Equiv.dagger (J := fun _ => Set.univ) H.w1 H.persistent H.equivariant H.noInvent H.formulas
    (fun _ _ _ => subset_rfl) sf sg
    (fun D a r hs ha _ => (next D a r hs ha).1.safe.conseq (fun _ => post_univ) (fun _ => subset_rfl))
    (fun D a r hs ha _ => (next D a r hs ha).1.safe'.conseq (fun _ => post_univ) (fun _ => subset_rfl))
    (fun D a r hs ha _ => next D a r hs ha) Finset.subset_union_right (hd.mono (by simp)) trivial

end Silmaril.SSA.QuotientIteration.Proofs
