module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.NormExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Norm.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.OpaqueExample.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeOpaqueExample
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeCtxExample
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeNorm

/-! # Proofs: hand-written mixed terms, normalized

The normal forms are **computed** (`rfl`) from the hand-written terms; no tree
is supplied. They coincide, as terms, with the trees of the earlier examples,
whose comparisons are reused.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeNormExample

open LocallyNameless (AbortEquiv Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open PreTest
open PreGenExample (Lv N)
open PreTestShapeReplyExample (R rtrg Sig Δa Γp shp shu body eA dBody dA own_tag)
open PreTestBTreeExample (BT ret retW_tl)
open PreTestBTreeOpaqueExample (tT plain plainY plainU leafOf alias_equiv tree_leaf_iff
  leaf_tree_iff operand_not branch_not)
open PreTestBTreeCtxExample (Γx pc pcR shapes_iff pc_pcR_iff ret_sa_not Γp_atomic pc_tl)
open PreTestBTreeOpaqueExample (trun_sreq)

set_option backward.isDefEq.respectTransparency false

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T)

/-! ## The computed normal forms -/

theorem norm_t1 (l m : Lv) : (BTree.norm (dt1 l m) σa).term = (tT l m).term := rfl
theorem norm_u1 (l m : Lv) : (BTree.norm (du1 l m) σa).term = (plain l m).term := rfl
theorem norm_u1Y (l m : Lv) : (BTree.norm (du1Y l m) σa).term = (plainY l m).term := rfl
theorem norm_u1U (l m : Lv) : (BTree.norm (du1U l m) σa).term = (plainU l m).term := rfl

theorem t1_frag (l m : Lv) : Frag (t1 l m) := by
  simp [Frag, isComp, isValue, TFree]

/-- **The normal form of `t1`**: a tree with test-free leaves, derivably equal
to the hand-written term. -/
theorem t1_normal (l m : Lv) :
    (BTree.norm (dt1 l m) σa).TLeaves ∧ AbortEquiv TEff.pure Γ₀ Δa (t1 l m) (tT l m).term N := by
  have h := PreTestProofs.norm_spec (dt1 l m) (t1_frag l m) σa (atomAssign_term Δa_atom)
  rw [norm_t1] at h
  exact h

theorem ref_right {t u u' : Tm Empty Sig 1} (h : Equiv TEff.pure Γ₀ Δa u u' N) :
    Ref Δa t u N ↔ Ref Δa t u' N :=
  ⟨fun r => r.trans (Refinement.equiv h), fun r => r.trans (Refinement.equiv h.symm)⟩

theorem ref_left {t t' u : Tm Empty Sig 1} (h : Equiv TEff.pure Γ₀ Δa t t' N) :
    Ref Δa t u N ↔ Ref Δa t' u N :=
  ⟨fun r => (Refinement.equiv h.symm).trans r, fun r => (Refinement.equiv h).trans r⟩

/-! ## Atomic input -/

theorem t1_u1_iff_proof (l l' m m' : Lv) : Ref Δa (t1 l m) (u1 l' m') N ↔ l ≤ l' ∧ m ≤ m' := by
  rw [frag_iff_norm (dt1 l m) (du1 l' m') σa (atomAssign_term Δa_atom), norm_t1, norm_u1]
  exact (ref_right (alias_equiv (plain l' m').termDer).symm).trans (tree_leaf_iff l l' m m')

theorem u1_t1_iff_proof (l l' m m' : Lv) : Ref Δa (u1 l m) (t1 l' m') N ↔ l ≤ l' ∧ m ≤ m' := by
  rw [frag_iff_norm (du1 l m) (dt1 l' m') σa (atomAssign_term Δa_atom), norm_t1, norm_u1]
  exact (ref_left (alias_equiv (plain l m).termDer).symm).trans (leaf_tree_iff l l' m m')

theorem t1_u1Y_not_proof (l l' m m' : Lv) : ¬ Ref Δa (t1 l m) (u1Y l' m') N := by
  rw [frag_iff_norm (dt1 l m) (du1Y l' m') σa (atomAssign_term Δa_atom), norm_t1, norm_u1Y,
    ref_right (alias_equiv (plainY l' m').termDer).symm]
  exact operand_not l l' m m'

theorem t1_u1U_not_proof (l l' m m' : Lv) : ¬ Ref Δa (t1 l m) (u1U l' m') N := by
  rw [frag_iff_norm (dt1 l m) (du1U l' m') σa (atomAssign_term Δa_atom), norm_t1, norm_u1U,
    ref_right (alias_equiv (plainU l' m').termDer).symm]
  exact branch_not l l' m m'

/-! ## Composite input -/

/-- The assignment of each shape of `x`. -/
abbrev σx (s : Shape R) : Assignment Γx (s.extend Δa).2 := openAssign σa s

theorem nb_shp (m : Lv) : (BTree.norm (dBody m dA) (σx shp)).term = (pc m).term := rfl
theorem nb_shu (m : Lv) :
    (BTree.norm (dBody m dA) (σx shu)).term = (ret 0 rfl : BT Δa).term := rfl
theorem nx_shp (m : Lv) : (BTree.norm (duX m) (σx shp)).term = (pcR m).term := rfl
theorem nx_shu (m : Lv) : (BTree.norm (duX m) (σx shu)).term = (ret 0 rfl : BT Δa).term := rfl
theorem nxY_shp (m : Lv) : (BTree.norm (duXY m) (σx shp)).term = (pcRY m).term := rfl
theorem nxU_shu (m : Lv) :
    (BTree.norm (duXU m) (σx shu)).term = (PreTestBTreeOpaqueExample.sa m).term := rfl

/-- The changed component in the pair shape, compared by `btree_iff`. -/
theorem pc_pcRY_not (m m' : Lv) : ¬ Ref Γp (pc m).term (pcRY m').term N := by
  intro h
  have hs := (btree_iff Γp_atomic (pc m) (pcRY m') (pc_tl m)
    ⟨⟨retW_tl, trivial⟩, trivial⟩).mp h (fun _ => true)
  rw [PreTestProofs.trun_testB, PreTestProofs.trun_testB, PreTestProofs.trun_testB] at hs
  simp only [ite_true] at hs
  rw [trun_sreq, trun_sreq] at hs
  have e := (PreTestProofs.tag_same (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
    (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ())
    (hs (own_tag m _ _))).2
  change (Code.input 1 : Code Sig) = Code.input 0 at e
  exact absurd (Code.input.inj e) (by decide)

theorem body_frag (m : Lv) : Frag (body m eA) := by
  simp [Frag, isComp, isValue, TFree]
theorem uX_frag (m : Lv) : Frag (uX m) := by simp [Frag, isComp, isValue, TFree]
theorem uXY_frag (m : Lv) : Frag (uXY m) := by
  simp [Frag, isComp, isValue, TFree]
theorem uXU_frag (m : Lv) : Frag (uXU m) := by
  simp [Frag, isComp, isValue, TFree]

theorem body_uX_iff_proof (m m' : Lv) : Ref Γx (body m eA) (uX m') N ↔ m ≤ m' := by
  rw [frag_slot_iff_norm Δa_atom (dBody m dA) (duX m') (body_frag m) (uX_frag m'), shapes_iff]
  change Ref Γp (BTree.norm (dBody m dA) (σx shp)).term (BTree.norm (duX m') (σx shp)).term N ∧
    Ref Δa (BTree.norm (dBody m dA) (σx shu)).term (BTree.norm (duX m') (σx shu)).term N ↔ _
  rw [nb_shp, nx_shp, nb_shu, nx_shu, pc_pcR_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, Refinement.refl HasType.bv⟩⟩

theorem body_uXY_not_proof (m m' : Lv) : ¬ Ref Γx (body m eA) (uXY m') N := by
  rw [frag_slot_iff_norm Δa_atom (dBody m dA) (duXY m') (body_frag m) (uXY_frag m'), shapes_iff]
  change ¬ (Ref Γp (BTree.norm (dBody m dA) (σx shp)).term (BTree.norm (duXY m') (σx shp)).term N ∧
    _)
  rw [nb_shp, nxY_shp]
  exact fun h => pc_pcRY_not m m' h.1

theorem body_uXU_not_proof (m m' : Lv) : ¬ Ref Γx (body m eA) (uXU m') N := by
  rw [frag_slot_iff_norm Δa_atom (dBody m dA) (duXU m') (body_frag m) (uXU_frag m'), shapes_iff]
  change ¬ (_ ∧
    Ref Δa (BTree.norm (dBody m dA) (σx shu)).term (BTree.norm (duXU m') (σx shu)).term N)
  rw [nb_shu, nxU_shu]
  exact fun h => ret_sa_not m' h.2

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeNormExample
