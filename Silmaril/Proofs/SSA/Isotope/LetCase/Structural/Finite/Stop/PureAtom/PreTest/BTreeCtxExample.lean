module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.CtxExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Ctx.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeOpaqueExample

/-! # Proofs: a composite input context -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeCtxExample

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreTest
open PreGenExample (Lv N)
open PreTestShapeReplyExample (R rtrg Sig Δa Γp shp shu Δa_atomic ok_not own_tag tag_le body eA
  dBody dA)
open PreTestBTreeExample (BT ret retW sz yy retW_tl)
open PreTestBTreeOpaqueExample (contP sy sa sz_ref trun_sreq)

set_option backward.isDefEq.respectTransparency false

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T)

theorem Γp_atomic : Atomic Γp := fun i => ⟨(), by fin_cases i <;> rfl⟩

/-! ## Witnesses -/

theorem contP_tl {pt : BT Γp} {ut : BT Δa} (hp : pt.TLeaves) (hu : ut.TLeaves) :
    ∀ σ : Shape R, (contP pt ut σ).TLeaves
  | .inl (.pair (.atom _) (.atom _)) => hp
  | .inr .unit => hu

theorem pc_tl (m : Lv) : (pc m).TLeaves := ⟨retW_tl, trivial⟩
theorem pcR_tl (m : Lv) : (pcR m).TLeaves := ⟨⟨retW_tl, trivial⟩, trivial⟩
theorem pcY_tl (m : Lv) : (pcY m).TLeaves := ⟨retW_tl, trivial⟩
theorem sa_tl (m : Lv) : (sa m).TLeaves := retW_tl
theorem ret_tl : (ret 0 rfl : BT Δa).TLeaves := trivial

/-- The hand-written `body m eA` is the term built from its shape trees. -/
theorem body_built (m : Lv) : body m eA = BTree.built (contP (pc m) (ret 0 rfl)) := rfl

/-- The alias of the composite input is derivably removed. -/
theorem aliasX_equiv {t : Tm Empty Sig 2} (d : Derivation Sig Γ₀ Γx t N) :
    Equiv TEff.pure Γ₀ Γx (aliasTm t) t N := by
  have e := Equiv.letBeta (pureEff := TEff.pure) .bv (.bv (ι := 0) (β := Γx))
    (d.toHasType.rename toAliasX)
  have h : (t.rename toAliasX.toFun).instantiate (.bv 0) = t := by
    rw [Tm.instantiate, Tm.bsubst_rename]
    conv_rhs => rw [← Tm.bsubst_id t]
    apply Tm.bsubst_congr
    intro i
    fin_cases i <;> rfl
  rw [h] at e
  exact e

theorem shapes_iff {F : (σ : Shape R) → Prop} : (∀ σ, F σ) ↔ F shp ∧ F shu :=
  ⟨fun h => ⟨h shp, h shu⟩, fun h σ => match σ, h with
    | .inl (.pair (.atom ()) (.atom ())), h => h.1
    | .inr .unit, h => h.2⟩

/-- **Opening the composite input**: refinement of the hand-written term against
an aliased built term is refinement of the witnesses of both shapes. -/
theorem body_alias {m : Lv} {pt : BT Γp} {ut : BT Δa} (hp : pt.TLeaves) (hu : ut.TLeaves) :
    Ref Γx (body m eA) (aliasOf pt ut) N ↔
      Ref Γp (pc m).term pt.term N ∧ Ref Δa (ret 0 rfl : BT Δa).term ut.term N :=
  (slot_iff Δa_atomic (dBody m dA) (aliasDerOf pt ut) (contP (pc m) (ret 0 rfl)) (contP pt ut)
    (contP_tl (pc_tl m) ret_tl) (contP_tl hp hu)
    (fun s => by rw [body_built m]; exact .equiv (BTree.built_open _ s))
    (fun s => .equiv ((open_equiv s (aliasX_equiv (BTree.builtDer (contP pt ut)))).trans
      (BTree.built_open _ s)))).trans shapes_iff

theorem alias_body {m : Lv} {pt : BT Γp} {ut : BT Δa} (hp : pt.TLeaves) (hu : ut.TLeaves) :
    Ref Γx (aliasOf pt ut) (body m eA) N ↔
      Ref Γp pt.term (pc m).term N ∧ Ref Δa ut.term (ret 0 rfl : BT Δa).term N :=
  (slot_iff Δa_atomic (aliasDerOf pt ut) (dBody m dA) (contP pt ut) (contP (pc m) (ret 0 rfl))
    (contP_tl hp hu) (contP_tl (pc_tl m) ret_tl)
    (fun s => .equiv ((open_equiv s (aliasX_equiv (BTree.builtDer (contP pt ut)))).trans
      (BTree.built_open _ s)))
    (fun s => by rw [body_built m]; exact .equiv (BTree.built_open _ s))).trans shapes_iff

/-! ## The witnesses compared by `btree_iff` -/

theorem pc_pcR_iff (m m' : Lv) : Ref Γp (pc m).term (pcR m').term N ↔ m ≤ m' := by
  rw [btree_iff Γp_atomic (pc m) (pcR m') (pc_tl m) (pcR_tl m')]
  constructor
  · intro h
    have hs := h (fun _ => true)
    rw [PreTestProofs.trun_testB, PreTestProofs.trun_testB, PreTestProofs.trun_testB] at hs
    simp only [ite_true] at hs
    rw [trun_sreq, trun_sreq] at hs
    exact tag_le (hs (own_tag m _ _))
  · intro hm δ
    rw [PreTestProofs.trun_testB, PreTestProofs.trun_testB, PreTestProofs.trun_testB]
    split_ifs
    · exact PreTest.trun_le_of_refinement δ _ _ (sz_ref hm) _
    · exact fun _ h => h

theorem pcR_pc_iff (m m' : Lv) : Ref Γp (pcR m).term (pc m').term N ↔ m ≤ m' := by
  rw [btree_iff Γp_atomic (pcR m) (pc m') (pcR_tl m) (pc_tl m')]
  constructor
  · intro h
    have hs := h (fun _ => true)
    rw [PreTestProofs.trun_testB, PreTestProofs.trun_testB, PreTestProofs.trun_testB] at hs
    simp only [ite_true] at hs
    rw [trun_sreq, trun_sreq] at hs
    exact tag_le (hs (own_tag m _ _))
  · intro hm δ
    rw [PreTestProofs.trun_testB, PreTestProofs.trun_testB, PreTestProofs.trun_testB]
    split_ifs
    · exact PreTest.trun_le_of_refinement δ _ _ (sz_ref hm) _
    · exact fun _ h => h

/-- The changed component: `s` on `y` against `s` on `z`. -/
theorem pc_pcY_not (m m' : Lv) : ¬ Ref Γp (pc m).term (pcY m').term N := by
  intro h
  have hs := (btree_iff Γp_atomic (pc m) (pcY m') (pc_tl m) (pcY_tl m')).mp h (fun _ => true)
  rw [PreTestProofs.trun_testB, PreTestProofs.trun_testB] at hs
  simp only [ite_true] at hs
  rw [trun_sreq, trun_sreq] at hs
  have e := (PreTestProofs.tag_same (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
    (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ())
    (hs (own_tag m _ _))).2
  change (Code.input 1 : Code Sig) = Code.input 0 at e
  exact absurd (Code.input.inj e) (by decide)

/-- The changed reachable request in the unit shape. -/
theorem ret_sa_not (m' : Lv) : ¬ Ref Δa (ret 0 rfl : BT Δa).term (sa m').term N := by
  intro h
  have hs := (btree_iff Δa_atomic (ret 0 rfl) (sa m') ret_tl (sa_tl m')).mp h (fun _ => true)
  change Tagged.outcomes (trun _ (varDerivation (Φ := Sig) (Δ := Δa) 0 rfl) _) ⊆ _ at hs
  rw [PreTestProofs.trun_var, trun_sreq] at hs
  exact ok_not (hs (MixedProofs.mem_pure.mpr ⟨rfl, rfl⟩))

/-! ## The regression -/

theorem body_uIn_iff_proof (m m' : Lv) : Ref Γx (body m eA) (uIn m') N ↔ m ≤ m' := by
  rw [body_alias (pcR_tl m') ret_tl, pc_pcR_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, Refinement.refl HasType.bv⟩⟩

theorem uIn_body_iff_proof (m m' : Lv) : Ref Γx (uIn m) (body m' eA) N ↔ m ≤ m' := by
  rw [alias_body (pcR_tl m) ret_tl, pcR_pc_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, Refinement.refl HasType.bv⟩⟩

theorem component_not_proof (m m' : Lv) : ¬ Ref Γx (body m eA) (uY m') N := fun h =>
  pc_pcY_not m m' ((body_alias (pcY_tl m') ret_tl).mp h).1

theorem request_not_proof (m m' : Lv) : ¬ Ref Γx (body m eA) (uU m') N := fun h =>
  ret_sa_not m' ((body_alias (pcR_tl m') (sa_tl m')).mp h).2

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeCtxExample
