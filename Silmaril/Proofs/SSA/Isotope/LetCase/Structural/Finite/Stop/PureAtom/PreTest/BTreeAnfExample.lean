module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.AnfExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Norm.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeNorm
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeNormExample

/-! # Proofs: mixed computations in bound positions and scrutinees

The normal forms are computed (`rfl`) from the hand-written terms.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeAnfExample

open LocallyNameless (AbortEquiv Derivation HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreTest
open PreGenExample (Lv N)
open PreTestShapeReplyExample (R rtrg Sig Δa va ok_not)
open PreTestBTreeExample (BT ret retW retW_tl)
open PreTestBTreeOpaqueExample (sa plain)
open PreTestBTreeNormExample (σa Δa_atom u1 du1 norm_u1)

set_option backward.isDefEq.respectTransparency false

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T)
local notation "OM" => PreProd.ocodeModel (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Bool ⊕ Unit) (P := TP (fun _ => Lv)) (src := tsrc () (fun _ => N))
  (trg := ttrg rtrg)

/-! ## The fragment and the computed normal forms -/

theorem t2_frag (m : Lv) : Frag (t2 m) := by simp [Frag, isComp, isValue, TFree]
theorem u2_frag (m : Lv) : Frag (u2 m) := by simp [Frag, isComp, isValue, TFree]
theorem u2bad_frag (m : Lv) : Frag (u2bad m) := by simp [Frag, isComp, isValue, TFree]
theorem t3_frag (l m : Lv) : Frag (t3 l m) := by simp [Frag, isComp, isValue, TFree]

theorem norm_t2 (m : Lv) : (BTree.norm (dt2 m) σa).term = (T2 m).term := rfl
theorem norm_u2 (m : Lv) : (BTree.norm (du2 m) σa).term = (T2 m).term := rfl
theorem norm_u2bad (m : Lv) : (BTree.norm (du2bad m) σa).term = (U2bad m).term := rfl
theorem norm_t3 (l m : Lv) : (BTree.norm (dt3 l m) σa).term = (plain l m).term := rfl

/-- **The computed normal form of `t2`**: test-free leaves, derivably equal. -/
theorem t2_normal (m : Lv) :
    (BTree.norm (dt2 m) σa).TLeaves ∧ AbortEquiv TEff.pure Γ₀ Δa (t2 m) (T2 m).term N := by
  have h := PreTestProofs.norm_spec (dt2 m) (t2_frag m) σa (atomAssign_term Δa_atom)
  rw [norm_t2] at h
  exact h

/-! ## Accepted: hand-written A-normal syntax -/

theorem t2_u2_proof (m : Lv) : Ref Δa (t2 m) (u2 m) N ∧ Ref Δa (u2 m) (t2 m) N := by
  rw [frag_iff_norm (dt2 m) (du2 m) σa (atomAssign_term Δa_atom),
    frag_iff_norm (du2 m) (dt2 m) σa (atomAssign_term Δa_atom), norm_t2, norm_u2]
  exact ⟨Refinement.refl (T2 m).termDer.toHasType, Refinement.refl (T2 m).termDer.toHasType⟩

theorem t3_u1_proof (l m : Lv) : Ref Δa (t3 l m) (u1 l m) N ∧ Ref Δa (u1 l m) (t3 l m) N := by
  rw [frag_iff_norm (dt3 l m) (du1 l m) σa (atomAssign_term Δa_atom),
    frag_iff_norm (du1 l m) (dt3 l m) σa (atomAssign_term Δa_atom), norm_t3, norm_u1]
  exact ⟨Refinement.refl (plain l m).termDer.toHasType,
    Refinement.refl (plain l m).termDer.toHasType⟩

/-! ## Rejected: the second request rescheduled before the test -/

theorem atomCont_tl {n : Nat} {Γ : BoundCtx (Ty Unit) n} {C : BT (Γ.snoc N)} (h : C.TLeaves) :
    ∀ σ : Shape N, (atomCont C σ).TLeaves
  | .atom _ => h

theorem T2_tl (m : Lv) : (T2 m).TLeaves :=
  ⟨⟨retW_tl, trivial⟩, atomCont_tl ⟨retW_tl, trivial⟩⟩

theorem U2bad_tl (m : Lv) : (U2bad m).TLeaves :=
  ⟨⟨retW_tl, trivial⟩, atomCont_tl (atomCont_tl ⟨trivial, trivial⟩)⟩

theorem trun_sreqK (δ : Code Sig → Bool) {n : Nat} {Γ : BoundCtx (Ty Unit) n} (m : Lv)
    (v : Free Sig false Γ N) (next : (σ : Shape N) → BT (σ.extend Γ).2)
    (ρ : Silmaril.Isotope.Semantics.BoundEnv (CVal Unit Sig) Γ) :
    trun δ (BTree.req false m v next).termDer ρ =
      (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim false m : Sig) (v.eval ρ) >>= fun w =>
        trun δ (elimDer N (Γ.snoc N) 0 rfl (fun s => (next s).termDer.rename (BTree.contRen s)))
          (ρ.snoc w)) :=
  PreTestProofs.trun_requestF δ false m v _ ρ

/-- With every test answering `inr`, both trees request `s(a)`; at its reply,
`T2` returns `z` at once, while `U2bad` first requests `s(z)`. -/
theorem T2_U2bad_not (m m' : Lv) : ¬ Ref Δa (T2 m).term (U2bad m').term N := by
  intro h
  have hs := (btree_iff Δa_atom (T2 m) (U2bad m') (T2_tl m) (U2bad_tl m')).mp h (fun _ => false)
  simp only [PreTestProofs.trun_testB, Bool.false_eq_true, ite_false] at hs
  have hc := PreTestProofs.request_cancel_reply (G := Empty) (gsrc := fun e => e.elim)
    (gtrg := fun e => e.elim) (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg)
    (a₀ := ()) (fun _ => false) false m m' va _ _ _ hs
    (PreTestProofs.shapeReply (.atom ()) (codeEnv (Φ := Sig) Δa_atom) 1)
  rw [PreTestProofs.trun_body_shape, PreTestProofs.trun_body_shape] at hc
  change Tagged.outcomes (trun _ (Kz m).termDer _) ⊆
    Tagged.outcomes (trun _ (BTree.req false m' (.var 0 () rfl) (atomCont Kw)).termDer _) at hc
  rw [PreTestProofs.trun_testB] at hc
  simp only [Bool.false_eq_true, ite_false] at hc
  change Tagged.outcomes (trun _ (varDerivation (Φ := Sig) (Δ := Γz) 0 rfl) _) ⊆ _ at hc
  rw [PreTestProofs.trun_var, trun_sreqK] at hc
  exact ok_not (hc (MixedProofs.mem_pure.mpr ⟨rfl, rfl⟩))

theorem t2_u2bad_not_proof (m m' : Lv) : ¬ Ref Δa (t2 m) (u2bad m') N := by
  rw [frag_iff_norm (dt2 m) (du2bad m') σa (atomAssign_term Δa_atom), norm_t2, norm_u2bad]
  exact T2_U2bad_not m m'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeAnfExample
