module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.OpaqueExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeOpen
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeExample

/-! # Proofs: a generic request tree against an opaque leaf -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeOpaqueExample

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreTest
open PreGenExample (Lv N)
open PreTestShapeReplyExample (R rtrg Sig Δa Γp va vz shp shu Δa_atomic ok_not own_tag tag_le
  bind_mono_label)
open PreTestBTreeExample (BT ret retW sz tree cont reqR retW_tl cont_tl tree_tl)

set_option backward.isDefEq.respectTransparency false

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T)
local notation "OM" => PreProd.ocodeModel (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Bool ⊕ Unit) (P := TP (fun _ => Lv)) (src := tsrc () (fun _ => N))
  (trg := ttrg rtrg)

/-! ## Test-freeness and the alias -/

theorem tfree_elimAt : ∀ (X : Ty Unit) {m : Nat} (Δ : BoundCtx (Ty Unit) m) (i : Fin m)
    (k : (s : Shape X) → Tm Empty Sig (s.elimCtx Δ).1), (∀ s, TFree (k s)) →
    TFree (elimAt X Δ i k)
  | .base a, _, _, _, _, h => h (.atom a)
  | .unit, _, _, _, _, h => h .unit
  | .empty, _, _, _, _, _ => trivial
  | .coprod A B, _, _, _, _, h =>
    ⟨trivial, tfree_elimAt A _ 0 _ (fun s => h (.inl s)), tfree_elimAt B _ 0 _ (fun s => h (.inr s))⟩
  | .product A B, _, _, _, _, h =>
    ⟨trivial, tfree_elimAt B _ 0 _ (fun s₂ => tfree_elimAt A _ _ _ (fun s₁ => h (.pair s₁ s₂)))⟩

theorem tfree_req {n : Nat} {Γ : BoundCtx (Ty Unit) n} (k : Bool) (p : Lv)
    (v : Free Sig false Γ N) (next : (s : Shape (rtrg k)) → BT (s.extend Γ).2)
    (h : ∀ s, TFree (next s).term) : TFree (BTree.req k p v next).term :=
  ⟨⟨rfl, PreTestProofs.free_tfree v⟩,
    tfree_elimAt _ _ 0 _ (fun s => PreTestProofs.tfree_rename _ _ (h s))⟩

theorem retW_tf {n : Nat} {Γ : BoundCtx (Ty Unit) n} : ∀ σ : Shape N, TFree (retW (Γ := Γ) σ).term
  | .atom _ => trivial

theorem plain_tf (l m : Lv) : TFree (plain l m).term :=
  tfree_req true l va _ (fun σ => match σ with
    | .inl (.pair (.atom _) (.atom _)) => tfree_req false m vz _ retW_tf
    | .inr .unit => trivial)

theorem plainY_tf (l m : Lv) : TFree (plainY l m).term :=
  tfree_req true l va _ (fun σ => match σ with
    | .inl (.pair (.atom _) (.atom _)) => tfree_req false m vy _ retW_tf
    | .inr .unit => trivial)

theorem plainU_tf (l m : Lv) : TFree (plainU l m).term :=
  tfree_req true l va _ (fun σ => match σ with
    | .inl (.pair (.atom _) (.atom _)) => tfree_req false m vz _ retW_tf
    | .inr .unit => tfree_req false m va _ retW_tf)

theorem leafOf_tl (P : BT Δa) (h : TFree P.term) : (leafOf P).TLeaves :=
  ⟨trivial, PreTestProofs.tfree_rename _ _ h⟩

theorem tT_tl (l m : Lv) : (tT l m).TLeaves := tree_tl l retW_tl retW_tl retW_tl retW_tl

/-- The alias is derivably removed. -/
theorem alias_equiv {t : Tm Empty Sig 1} (d : Derivation Sig Γ₀ Δa t N) :
    Equiv TEff.pure Γ₀ Δa (.let₁ (.bv 0) (t.rename toAlias.toFun)) t N := by
  have e := Equiv.letBeta (pureEff := TEff.pure) .bv (.bv (ι := 0) (β := Δa))
    (d.toHasType.rename toAlias)
  have h : (t.rename toAlias.toFun).instantiate (.bv 0) = t := by
    rw [Tm.instantiate, Tm.bsubst_rename]
    conv_rhs => rw [← Tm.bsubst_id t]
    apply Tm.bsubst_congr
    intro i
    fin_cases i
    rfl
  rw [h] at e
  exact e

/-! ## Runs -/

theorem trun_leafOf (δ : Code Sig → Bool) (P : BT Δa) (ρ : BoundEnv (CVal Unit Sig) Δa) :
    trun δ (leafOf P).termDer ρ = trun δ P.termDer ρ :=
  PreTestProofs.trun_of_abortEquiv δ _ _ (.equiv (alias_equiv P.termDer)) ρ

theorem trun_req1 (δ : Code Sig → Bool) (l : Lv) (next : (s : Shape R) → BT (s.extend Δa).2)
    (ρ : BoundEnv (CVal Unit Sig) Δa) :
    trun δ (BTree.req true l va next).termDer ρ =
      (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim true l : Sig) (va.eval ρ) >>= fun x =>
        trun δ (elimDer R (Δa.snoc R) 0 rfl (fun s => (next s).termDer.rename (BTree.contRen s)))
          (ρ.snoc x)) :=
  PreTestProofs.trun_requestF δ true l va _ ρ

theorem trun_sreq (δ : Code Sig → Bool) {n : Nat} {Γ : BoundCtx (Ty Unit) n} (m : Lv)
    (v : Free Sig false Γ N) (ρ : BoundEnv (CVal Unit Sig) Γ) :
    trun δ (BTree.req false m v retW).termDer ρ =
      (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim false m : Sig) (v.eval ρ) >>= fun w =>
        trun δ (elimDer N (Γ.snoc N) 0 rfl (fun s => (retW s).termDer.rename (BTree.contRen s)))
          (ρ.snoc w)) :=
  PreTestProofs.trun_requestF δ false m v _ ρ

/-- The redundant test of `a` before the request selects the same request. -/
theorem trun_tT (δ : Code Sig → Bool) (l m : Lv) (ρ : BoundEnv (CVal Unit Sig) Δa) :
    trun δ (tT l m).termDer ρ = trun δ (reqR l (sz m) (sz m)).termDer ρ := by
  rw [PreTestProofs.trun_testB, ite_self]

/-- In the pair continuation, the redundant re-test of `a` selects `s` on `z`. -/
theorem trun_retest (δ : Code Sig → Bool) (m : Lv) (ρ : BoundEnv (CVal Unit Sig) Γp) :
    trun δ (BTree.test (Γ := Γp) 2 rfl (sz m) (sz m)).termDer ρ = trun δ (sz m).termDer ρ := by
  rw [PreTestProofs.trun_testB, ite_self]

/-! ## Refinements of the continuations -/

theorem retest_equiv (m : Lv) :
    Equiv TEff.pure Γ₀ Γp (sz m).term (BTree.test (Γ := Γp) 2 rfl (sz m) (sz m)).term N :=
  case_insert 2 rfl (sz m).termDer.toHasType

theorem sz_ref {m m' : Lv} (hm : m ≤ m') : Ref Γp (sz m).term (sz m').term N := by
  have hv : HasType Sig Γ₀ Γp vz.term N := vz.derivation.toHasType
  have hp := HasType.op (Φ := Sig) (Γ := Γ₀) (f := (TSig.eprim false m : Sig)) hv
  have hq := HasType.op (Φ := Sig) (Γ := Γ₀) (f := (TSig.eprim false m' : Sig)) hv
  exact Refinement.let₁ (.primitive (Or.inl ⟨false, m, m', vz.term, hm, rfl, rfl⟩) hp hq)
    (Refinement.refl (PreTestProofs.body_hasType (G := Empty) (gsrc := fun e => e.elim)
      (gtrg := fun e => e.elim) (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg)
      (a₀ := ()) (k := false) (retW (Γ := Γp))))

theorem runs_mono {l l' : Lv} (hl : l ≤ l') {next next' : (s : Shape R) → BT (s.extend Δa).2}
    (h : ∀ σ, Ref (σ.extend Δa).2 (next σ).term (next' σ).term N) (δ : Code Sig → Bool)
    (ρ : BoundEnv (CVal Unit Sig) Δa) :
    Tagged.outcomes (trun δ (BTree.req true l va next).termDer ρ) ⊆
      Tagged.outcomes (trun δ (BTree.req true l' va next').termDer ρ) := by
  rw [trun_req1, trun_req1]
  exact bind_mono_label hl _ _ _ fun x =>
    PreTest.trun_le_of_refinement δ _ _ (PreTestProofs.elimAt_refine R _ 0 rfl (fun σ =>
      PreProdProofs.refine_rename_at PreTestProofs.test_renameStable (h σ) (BTree.contRen σ))) _

/-- Cancel the outer request at the canonical reply of shape `σ`. -/
theorem cancel_shape {l l' : Lv} {next next' : (s : Shape R) → BT (s.extend Δa).2}
    (δ : Code Sig → Bool) (ρ : BoundEnv (CVal Unit Sig) Δa) (σ : Shape R)
    (hs : Tagged.outcomes (trun δ (BTree.req true l va next).termDer ρ) ⊆
      Tagged.outcomes (trun δ (BTree.req true l' va next').termDer ρ)) :
    Tagged.outcomes (trun δ (next σ).termDer (MixedProofs.Shape.cfreshEnv σ ρ 1)) ⊆
      Tagged.outcomes (trun δ (next' σ).termDer (MixedProofs.Shape.cfreshEnv σ ρ 1)) := by
  have hc := PreTestProofs.request_cancel_reply (G := Empty) (gsrc := fun e => e.elim)
    (gtrg := fun e => e.elim) (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg)
    (a₀ := ()) δ true l l' va _ _ ρ hs (PreTestProofs.shapeReply σ ρ 1)
  rw [PreTestProofs.trun_body_shape, PreTestProofs.trun_body_shape] at hc
  exact hc

/-! ## The regression -/

/-- **The tree against the opaque leaf.** -/
theorem tree_leaf_iff_proof (l l' m m' : Lv) :
    Ref Δa (tT l m).term (leafOf (plain l' m')).term N ↔ l ≤ l' ∧ m ≤ m' := by
  constructor
  · intro h
    let ρ := codeEnv (Φ := Sig) Δa_atomic
    have hs := PreTest.trun_le_of_refinement (fun _ => true) (tT l m).termDer
      (leafOf (plain l' m')).termDer h ρ
    rw [trun_tT, trun_leafOf] at hs
    have hs' := hs
    rw [trun_req1, trun_req1] at hs'
    refine ⟨tag_le (hs' (own_tag l _ _)), ?_⟩
    have hc := cancel_shape _ ρ shp hs
    change Tagged.outcomes (trun _ (BTree.test (Γ := Γp) 2 rfl (sz m) (sz m)).termDer _) ⊆
      Tagged.outcomes (trun _ (sz m').termDer _) at hc
    rw [trun_retest, trun_sreq, trun_sreq] at hc
    exact tag_le (hc (own_tag m _ _))
  · rintro ⟨hl, hm⟩
    refine (btree_iff Δa_atomic (tT l m) (leafOf (plain l' m')) (tT_tl l m)
      (leafOf_tl _ (plain_tf l' m'))).mpr fun δ => ?_
    rw [trun_tT, trun_leafOf]
    have each : ∀ σ : Shape R, Ref (σ.extend Δa).2 (cont (sz m) (sz m) σ).term
        (contP (sz m') (ret 0 rfl) σ).term N := fun σ => match σ with
      | .inl (.pair (.atom _) (.atom _)) =>
        (Refinement.equiv (retest_equiv m).symm).trans (sz_ref hm)
      | .inr .unit => Refinement.refl HasType.bv
    exact runs_mono hl each δ _

/-- **The opaque leaf against the tree.** -/
theorem leaf_tree_iff_proof (l l' m m' : Lv) :
    Ref Δa (leafOf (plain l m)).term (tT l' m').term N ↔ l ≤ l' ∧ m ≤ m' := by
  constructor
  · intro h
    let ρ := codeEnv (Φ := Sig) Δa_atomic
    have hs := PreTest.trun_le_of_refinement (fun _ => true) (leafOf (plain l m)).termDer
      (tT l' m').termDer h ρ
    rw [trun_tT, trun_leafOf] at hs
    have hs' := hs
    rw [trun_req1, trun_req1] at hs'
    refine ⟨tag_le (hs' (own_tag l _ _)), ?_⟩
    have hc := cancel_shape _ ρ shp hs
    change Tagged.outcomes (trun _ (sz m).termDer _) ⊆
      Tagged.outcomes (trun _ (BTree.test (Γ := Γp) 2 rfl (sz m') (sz m')).termDer _) at hc
    rw [trun_retest, trun_sreq, trun_sreq] at hc
    exact tag_le (hc (own_tag m _ _))
  · rintro ⟨hl, hm⟩
    refine (btree_iff Δa_atomic (leafOf (plain l m)) (tT l' m') (leafOf_tl _ (plain_tf l m))
      (tT_tl l' m')).mpr fun δ => ?_
    rw [trun_tT, trun_leafOf]
    have each : ∀ σ : Shape R, Ref (σ.extend Δa).2 (contP (sz m) (ret 0 rfl) σ).term
        (cont (sz m') (sz m') σ).term N := fun σ => match σ with
      | .inl (.pair (.atom _) (.atom _)) =>
        (sz_ref hm).trans (Refinement.equiv (retest_equiv m'))
      | .inr .unit => Refinement.refl HasType.bv
    exact runs_mono hl each δ _

/-- **A changed operand behind the alias is rejected**: the hidden request `s` is
on `y`, not `z`. -/
theorem operand_not_proof (l l' m m' : Lv) : ¬ Ref Δa (tT l m).term (leafOf (plainY l' m')).term N := by
  intro h
  let ρ := codeEnv (Φ := Sig) Δa_atomic
  have hs := PreTest.trun_le_of_refinement (fun _ => true) (tT l m).termDer
    (leafOf (plainY l' m')).termDer h ρ
  rw [trun_tT, trun_leafOf] at hs
  have hc := cancel_shape _ ρ shp hs
  change Tagged.outcomes (trun _ (BTree.test (Γ := Γp) 2 rfl (sz m) (sz m)).termDer _) ⊆
    Tagged.outcomes (trun _ (sy m').termDer _) at hc
  rw [trun_retest, trun_sreq, trun_sreq] at hc
  have e := (PreTestProofs.tag_same (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
    (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ())
    (hc (own_tag m _ _))).2
  change (Code.input 1 : Code Sig) = Code.input 2 at e
  exact absurd (Code.input.inj e) (by decide)

/-- **A different reachable branch behind the alias is rejected**: the hidden unit
branch makes a request. -/
theorem branch_not_proof (l l' m m' : Lv) : ¬ Ref Δa (tT l m).term (leafOf (plainU l' m')).term N := by
  intro h
  let ρ := codeEnv (Φ := Sig) Δa_atomic
  have hs := PreTest.trun_le_of_refinement (fun _ => true) (tT l m).termDer
    (leafOf (plainU l' m')).termDer h ρ
  rw [trun_tT, trun_leafOf] at hs
  have hc := cancel_shape _ ρ shu hs
  change Tagged.outcomes (trun _ (varDerivation (Φ := Sig) (Δ := Δa) 0 rfl) _) ⊆
    Tagged.outcomes (trun _ (sa m').termDer _) at hc
  rw [PreTestProofs.trun_var, trun_sreq] at hc
  exact ok_not (hc (MixedProofs.mem_pure.mpr ⟨rfl, rfl⟩))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeOpaqueExample
