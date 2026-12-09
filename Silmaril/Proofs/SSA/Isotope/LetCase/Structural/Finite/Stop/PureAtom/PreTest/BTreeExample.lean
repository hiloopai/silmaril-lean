module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeRead
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.ShapeReplyExample

/-! # Proofs: re-testing a slot after a nested reply -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeExample

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreTest
open PreGenExample (Lv N)
open PreTestShapeReplyExample (R rtrg Sig Δa Γp va vz shp Δa_atomic ok_not own_tag)

set_option backward.isDefEq.respectTransparency false

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa

theorem retW_tl {n : Nat} {Γ : BoundCtx (Ty Unit) n} : ∀ σ : Shape N, (retW (Γ := Γ) σ).TLeaves
  | .atom _ => trivial

theorem cont_tl {pl pr : BT Γp} (hl : pl.TLeaves) (hr : pr.TLeaves) :
    ∀ σ : Shape R, (cont pl pr σ).TLeaves
  | .inl (.pair (.atom _) (.atom _)) => ⟨hl, hr⟩
  | .inr .unit => trivial

theorem tree_tl (l : Lv) {c₁ e₁ e₂ c₂ : BT Γp} (h₁ : c₁.TLeaves) (h₂ : e₁.TLeaves)
    (h₃ : e₂.TLeaves) (h₄ : c₂.TLeaves) : (tree l c₁ e₁ e₂ c₂).TLeaves :=
  ⟨cont_tl h₁ h₂, cont_tl h₃ h₄⟩

/-- **An effect change on a contradictory branch is irrelevant**, derivably: both
trees split on `a` with the re-test pruned through the request to the same
trees. -/
theorem contra_equiv_proof (l m : Lv) :
    Equiv TEff.pure Γ₀ Δa (base l m).term (contra l m).term N := by
  have e1 := BTree.split_equiv 0 rfl (base l m)
    (tree_tl l retW_tl trivial trivial trivial)
  have e2 := BTree.split_equiv 0 rfl (contra l m)
    (tree_tl l retW_tl retW_tl trivial trivial)
  have heq : (BTree.test 0 rfl ((base l m).pruneSlot 0 true)
      ((base l m).pruneSlot 0 false)).term =
      (BTree.test 0 rfl ((contra l m).pruneSlot 0 true) ((contra l m).pruneSlot 0 false)).term := rfl
  exact e1.trans (heq ▸ e2.symm)

theorem leaf_ok (δ : Code Sig → Bool) (ρ : BoundEnv (CVal Unit Sig) Γp) :
    (Except.ok (ρ 0), (1 : FreeMonoid (CEvent Unit Sig))) ∈
      Tagged.outcomes (trun δ yy.termDer ρ) := by
  change _ ∈ Tagged.outcomes (trun δ (varDerivation (Φ := Sig) (Δ := Γp) (0 : Fin 3) rfl) ρ)
  rw [PreTestProofs.trun_var]
  exact MixedProofs.mem_pure.mpr ⟨rfl, rfl⟩

/-- In the models answering `inr` at `a`, the pair continuations of two trees
whose reachable `inr`-`inr` branches are `c` and `c'` compare as `c` and `c'`. -/
theorem reach_cont {l l' m m' : Lv} {c c' e e' : BT Γp} (ρ : BoundEnv (CVal Unit Sig) Δa)
    (hs : Tagged.outcomes (trun (fun _ => false) (tree l (sz m) yy e c).termDer ρ) ⊆
      Tagged.outcomes (trun (fun _ => false) (tree l' (sz m') yy e' c').termDer ρ)) :
    Tagged.outcomes (trun (fun _ => false) c.termDer (MixedProofs.Shape.cfreshEnv shp ρ 1)) ⊆
      Tagged.outcomes (trun (fun _ => false) c'.termDer (MixedProofs.Shape.cfreshEnv shp ρ 1)) := by
  rw [PreTestProofs.trun_testB, PreTestProofs.trun_testB] at hs
  simp only [Bool.false_eq_true, ite_false] at hs
  have hc := PreTestProofs.request_cancel_reply (G := Empty) (gsrc := fun e => e.elim)
    (gtrg := fun e => e.elim) (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg)
    (a₀ := ()) (fun _ => false) true l l' va _ _ ρ hs (PreTestProofs.shapeReply shp ρ 1)
  rw [PreTestProofs.trun_body_shape, PreTestProofs.trun_body_shape] at hc
  change Tagged.outcomes (trun (fun _ => false) (BTree.test (Γ := Γp) 2 rfl e c).termDer _) ⊆
    Tagged.outcomes (trun (fun _ => false) (BTree.test (Γ := Γp) 2 rfl e' c').termDer _) at hc
  rw [PreTestProofs.trun_testB, PreTestProofs.trun_testB] at hc
  simp only [Bool.false_eq_true, ite_false] at hc
  exact hc

/-- **The same effect change on a reachable branch is rejected.** -/
theorem reach_not_proof (l l' m m' : Lv) : ¬ Ref (base l m).term (reach l' m').term N := by
  intro h
  let ρ := codeEnv (Φ := Sig) Δa_atomic
  have hc := reach_cont ρ (PreTest.trun_le_of_refinement (fun _ => false) (base l m).termDer
    (reach l' m').termDer h ρ)
  have hm := hc (leaf_ok _ _)
  change _ ∈ Tagged.outcomes (trun _ (.let₁ (.op (f := (TSig.eprim false m' : Sig)) vz.derivation)
    (elimDer N (Γp.snoc N) 0 rfl (fun s => (retW s).termDer.rename (BTree.contRen s)))) _) at hm
  rw [PreTestProofs.trun_requestF] at hm
  exact ok_not hm

/-- **And in the other direction**: the changed tree makes a request the base tree
does not. -/
theorem reach_not'_proof (l l' m m' : Lv) : ¬ Ref (reach l m).term (base l' m').term N := by
  intro h
  let ρ := codeEnv (Φ := Sig) Δa_atomic
  have hc := reach_cont ρ (PreTest.trun_le_of_refinement (fun _ => false) (reach l m).termDer
    (base l' m').termDer h ρ)
  have hm := hc (by
    change _ ∈ Tagged.outcomes (trun _ (.let₁ (.op (f := (TSig.eprim false m : Sig)) vz.derivation)
      (elimDer N (Γp.snoc N) 0 rfl (fun s => (retW s).termDer.rename (BTree.contRen s)))) _)
    rw [PreTestProofs.trun_requestF]
    exact own_tag m _ _)
  change _ ∈ Tagged.outcomes (trun _ (varDerivation (Φ := Sig) (Δ := Γp) (0 : Fin 3) rfl) _) at hm
  rw [PreTestProofs.trun_var] at hm
  cases (MixedProofs.mem_pure.mp hm).1

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeExample
