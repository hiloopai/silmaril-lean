module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.OperandExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Norm.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTreeReqExample

/-! # Proofs: effectful operands

The keyed trees are computed (`rfl`) from the hand-written terms; the
comparisons go through `kterm_iff_norm`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeOperandExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreTest
open PreProd (PrSig)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (rtrg Δa)
open PreTestKTreeReqExample (Sig KT va ga own_tag)
open PreTestKTreeNormExample (σa)
open PreTestKTreeCtxExample (ret)
open PreTestBTreeNormExample (Δa_atom)
open MixedProofs (mem_pure)

set_option backward.isDefEq.respectTransparency false

local notation "T" => tTheory (G := Unit) (gsrc := fun _ => N)
  (gtrg := fun _ => PreProd.PTy.atom ()) (K := Bool) (P := fun _ => Lv) (src := fun _ => N)
  (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa
local notation "OM" => PreProd.ocodeModel (G := Unit) (gsrc := fun _ => N)
  (gtrg := fun _ => PreProd.PTy.atom ()) (K := Bool ⊕ Unit) (P := TP (fun _ => Lv))
  (src := tsrc () (fun _ => N)) (trg := ttrg rtrg)


/-! ## The computed keyed trees -/

theorem knorm_t_proof (l m : Lv) : (KTree.knorm (dt l m) σa).term = (TT l m).term := rfl
theorem knorm_u_proof (l m : Lv) : (KTree.knorm (du l m) σa).term = (TT l m).term := rfl
theorem knorm_tE_proof (l m : Lv) : (KTree.knorm (dtE l m) σa).term = (TE l m).term := rfl
theorem knorm_tS_proof (l m : Lv) : (KTree.knorm (dtS l m) σa).term = (TS l m).term := rfl
theorem knorm_tP_proof (m m' : Lv) : (KTree.knorm (dtP m m') σa).term = (TPair m m').term := rfl
theorem knorm_uP_proof (m m' : Lv) : (KTree.knorm (duP m m') σa).term = (TPair m m').term := rfl

/-! ## Accepted: the explicit let-bound forms -/

theorem t_u_proof (l m : Lv) : Ref (t l m) (u l m) N ∧ Ref (u l m) (t l m) N := by
  rw [kterm_iff_norm Δa_atom (dt l m) (du l m), kterm_iff_norm Δa_atom (du l m) (dt l m)]
  change Ref (KTree.knorm (dt l m) σa).term (KTree.knorm (du l m) σa).term N ∧
    Ref (KTree.knorm (du l m) σa).term (KTree.knorm (dt l m) σa).term N
  rw [knorm_t_proof, knorm_u_proof]
  exact ⟨Refinement.refl (TT l m).termDer.toHasType, Refinement.refl (TT l m).termDer.toHasType⟩

theorem tP_uP_proof (m m' : Lv) : Ref (tP m m') (uP m m') N ∧ Ref (uP m m') (tP m m') N := by
  rw [kterm_iff_norm Δa_atom (dtP m m') (duP m m'), kterm_iff_norm Δa_atom (duP m m') (dtP m m')]
  change Ref (KTree.knorm (dtP m m') σa).term (KTree.knorm (duP m m') σa).term N ∧
    Ref (KTree.knorm (duP m m') σa).term (KTree.knorm (dtP m m') σa).term N
  rw [knorm_tP_proof, knorm_uP_proof]
  exact ⟨Refinement.refl (TPair m m').termDer.toHasType,
    Refinement.refl (TPair m m').termDer.toHasType⟩

/-! ## Rejected: an earlier request, and a swapped operand -/

theorem trun_reqS (δ : Code Sig → Bool) {n : Nat} {Γ : BoundCtx (Ty Unit) n} (m : Lv)
    (v : Free Sig false Γ N) (next : (s : Shape N) → KT (s.extend Γ).2)
    (ρ : BoundEnv (CVal Unit Sig) Γ) :
    trun δ (KTree.req false m v next).termDer ρ =
      (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim false m : Sig) (v.eval ρ) >>= fun x =>
        trun δ (elimDer N (Γ.snoc N) 0 rfl (fun s => (next s).termDer.rename (BTree.contRen s)))
          (ρ.snoc x)) :=
  PreTestProofs.trun_requestF δ false m v _ ρ

/-- **An observable request before the first one is rejected.** Cancelling the
common first request `s_m(a)` at its canonical fresh reply, `t` continues with
the test of `g(x)`, which a model answering `inr` everywhere takes to the pure
result `a`, while `tE` requests `s_m(a)` again. -/
theorem t_tE_not_proof (l m l' m' : Lv) : ¬ Ref (t l m) (tE l' m') N := by
  rw [kterm_iff_norm Δa_atom (dt l m) (dtE l' m')]
  change ¬ Ref (KTree.knorm (dt l m) σa).term (KTree.knorm (dtE l' m') σa).term N
  rw [knorm_t_proof, knorm_tE_proof]
  intro h
  let δ : Code Sig → Bool := fun _ => false
  let ρ := codeEnv (Φ := Sig) Δa_atom
  have hs := trun_le_of_refinement δ (TT l m).termDer (TE l' m').termDer h ρ
  have hc := PreTestProofs.cancel_reqK δ false m m' va _ _ ρ 1 hs (.atom ())
  change Tagged.outcomes (trun δ (TX l (Γ := Δa.snoc N) 0 1 rfl rfl).termDer _) ⊆
    Tagged.outcomes (trun δ (KTree.req false m' (.var 1 () rfl)
      (atomK (TX l' (Γ := (Δa.snoc N).snoc N) 0 2 rfl rfl))).termDer _) at hc
  rw [KTree.trun_test, trun_reqS] at hc
  simp only [δ, Bool.false_eq_true, ite_false] at hc
  have hr : ∀ ρ' : BoundEnv (CVal Unit Sig) (Δa.snoc N),
      trun (fun _ => false) (ret (Γ := Δa.snoc N) 1 rfl).termDer ρ' = pure (cast rfl (ρ' 1)) :=
    fun ρ' => PreTestProofs.trun_var _ 1 rfl ρ'
  rw [hr] at hc
  have hm := hc (mem_pure.mpr ⟨rfl, rfl⟩)
  exact PreTestProofs.ok_not_req (G := Unit) (gsrc := fun _ => N)
    (gtrg := fun _ => PreProd.PTy.atom ()) (K := Bool) (P := fun _ => Lv) (src := fun _ => N)
    (trg := rtrg) (a₀ := ()) hm

/-- **A swapped operand is rejected.** `t` first requests `s_m` on the input
`a`, `tS` on the generator result `g(a)`: the pending call of `t` names the
input code, which no call of `tS` does (generator codes are never input codes). -/
theorem t_tS_not_proof (l m l' m' : Lv) : ¬ Ref (t l m) (tS l' m') N := by
  rw [kterm_iff_norm Δa_atom (dt l m) (dtS l' m')]
  change ¬ Ref (KTree.knorm (dt l m) σa).term (KTree.knorm (dtS l' m') σa).term N
  rw [knorm_t_proof, knorm_tS_proof]
  intro h
  let ρ := codeEnv (Φ := Sig) Δa_atom
  have hs := trun_le_of_refinement (fun _ => true) (TT l m).termDer (TS l' m').termDer h ρ
  rw [trun_reqS, trun_reqS] at hs
  have hc := (PreTestProofs.tag_same (G := Unit) (gsrc := fun _ => N)
    (gtrg := fun _ => PreProd.PTy.atom ()) (K := Bool) (P := fun _ => Lv) (src := fun _ => N)
    (trg := rtrg) (a₀ := ()) (hs (own_tag (k := false) m (va.eval ρ) _))).2
  exact KTree.gen_code_ne_input (PrSig.gen () : Sig) rfl _ _ va ρ 0 (hc.symm.trans rfl)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeOperandExample
