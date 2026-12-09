module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.AbortExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Norm.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTreeNorm

/-! # Proofs: `abort` behind a non-returning request

The keyed trees are computed (`rfl`); the comparisons go through
`kterm_iff_norm`, cancelling the common request `r_l(a)` at its canonical fresh
pair reply and answering every test `inl`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeAbortExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreTest
open PreGenExample (Lv N)
open PreTestShapeReplyExample (Δa shp)
open PreTestBTreeNormExample (Δa_atom)
open MixedProofs (mem_pure)

set_option backward.isDefEq.respectTransparency false

local notation "T" => tTheory (G := Unit) (gsrc := fun _ => N)
  (gtrg := fun _ => PreProd.PTy.atom ()) (K := Option Bool) (P := fun _ => Lv) (src := fun _ => N)
  (trg := htrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa
local notation "OM" => PreProd.ocodeModel (G := Unit) (gsrc := fun _ => N)
  (gtrg := fun _ => PreProd.PTy.atom ()) (K := Option Bool ⊕ Unit) (P := TP (fun _ => Lv))
  (src := tsrc () (fun _ => N)) (trg := ttrg htrg)

/-! ## The computed keyed trees -/

theorem knorm_t_proof (l m h : Lv) : (KTree.knorm (dt l m h) σa).term = (TT l h).term := rfl
theorem knorm_u_proof (l h : Lv) : (KTree.knorm (du l h) σa).term = (TT l h).term := rfl
theorem knorm_tB_proof (l m h : Lv) : (KTree.knorm (dtB l m h) σa).term = (TB l m h).term := rfl
theorem knorm_tR_proof (l : Lv) : (KTree.knorm (dtR l) σa).term = (TR l).term := rfl

/-! ## Accepted: the unreachable work after `abort` disappears -/

theorem t_u_proof (l m h : Lv) : Ref (t l m h) (u l h) N ∧ Ref (u l h) (t l m h) N := by
  rw [kterm_iff_norm Δa_atom (dt l m h) (du l h), kterm_iff_norm Δa_atom (du l h) (dt l m h)]
  change Ref (KTree.knorm (dt l m h) σa).term (KTree.knorm (du l h) σa).term N ∧
    Ref (KTree.knorm (du l h) σa).term (KTree.knorm (dt l m h) σa).term N
  rw [knorm_t_proof, knorm_u_proof]
  exact ⟨Refinement.refl (TT l h).termDer.toHasType, Refinement.refl (TT l h).termDer.toHasType⟩

/-! ## Runs -/

theorem trun_reqH (δ : Code Sig → Bool) {n : Nat} {Γ : BoundCtx (Ty Unit) n} (k : Option Bool)
    (p : Lv) (v : Free Sig false Γ N) (next : (s : Shape (htrg k)) → KT (s.extend Γ).2)
    (ρ : BoundEnv (CVal Unit Sig) Γ) :
    trun δ (KTree.req k p v next).termDer ρ =
      (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim k p : Sig) (v.eval ρ) >>= fun x =>
        trun δ (elimDer (htrg k) (Γ.snoc (htrg k)) 0 rfl
          (fun s => (next s).termDer.rename (BTree.contRen s))) (ρ.snoc x)) :=
  PreTestProofs.trun_requestF δ k p v _ ρ

/-- A request's own pending call is among its outcomes. -/
theorem own_tagH {k : Option Bool} (p : Lv) (c : CVal Unit Sig N) {B : Type}
    (F : CVal Unit Sig (htrg k) → CObs Unit Sig B) :
    (Except.error ⟨(TSig.eprim k p : Sig), c⟩, (1 : FreeMonoid (CEvent Unit Sig))) ∈
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim k p : Sig) c >>= F) :=
  Tagged.mem_bind.mpr (.inl ⟨_, rfl, PreProdProofs.mem_oeval.mpr ⟨p, le_rfl,
    MixedProofs.mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩)

theorem trun_retY (δ : Code Sig → Bool) (ρ : BoundEnv (CVal Unit Sig) Γp) :
    trun δ (ret (Γ := Γp) 0 rfl).termDer ρ = pure (cast rfl (ρ 0)) :=
  PreTestProofs.trun_var δ 0 rfl ρ

/-- After cancelling `r_l(a)` at its canonical fresh pair reply, with every
test answering `inl`, the runs compare the `inl` branches of the test. -/
theorem cancel_branch {l l' : Lv} {L L' R R' : KT Γp}
    (h : Ref (KTree.req (some true) l va (contR (.test (gOf (.var 0 () rfl)) L R))).term
      (KTree.req (some true) l' va (contR (.test (gOf (.var 0 () rfl)) L' R'))).term N) :
    Tagged.outcomes (trun (fun _ => true) L.termDer
        (MixedProofs.Shape.cfreshEnv shp (codeEnv (Φ := Sig) Δa_atom) 1)) ⊆
      Tagged.outcomes (trun (fun _ => true) L'.termDer
        (MixedProofs.Shape.cfreshEnv shp (codeEnv (Φ := Sig) Δa_atom) 1)) := by
  have hs := trun_le_of_refinement (fun _ => true)
    (KTree.req (some true) l va (contR (.test (gOf (.var 0 () rfl)) L R))).termDer
    (KTree.req (some true) l' va (contR (.test (gOf (.var 0 () rfl)) L' R'))).termDer h
    (codeEnv (Φ := Sig) Δa_atom)
  have hc := PreTestProofs.cancel_reqK (fun _ => true) (some true) l l' va _ _ _ 1 hs shp
  change Tagged.outcomes (trun _ (KTree.test (gOf (.var 0 () rfl)) L R).termDer _) ⊆
    Tagged.outcomes (trun _ (KTree.test (gOf (.var 0 () rfl)) L' R').termDer _) at hc
  rw [KTree.trun_test, KTree.trun_test] at hc
  simpa only [ite_true] using hc

/-! ## Rejected: an observable request moved before the `abort` -/

/-- **Moving an observable request before the `abort` is detected**: in the
aborting branch, `t`'s first pending call is `halt_h(w)`, `tB`'s is `s_m(a)`,
a different operation. -/
theorem t_tB_not_proof (l m h l' m' h' : Lv) : ¬ Ref (t l m h) (tB l' m' h') N := by
  rw [kterm_iff_norm Δa_atom (dt l m h) (dtB l' m' h')]
  change ¬ Ref (KTree.knorm (dt l m h) σa).term (KTree.knorm (dtB l' m' h') σa).term N
  rw [knorm_t_proof, knorm_tB_proof]
  intro hr
  have hc := cancel_branch hr
  rw [trun_reqH, trun_reqH] at hc
  have := PreTestProofs.tag_key (G := Unit) (gsrc := fun _ => N)
    (gtrg := fun _ => PreProd.PTy.atom ()) (K := Option Bool) (P := fun _ => Lv)
    (src := fun _ => N) (trg := htrg) (a₀ := ()) (hc (own_tagH (k := none) h _ _))
  cases this

/-! ## `abort` is neither below nor above a return -/

/-- **`abort` is not bottom**: the aborting branch's pending call `halt_h(w)` is
observable, and a return never makes it. -/
theorem t_tR_not_proof (l m h l' : Lv) : ¬ Ref (t l m h) (tR l') N := by
  rw [kterm_iff_norm Δa_atom (dt l m h) (dtR l')]
  change ¬ Ref (KTree.knorm (dt l m h) σa).term (KTree.knorm (dtR l') σa).term N
  rw [knorm_t_proof, knorm_tR_proof]
  intro hr
  have hc := cancel_branch hr
  rw [trun_reqH, trun_retY] at hc
  have hm := hc (own_tagH (k := none) h _ _)
  rw [mem_pure] at hm
  cases hm.1

/-- **A return is not below an `abort`**: the aborting branch never returns. -/
theorem tR_t_not_proof (l m h l' : Lv) : ¬ Ref (tR l') (t l m h) N := by
  rw [kterm_iff_norm Δa_atom (dtR l') (dt l m h)]
  change ¬ Ref (KTree.knorm (dtR l') σa).term (KTree.knorm (dt l m h) σa).term N
  rw [knorm_tR_proof, knorm_t_proof]
  intro hr
  have hc := cancel_branch hr
  rw [trun_retY, trun_reqH] at hc
  exact PreTestProofs.ok_not_req (G := Unit) (gsrc := fun _ => N)
    (gtrg := fun _ => PreProd.PTy.atom ()) (K := Option Bool) (P := fun _ => Lv) (src := fun _ => N)
    (trg := htrg) (a₀ := ()) (hc (mem_pure.mpr ⟨rfl, rfl⟩))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeAbortExample
