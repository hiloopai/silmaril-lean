module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.ShapeReply.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Shape.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.ShapeRead

/-! # Proofs: a nested reply `(atom × atom) + unit` -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreTest
open PreGenExample (Lv N)
open PreProdProofs (mem_oeval oeval_mono)
open MixedProofs (mem_pending mem_pure)

set_option backward.isDefEq.respectTransparency false

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T)
local notation "OM" => PreProd.ocodeModel (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Bool ⊕ Unit) (P := TP (fun _ => Lv)) (src := tsrc () (fun _ => N))
  (trg := ttrg rtrg)

theorem Δa_atomic : Atomic Δa := fun i => ⟨(), by fin_cases i; rfl⟩

/-! ## Coherence: each shape's opening of the body is its continuation tree -/

theorem hMpT (m : Lv) {k : Nat} (Γ' : BoundCtx (Ty Unit) k) :
    HasType Sig Γ₀ ((Γ'.snoc N).snoc N) (Mp m k) N :=
  .case (.op (f := (TSig.test : Sig)) .bv) (.let₁ (.op (f := s m) .bv) .bv) .bv

/-- The pair shape `inl (y, z)`: case and pair beta. -/
theorem coh_pair (m : Lv) (r : Tm Empty Sig 4) (hr : HasType Sig Γ₀ (Γp.snoc .unit) r N) :
    Equiv TEff.pure Γ₀ Γp (.case (.inl (.pair (.bv 0) (.bv 1))) (.let₂ (.bv 0) (Mp m 4)) r)
      ((pairTree m).term true) N := by
  have hP : HasType Sig Γ₀ Γp (.pair (.bv 0) (.bv 1)) (.product N N) := .pair .bv .bv
  have hL : HasType Sig Γ₀ (Γp.snoc (.product N N)) (.let₂ (.bv 0) (Mp m 4)) N :=
    .let₂ .bv (hMpT m _)
  have e1 := Equiv.caseBetaL (pureEff := TEff.pure) (B := Ty.unit) hP hL hr
  have e2 := Equiv.letBeta (pureEff := TEff.pure) (.pair .bv .bv) hP hL
  have e3 : Equiv TEff.pure Γ₀ Γp (.let₂ (.pair (.bv 0) (.bv 1)) (Mp m 3))
      (.let₁ (.bv 0) (.let₁ (.bv 2) (Mp m 3))) N := Equiv.pairBeta .bv .bv (hMpT m _)
  have e4 : Equiv TEff.pure Γ₀ Γp (.let₁ (.bv 0) (.let₁ (.bv 2) (Mp m 3)))
      (.let₁ (.bv 1) (Mp m 2)) N := Equiv.letBeta .bv .bv (.let₁ .bv (hMpT m _))
  have e5 : Equiv TEff.pure Γ₀ Γp (.let₁ (.bv 1) (Mp m 2)) ((pairTree m).term true) N :=
    Equiv.letBeta .bv .bv (hMpT m _)
  exact e1.trans (e2.trans (e3.trans (e4.trans e5)))

/-- The unit shape `inr ()`: case and let beta; no atom slot is added. -/
theorem coh_unit (m : Lv) (r : Tm Empty Sig 2) (hr : HasType Sig Γ₀ (Δa.snoc .unit) r N) :
    Equiv TEff.pure Γ₀ Δa (.case (.inr .unit) (.let₂ (.bv 0) (Mp m 2)) r) (Tm.instantiate r .unit) N :=
  (Equiv.caseBetaR (pureEff := TEff.pure) (A := .product N N) .unit (.let₂ .bv (hMpT m _)) hr).trans
    (Equiv.letBeta .unit .unit hr)

theorem top_coherent (l m : Lv) : (top l m).Coherent := by
  change ∀ σ : Shape R, Equiv TEff.pure Γ₀ (σ.extend Δa).2 (σ.open Δa (body m eA))
    (next m unitTree σ).term N ∧ (next m unitTree σ).Coherent
  intro σ
  match σ with
  | .inl (.pair (.atom _) (.atom _)) => exact ⟨coh_pair m (.bv 3) .bv, trivial⟩
  | .inr .unit => exact ⟨coh_unit m (.bv 1) .bv, trivial⟩

theorem topU_coherent (l m : Lv) : (topU l m).Coherent := by
  change ∀ σ : Shape R, Equiv TEff.pure Γ₀ (σ.extend Δa).2 (σ.open Δa (body m (eS m)))
    (next m (unitReq m) σ).term N ∧ (next m (unitReq m) σ).Coherent
  intro σ
  match σ with
  | .inl (.pair (.atom _) (.atom _)) =>
    exact ⟨coh_pair m (.let₁ (.op (s m) (.bv 3)) (.bv 0)) (.let₁ (.op .bv) .bv), trivial⟩
  | .inr .unit => exact ⟨coh_unit m (.let₁ (.op (s m) (.bv 1)) (.bv 0)) (.let₁ (.op .bv) .bv), trivial⟩

theorem next_aligned (m m' : Lv) (u u' : SK Δa) :
    ∀ σ : Shape R, GTree.Aligned (next m u σ) (next m' u' σ)
  | .inl (.pair (.atom _) (.atom _)) => .skel _ _
  | .inr .unit => .skel _ _

theorem top_aligned (l l' m m' : Lv) : GTree.Aligned (top l m) (top l' m') :=
  .req true l l' va va _ _ (next m unitTree) (next m' unitTree) (next_aligned m m' _ _)

/-! ## Request outcomes at this signature -/

theorem bind_mono_label {k : Bool} {l l' : Lv} (hl : l ≤ l') (c : CVal Unit Sig N) {B : Type}
    (F G : CVal Unit Sig (rtrg k) → CObs Unit Sig B)
    (hFG : ∀ y, Tagged.outcomes (F y) ⊆ Tagged.outcomes (G y)) :
    Tagged.outcomes (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim k l : Sig) c >>= F) ⊆
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim k l' : Sig) c >>= G) := by
  rintro ⟨x, w⟩ hm
  rcases Tagged.mem_bind.mp hm with ⟨t, ht, hmem⟩ | ⟨y, u, v, hy, hv, huv⟩
  · exact Tagged.mem_bind.mpr
      (.inl ⟨t, ht, oeval_mono (k := Sum.inl k) (p := l) (q := l') hl c hmem⟩)
  · exact Tagged.mem_bind.mpr
      (.inr ⟨y, u, v, oeval_mono (k := Sum.inl k) (p := l) (q := l') hl c hy, hFG y hv, huv⟩)

theorem tag_le {k : Bool} {l l' : Lv} {c c' : CVal Unit Sig N} {B : Type}
    {F : CVal Unit Sig (rtrg k) → CObs Unit Sig B}
    (h : (Except.error ⟨(TSig.eprim k l : Sig), c⟩, (1 : FreeMonoid (CEvent Unit Sig))) ∈
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim k l' : Sig) c' >>= F)) :
    l ≤ l' :=
  (PreTestProofs.tag_same (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
    (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()) h).1

theorem ok_not {k : Bool} {l : Lv} {c : CVal Unit Sig N} {B : Type}
    {F : CVal Unit Sig (rtrg k) → CObs Unit Sig B} {x : B}
    (h : (Except.ok x, (1 : FreeMonoid (CEvent Unit Sig))) ∈
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim k l : Sig) c >>= F)) :
    False :=
  PreTestProofs.ok_not_req (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
    (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()) h

theorem own_tag {k : Bool} (l : Lv) (c : CVal Unit Sig N) {B : Type}
    (F : CVal Unit Sig (rtrg k) → CObs Unit Sig B) :
    (Except.error ⟨(TSig.eprim k l : Sig), c⟩, (1 : FreeMonoid (CEvent Unit Sig))) ∈
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim k l : Sig) c >>= F) :=
  Tagged.mem_bind.mpr (.inl ⟨_, rfl, mem_oeval.mpr ⟨l, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩)

/-! ## Runs -/

theorem trun_top (δ : Code Sig → Bool) (l m : Lv) {e : Tm Empty Sig 3}
    (de : Derivation Sig Γ₀ ((Δa.snoc R).snoc .unit) e N) (u : SK Δa)
    (ρ : BoundEnv (CVal Unit Sig) Δa) :
    trun δ (GTree.req true l va (dBody m de) (next m u)).termDer ρ =
      (Isotope.Semantics.InstructionModel.eval OM (r l) (va.eval ρ) >>= fun x =>
        trun δ (dBody m de) (ρ.snoc x)) :=
  PreTestProofs.trun_requestF δ true l va (dBody m de) ρ

theorem trun_body_unitA (δ : Code Sig → Bool) (m : Lv) (ρ : BoundEnv (CVal Unit Sig) Δa) :
    trun δ (dBody m dA) (ρ.snoc (Sum.inr PUnit.unit : CVal Unit Sig R)) =
      (pure (ρ 0) : CObs Unit Sig (CVal Unit Sig N)) := by
  rw [PreTestProofs.trun_case, PreTestProofs.trun_bv, pure_bind]
  rfl

theorem trun_body_unitS (δ : Code Sig → Bool) (m : Lv) (ρ : BoundEnv (CVal Unit Sig) Δa) :
    trun δ (dBody m (dS m)) (ρ.snoc (Sum.inr PUnit.unit : CVal Unit Sig R)) =
      (Isotope.Semantics.InstructionModel.eval OM (s m) (ρ 0) >>= fun w =>
        (pure w : CObs Unit Sig (CVal Unit Sig N))) := by
  rw [PreTestProofs.trun_case, PreTestProofs.trun_bv, pure_bind]
  exact PreTestProofs.trun_requestF δ false m vU _ _

/-- At the pair reply `inl (y, z)`, in the model answering `true`, the body tests
`y` and requests `s` on `z`. -/
theorem trun_body_pair (m : Lv) {e : Tm Empty Sig 3}
    (de : Derivation Sig Γ₀ ((Δa.snoc R).snoc .unit) e N) (ρ : BoundEnv (CVal Unit Sig) Δa)
    (y z : Code Sig) :
    trun (fun _ => true) (dBody m de) (ρ.snoc (Sum.inl (y, z) : CVal Unit Sig R)) =
      (Isotope.Semantics.InstructionModel.eval OM (s m) z >>= fun w =>
        (pure w : CObs Unit Sig (CVal Unit Sig N))) := by
  rw [PreTestProofs.trun_case, PreTestProofs.trun_bv, pure_bind]
  change trun _ (.let₂ (.bv (ι := 0)) (dMp m)) _ = _
  rw [PreTestProofs.trun_let₂, PreTestProofs.trun_bv, pure_bind, PreTestProofs.trun_case]
  change ((trun _ (Derivation.bv (Φ := Sig) (Γ := Γ₀) (β := Δ5) (ι := 1)) _ >>= fun c =>
    Isotope.Semantics.InstructionModel.eval (testModel (fun _ => true)) (TSig.test : Sig) c) >>= _) = _
  rw [PreTestProofs.trun_bv, pure_bind, PreTestProofs.tag_eval_test, pure_bind]
  exact PreTestProofs.trun_requestF _ false m vM _ _

/-- A label order inside the pair branch refines the body. -/
theorem body_ref {m m' : Lv} (hm : m ≤ m') :
    Ref (Δa.snoc R) (body m eA) (body m' eA) N := by
  have ht : HasType Sig Γ₀ Δ5 (.op (TSig.test : Sig) (.bv 1)) (.coprod .unit .unit) := .op .bv
  have hp : HasType Sig Γ₀ (Δ5.snoc .unit) (.op (s m) (.bv 1)) N := .op .bv
  have hq : HasType Sig Γ₀ (Δ5.snoc .unit) (.op (s m') (.bv 1)) N := .op .bv
  have mp : Ref Δ5 (Mp m 3) (Mp m' 3) N :=
    Refinement.case (Refinement.refl ht)
      (Refinement.let₁ (.primitive (Or.inl ⟨false, m, m', .bv 1, hm, rfl, rfl⟩) hp hq)
        (Refinement.refl .bv))
      (Refinement.refl .bv)
  exact Refinement.case (Refinement.refl .bv) (Refinement.let₂ (Refinement.refl .bv) mp)
    (Refinement.refl .bv)

/-! ## The regression -/

/-- **The nested reply `(atom × atom) + unit`.** -/
theorem top_iff_proof (l l' m m' : Lv) :
    Ref Δa (top l m).term (top l' m').term N ↔ l ≤ l' ∧ m ≤ m' := by
  constructor
  · intro h
    let ρ := codeEnv (Φ := Sig) Δa_atomic
    have hs := PreTest.trun_le_of_refinement (fun _ => true) (top l m).termDer
      (top l' m').termDer h ρ
    have hs' := hs
    rw [trun_top, trun_top] at hs'
    refine ⟨tag_le (hs' (own_tag l _ _)), ?_⟩
    have hc := PreTest.request_cancel_reply (G := Empty) (gsrc := fun e => e.elim)
      (gtrg := fun e => e.elim) (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg)
      (a₀ := ()) (fun _ => true) true l l' va (dBody m dA) (dBody m' dA) ρ hs
      (Sum.inl ((Code.input 5 : Code Sig), (Code.input 6 : Code Sig)))
    rw [trun_body_pair, trun_body_pair] at hc
    exact tag_le (hc (own_tag (k := false) m _ _))
  · rintro ⟨hl, hm⟩
    refine (gtree_iff Δa_atomic (top_aligned l l' m m') (top_coherent l m)
      (top_coherent l' m')).mpr fun δ => ?_
    rw [trun_top, trun_top]
    exact bind_mono_label hl _ _ _ fun x =>
      PreTest.trun_le_of_refinement δ (dBody m dA) (dBody m' dA) (body_ref hm) _

/-- **A changed reachable branch is rejected**: the unit branch must not
request. -/
theorem topU_proof (l l' m m' : Lv) : ¬ Ref Δa (top l m).term (topU l' m').term N := by
  intro h
  let ρ := codeEnv (Φ := Sig) Δa_atomic
  have hs := PreTest.trun_le_of_refinement (fun _ => true) (top l m).termDer
    (topU l' m').termDer h ρ
  have hc := PreTest.request_cancel_reply (G := Empty) (gsrc := fun e => e.elim)
    (gtrg := fun e => e.elim) (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg)
    (a₀ := ()) (fun _ => true) true l l' va (dBody m dA) (dBody m' (dS m')) ρ hs
    (Sum.inr PUnit.unit)
  rw [trun_body_unitA, trun_body_unitS] at hc
  exact ok_not (hc (mem_pure.mpr ⟨rfl, rfl⟩))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample
