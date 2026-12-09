module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.SumReply.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Opaque.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Opaque

/-! # Proofs: requests with a sum reply -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestSumReplyExample

open LocallyNameless (Derivation Refinement Tm)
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
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa
local notation "OM" => PreProd.ocodeModel (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Bool ⊕ Unit) (P := TP (fun _ => Lv)) (src := tsrc () (fun _ => N))
  (trg := ttrg rtrg)

theorem Δa_atomic : Atomic Δa := fun i => ⟨(), by fin_cases i; rfl⟩

/-! ## Request outcomes at this signature -/

/-- A lower label with included continuations has fewer outcomes. -/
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

/-- Reply cancellation at this signature. -/
theorem cancel {k : Bool} (l l' : Lv) (c : CVal Unit Sig N) {B : Type}
    (F G : CVal Unit Sig (rtrg k) → CObs Unit Sig B)
    (h : Tagged.outcomes (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim k l : Sig) c >>= F) ⊆
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim k l' : Sig) c >>= G))
    (y : CVal Unit Sig (rtrg k)) : Tagged.outcomes (F y) ⊆ Tagged.outcomes (G y) :=
  PreTestProofs.bind_cancelG (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
    (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()) k l l' c F G h y

/-- A pending tag of label `l` in a request of label `l'` gives `l ≤ l'`. -/
theorem tag_le {k : Bool} {l l' : Lv} {c c' : CVal Unit Sig N} {B : Type}
    {F : CVal Unit Sig (rtrg k) → CObs Unit Sig B}
    (h : (Except.error ⟨(TSig.eprim k l : Sig), c⟩, (1 : FreeMonoid (CEvent Unit Sig))) ∈
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim k l' : Sig) c' >>= F)) :
    l ≤ l' :=
  (PreTestProofs.tag_same (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
    (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()) h).1

/-- A request never returns without logging its exchange. -/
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

/-- The run of a sum-reply node: one request, then its tag selects the branch. -/
theorem trun_reqS (δ : Code Sig → Bool) (l : Lv) (L R : SK Δy) (ρ : BoundEnv (CVal Unit Sig) Δa) :
    trun δ ((Skel.reqS true l l va () () rfl L R : SK Δa).termDer true) ρ =
      (Isotope.Semantics.InstructionModel.eval OM (r l) (va.eval ρ) >>= fun y =>
        Sum.elim (fun y' => trun δ (L.termDer true) (ρ.snoc y'))
          (fun z => trun δ (R.termDer true) (ρ.snoc z)) y) :=
  PreTestProofs.trun_requestS δ true l va rfl (L.termDer true) (R.termDer true) ρ

theorem trun_more (δ : Code Sig → Bool) (m : Lv) (ρ : BoundEnv (CVal Unit Sig) Δy) :
    trun δ ((more m).termDer true) ρ =
      (Isotope.Semantics.InstructionModel.eval OM (s m) (vy.eval ρ) >>= fun w =>
        trun δ ((ret0 : SK (Δy.snoc N)).termDer true) (ρ.snoc w)) :=
  PreTestProofs.trun_requestF δ false m vy _ ρ

theorem trun_ret0 (δ : Code Sig → Bool) {n : Nat} {Γ : BoundCtx (Ty Unit) n}
    (ρ : BoundEnv (CVal Unit Sig) (Γ.snoc N)) :
    trun δ ((ret0 : SK (Γ.snoc N)).termDer true) ρ = (pure (ρ 0) : CObs Unit Sig (CVal Unit Sig N)) :=
  PreTestProofs.trun_var δ 0 rfl ρ

theorem trun_moreX (δ : Code Sig → Bool) (m : Lv)
    (ρ : BoundEnv (CVal Unit Sig) ((Δa.snoc (.coprod N N)).snoc N)) :
    trun δ (dMoreX m) ρ =
      (Isotope.Semantics.InstructionModel.eval OM (s m) (vx.eval ρ) >>= fun w =>
        trun δ (Derivation.bv (Φ := Sig) (Γ := Γ₀)
          (β := ((Δa.snoc (.coprod N N)).snoc N).snoc (rtrg false)) (ι := 0)) (ρ.snoc w)) :=
  PreTestProofs.trun_requestF δ false m vx _ ρ

/-- The run of an opaque leaf that binds the sum reply whole and cases on it. -/
theorem trun_caseLeaf (δ : Code Sig → Bool) (l : Lv) {tl tr : Tm Empty Sig 3}
    (dl : Derivation Sig Γ₀ ((Δa.snoc (.coprod N N)).snoc N) tl N)
    (dr : Derivation Sig Γ₀ ((Δa.snoc (.coprod N N)).snoc N) tr N)
    (ρ : BoundEnv (CVal Unit Sig) Δa) :
    trun δ (.let₁ (.op (f := r l) va.derivation) (.case (A := N) (B := N) (.bv (ι := 0)) dl dr)) ρ =
      (Isotope.Semantics.InstructionModel.eval OM (r l) (va.eval ρ) >>= fun y =>
        Sum.elim (fun y' => trun δ dl ((ρ.snoc y).snoc y'))
          (fun z => trun δ dr ((ρ.snoc y).snoc z)) y) := by
  refine (PreTestProofs.trun_requestF δ true l va _ ρ).trans ?_
  congr 1
  funext y
  rw [PreTestProofs.trun_case, PreTestProofs.trun_bv, pure_bind]
  rfl

theorem trun_viaX (δ : Code Sig → Bool) (l m : Lv) (ρ : BoundEnv (CVal Unit Sig) Δa) :
    trun δ (dViaX l m) ρ =
      (Isotope.Semantics.InstructionModel.eval OM (r l) (va.eval ρ) >>= fun y =>
        Sum.elim (fun y' => trun δ (dMoreX m) ((ρ.snoc y).snoc y'))
          (fun z => trun δ (Derivation.bv (Φ := Sig) (Γ := Γ₀)
            (β := (Δa.snoc (.coprod N N)).snoc N) (ι := 0)) ((ρ.snoc y).snoc z)) y) :=
  trun_caseLeaf δ l _ _ ρ

theorem trun_viaXSwap (δ : Code Sig → Bool) (l m : Lv) (ρ : BoundEnv (CVal Unit Sig) Δa) :
    trun δ (dViaXSwap l m) ρ =
      (Isotope.Semantics.InstructionModel.eval OM (r l) (va.eval ρ) >>= fun y =>
        Sum.elim (fun y' => trun δ (Derivation.bv (Φ := Sig) (Γ := Γ₀)
            (β := (Δa.snoc (.coprod N N)).snoc N) (ι := 0)) ((ρ.snoc y).snoc y'))
          (fun z => trun δ (dMoreX m) ((ρ.snoc y).snoc z)) y) :=
  trun_caseLeaf δ l _ _ ρ

/-- The additional request's pending tag on the payload. -/
theorem more_tag (m : Lv) (ρ : BoundEnv (CVal Unit Sig) Δy) :
    (Except.error ⟨s m, vy.eval ρ⟩, (1 : FreeMonoid (CEvent Unit Sig))) ∈
      Tagged.outcomes (trun (fun _ => true) ((more m).termDer true) ρ) := by
  rw [trun_more]
  exact own_tag m _ _

theorem more_mono (δ : Code Sig → Bool) {m m' : Lv} (hm : m ≤ m') (ρ : BoundEnv (CVal Unit Sig) Δy) :
    Tagged.outcomes (trun δ ((more m).termDer true) ρ) ⊆
      Tagged.outcomes (trun δ ((more m').termDer true) ρ) := by
  rw [trun_more, trun_more]
  exact bind_mono_label hm _ _ _ fun _ => subset_rfl

/-- The fresh payload `5`, tagged left or right. -/
abbrev inl5 : CVal Unit Sig (rtrg true) := Sum.inl (Code.input 5)
abbrev inr5 : CVal Unit Sig (rtrg true) := Sum.inr (Code.input 5)

/-! ## The regression -/

/-- **One tag triggers an additional request, the other returns.** -/
theorem sched_iff_proof (l l' m m' : Lv) :
    Ref ((sched l m).term true) ((sched l' m').term true) N ↔ l ≤ l' ∧ m ≤ m' := by
  constructor
  · intro h
    let ρ := codeEnv (Φ := Sig) Δa_atomic
    have hs := PreTest.trun_le_of_refinement (fun _ => true) ((sched l m).termDer true)
      ((sched l' m').termDer true) h ρ
    rw [trun_reqS, trun_reqS] at hs
    refine ⟨tag_le (hs (own_tag l _ _)), ?_⟩
    have hc := cancel l l' (va.eval ρ) _ _ hs inl5
    exact tag_le (k := false) (by
      have hm := hc (more_tag m (ρ.snoc (Code.input 5)))
      change _ ∈ Tagged.outcomes (trun (fun _ => true) ((more m').termDer true)
        (ρ.snoc (Code.input 5))) at hm
      rw [trun_more] at hm
      exact hm)
  · rintro ⟨hl, hm⟩
    refine (tree_iff_opaque Δa_atomic (sched l m) (sched l' m')).mpr fun δ => ?_
    rw [trun_reqS, trun_reqS]
    refine bind_mono_label hl _ _ _ fun y => ?_
    rcases y with y | y
    · exact more_mono δ hm _
    · exact subset_rfl

/-- **Swapped branches are rejected.** -/
theorem swapped_proof (l l' m m' : Lv) :
    ¬ Ref ((sched l m).term true) ((swapped l' m').term true) N := by
  intro h
  let ρ := codeEnv (Φ := Sig) Δa_atomic
  have hs := PreTest.trun_le_of_refinement (fun _ => true) ((sched l m).termDer true)
    ((swapped l' m').termDer true) h ρ
  rw [trun_reqS, trun_reqS] at hs
  have hc := cancel l l' (va.eval ρ) _ _ hs inl5
  have hm := hc (more_tag m (ρ.snoc (Code.input 5)))
  change _ ∈ Tagged.outcomes (trun (fun _ => true) ((ret0 : SK Δy).termDer true)
    (ρ.snoc (Code.input 5))) at hm
  rw [trun_ret0] at hm
  cases (mem_pure.mp hm).1

/-- **Changed branch scheduling is rejected**: the right tag must not trigger
the additional request. -/
theorem both_proof (l l' m m' : Lv) :
    ¬ Ref ((sched l m).term true) ((both l' m').term true) N := by
  intro h
  let ρ := codeEnv (Φ := Sig) Δa_atomic
  have hs := PreTest.trun_le_of_refinement (fun _ => true) ((sched l m).termDer true)
    ((both l' m').termDer true) h ρ
  rw [trun_reqS, trun_reqS] at hs
  have hc := cancel l l' (va.eval ρ) _ _ hs inr5
  have m1 : (Except.ok (Code.input 5 : Code Sig), (1 : FreeMonoid (CEvent Unit Sig))) ∈
      Tagged.outcomes (trun (fun _ => true) ((ret0 : SK Δy).termDer true)
        (ρ.snoc (Code.input 5))) := by
    rw [trun_ret0]
    exact mem_pure.mpr ⟨rfl, rfl⟩
  have hm := hc m1
  change _ ∈ Tagged.outcomes (trun (fun _ => true) ((more m').termDer true)
    (ρ.snoc (Code.input 5))) at hm
  rw [trun_more] at hm
  exact ok_not hm

/-- **A sum reply bound whole inside an opaque leaf.** -/
theorem viaX_iff_proof (l l' m m' : Lv) :
    Ref ((sched l m).term true) (viaX l' m') N ↔ l ≤ l' ∧ m ≤ m' := by
  constructor
  · intro h
    let ρ := codeEnv (Φ := Sig) Δa_atomic
    have hs := PreTest.trun_le_of_refinement (fun _ => true) ((sched l m).termDer true)
      (dViaX l' m') h ρ
    rw [trun_reqS, trun_viaX] at hs
    refine ⟨tag_le (hs (own_tag l _ _)), ?_⟩
    have hc := cancel l l' (va.eval ρ) _ _ hs inl5
    have hm := hc (more_tag m (ρ.snoc (Code.input 5)))
    change _ ∈ Tagged.outcomes (trun (fun _ => true) (dMoreX m')
      ((ρ.snoc inl5).snoc (Code.input 5))) at hm
    rw [trun_moreX] at hm
    exact tag_le hm
  · rintro ⟨hl, hm⟩
    refine (tree_term_iff Δa_atomic (sched l m) (dViaX l' m')
      ⟨⟨rfl, trivial⟩, trivial, ⟨⟨rfl, trivial⟩, trivial⟩, trivial⟩).mpr fun δ => ?_
    rw [trun_reqS, trun_viaX]
    refine bind_mono_label hl _ _ _ fun y => ?_
    rcases y with y | y
    · change Tagged.outcomes (trun δ ((more m).termDer true) ((codeEnv Δa_atomic).snoc y)) ⊆
        Tagged.outcomes (trun δ (dMoreX m') (((codeEnv Δa_atomic).snoc (A := Ty.coprod N N) (Sum.inl y)).snoc y))
      rw [trun_more, trun_moreX]
      exact bind_mono_label hm _ _ _ fun w => by
        rw [trun_ret0, PreTestProofs.trun_bv]
        exact subset_rfl
    · change Tagged.outcomes (trun δ ((ret0 : SK Δy).termDer true) ((codeEnv Δa_atomic).snoc y)) ⊆
        Tagged.outcomes (trun δ (Derivation.bv (Φ := Sig) (Γ := Γ₀)
          (β := (Δa.snoc (.coprod N N)).snoc N) (ι := 0))
          (((codeEnv Δa_atomic).snoc (A := Ty.coprod N N) (Sum.inr y)).snoc y))
      rw [trun_ret0, PreTestProofs.trun_bv]
      exact subset_rfl

/-- **The opaque leaf with exchanged branches is rejected.** -/
theorem viaXSwap_proof (l l' m m' : Lv) : ¬ Ref ((sched l m).term true) (viaXSwap l' m') N := by
  intro h
  let ρ := codeEnv (Φ := Sig) Δa_atomic
  have hs := PreTest.trun_le_of_refinement (fun _ => true) ((sched l m).termDer true)
    (dViaXSwap l' m') h ρ
  rw [trun_reqS, trun_viaXSwap] at hs
  have hc := cancel l l' (va.eval ρ) _ _ hs inl5
  have hm := hc (more_tag m (ρ.snoc (Code.input 5)))
  change _ ∈ Tagged.outcomes (trun (fun _ => true) (Derivation.bv (Φ := Sig) (Γ := Γ₀)
    (β := (Δa.snoc (.coprod N N)).snoc N) (ι := 0)) ((ρ.snoc inl5).snoc (Code.input 5))) at hm
  rw [PreTestProofs.trun_bv] at hm
  cases (mem_pure.mp hm).1

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestSumReplyExample
