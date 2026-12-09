module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Valid
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Thms

/-! # Proofs: a request producing a tested atom

For `let x = r_p(x_i) in B`, a run in a test model completes the request with an
arbitrary reply code `y`, logs the exchange, and runs `B` at the reply `y`.

- `trun_tag`: the request's own pending tag fixes the fibre: `p ≤ q`;
- `trun_cancel` (**reply reflection**): inclusion of the runs of the whole terms
  gives inclusion of the runs of the bodies at every reply code `y`, because the
  logged exchange records `y`;
- `prefix_refine`: so the bodies are compared at the canonical codes of the
  extended context, where the reply carries the code `input 0`, distinct from
  every input code. The reply slot is an atom slot of that context, so tests on
  the reply, repeated and below binders, are read back by `PreTest`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig PTy)
open PreProdProofs (mem_oeval oeval_error)
open MixedProofs (mem_pending mem_pure)
open PreTest

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "OM" => PreProd.ocodeModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K ⊕ Unit)
  (P := TP P) (src := tsrc a₀ src) (trg := ttrg trg)
local notation "Qd" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

omit [∀ k, Preorder (P k)] in
private theorem of_mul_ne_one (e : CEvent α Σ') (w : FreeMonoid (CEvent α Σ')) :
    FreeMonoid.of e * w ≠ 1 := by
  intro h
  have := congrArg FreeMonoid.toList h
  simp at this

omit [∀ k, Preorder (P k)] in
private theorem of_mul_inj {e e' : CEvent α Σ'} {w w' : FreeMonoid (CEvent α Σ')}
    (h : FreeMonoid.of e * w = FreeMonoid.of e' * w') : e = e' ∧ w = w' := by
  have := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.cons.injEq] at this
  exact ⟨this.1, by simpa using congrArg FreeMonoid.ofList this.2⟩

/-- The run of a request on an input slot, then a body. -/
theorem trun_request (δ : Code Σ' → Bool) (k : K) (p : P k) (i : Fin n) (hi : Δ.get i = src k)
    {b : Tm Empty Σ' (n + 1)} {A : Ty α} (db : Derivation Σ' Γ₀ (Δ.snoc (trg k)) b A)
    (ρ : BoundEnv (CVal α Σ') Δ) :
    trun δ (.let₁ (.op (f := (TSig.eprim k p : Σ')) (varDerivation i hi)) db) ρ =
      (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim k p : Σ')
        (cast (congrArg (CVal α Σ') hi) (ρ i)) >>= fun y => trun δ db (ρ.snoc y)) := by
  change ((trun δ (varDerivation i hi) ρ >>= _) >>= _) = _
  rw [trun_var, pure_bind]
  rfl

/-- **The request's own tag fixes the fibre.** -/
theorem trun_tag (δ : Code Σ' → Bool) (k : K) (p q : P k) (i : Fin n) (hi : Δ.get i = src k)
    {b c : Tm Empty Σ' (n + 1)} {A : Ty α} (db : Derivation Σ' Γ₀ (Δ.snoc (trg k)) b A)
    (dc : Derivation Σ' Γ₀ (Δ.snoc (trg k)) c A) (ρ : BoundEnv (CVal α Σ') Δ)
    (h : Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim k p : Σ')) (varDerivation i hi)) db) ρ) ⊆
      Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim k q : Σ')) (varDerivation i hi)) dc) ρ)) :
    p ≤ q := by
  have hm := h (by
    rw [trun_request, Tagged.mem_bind]
    exact .inl ⟨_, rfl, mem_oeval.mpr ⟨p, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩)
  rw [trun_request, Tagged.mem_bind] at hm
  rcases hm with ⟨t, ht, hmem⟩ | ⟨y, u, v, hy, _, huv⟩
  · obtain ⟨_, p', hp', hc⟩ := oeval_error hmem
    obtain ⟨hf, _⟩ := CCall.mk.inj ((Except.error.inj ht).trans hc)
    obtain ⟨-, hpp⟩ := PrSig.prim.inj hf
    obtain rfl := eq_of_heq hpp
    exact hp'
  · obtain ⟨e, rfl⟩ := PreProdProofs.oeval_ok hy
    exact (of_mul_ne_one e v huv).elim

/-- **Reply reflection**: the left request's own exchange recovers the right body
at the same reply code. -/
theorem trun_cancel (δ : Code Σ' → Bool) (k : K) (p q : P k) (i : Fin n) (hi : Δ.get i = src k)
    {b c : Tm Empty Σ' (n + 1)} {A : Ty α} (db : Derivation Σ' Γ₀ (Δ.snoc (trg k)) b A)
    (dc : Derivation Σ' Γ₀ (Δ.snoc (trg k)) c A) (ρ : BoundEnv (CVal α Σ') Δ)
    (h : Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim k p : Σ')) (varDerivation i hi)) db) ρ) ⊆
      Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim k q : Σ')) (varDerivation i hi)) dc) ρ))
    (y : CVal α Σ' (trg k)) :
    Tagged.outcomes (trun δ db (ρ.snoc y)) ⊆ Tagged.outcomes (trun δ dc (ρ.snoc y)) := by
  rintro ⟨r, w⟩ hrw
  have hm := h (by
    rw [trun_request, Tagged.mem_bind]
    exact .inr ⟨y, _, w, mem_oeval.mpr ⟨p, le_rfl, mem_pending.mpr (.inr ⟨y, rfl, rfl⟩)⟩,
      hrw, rfl⟩)
  rw [trun_request, Tagged.mem_bind] at hm
  rcases hm with ⟨t, _, hmem⟩ | ⟨y', u, v, hy, hv, huv⟩
  · exact (of_mul_ne_one _ w (oeval_error hmem).1).elim
  · obtain ⟨p', _, hp'⟩ := mem_oeval.mp hy
    rcases mem_pending.mp hp' with ⟨hc, _⟩ | ⟨z, hz, hw⟩
    · cases hc
    · obtain rfl := Except.ok.inj hz
      subst hw
      obtain ⟨he, rfl⟩ := of_mul_inj huv
      have : y' = y := eq_of_heq (CEvent.mk.inj he).2.2
      subst this
      exact hv

omit [∀ k, Preorder (P k)] in
theorem atomic_snoc (hΔ : Atomic Δ) {X : Ty α} (hX : X = .base a₀) : Atomic (Δ.snoc X) :=
  fun i => by
    cases i using Fin.cases with
    | zero => exact ⟨a₀, hX⟩
    | succ j => exact hΔ j

omit [∀ k, Preorder (P k)] in
theorem env_eta {X : Ty α} (ρ : BoundEnv (CVal α Σ') (Δ.snoc X)) :
    ρ = BoundEnv.snoc (fun j => ρ j.succ) (ρ 0) :=
  funext (Fin.cases rfl (fun _ => rfl))

/-- **Readback for a request producing a tested atom.** -/
theorem prefix_refine (hΔ : Atomic Δ) (k : K) (p q : P k) (i : Fin n) (hi : Δ.get i = src k)
    (htrg : trg k = .base a₀) (S : List (Fin (n + 1))) (nd : S.Nodup)
    (hS : ∀ j ∈ S, (Δ.snoc (trg k)).get j = .base a₀) {b c : Tm Empty Σ' (n + 1)} {A : Ty α}
    (hb : TArgs S b) (hc : TArgs S c) (db : Derivation Σ' Γ₀ (Δ.snoc (trg k)) b A)
    (dc : Derivation Σ' Γ₀ (Δ.snoc (trg k)) c A)
    (le : ∀ (δ : Code Σ' → Bool) (ρ : BoundEnv (CVal α Σ') Δ),
      Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim k p : Σ')) (varDerivation i hi)) db) ρ) ⊆
        Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim k q : Σ')) (varDerivation i hi)) dc) ρ)) :
    p ≤ q ∧ Refinement TEff.pure Γ₀ Qd (Δ.snoc (trg k)) b c A := by
  refine ⟨trun_tag (fun _ => true) k p q i hi db dc (codeEnv hΔ) (le _ _), ?_⟩
  have hΔ' := atomic_snoc hΔ htrg
  apply PreTest.refine_of_trun_atomic hΔ' S nd hS hb hc db dc
  intro δ
  rw [env_eta (codeEnv hΔ')]
  exact trun_cancel δ k p q i hi db dc _ (le δ _) _

/-- **Restricted iff for a request producing a tested atom.** -/
theorem prefix_iff (hΔ : Atomic Δ) (k : K) (p q : P k) (i : Fin n) (hi : Δ.get i = src k)
    (htrg : trg k = .base a₀) (S : List (Fin (n + 1))) (nd : S.Nodup)
    (hS : ∀ j ∈ S, (Δ.snoc (trg k)).get j = .base a₀) {b c : Tm Empty Σ' (n + 1)} {A : Ty α}
    (hb : TArgs S b) (hc : TArgs S c) (db : Derivation Σ' Γ₀ (Δ.snoc (trg k)) b A)
    (dc : Derivation Σ' Γ₀ (Δ.snoc (trg k)) c A) :
    Refinement TEff.pure Γ₀ Qd Δ (.let₁ (.op (TSig.eprim k p) (.bv i)) b)
        (.let₁ (.op (TSig.eprim k q) (.bv i)) c) A ↔
      p ≤ q ∧ Refinement TEff.pure Γ₀ Qd (Δ.snoc (trg k)) b c A := by
  constructor
  · intro h
    exact prefix_refine hΔ k p q i hi htrg S nd hS hb hc db dc (fun δ ρ =>
      PreTest.trun_le_of_refinement δ (.let₁ (.op (f := (TSig.eprim k p : Σ')) (varDerivation i hi)) db)
        (.let₁ (.op (f := (TSig.eprim k q : Σ')) (varDerivation i hi)) dc) h ρ)
  · rintro ⟨hpq, hbc⟩
    have hv : HasType Σ' Γ₀ Δ (.bv i) (src k) := hi ▸ .bv
    have ha := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k p : Σ')) hv
    have ha' := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k q : Σ')) hv
    exact (Refinement.let₁ (Refinement.refl ha) hbc).trans
      (Refinement.let₁ (.primitive (Or.inl ⟨k, p, q, .bv i, hpq, rfl, rfl⟩) ha ha')
        (Refinement.refl dc.toHasType))

theorem prefix_iff_valid (hΔ : Atomic Δ) (k : K) (p q : P k) (i : Fin n) (hi : Δ.get i = src k)
    (htrg : trg k = .base a₀) (S : List (Fin (n + 1))) (nd : S.Nodup)
    (hS : ∀ j ∈ S, (Δ.snoc (trg k)).get j = .base a₀) {b c : Tm Empty Σ' (n + 1)} {A : Ty α}
    (hb : TArgs S b) (hc : TArgs S c) (db : Derivation Σ' Γ₀ (Δ.snoc (trg k)) b A)
    (dc : Derivation Σ' Γ₀ (Δ.snoc (trg k)) c A) :
    LetIter.Semantics.Categorical.Ordered.OrderedLocallySmallValidity TEff.pure
        (Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
          (src := src) (trg := trg) (a₀ := a₀)))
        (Morphism.CaseIter.derivation
          (.let₁ (.op (f := (TSig.eprim k p : Σ')) (varDerivation i hi)) db))
        (Morphism.CaseIter.derivation
          (.let₁ (.op (f := (TSig.eprim k q : Σ')) (varDerivation i hi)) dc)) ↔
      p ≤ q ∧ Refinement TEff.pure Γ₀ Qd (Δ.snoc (trg k)) b c A :=
  ⟨fun hv => prefix_refine hΔ k p q i hi htrg S nd hS hb hc db dc
      (fun δ ρ => trun_le_of_valid δ _ _ hv ρ),
    fun h => Ordered.valid_of_refinement TEff.pure
      ((prefix_iff hΔ k p q i hi htrg S nd hS hb hc db dc).2 h) _ _⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
