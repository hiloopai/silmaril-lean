module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Run
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Shape
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Reflection
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Exchange

/-! # Proofs: ordered readback with product-tree pure generators

Normal forms are #6781's `PHead` at purity test `false`: a pure generator call
is the tuple of its leaf nodes `Free.app (gen g) … p x`, one per typed path `p`
to an atom of the result, inside a symbolic value. It is never a request. Its
argument `x` is itself a symbolic value, so applications nest. In the ordered
code model:
- **operand reflection**: at a separated input environment, symbolic values
  are determined by their codes (`MixedProofs.eval_injective_of`), by
  induction through nested applications. A leaf code
  `Code.app (gen g) (pathTag p (encode x))` records the generator, the path and
  the exact typed code of the argument, so different generators, leaves or
  arguments are never conflated, and no leaf code is an input code;
- **request reflection**: the left head's own pending tag occurs on the right
  only as the tag of a primitive below the right head, at the same operand
  code. That gives a common fibre, `p ≤ q`, and equal symbolic operands;
- **reply reflection**: the left head's own labelled exchange occurs on the
  right only with the right continuation at the same reply. Replies are tested
  shape by shape with fresh input codes.

Contexts with non-atom slots are reduced to atomic ones as in #8157.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProdProofs

open LocallyNameless (AbortEquiv AbortSequence Derivation Equiv HasType Refinement Tm
  TypedRenaming)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig PTy ocodeModel ocrun prodTheory)
open PureAtomProofs (free_typed)
open MixedProofs (CSeparated CBounded eval_injective_of mem_pending mem_pure shapeSize)

set_option backward.isDefEq.respectTransparency false

variable {G : Type} {α : Type} {gsrc : G → Ty α} {gtrg : G → PreProd.PTy α} {K : Type} {P : K → Type} {src trg : K → Ty α}
  [∀ k, Preorder (P k)]

local notation "Σ'" => PrSig G gsrc gtrg K P src trg
local notation "M" => ocodeModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg)
local notation "Q" => Ordered.caseTheory (prodTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
  (src := src) (trg := trg))

theorem gen_renameStable : RenameStable (Φ := Σ') Q := by
  intro n m β β' a b A ρ h
  rcases h with ⟨k, p, q, t, hpq, rfl, rfl⟩ | h
  · exact Or.inl ⟨k, p, q, t.rename ρ.toFun, hpq, rfl, rfl⟩
  · right
    cases h with
    | sequence h => exact .sequence (h.rename ρ)
    | unsequence h => exact .unsequence (h.rename ρ)

theorem seq_gen {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Σ' n} {A : Ty α}
    (h : AbortSequence Γ₀ β a b A) : Q β a b A :=
  Or.inr h

theorem refine_of_abortEquiv_gen {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Σ' n}
    {A : Ty α} (h : AbortEquiv false Γ₀ β a b A) : Refinement false Γ₀ Q β a b A :=
  refine_of_abortEquiv_at seq_gen h

omit [∀ k, Preorder (P k)] in
/-- Pure generators return product trees, so `PHead` normalization applies. -/
theorem gen_pureProduct : PureProduct (α := α) (Φ := Σ') false := by
  intro f hf
  obtain ⟨c, rfl⟩ := pure_gen hf
  exact prodTy_ty (gtrg c)

/-! ## Outcomes of a primitive -/

/-- A primitive's outcomes are the own-labelled outcomes of the primitives below it. -/
theorem mem_oeval {k : K} {q : P k} {x : CVal α Σ' (src k)}
    {o : Except (CCall α Σ') (CVal α Σ' (trg k)) × FreeMonoid (CEvent α Σ')} :
    o ∈ Tagged.outcomes (Isotope.Semantics.InstructionModel.eval M (.prim k q) x) ↔
      ∃ p : P k, p ≤ q ∧ o ∈ Tagged.outcomes (pending (α := α) (.prim k p : Σ') x) := by
  show o ∈ Tagged.outcomes (Tagged.ofOutcomes (⋃ (p : P k) (_ : p ≤ q),
    Tagged.outcomes (pending (α := α) (.prim k p : Σ') x))) ↔ _
  simp only [Tagged.outcomes_ofOutcomes, Set.mem_iUnion, exists_prop]

/-- **Inclusion of downsets**: a lower primitive has fewer outcomes. -/
theorem oeval_mono {k : K} {p q : P k} (hpq : p ≤ q) (x : CVal α Σ' (src k)) :
    Tagged.outcomes (Isotope.Semantics.InstructionModel.eval M (.prim k p) x) ⊆
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval M (.prim k q) x) := by
  intro o ho
  obtain ⟨r, hr, ho⟩ := mem_oeval.mp ho
  exact mem_oeval.mpr ⟨r, le_trans hr hpq, ho⟩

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

/-- Error outcomes are pending tags of lower primitives, at the empty log. -/
theorem oeval_error {k : K} {q : P k} {x : CVal α Σ' (src k)} {c : CCall α Σ'}
    {w : FreeMonoid (CEvent α Σ')}
    (h : (Except.error c, w) ∈
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval M (.prim k q) x)) :
    w = 1 ∧ ∃ p : P k, p ≤ q ∧ c = ⟨.prim k p, x⟩ := by
  obtain ⟨p, hp, h⟩ := mem_oeval.mp h
  rcases mem_pending.mp h with ⟨hc, hw⟩ | ⟨_, hc, _⟩
  · exact ⟨hw, p, hp, Except.error.inj hc⟩
  · cases hc

/-- Successful outcomes log exactly one exchange. -/
theorem oeval_ok {k : K} {q : P k} {x : CVal α Σ' (src k)} {y : CVal α Σ' (trg k)}
    {w : FreeMonoid (CEvent α Σ')}
    (h : (Except.ok y, w) ∈
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval M (.prim k q) x)) :
    ∃ e, w = FreeMonoid.of e := by
  obtain ⟨p, _, h⟩ := mem_oeval.mp h
  rcases mem_pending.mp h with ⟨hc, _⟩ | ⟨_, _, hw⟩
  · cases hc
  · exact ⟨_, hw⟩

section Heads

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

theorem request_ocrun {A : Ty α} {b : Tm Empty Σ' (n + 1)} (f : Σ')
    (a : Free Σ' false Δ (instrSrc (τ := Ty α) f))
    (d : Derivation Σ' Γ₀ (Δ.snoc (instrTrg f)) b A) (ρ : BoundEnv (CVal α Σ') Δ) :
    ocrun (.let₁ (.op (f := f) a.derivation) d) ρ =
      (Isotope.Semantics.InstructionModel.eval M f (a.eval ρ) >>=
        fun x => ocrun d (ρ.snoc x)) := by
  change ((ocrun a.derivation ρ >>= Isotope.Semantics.InstructionModel.eval M f) >>= _) = _
  rw [ocrun_free, pure_bind]
  rfl

theorem request_one {A : Ty α} {b : Tm Empty Σ' (n + 1)} {k : K} {q : P k}
    {a : Free Σ' false Δ (src k)} {d : Derivation Σ' Γ₀ (Δ.snoc (trg k)) b A}
    {ρ : BoundEnv (CVal α Σ') Δ} {r : Except (CCall α Σ') (CVal α Σ' A)}
    (h : (r, 1) ∈ Tagged.outcomes (ocrun (.let₁ (.op (f := (.prim k q : Σ')) a.derivation) d) ρ)) :
    ∃ p : P k, p ≤ q ∧ r = .error ⟨.prim k p, a.eval ρ⟩ := by
  rw [request_ocrun, Tagged.mem_bind] at h
  rcases h with ⟨c, rfl, hc⟩ | ⟨y, u, v, hy, _, huv⟩
  · obtain ⟨_, p, hp, rfl⟩ := oeval_error hc
    exact ⟨p, hp, rfl⟩
  · obtain ⟨e, rfl⟩ := oeval_ok hy
    exact (of_mul_ne_one e v huv).elim

theorem request_tag {A : Ty α} {b : Tm Empty Σ' (n + 1)} (k : K) (q : P k)
    (a : Free Σ' false Δ (src k)) (d : Derivation Σ' Γ₀ (Δ.snoc (trg k)) b A)
    (ρ : BoundEnv (CVal α Σ') Δ) :
    (Except.error ⟨.prim k q, a.eval ρ⟩, (1 : FreeMonoid (CEvent α Σ'))) ∈
      Tagged.outcomes (ocrun (.let₁ (.op (f := (.prim k q : Σ')) a.derivation) d) ρ) := by
  rw [request_ocrun, Tagged.mem_bind]
  exact .inl ⟨_, rfl, mem_oeval.mpr ⟨q, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩

theorem request_own {A : Ty α} {b : Tm Empty Σ' (n + 1)} (k : K) (q : P k)
    (a : Free Σ' false Δ (src k)) (d : Derivation Σ' Γ₀ (Δ.snoc (trg k)) b A)
    (ρ : BoundEnv (CVal α Σ') Δ) (y : CVal α Σ' (trg k))
    {r : Except (CCall α Σ') (CVal α Σ' A)} {w : FreeMonoid (CEvent α Σ')}
    (h : (r, w) ∈ Tagged.outcomes (ocrun d (ρ.snoc y))) :
    (r, FreeMonoid.of ⟨.prim k q, a.eval ρ, y⟩ * w) ∈
      Tagged.outcomes (ocrun (.let₁ (.op (f := (.prim k q : Σ')) a.derivation) d) ρ) := by
  rw [request_ocrun, Tagged.mem_bind]
  exact .inr ⟨y, _, w, mem_oeval.mpr ⟨q, le_rfl, mem_pending.mpr (.inr ⟨y, rfl, rfl⟩)⟩, h, rfl⟩

theorem request_exchange {A : Ty α} {b : Tm Empty Σ' (n + 1)} {k : K} {q : P k}
    {a : Free Σ' false Δ (src k)} {d : Derivation Σ' Γ₀ (Δ.snoc (trg k)) b A}
    {ρ : BoundEnv (CVal α Σ') Δ} {r : Except (CCall α Σ') (CVal α Σ' A)} {e : CEvent α Σ'}
    {w : FreeMonoid (CEvent α Σ')}
    (h : (r, FreeMonoid.of e * w) ∈
      Tagged.outcomes (ocrun (.let₁ (.op (f := (.prim k q : Σ')) a.derivation) d) ρ)) :
    ∃ y, (Except.ok y, FreeMonoid.of e) ∈
        Tagged.outcomes (Isotope.Semantics.InstructionModel.eval M (.prim k q) (a.eval ρ)) ∧
      (r, w) ∈ Tagged.outcomes (ocrun d (ρ.snoc y)) := by
  rw [request_ocrun, Tagged.mem_bind] at h
  rcases h with ⟨c, rfl, hc⟩ | ⟨y, u, v, hy, hv, huv⟩
  · exact (of_mul_ne_one e w (oeval_error hc).1).elim
  · obtain ⟨e', rfl⟩ := oeval_ok hy
    obtain ⟨rfl, rfl⟩ := of_mul_inj huv
    exact ⟨y, hy, hv⟩

/-- **Reply reflection**: the left head's own exchange recovers the right
continuation at the same reply, whichever lower alternative of the right head
supplied the exchange. -/
theorem cancel {A : Ty α} {k₀ l₀ : Tm Empty Σ' (n + 1)} {k : K} {p q : P k}
    {a : Free Σ' false Δ (src k)}
    {dk : Derivation Σ' Γ₀ (Δ.snoc (trg k)) k₀ A} {dl : Derivation Σ' Γ₀ (Δ.snoc (trg k)) l₀ A}
    {ρ : BoundEnv (CVal α Σ') Δ}
    (h : Tagged.outcomes (ocrun (.let₁ (.op (f := (.prim k p : Σ')) a.derivation) dk) ρ) ⊆
      Tagged.outcomes (ocrun (.let₁ (.op (f := (.prim k q : Σ')) a.derivation) dl) ρ))
    (y : CVal α Σ' (trg k)) :
    Tagged.outcomes (ocrun dk (ρ.snoc y)) ⊆ Tagged.outcomes (ocrun dl (ρ.snoc y)) := by
  rintro ⟨r, w⟩ hrw
  obtain ⟨y', hy', hw⟩ := request_exchange (h (request_own k p a dk ρ y hrw))
  suffices y' = y by subst this; exact hw
  obtain ⟨p', _, hp'⟩ := mem_oeval.mp hy'
  rcases mem_pending.mp hp' with ⟨hc, _⟩ | ⟨z, hz, hev⟩
  · cases hc
  · obtain rfl := Except.ok.inj hz
    exact (eq_of_heq (CEvent.mk.inj (FreeMonoid.of_injective hev)).2.2).symm

/-- **Ordered readback of normal forms** at a separated input environment. -/
theorem PHead.reflect_gen {A : Ty α} {t u : Tm Empty Σ' n} (p : PHead Σ' false Δ A t)
    (q : PHead Σ' false Δ A u) (ρ : BoundEnv (CVal α Σ') Δ) (sep : CSeparated ρ) (N : Nat)
    (bnd : CBounded ρ N)
    (h : Tagged.outcomes (ocrun p.typing ρ) ⊆ Tagged.outcomes (ocrun q.typing ρ)) :
    Refinement false Γ₀ Q Δ t u A := by
  induction p generalizing N with
  | ret a =>
    have hm : (Except.ok (a.eval ρ), (1 : FreeMonoid (CEvent α Σ'))) ∈
        Tagged.outcomes (ocrun (PHead.ret (Φ := Σ') (pe := false) a).typing ρ) := by
      rw [PHead.typing, ocrun_free]
      exact mem_pure.mpr ⟨rfl, rfl⟩
    cases q with
    | ret b =>
      have hb := h hm
      rw [PHead.typing, ocrun_free] at hb
      obtain ⟨equal, _⟩ := mem_pure.mp hb
      obtain rfl := eval_injective_of sep bnd (Except.ok.inj equal)
      exact Refinement.refl (free_typed a)
    | request g hg b dl next' q hq =>
      cases g with
      | gen c => exact (hg rfl).elim
      | prim k' q' =>
        obtain ⟨_, _, hc⟩ := request_one (h hm)
        cases hc
  | request f hf a dk next p hp ih =>
    cases f with
    | gen c => exact (hf rfl).elim
    | prim k pf =>
    cases q with
    | ret b =>
      have hb := h (request_tag k pf a dk ρ)
      rw [PHead.typing, ocrun_free] at hb
      cases (mem_pure.mp hb).1
    | request g hg b dl next' q hq =>
      cases g with
      | gen c => exact (hg rfl).elim
      | prim k' qg =>
      obtain ⟨p', hp', hcall⟩ := request_one (h (request_tag k pf a dk ρ))
      obtain ⟨hfg, hargs⟩ := CCall.mk.inj (Except.error.inj hcall)
      obtain ⟨rfl, hpp⟩ := PrSig.prim.inj hfg
      obtain rfl := eq_of_heq hpp
      obtain rfl := eval_injective_of sep bnd (eq_of_heq hargs)
      have cont := refine_shape_ext_at seq_gen gen_renameStable _ dk.toHasType dl.toHasType
        (fun s => by
          obtain ⟨sep', bnd'⟩ := MixedProofs.Shape.cfreshEnv_separated s sep bnd
          obtain ⟨dko⟩ := Derivation.ofHasType (s.open_typed dk.toHasType)
          obtain ⟨dlo⟩ := Derivation.ofHasType (s.open_typed dl.toHasType)
          have conts := cancel h ((Free.ofSymbol (Φ := Σ') (pe := false) (s.symbol _)).eval
            (MixedProofs.Shape.cfreshEnv s ρ N))
          have runs : Tagged.outcomes (ocrun (p s).typing (MixedProofs.Shape.cfreshEnv s ρ N)) ⊆
              Tagged.outcomes (ocrun (q s).typing (MixedProofs.Shape.cfreshEnv s ρ N)) := by
            rw [← ocrun_of_abortEquiv dko (p s).typing (hp s), ocrun_open s dk dko ρ N,
              ← ocrun_of_abortEquiv dlo (q s).typing (hq s), ocrun_open s dl dlo ρ N]
            exact conts
          exact (refine_of_abortEquiv_gen (hp s)).trans
            ((ih s (q s) _ sep' (N + shapeSize s) bnd' runs).trans
              (refine_of_abortEquiv_gen (AbortEquiv.symm (hq s)))))
      have ha := HasType.op (Φ := Σ') (Γ := Γ₀) (f := .prim k pf) (free_typed a)
      have hb := HasType.op (Φ := Σ') (Γ := Γ₀) (f := .prim k qg) (free_typed a)
      exact (Refinement.let₁ (Refinement.refl ha) cont).trans
        (Refinement.let₁ (.primitive (Or.inl ⟨k, pf, qg, a.term, hp', rfl, rfl⟩) ha hb)
          (Refinement.refl dl.toHasType))

/-- **Ordered readback at an atomic context**, at the canonical input codes. -/
theorem refine_atomic_gen (hΔ : Atomic Δ) {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (h : Tagged.outcomes (ocrun d (codeEnv hΔ)) ⊆ Tagged.outcomes (ocrun e (codeEnv hΔ))) :
    Refinement false Γ₀ Q Δ t u A := by
  obtain ⟨_, p, hp⟩ := MixedProofs.pnormalize_atomic gen_pureProduct hΔ d
  obtain ⟨_, q, hq⟩ := MixedProofs.pnormalize_atomic gen_pureProduct hΔ e
  have heads : Tagged.outcomes (ocrun p.typing (codeEnv hΔ)) ⊆
      Tagged.outcomes (ocrun q.typing (codeEnv hΔ)) := by
    rw [← ocrun_of_abortEquiv d p.typing hp, ← ocrun_of_abortEquiv e q.typing hq]
    exact h
  exact (refine_of_abortEquiv_gen hp).trans
    ((PHead.reflect_gen p q (codeEnv hΔ) (MixedProofs.codeEnv_separated hΔ) n
      (MixedProofs.codeEnv_bounded hΔ) heads).trans
      (refine_of_abortEquiv_gen (AbortEquiv.symm hq)))

end Heads

/-! ## Arbitrary bound contexts -/

private theorem unexchange_gen {n : Nat} {Γ : BoundCtx (Ty α) (n + 1)} (k : Fin (n + 1))
    {t u : Tm Empty Σ' (n + 1)} {A : Ty α}
    (h : Refinement false Γ₀ Q ((removeSlot Γ k).snoc (Γ.get k))
      (t.rename (exchange Γ k).toFun) (u.rename (exchange Γ k).toFun) A) :
    Refinement false Γ₀ Q Γ t u A := by
  have back := refine_rename_at gen_renameStable h (exchangeInv Γ k)
  have id_t : (t.rename (exchange Γ k).toFun).rename (exchangeInv Γ k).toFun = t := by
    rw [Tm.rename_comp]
    exact (Tm.rename_congr (fun i => exchange_back_to Γ k i) t).trans (Tm.rename_id t)
  have id_u : (u.rename (exchange Γ k).toFun).rename (exchangeInv Γ k).toFun = u := by
    rw [Tm.rename_comp]
    exact (Tm.rename_congr (fun i => exchange_back_to Γ k i) u).trans (Tm.rename_id u)
  rwa [id_t, id_u] at back

private theorem reflect_count : ∀ (c : Nat) {n : Nat} {Γ : BoundCtx (Ty α) n}, nonAtoms Γ = c →
    ∀ {t u : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A),
      (∀ ρ : BoundEnv (CVal α Σ') Γ,
        Tagged.outcomes (ocrun d ρ) ⊆ Tagged.outcomes (ocrun e ρ)) →
        Refinement false Γ₀ Q Γ t u A := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro n Γ hc t u A d e le
    by_cases zero : c = 0
    · exact refine_atomic_gen (atomic_of_nonAtoms (hc.trans zero)) d e (le _)
    · cases Γ with
      | nil => simp [nonAtoms] at hc; omega
      | @snoc m β B =>
        obtain ⟨k, hk⟩ := exists_nonAtom (β.snoc B) (by omega)
        have fewer := nonAtoms_removeSlot (β.snoc B) k hk
        apply unexchange_gen k
        apply refine_shape_ext_at seq_gen gen_renameStable _
          (d.rename (exchange _ k)).toHasType (e.rename (exchange _ k)).toHasType
        intro s
        obtain ⟨dopen⟩ := Derivation.ofHasType (s.open_typed (d.rename (exchange _ k)).toHasType)
        obtain ⟨eopen⟩ := Derivation.ofHasType (s.open_typed (e.rename (exchange _ k)).toHasType)
        refine ih (nonAtoms (s.extend (removeSlot (β.snoc B) k)).2) ?_ rfl dopen eopen ?_
        · rw [nonAtoms_extend]
          omega
        · intro ρ
          rw [ocrun_open_pull s _ dopen, ocrun_open_pull s _ eopen, ocrun_rename_pull,
            ocrun_rename_pull]
          exact le _

/-- **Ordered readback at every bound context.** -/
theorem refine_general_gen {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A)
    (le : ∀ ρ : BoundEnv (CVal α Σ') Γ, Tagged.outcomes (ocrun d ρ) ⊆ Tagged.outcomes (ocrun e ρ)) :
    Refinement false Γ₀ Q Γ t u A :=
  reflect_count _ rfl d e le

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProdProofs
