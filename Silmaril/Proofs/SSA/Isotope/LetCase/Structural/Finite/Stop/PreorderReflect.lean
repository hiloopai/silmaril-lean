module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PreorderRun
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.RefineShape
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Reflection
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Normalize
public import Silmaril.SSA.Isotope.LetCase.Ordered.Defs

/-! # Proofs: ordered readback for a preorder on primitives

At a separated environment, inclusion of preorder runs of two request heads
reflects into refinement over `preTheory`:
- the left head's own pending tag at the empty log occurs on the right only as
  the tag of some primitive below the right head. So the two heads share a
  fibre `k`, the left primitive `p` lies below the right primitive `q`, and
  the operands agree;
- the left head's own labelled exchange then occurs on the right only through
  some primitive below `q`, but always with the right head's continuation and
  the same reply. That gives exact branch inclusion, whichever lower
  alternative supplied it;
- continuations are compared shape by shape, and the step uses the primitive
  inequality `op ⟨k, p⟩ a ⊑ op ⟨k, q⟩ a`.
Equivalent primitives (`p ≤ q ≤ p`, `p ≠ q`) need no antisymmetry.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open LocallyNameless (AbortEquiv AbortSequence Derivation Equiv HasType Refinement Tm TypedRenaming)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetSeq.StraightLine.Structural (Event Log)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Ordered.Preorder (PSig preModel preTheory)
open scoped LetSeq.StraightLine.Structural

set_option backward.isDefEq.respectTransparency false

variable {K : Type} {P : K → Type} {α : Type} {src trg : K → Ty α} [∀ k, Preorder (P k)]

local notation "Σ'" => PSig K P src trg
local notation "Q" => Ordered.caseTheory (preTheory (K := K) (P := P) (src := src) (trg := trg))

theorem pre_renameStable : RenameStable (Φ := Σ') Q := by
  intro n m β β' a b A ρ h
  rcases h with ⟨k, p, q, t, hpq, rfl, rfl⟩ | h
  · exact Or.inl ⟨k, p, q, t.rename ρ.toFun, hpq, rfl, rfl⟩
  · right
    cases h with
    | sequence h => exact .sequence (h.rename ρ)
    | unsequence h => exact .unsequence (h.rename ρ)

theorem refine_of_abortEquiv_pre {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Σ' n} {A : Ty α}
    (h : AbortEquiv false Γ₀ β a b A) : Refinement false Γ₀ Q β a b A :=
  h.monotone fun s => Or.inr s

/-! ## Outcomes of a primitive -/

omit [∀ k, Preorder (P k)] in
theorem mem_pend_pre {f : Σ'} {x : Val α (instrSrc (τ := Ty α) f)}
    {r : Except (Call α Σ') (Val α (instrTrg (τ := Ty α) f))} {w : Log α Σ'} :
    (r, w) ∈ Tagged.outcomes ((pendingModel (Φ := Σ')).eval f x) ↔
      (r = .error ⟨f, x⟩ ∧ w = 1) ∨ ∃ y, r = .ok y ∧ w = FreeMonoid.of ⟨f, x, y⟩ := by
  change (r, w) ∈ insert _ _ ↔ _
  rw [Set.mem_insert_iff, Set.mem_range, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨y, hy⟩)
    · exact .inl h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
      exact .inr ⟨y, rfl, rfl⟩
  · rintro (h | ⟨y, rfl, rfl⟩)
    · exact .inl h
    · exact .inr ⟨y, rfl⟩

/-- A primitive's outcomes are the own-labelled outcomes of the primitives below it. -/
theorem mem_oeval {f : Σ'} {x : Val α (instrSrc (τ := Ty α) f)}
    {o : Except (Call α Σ') (Val α (instrTrg (τ := Ty α) f)) × Log α Σ'} :
    o ∈ Tagged.outcomes ((preModel (K := K) (P := P) (src := src) (trg := trg)).eval f x) ↔
      ∃ p : P f.key, p ≤ f.prim ∧
        o ∈ Tagged.outcomes ((pendingModel (Φ := Σ')).eval (⟨f.key, p⟩ : Σ') x) := by
  simp only [preModel, Tagged.outcomes_ofOutcomes, Set.mem_iUnion, exists_prop]

omit [∀ k, Preorder (P k)] in
theorem of_mul_ne_one_pre (e : Event (α := α) (Φ := Σ')) (w : Log α Σ') :
    FreeMonoid.of e * w ≠ 1 := by
  intro h
  have := congrArg FreeMonoid.toList h
  simp at this

omit [∀ k, Preorder (P k)] in
theorem of_mul_inj_pre {e e' : Event (α := α) (Φ := Σ')} {w w' : Log α Σ'}
    (h : FreeMonoid.of e * w = FreeMonoid.of e' * w') : e = e' ∧ w = w' := by
  have := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.cons.injEq] at this
  exact ⟨this.1, by simpa using congrArg FreeMonoid.ofList this.2⟩

/-- Error outcomes are pending tags of lower primitives, at the empty log. -/
theorem oeval_error {f : Σ'} {x : Val α (instrSrc (τ := Ty α) f)} {c : Call α Σ'} {w : Log α Σ'}
    (h : (Except.error c, w) ∈
      Tagged.outcomes ((preModel (K := K) (P := P) (src := src) (trg := trg)).eval f x)) :
    w = 1 ∧ ∃ p : P f.key, p ≤ f.prim ∧ c = ⟨⟨f.key, p⟩, x⟩ := by
  obtain ⟨p, hp, h⟩ := mem_oeval.mp h
  rcases mem_pend_pre.mp h with ⟨hc, hw⟩ | ⟨_, hc, _⟩
  · exact ⟨hw, p, hp, Except.error.inj hc⟩
  · cases hc

/-- Successful outcomes log exactly one exchange. -/
theorem oeval_ok {f : Σ'} {x : Val α (instrSrc (τ := Ty α) f)} {y : Val α (instrTrg (τ := Ty α) f)}
    {w : Log α Σ'}
    (h : (Except.ok y, w) ∈
      Tagged.outcomes ((preModel (K := K) (P := P) (src := src) (trg := trg)).eval f x)) :
    ∃ e, w = FreeMonoid.of e := by
  obtain ⟨p, _, h⟩ := mem_oeval.mp h
  rcases mem_pend_pre.mp h with ⟨hc, _⟩ | ⟨_, _, hw⟩
  · cases hc
  · exact ⟨_, hw⟩

/-- **Inclusion of downsets**: a lower primitive has fewer outcomes. -/
theorem oeval_mono {k : K} {p q : P k} (hpq : p ≤ q) (x : Val α (src k)) :
    Tagged.outcomes ((preModel (K := K) (P := P) (src := src) (trg := trg)).eval ⟨k, p⟩ x) ⊆
      Tagged.outcomes ((preModel (K := K) (P := P) (src := src) (trg := trg)).eval ⟨k, q⟩ x) := by
  intro o ho
  obtain ⟨r, hr, ho⟩ := mem_oeval.mp ho
  exact mem_oeval.mpr ⟨r, le_trans hr hpq, ho⟩

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

theorem request_orun {A : Ty α} {b : Tm Empty Σ' (n + 1)} (f : Σ')
    (a : Symbol Δ (instrSrc (τ := Ty α) f))
    (d : Derivation Σ' Γ₀ (Δ.snoc (instrTrg f)) b A) (ρ : BoundEnv (Val α) Δ) :
    orun (.let₁ (.op (f := f) a.derivation) d) ρ =
      ((preModel (K := K) (P := P) (src := src) (trg := trg)).eval f (a.eval ρ) >>=
        fun x => orun d (ρ.snoc x)) := by
  change ((orun a.derivation ρ >>= preModel.eval f) >>= _) = _
  rw [symbol_orun, pure_bind]
  rfl

theorem request_one_pre {A : Ty α} {b : Tm Empty Σ' (n + 1)} {f : Σ'}
    {a : Symbol Δ (instrSrc (τ := Ty α) f)} {d : Derivation Σ' Γ₀ (Δ.snoc (instrTrg f)) b A}
    {ρ : BoundEnv (Val α) Δ} {r : Except (Call α Σ') (Val α A)}
    (h : (r, 1) ∈ Tagged.outcomes (orun (.let₁ (.op (f := f) a.derivation) d) ρ)) :
    ∃ c, r = .error c ∧ ∃ p : P f.key, p ≤ f.prim ∧ c = ⟨⟨f.key, p⟩, a.eval ρ⟩ := by
  rw [request_orun, Tagged.mem_bind] at h
  rcases h with ⟨c, rfl, hc⟩ | ⟨y, u, v, hy, _, huv⟩
  · exact ⟨c, rfl, (oeval_error hc).2⟩
  · obtain ⟨e, rfl⟩ := oeval_ok hy
    exact (of_mul_ne_one_pre e v huv).elim

theorem request_tag_pre {A : Ty α} {b : Tm Empty Σ' (n + 1)} (f : Σ')
    (a : Symbol Δ (instrSrc (τ := Ty α) f)) (d : Derivation Σ' Γ₀ (Δ.snoc (instrTrg f)) b A)
    (ρ : BoundEnv (Val α) Δ) :
    (Except.error ⟨f, a.eval ρ⟩, (1 : Log α Σ')) ∈
      Tagged.outcomes (orun (.let₁ (.op (f := f) a.derivation) d) ρ) := by
  rw [request_orun, Tagged.mem_bind]
  exact .inl ⟨_, rfl, mem_oeval.mpr ⟨f.prim, le_rfl, mem_pend_pre.mpr (.inl ⟨rfl, rfl⟩)⟩⟩

theorem request_own_pre {A : Ty α} {b : Tm Empty Σ' (n + 1)} (f : Σ')
    (a : Symbol Δ (instrSrc (τ := Ty α) f)) (d : Derivation Σ' Γ₀ (Δ.snoc (instrTrg f)) b A)
    (ρ : BoundEnv (Val α) Δ) (y : Val α (instrTrg (τ := Ty α) f))
    {r : Except (Call α Σ') (Val α A)} {w : Log α Σ'}
    (h : (r, w) ∈ Tagged.outcomes (orun d (ρ.snoc y))) :
    (r, FreeMonoid.of ⟨f, a.eval ρ, y⟩ * w) ∈
      Tagged.outcomes (orun (.let₁ (.op (f := f) a.derivation) d) ρ) := by
  rw [request_orun, Tagged.mem_bind]
  exact .inr ⟨y, _, w, mem_oeval.mpr ⟨f.prim, le_rfl, mem_pend_pre.mpr (.inr ⟨y, rfl, rfl⟩)⟩, h, rfl⟩

theorem request_exchange_pre {A : Ty α} {b : Tm Empty Σ' (n + 1)} {g : Σ'}
    {a : Symbol Δ (instrSrc (τ := Ty α) g)} {d : Derivation Σ' Γ₀ (Δ.snoc (instrTrg g)) b A}
    {ρ : BoundEnv (Val α) Δ} {r : Except (Call α Σ') (Val α A)} {e : Event (α := α) (Φ := Σ')}
    {w : Log α Σ'}
    (h : (r, FreeMonoid.of e * w) ∈ Tagged.outcomes (orun (.let₁ (.op (f := g) a.derivation) d) ρ)) :
    ∃ y, (Except.ok y, FreeMonoid.of e) ∈
        Tagged.outcomes ((preModel (K := K) (P := P) (src := src) (trg := trg)).eval g (a.eval ρ)) ∧
      (r, w) ∈ Tagged.outcomes (orun d (ρ.snoc y)) := by
  rw [request_orun, Tagged.mem_bind] at h
  rcases h with ⟨c, rfl, hc⟩ | ⟨y, u, v, hy, hv, huv⟩
  · exact (of_mul_ne_one_pre e w (oeval_error hc).1).elim
  · obtain ⟨e', rfl⟩ := oeval_ok hy
    obtain ⟨rfl, rfl⟩ := of_mul_inj_pre huv
    exact ⟨y, hy, hv⟩

/-- **Exact branch inclusion**: the left head's own exchange recovers the right
continuation at the same reply, whichever lower alternative of the right head
supplied the exchange. -/
theorem cancel_pre {A : Ty α} {k₀ l₀ : Tm Empty Σ' (n + 1)} {k : K} {p q : P k}
    {a : Symbol Δ (src k)}
    {dk : Derivation Σ' Γ₀ (Δ.snoc (trg k)) k₀ A} {dl : Derivation Σ' Γ₀ (Δ.snoc (trg k)) l₀ A}
    {ρ : BoundEnv (Val α) Δ}
    (h : Tagged.outcomes (orun (.let₁ (.op (f := (⟨k, p⟩ : Σ')) a.derivation) dk) ρ) ⊆
      Tagged.outcomes (orun (.let₁ (.op (f := (⟨k, q⟩ : Σ')) a.derivation) dl) ρ))
    (y : Val α (trg k)) :
    Tagged.outcomes (orun dk (ρ.snoc y)) ⊆ Tagged.outcomes (orun dl (ρ.snoc y)) := by
  rintro ⟨r, w⟩ hrw
  obtain ⟨y', hy', hw⟩ := request_exchange_pre (h (request_own_pre ⟨k, p⟩ a dk ρ y hrw))
  suffices y' = y by subst this; exact hw
  obtain ⟨p', _, hp'⟩ := mem_oeval.mp hy'
  rcases mem_pend_pre.mp hp' with ⟨hc, _⟩ | ⟨z, hz, hev⟩
  · cases hc
  · obtain rfl := Except.ok.inj hz
    exact (eq_of_heq (Event.mk.inj (FreeMonoid.of_injective hev)).2.2).symm

/-! ## Ordered readback of heads -/

omit [∀ k, Preorder (P k)] in
theorem mem_pure_one_pre {X : Type} {x y : X} {r : Except (Call α Σ') X}
    (h : (r, (1 : Log α Σ')) ∈ Tagged.outcomes (pure y : Obs α Σ' X)) (hx : r = .ok x) : x = y := by
  have e : (r, (1 : Log α Σ')) = (Except.ok y, 1) := h
  subst hx
  exact Except.ok.inj (Prod.mk.inj e).1

/-- **Inclusion of preorder runs of heads reflects into refinement.** -/
theorem Head.reflect_pre {A : Ty α} {t u : Tm Empty Σ' n} (p : Head Δ A t) (q : Head Δ A u)
    (ρ : BoundEnv (Val α) Δ) (sep : Separated ρ) (N : Nat) (bnd : Bounded ρ N)
    (h : Tagged.outcomes (orun p.typing ρ) ⊆ Tagged.outcomes (orun q.typing ρ)) :
    Refinement false Γ₀ Q Δ t u A := by
  induction p generalizing N with
  | ret a =>
    have hm : (Except.ok (a.eval ρ), (1 : Log α Σ')) ∈
        Tagged.outcomes (orun (Head.ret (Φ := Σ') a).typing ρ) := by
      rw [Head.typing, symbol_orun]
      exact rfl
    cases q with
    | ret b =>
      have hb := h hm
      rw [Head.typing, symbol_orun] at hb
      obtain rfl := Symbol.eval_injective_of sep (mem_pure_one_pre hb rfl)
      exact Refinement.refl (symbol_typed a)
    | request g b dl next' q hq =>
      obtain ⟨c, hc, _⟩ := request_one_pre (h hm)
      cases hc
  | request f a dk next p hp ih =>
    cases q with
    | ret b =>
      have hb := h (request_tag_pre f a dk ρ)
      rw [Head.typing, symbol_orun] at hb
      have e : ((Except.error ⟨f, a.eval ρ⟩ : Except (Call α Σ') _), (1 : Log α Σ')) =
        (Except.ok (b.eval ρ), 1) := hb
      cases (Prod.mk.inj e).1
    | request g b dl next' q hq =>
      obtain ⟨c, hc, p', hp', hcall⟩ := request_one_pre (h (request_tag_pre f a dk ρ))
      obtain rfl := (Except.error.inj hc).symm
      obtain ⟨hfg, hargs⟩ := Call.mk.inj hcall
      obtain ⟨k, pf⟩ := f
      obtain ⟨k', qg⟩ := g
      obtain ⟨rfl, hpp⟩ := PSig.mk.inj hfg
      obtain rfl := eq_of_heq hpp
      obtain rfl := Symbol.eval_injective_of sep (eq_of_heq hargs)
      have cont := refine_shape_ext (pre_renameStable (K := K) (P := P) (src := src) (trg := trg)) _
        dk.toHasType dl.toHasType (fun s => by
          obtain ⟨sep', bnd'⟩ := s.freshEnv_separated sep bnd
          obtain ⟨dko⟩ := Derivation.ofHasType (s.open_typed dk.toHasType)
          obtain ⟨dlo⟩ := Derivation.ofHasType (s.open_typed dl.toHasType)
          have conts := cancel_pre h ((s.symbol _).eval (s.freshEnv ρ N))
          have runs : Tagged.outcomes (orun (p s).typing (s.freshEnv ρ N)) ⊆
              Tagged.outcomes (orun (q s).typing (s.freshEnv ρ N)) := by
            rw [← orun_of_abortEquiv dko (p s).typing (hp s), orun_open s dk dko ρ N,
              ← orun_of_abortEquiv dlo (q s).typing (hq s), orun_open s dl dlo ρ N]
            exact conts
          exact (refine_of_abortEquiv_pre (hp s)).trans
            ((ih s (q s) _ sep' (N + s.size) bnd' runs).trans
              (refine_of_abortEquiv_pre (AbortEquiv.symm (hq s)))))
      have ha := HasType.op (Φ := Σ') (Γ := Γ₀) (f := ⟨k, pf⟩) (symbol_typed a)
      have hb := HasType.op (Φ := Σ') (Γ := Γ₀) (f := ⟨k, qg⟩) (symbol_typed a)
      exact (Refinement.let₁ (Refinement.refl ha) cont).trans
        (Refinement.let₁ (.primitive (Or.inl ⟨k, pf, qg, a.term, hp', rfl, rfl⟩) ha hb)
          (Refinement.refl dl.toHasType))

/-- **Ordered readback at an atomic context.** -/
theorem refine_atomic_pre (hΔ : Atomic Δ) {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (h : Tagged.outcomes (orun d (atomEnv hΔ)) ⊆ Tagged.outcomes (orun e (atomEnv hΔ))) :
    Refinement false Γ₀ Q Δ t u A := by
  have nd := normalize_proof d (idAssignment hΔ)
  have ne := normalize_proof e (idAssignment hΔ)
  rw [idAssignment_terms, Tm.bsubst_id] at nd ne
  obtain ⟨_, p, hp⟩ := nd
  obtain ⟨_, q, hq⟩ := ne
  have heads : Tagged.outcomes (orun p.typing (atomEnv hΔ)) ⊆
      Tagged.outcomes (orun q.typing (atomEnv hΔ)) := by
    rw [← orun_of_abortEquiv d p.typing hp, ← orun_of_abortEquiv e q.typing hq]
    exact h
  exact (refine_of_abortEquiv_pre hp).trans
    ((p.reflect_pre q (atomEnv hΔ) (atomEnv_separated hΔ) n (atomEnv_bounded hΔ) heads).trans
      (refine_of_abortEquiv_pre (AbortEquiv.symm hq)))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
