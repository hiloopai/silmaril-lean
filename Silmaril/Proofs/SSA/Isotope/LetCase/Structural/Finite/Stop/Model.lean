module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Reply.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.AbortSequence.Thms
public import Silmaril.Semantics.ElgotMonads.Thms
public import Silmaril.Semantics.NondeterministicTrace.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Substitution
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Trace
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Extensional

/-! # The pending-request model and head separation -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open CategoryTheory
open LocallyNameless (AbortEquiv Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical
open LetSeq.StraightLine.Structural (Event Log)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open scoped LetSeq.StraightLine.Structural

variable {α Φ : Type} [HasTy Φ (Ty α)]
set_option backward.isDefEq.respectTransparency false

/-- Repaired equations are sound in the compatible Freyd class. -/
theorem valid_of_abortEquiv_proof {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (h : AbortEquiv false Γ₀ β t u A) : Reply.Valid d e := by
  intro V C vcat ccat cart sym prem symPrem sumV sumC distV distC iter elgot J freyd central
    M instr coherent shared pureInstr
  exact denote_abortEquiv_of_coherent_shared_tensor J M coherent shared pureInstr
    h.toLetIter (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e)

/-- The categorical arrow in the pending-request Kleisli category. -/
noncomputable abbrev pendingArrow {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) :=
  denoteOfType (Val α) (pendingModel (Φ := Φ)) (Morphism.CaseIter.derivation d)

theorem pendingArrow_apply {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (ρ : boundObj (ofTypeModel (Val α)) β) :
    (pendingArrow d).of (PUnit.unit, ρ) = prun d (boundEnv (Val α) ρ) := by
  simp only [pendingArrow, denoteOfType_eq, Morphism.CaseIter.denote_derivation, prun]
  congr 1
  funext x
  exact x.elim

private theorem boundEnv_surjective {n : Nat} (β : BoundCtx (Ty α) n) :
    Function.Surjective (boundEnv (Val α) (β := β)) := by
  induction β with
  | nil =>
    intro ρ
    exact ⟨PUnit.unit, funext (fun i => i.elim0)⟩
  | @snoc _ β A ih =>
    intro ρ
    obtain ⟨packed, equal⟩ := ih (fun i => ρ i.succ)
    refine ⟨(packed, ρ 0), ?_⟩
    rw [boundEnv_snoc, equal]
    exact funext (Fin.cases rfl (fun _ => rfl))

/-- The pending-request model belongs to the compatible Freyd class. -/
theorem prun_of_valid_proof {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    {d : Derivation Φ Γ₀ β t A} {e : Derivation Φ Γ₀ β u A}
    (h : Reply.Valid d e) (ρ : BoundEnv (Val α) β) : prun d ρ = prun e ρ := by
  classical
  let := ofInstructionModel (Val α) (pendingModel (Φ := Φ))
  have arrows : pendingArrow d = pendingArrow e :=
    h (Kleisli.Adjunction.toKleisli (ofTypeMonad (Obs α Φ))) (ofTypeModel (Val α))
      (typingCoherent_ofType (ν := Empty) (fun _ : α => Nat) (pendingModel (Φ := Φ)))
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ hf => by cases hf)
  obtain ⟨packed, rfl⟩ := boundEnv_surjective β ρ
  rw [← pendingArrow_apply, ← pendingArrow_apply, arrows]

theorem prun_of_abortEquiv {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (h : AbortEquiv false Γ₀ β t u A) (ρ : BoundEnv (Val α) β) : prun d ρ = prun e ρ :=
  prun_of_valid_proof (valid_of_abortEquiv_proof d e h) ρ

private theorem prun_var {n : Nat} {Δ : BoundCtx (Ty α) n} (i : Fin n) {B : Ty α}
    (h : Δ.get i = B) (ρ : BoundEnv (Val α) Δ) :
    prun (varDerivation (Φ := Φ) i h) ρ = pure (cast (congrArg (Val α) h) (ρ i)) := by
  subst h
  rfl

theorem symbol_prun {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}
    (a : Symbol Δ A) (ρ : BoundEnv (Val α) Δ) :
    prun (a.derivation (Φ := Φ)) ρ = pure (a.eval ρ) := by
  induction a with
  | var i _ h => exact prun_var i h ρ
  | unit => rfl
  | pair a b ha hb =>
    change (prun a.derivation ρ >>= fun x => prun b.derivation ρ >>= fun y => pure (x, y)) = _
    rw [ha, hb, pure_bind, pure_bind]
    rfl
  | inl a ih =>
    change (prun a.derivation ρ >>= fun x => pure (Sum.inl x)) = _
    rw [ih, pure_bind]
    rfl
  | inr a ih =>
    change (prun a.derivation ρ >>= fun x => pure (Sum.inr x)) = _
    rw [ih, pure_bind]
    rfl

theorem literal_prun {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α}
    (a : Literal A) (ρ : BoundEnv (Val α) β) :
    prun (a.derivation (Φ := Φ) (β := β)) ρ = pure a.value := by
  induction a with
  | unit => rfl
  | pair a b ha hb =>
    change (prun a.derivation ρ >>= fun x => prun b.derivation ρ >>= fun y => pure (x, y)) = _
    rw [ha, hb, pure_bind, pure_bind]
    rfl
  | inl a ih =>
    change (prun a.derivation ρ >>= fun x => pure (Sum.inl x)) = _
    rw [ih, pure_bind]
    rfl
  | inr a ih =>
    change (prun a.derivation ρ >>= fun x => pure (Sum.inr x)) = _
    rw [ih, pure_bind]
    rfl

omit [HasTy Φ (Ty α)] in
theorem Literal.value_injective {A : Ty α} : Function.Injective (Literal.value (A := A)) := by
  intro a
  induction a with
  | unit => intro b _; cases b; rfl
  | pair a b ha hb =>
    intro c h
    cases c with
    | pair x y =>
      obtain ⟨hx, hy⟩ := Prod.mk.inj h
      rw [ha hx, hb hy]
  | inl a ih =>
    intro b h
    cases b with
    | inl b => rw [ih (Sum.inl.inj h)]
    | inr b => cases h
  | inr a ih =>
    intro b h
    cases b with
    | inl b => cases h
    | inr b => rw [ih (Sum.inr.inj h)]

omit [HasTy Φ (Ty α)] in
private theorem atomEnv_var {n : Nat} {Δ : BoundCtx (Ty α) n} (h : Atomic Δ) (i : Fin n) {a : α}
    (hi : Δ.get i = .base a) : cast (congrArg (Val α) hi) (atomEnv h i) = (i.val : Nat) := by
  unfold atomEnv
  rw [cast_cast]
  exact cast_eq _ _

omit [HasTy Φ (Ty α)] in
/-- At the canonical environment of an atomic context, evaluation of symbolic
values is injective: distinct variables have distinct values. -/
theorem Symbol.eval_injective {n : Nat} {Δ : BoundCtx (Ty α) n} (h : Atomic Δ) {A : Ty α} :
    Function.Injective (Symbol.eval (atomEnv h) : Symbol Δ A → Val α A) := by
  intro v
  induction v with
  | var i a hi =>
    intro w hw
    cases w with
    | var j _ hj =>
      have values : (i.val : Nat) = j.val := by
        have := hw
        simp only [Symbol.eval] at this
        rwa [atomEnv_var h i hi, atomEnv_var h j hj] at this
      obtain rfl := Fin.ext values
      rfl
  | unit => intro w _; cases w; rfl
  | pair a b ha hb =>
    intro w hw
    cases w with
    | pair x y =>
      obtain ⟨hx, hy⟩ := Prod.mk.inj hw
      rw [ha hx, hb hy]
  | inl a ih =>
    intro w hw
    cases w with
    | inl b => rw [ih (Sum.inl.inj hw)]
    | inr b => cases hw
  | inr a ih =>
    intro w hw
    cases w with
    | inl b => cases hw
    | inr b => rw [ih (Sum.inr.inj hw)]

section Head

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

private theorem request_prun {A : Ty α} {b : Tm Empty Φ (n + 1)} (f : Φ)
    (a : Symbol Δ (instrSrc (τ := Ty α) f))
    (d : Derivation Φ Γ₀ (Δ.snoc (instrTrg f)) b A) (ρ : BoundEnv (Val α) Δ) :
    prun (.let₁ (.op (f := f) a.derivation) d) ρ =
      ((pendingModel (Φ := Φ)).eval f (a.eval ρ) >>= fun x => prun d (ρ.snoc x)) := by
  change ((prun a.derivation ρ >>= (pendingModel (Φ := Φ)).eval f) >>= _) = _
  rw [symbol_prun, pure_bind]
  rfl

theorem prun_instantiate {m : Nat} {β : BoundCtx (Ty α) m} {A B : Ty α}
    {b : Tm Empty Φ (m + 1)} {t : Tm Empty Φ m}
    (d : Derivation Φ Γ₀ (.snoc β B) b A) (x : Literal B)
    (p : Derivation Φ Γ₀ β t A)
    (h : AbortEquiv false Γ₀ β (Tm.instantiate b x.term) t A)
    (ρ : BoundEnv (Val α) β) :
    prun d (ρ.snoc x.value) = prun p ρ := by
  have eq := prun_of_abortEquiv (.let₁ x.derivation d) p
    ((Refinement.equiv (Equiv.letBeta x.pure x.derivation.toHasType d.toHasType)).trans h) ρ
  change (prun x.derivation ρ >>= fun y => prun d (ρ.snoc y)) = _ at eq
  rwa [literal_prun, pure_bind] at eq

private theorem mem_eval {f : Φ} {x : Val α (instrSrc (τ := Ty α) f)}
    {r : Except (Call α Φ) (Val α (instrTrg (τ := Ty α) f))} {w : Log α Φ} :
    (r, w) ∈ Tagged.outcomes ((pendingModel (Φ := Φ)).eval f x) ↔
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

private theorem mem_pure {X : Type} {x : X} {r : Except (Call α Φ) X} {w : Log α Φ} :
    (r, w) ∈ Tagged.outcomes (pure x : Obs α Φ X) ↔ r = .ok x ∧ w = 1 := by
  change (r, w) = (.ok x, 1) ↔ _
  exact Prod.ext_iff

private theorem of_mul_ne_one (e : Event (α := α) (Φ := Φ)) (w : Log α Φ) :
    FreeMonoid.of e * w ≠ 1 := by
  intro h
  have := congrArg FreeMonoid.toList h
  simp at this

private theorem of_mul_inj {e e' : Event (α := α) (Φ := Φ)} {w w' : Log α Φ}
    (h : FreeMonoid.of e * w = FreeMonoid.of e' * w') : e = e' ∧ w = w' := by
  have := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.cons.injEq] at this
  exact ⟨this.1, by simpa using congrArg FreeMonoid.ofList this.2⟩

private theorem request_log_one {X : Type} {f : Φ} {x : Val α (instrSrc (τ := Ty α) f)}
    {k : Val α (instrTrg (τ := Ty α) f) → Obs α Φ X} {r : Except (Call α Φ) X} :
    (r, 1) ∈ Tagged.outcomes ((pendingModel (Φ := Φ)).eval f x >>= k) ↔ r = .error ⟨f, x⟩ := by
  rw [Tagged.mem_bind]
  constructor
  · rintro (⟨c, rfl, hc⟩ | ⟨y, u, v, hy, _, huv⟩)
    · rcases mem_eval.mp hc with ⟨hc, _⟩ | ⟨_, hc, _⟩
      · rw [Except.error.inj hc]
      · cases hc
    · rcases mem_eval.mp hy with ⟨hy, _⟩ | ⟨_, _, rfl⟩
      · cases hy
      · exact (of_mul_ne_one _ _ huv).elim
  · rintro rfl
    exact .inl ⟨_, rfl, mem_eval.mpr (.inl ⟨rfl, rfl⟩)⟩

private theorem request_mem_reply {X : Type} {f : Φ} {x : Val α (instrSrc (τ := Ty α) f)}
    {k : Val α (instrTrg (τ := Ty α) f) → Obs α Φ X} (y : Val α (instrTrg (τ := Ty α) f))
    {r : Except (Call α Φ) X} {w : Log α Φ} :
    (r, FreeMonoid.of ⟨f, x, y⟩ * w) ∈ Tagged.outcomes ((pendingModel (Φ := Φ)).eval f x >>= k) ↔
      (r, w) ∈ Tagged.outcomes (k y) := by
  rw [Tagged.mem_bind]
  constructor
  · rintro (⟨c, rfl, hc⟩ | ⟨z, u, v, hz, hv, huv⟩)
    · rcases mem_eval.mp hc with ⟨_, hw⟩ | ⟨_, hc, _⟩
      · exact (of_mul_ne_one _ _ hw).elim
      · cases hc
    · rcases mem_eval.mp hz with ⟨hz', _⟩ | ⟨z', hz', rfl⟩
      · cases hz'
      · obtain ⟨events, rfl⟩ := of_mul_inj huv
        obtain rfl : z = z' := Except.ok.inj hz'
        have : z = y := eq_of_heq (Event.mk.inj events).2.2
        subst this
        exact hv
  · intro h
    exact .inr ⟨y, _, w, mem_eval.mpr (.inr ⟨y, rfl, rfl⟩), h, rfl⟩

private theorem request_pending {A : Ty α} {b : Tm Empty Φ (n + 1)} (f : Φ)
    (a : Symbol Δ (instrSrc (τ := Ty α) f))
    (d : Derivation Φ Γ₀ (Δ.snoc (instrTrg f)) b A) (ρ : BoundEnv (Val α) Δ)
    {r : Except (Call α Φ) (Val α A)} :
    (r, 1) ∈ Tagged.outcomes (prun (.let₁ (.op (f := f) a.derivation) d) ρ) ↔
      r = .error ⟨f, a.eval ρ⟩ := by
  rw [request_prun]
  exact request_log_one

/-- A request is observed as pending with the empty log. -/
theorem prun_op_pending (f : Φ) (a : Symbol Δ (instrSrc (τ := Ty α) f)) (ρ : BoundEnv (Val α) Δ)
    {r : Except (Call α Φ) (Val α (instrTrg (τ := Ty α) f))} :
    (r, 1) ∈ Tagged.outcomes (prun (.op (f := f) a.derivation) ρ) ↔ r = .error ⟨f, a.eval ρ⟩ := by
  have run : prun (.op (f := f) a.derivation) ρ = (pendingModel (Φ := Φ)).eval f (a.eval ρ) := by
    change (prun a.derivation ρ >>= (pendingModel (Φ := Φ)).eval f) = _
    rw [symbol_prun, pure_bind]
  rw [run, mem_eval]
  constructor
  · rintro (⟨h, _⟩ | ⟨y, _, hw⟩)
    · exact h
    · exact (of_mul_ne_one (α := α) (Φ := Φ) ⟨f, a.eval ρ, y⟩ 1 (by simpa using hw.symm)).elim
  · intro h
    exact .inl ⟨h, rfl⟩

variable (hΔ : Atomic Δ)
include hΔ

private theorem ret_ne_request {A : Ty α} (v : Symbol Δ A)
    {f : Φ} {arg : Symbol Δ (instrSrc (τ := Ty α) f)}
    {k : Tm Empty Φ (n + 1)} {dk : Derivation Φ Γ₀ (Δ.snoc (instrTrg f)) k A}
    {next : Literal (instrTrg (τ := Ty α) f) → Tm Empty Φ n}
    (p : ∀ x, Head Δ A (next x))
    (replay : ∀ x, AbortEquiv false Γ₀ Δ (Tm.instantiate k x.term) (next x) A) :
    prun (Head.ret (Φ := Φ) v).typing (atomEnv hΔ) ≠
      prun (Head.request f arg dk next p replay).typing (atomEnv hΔ) := by
  intro eq
  have obs : (Except.ok (v.eval (atomEnv hΔ)), (1 : Log α Φ)) ∈
      Tagged.outcomes (prun (Head.ret (Φ := Φ) v).typing (atomEnv hΔ)) := by
    rw [Head.typing, symbol_prun]
    exact mem_pure.mpr ⟨rfl, rfl⟩
  rw [eq] at obs
  cases (request_pending f arg dk (atomEnv hΔ)).mp obs

private theorem request_heads_eq {A : Ty α}
    {f g : Φ} {a : Symbol Δ (instrSrc (τ := Ty α) f)} {b : Symbol Δ (instrSrc (τ := Ty α) g)}
    {k l : Tm Empty Φ (n + 1)} {dk : Derivation Φ Γ₀ (Δ.snoc (instrTrg f)) k A}
    {dl : Derivation Φ Γ₀ (Δ.snoc (instrTrg g)) l A}
    {next : Literal (instrTrg (τ := Ty α) f) → Tm Empty Φ n}
    {next' : Literal (instrTrg (τ := Ty α) g) → Tm Empty Φ n}
    (p : ∀ x, Head Δ A (next x)) (q : ∀ x, Head Δ A (next' x))
    (hp : ∀ x, AbortEquiv false Γ₀ Δ (Tm.instantiate k x.term) (next x) A)
    (hq : ∀ x, AbortEquiv false Γ₀ Δ (Tm.instantiate l x.term) (next' x) A)
    (eq : prun (Head.request f a dk next p hp).typing (atomEnv hΔ) =
      prun (Head.request g b dl next' q hq).typing (atomEnv hΔ)) :
    f = g ∧ HEq a b := by
  have mine := (request_pending f a dk (atomEnv hΔ)).mpr rfl
  change (_, _) ∈ Tagged.outcomes (prun (Head.request f a dk next p hp).typing (atomEnv hΔ)) at mine
  rw [eq] at mine
  have calls := Except.error.inj ((request_pending g b dl (atomEnv hΔ)).mp mine)
  obtain ⟨rfl, args⟩ := Call.mk.inj calls
  exact ⟨rfl, heq_of_eq (Symbol.eval_injective hΔ (eq_of_heq args))⟩

omit hΔ in
private theorem request_heads_replies {A : Ty α} {f : Φ} {a : Symbol Δ (instrSrc (τ := Ty α) f)}
    {k l : Tm Empty Φ (n + 1)} {dk : Derivation Φ Γ₀ (Δ.snoc (instrTrg f)) k A}
    {dl : Derivation Φ Γ₀ (Δ.snoc (instrTrg f)) l A}
    {next next' : Literal (instrTrg (τ := Ty α) f) → Tm Empty Φ n}
    (p : ∀ x, Head Δ A (next x)) (q : ∀ x, Head Δ A (next' x))
    (hp : ∀ x, AbortEquiv false Γ₀ Δ (Tm.instantiate k x.term) (next x) A)
    (hq : ∀ x, AbortEquiv false Γ₀ Δ (Tm.instantiate l x.term) (next' x) A)
    (ρ : BoundEnv (Val α) Δ)
    (eq : prun (Head.request f a dk next p hp).typing ρ =
      prun (Head.request f a dl next' q hq).typing ρ)
    (x : Literal (instrTrg (τ := Ty α) f)) :
    prun (p x).typing ρ = prun (q x).typing ρ := by
  simp only [Head.typing, request_prun] at eq
  have conts : prun dk (ρ.snoc x.value) = prun dl (ρ.snoc x.value) := by
    apply Tagged.outcomes_injective
    ext ⟨r, w⟩
    rw [← request_mem_reply (k := fun y => prun dk (ρ.snoc y)) x.value,
      ← request_mem_reply (k := fun y => prun dl (ρ.snoc y)) x.value, eq]
  exact (prun_instantiate dk x (p x).typing (hp x) ρ).symm.trans
    (conts.trans (prun_instantiate dl x (q x).typing (hq x) ρ))

/-- Reflect equal pending-request runs of heads at the canonical environment
of an atomic context into the repaired equations. Replies must be atom-free. -/
theorem Head.reflect (replies : RepliesAtomFree α Φ) {A : Ty α} {t u : Tm Empty Φ n}
    (p : Head Δ A t) (q : Head Δ A u)
    (eq : prun p.typing (atomEnv hΔ) = prun q.typing (atomEnv hΔ)) :
    AbortEquiv false Γ₀ Δ t u A := by
  induction p generalizing u with
  | ret a =>
    cases q with
    | ret b =>
      simp only [Head.typing, symbol_prun] at eq
      have h : (Except.ok (a.eval (atomEnv hΔ)), (1 : Log α Φ)) ∈
          Tagged.outcomes (pure (a.eval (atomEnv hΔ)) : Obs α Φ (Val α A)) := mem_pure.mpr ⟨rfl, rfl⟩
      rw [eq] at h
      obtain ⟨equal, _⟩ := mem_pure.mp h
      obtain rfl := Symbol.eval_injective hΔ (Except.ok.inj equal)
      exact Refinement.refl (symbol_typed a)
    | request _ _ _ _ heads replay => exact (ret_ne_request hΔ a heads replay eq).elim
  | request f a dk _ p hp ih =>
    cases q with
    | ret b => exact (ret_ne_request hΔ b p hp eq.symm).elim
    | request g b dl _ q hq =>
      obtain ⟨rfl, same⟩ := request_heads_eq hΔ p q hp hq eq
      obtain rfl := eq_of_heq same
      apply Refinement.let₁ (Refinement.refl (.op (symbol_typed a)))
      apply constructor_ext (instrTrg f) (replies f) dk.toHasType dl.toHasType
      intro x
      exact (hp x).trans ((ih x (q x) (request_heads_replies p q hp hq _ eq x)).trans
        (AbortEquiv.symm (hq x)))

end Head

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
