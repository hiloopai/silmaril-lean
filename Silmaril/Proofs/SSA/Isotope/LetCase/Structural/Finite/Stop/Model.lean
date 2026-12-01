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

variable {Φ : Type} [HasTy Φ Types]
set_option backward.isDefEq.respectTransparency false

/-- Repaired equations are sound in the compatible Freyd class. -/
theorem valid_of_abortEquiv_proof {n : Nat} {β : Context n} {t u : Term Φ n} {A : Types}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (h : AbortEquiv false Γ₀ β t u A) : Reply.Valid d e := by
  intro V C vcat ccat cart sym prem symPrem sumV sumC distV distC iter elgot J freyd central
    M instr coherent shared pureInstr
  exact denote_abortEquiv_of_coherent_shared_tensor J M coherent shared pureInstr
    h.toLetIter (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e)

/-- The categorical arrow in the pending-request Kleisli category. -/
noncomputable abbrev pendingArrow {n : Nat} {β : Context n} {t : Term Φ n} {A : Types}
    (d : Derivation Φ Γ₀ β t A) :=
  denoteOfType Value (pendingModel (Φ := Φ)) (Morphism.CaseIter.derivation d)

theorem pendingArrow_apply {n : Nat} {β : Context n} {t : Term Φ n} {A : Types}
    (d : Derivation Φ Γ₀ β t A) (ρ : boundObj (ofTypeModel Value) β) :
    (pendingArrow d).of (PUnit.unit, ρ) = prun d (boundEnv Value ρ) := by
  simp only [pendingArrow, denoteOfType_eq, Morphism.CaseIter.denote_derivation, prun]
  congr 1
  funext x
  exact x.elim

private theorem boundEnv_surjective {n : Nat} (β : Context n) :
    Function.Surjective (boundEnv Value (β := β)) := by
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
theorem prun_of_valid_proof {n : Nat} {β : Context n} {t u : Term Φ n} {A : Types}
    {d : Derivation Φ Γ₀ β t A} {e : Derivation Φ Γ₀ β u A}
    (h : Reply.Valid d e) (ρ : BoundEnv Value β) : prun d ρ = prun e ρ := by
  classical
  let := ofInstructionModel Value (pendingModel (Φ := Φ))
  have arrows : pendingArrow d = pendingArrow e :=
    h (Kleisli.Adjunction.toKleisli (ofTypeMonad (Obs Φ))) (ofTypeModel Value)
      (typingCoherent_ofType (ν := Empty) (fun _ : Empty => Nat) (pendingModel (Φ := Φ)))
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ hf => by cases hf)
  obtain ⟨packed, rfl⟩ := boundEnv_surjective β ρ
  rw [← pendingArrow_apply, ← pendingArrow_apply, arrows]

theorem prun_of_abortEquiv {n : Nat} {β : Context n} {t u : Term Φ n} {A : Types}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (h : AbortEquiv false Γ₀ β t u A) (ρ : BoundEnv Value β) : prun d ρ = prun e ρ :=
  prun_of_valid_proof (valid_of_abortEquiv_proof d e h) ρ

abbrev closedEnv : BoundEnv Value (.nil : Context 0) := fun i => i.elim0

private theorem constructor_prun {n : Nat} {β : Context n} {A : Types}
    (a : Constructor A) (ρ : BoundEnv Value β) :
    prun (a.derivation (Φ := Φ)) ρ = pure a.value := by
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

private theorem request_prun {A : Types} {b : Term Φ 1} (f : Φ) (a : Constructor (instrSrc f))
    (d : Derivation Φ Γ₀ (.snoc .nil (instrTrg f)) b A) :
    prun (.let₁ (.op (f := f) a.derivation) d) closedEnv =
      ((pendingModel (Φ := Φ)).eval f a.value >>= fun x => prun d (closedEnv.snoc x)) := by
  change ((prun a.derivation closedEnv >>= (pendingModel (Φ := Φ)).eval f) >>= _) = _
  rw [constructor_prun, pure_bind]
  rfl

theorem prun_instantiate {n : Nat} {β : Context n} {A B : Types}
    {b : Term Φ (n + 1)} {t : Term Φ n}
    (d : Derivation Φ Γ₀ (.snoc β B) b A) (x : Constructor B)
    (p : Derivation Φ Γ₀ β t A)
    (h : AbortEquiv false Γ₀ β (Tm.instantiate b x.term) t A)
    (ρ : BoundEnv Value β) :
    prun d (ρ.snoc x.value) = prun p ρ := by
  have eq := prun_of_abortEquiv (.let₁ x.derivation d) p
    ((Refinement.equiv (Equiv.letBeta x.pure (constructor_typed x) d.toHasType)).trans h) ρ
  change (prun x.derivation ρ >>= fun y => prun d (ρ.snoc y)) = _ at eq
  rwa [constructor_prun, pure_bind] at eq

private theorem mem_eval {f : Φ} {x : Value (instrSrc (τ := Types) f)}
    {r : Except (Call Φ) (Value (instrTrg (τ := Types) f))} {w : Log Empty Φ} :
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

private theorem mem_pure {X : Type} {x : X} {r : Except (Call Φ) X} {w : Log Empty Φ} :
    (r, w) ∈ Tagged.outcomes (pure x : Obs Φ X) ↔ r = .ok x ∧ w = 1 := by
  change (r, w) = (.ok x, 1) ↔ _
  exact Prod.ext_iff

private theorem of_mul_ne_one (e : Event (α := Empty) (Φ := Φ)) (w : Log Empty Φ) :
    FreeMonoid.of e * w ≠ 1 := by
  intro h
  have := congrArg FreeMonoid.toList h
  simp at this

private theorem of_mul_inj {e e' : Event (α := Empty) (Φ := Φ)} {w w' : Log Empty Φ}
    (h : FreeMonoid.of e * w = FreeMonoid.of e' * w') : e = e' ∧ w = w' := by
  have := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.cons.injEq] at this
  exact ⟨this.1, by simpa using congrArg FreeMonoid.ofList this.2⟩

/-- The pending call is the only observation of a request with an empty log. -/
private theorem request_log_one {X : Type} {f : Φ} {x : Value (instrSrc (τ := Types) f)}
    {k : Value (instrTrg (τ := Types) f) → Obs Φ X} {r : Except (Call Φ) X} :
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

/-- After a request, one completed exchange selects the continuation's observations. -/
private theorem request_mem_reply {X : Type} {f : Φ} {x : Value (instrSrc (τ := Types) f)}
    {k : Value (instrTrg (τ := Types) f) → Obs Φ X} (y : Value (instrTrg (τ := Types) f))
    {r : Except (Call Φ) X} {w : Log Empty Φ} :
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

private theorem request_pending {A : Types} {b : Term Φ 1} (f : Φ) (a : Constructor (instrSrc f))
    (d : Derivation Φ Γ₀ (.snoc .nil (instrTrg f)) b A) {r : Except (Call Φ) (Value A)} :
    (r, 1) ∈ Tagged.outcomes (prun (.let₁ (.op (f := f) a.derivation) d) closedEnv) ↔
      r = .error ⟨f, a.value⟩ := by
  rw [request_prun]
  exact request_log_one

private theorem ret_ne_request {A : Types} (v : Constructor A)
    {f : Φ} {arg : Constructor (instrSrc f)}
    {k : Term Φ 1} {dk : Derivation Φ Γ₀ (.snoc .nil (instrTrg f)) k A}
    {next : Constructor (instrTrg f) → Term Φ 0}
    (p : ∀ x, Head A (next x))
    (replay : ∀ x, AbortEquiv false Γ₀ .nil (Tm.instantiate k x.term) (next x) A) :
    prun (Head.ret (Φ := Φ) v).typing closedEnv ≠
      prun (Head.request f arg dk next p replay).typing closedEnv := by
  intro eq
  have obs : (Except.ok v.value, (1 : Log Empty Φ)) ∈
      Tagged.outcomes (prun (Head.ret (Φ := Φ) v).typing closedEnv) := by
    rw [Head.typing, constructor_prun]
    exact mem_pure.mpr ⟨rfl, rfl⟩
  rw [eq] at obs
  cases (request_pending f arg dk).mp obs

private theorem request_heads_eq {A : Types}
    {f g : Φ} {a : Constructor (instrSrc f)} {b : Constructor (instrSrc g)}
    {k l : Term Φ 1} {dk : Derivation Φ Γ₀ (.snoc .nil (instrTrg f)) k A}
    {dl : Derivation Φ Γ₀ (.snoc .nil (instrTrg g)) l A}
    {next : Constructor (instrTrg f) → Term Φ 0} {next' : Constructor (instrTrg g) → Term Φ 0}
    (p : ∀ x, Head A (next x)) (q : ∀ x, Head A (next' x))
    (hp : ∀ x, AbortEquiv false Γ₀ .nil (Tm.instantiate k x.term) (next x) A)
    (hq : ∀ x, AbortEquiv false Γ₀ .nil (Tm.instantiate l x.term) (next' x) A)
    (eq : prun (Head.request f a dk next p hp).typing closedEnv =
      prun (Head.request g b dl next' q hq).typing closedEnv) :
    f = g ∧ HEq a b := by
  have mine := (request_pending f a dk).mpr rfl
  change (_, _) ∈ Tagged.outcomes (prun (Head.request f a dk next p hp).typing closedEnv) at mine
  rw [eq] at mine
  have calls := Except.error.inj ((request_pending g b dl).mp mine)
  obtain ⟨rfl, args⟩ := Call.mk.inj calls
  exact ⟨rfl, heq_of_eq (Constructor.value_injective (eq_of_heq args))⟩

private theorem request_heads_replies {A : Types} {f : Φ} {a : Constructor (instrSrc f)}
    {k l : Term Φ 1} {dk : Derivation Φ Γ₀ (.snoc .nil (instrTrg f)) k A}
    {dl : Derivation Φ Γ₀ (.snoc .nil (instrTrg f)) l A}
    {next next' : Constructor (instrTrg f) → Term Φ 0}
    (p : ∀ x, Head A (next x)) (q : ∀ x, Head A (next' x))
    (hp : ∀ x, AbortEquiv false Γ₀ .nil (Tm.instantiate k x.term) (next x) A)
    (hq : ∀ x, AbortEquiv false Γ₀ .nil (Tm.instantiate l x.term) (next' x) A)
    (eq : prun (Head.request f a dk next p hp).typing closedEnv =
      prun (Head.request f a dl next' q hq).typing closedEnv)
    (x : Constructor (instrTrg f)) :
    prun (p x).typing closedEnv = prun (q x).typing closedEnv := by
  simp only [Head.typing, request_prun] at eq
  have conts : prun dk (closedEnv.snoc x.value) = prun dl (closedEnv.snoc x.value) := by
    apply Tagged.outcomes_injective
    ext ⟨r, w⟩
    rw [← request_mem_reply (k := fun y => prun dk (closedEnv.snoc y)) x.value,
      ← request_mem_reply (k := fun y => prun dl (closedEnv.snoc y)) x.value, eq]
  exact (prun_instantiate dk x (p x).typing (hp x) closedEnv).symm.trans
    (conts.trans (prun_instantiate dl x (q x).typing (hq x) closedEnv))

/-- Reflect equal pending-request runs of heads into the repaired equations. -/
theorem Head.reflect {A : Types} {t u : Term Φ 0} (p : Head A t) (q : Head A u)
    (eq : prun p.typing closedEnv = prun q.typing closedEnv) :
    AbortEquiv false Γ₀ .nil t u A := by
  induction p generalizing u with
  | ret a =>
    cases q with
    | ret b =>
      simp only [Head.typing, constructor_prun] at eq
      have h : (Except.ok a.value, (1 : Log Empty Φ)) ∈
          Tagged.outcomes (pure a.value : Obs Φ (Value A)) := mem_pure.mpr ⟨rfl, rfl⟩
      rw [eq] at h
      obtain ⟨equal, _⟩ := mem_pure.mp h
      obtain rfl := Constructor.value_injective (Except.ok.inj equal)
      exact Refinement.refl (constructor_typed a)
    | request _ _ _ _ heads replay => exact (ret_ne_request a heads replay eq).elim
  | request f a dk _ p hp ih =>
    cases q with
    | ret b => exact (ret_ne_request b p hp eq.symm).elim
    | request g b dl _ q hq =>
      obtain ⟨rfl, same⟩ := request_heads_eq p q hp hq eq
      obtain rfl := eq_of_heq same
      apply Refinement.let₁ (Refinement.refl (.op (constructor_typed a)))
      apply constructor_ext (instrTrg f) dk.toHasType dl.toHasType
      intro x
      exact (hp x).trans ((ih x (q x) (request_heads_replies p q hp hq eq x)).trans
        (AbortEquiv.symm (hq x)))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
