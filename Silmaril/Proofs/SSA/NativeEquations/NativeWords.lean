module

public import Silmaril.SSA.NativeEquations.Words.Defs
import Silmaril.Proofs.SSA.NativeEquations.Trace

/-! # Exact normalization and separation under repaired LetIter equality -/

public section

namespace SSA.NativeEquations.Words.Proofs

open Silmaril.Isotope Silmaril.Isotope.LetIter
open Silmaril.Isotope.LetIter.LocallyNameless

attribute [local instance] types effects

variable {P E : Type} {n m : Nat}

local notation "Γ₀" => (Silmaril.Isotope.Ctx.nil : Silmaril.Isotope.Ctx Empty (Silmaril.Ty Empty))

theorem calls_bsubst (fs : List (P ⊕ E)) (σ : Fin n → LocallyNameless.Tm Empty (P ⊕ E) m) :
    LocallyNameless.Tm.bsubst σ (nativeCalls fs) = nativeCalls fs := by
  induction fs generalizing n m with
  | nil => rfl
  | cons f fs ih => simp only [nativeCalls, LocallyNameless.Tm.bsubst, ih]

theorem native_visible (β : BoundCtx (Silmaril.Ty Empty) n) (fs : List (P ⊕ E)) :
    Equiv false Γ₀ β (nativeCalls fs) (nativeCalls (visible fs)) U := by
  induction fs generalizing n with
  | nil => exact .refl .unit
  | cons f fs ih =>
    cases f with
    | inl p =>
      have h := Equiv.letBeta (pureEff := false) (a := .op (Sum.inl p : P ⊕ E) .unit)
        (.op rfl .unit) (.op .unit) (callsTyped (β.snoc U) fs).toHasType
      rw [LocallyNameless.Tm.instantiate, calls_bsubst] at h
      exact h.trans (ih β)
    | inr e => exact .let₁ (.refl (.op .unit)) (ih (β.snoc U))

private theorem normalize (β : BoundCtx (Silmaril.Ty Empty) n) (fs : List (P ⊕ E)) (s : Bool) :
    Equiv false Γ₀ β (native fs s) (native (visible fs) s) U := by
  cases s
  · exact native_visible β fs
  · exact .iter (native_visible β fs) (.refl (.inr .bv))

local notation "J" => instructions P E
local notation "M" => Tree.contMonad (Reply (P ⊕ E))

theorem respects : Silmaril.Isotope.Semantics.InstructionModel.RespectsPure (ε := Bool) J := by
  rintro (p | e) hp
  · exact ⟨fun _ => (), fun _ => rfl⟩
  · cases hp

variable {β : BoundCtx (Silmaril.Ty Empty) n}

theorem denote_calls (fs : List (P ⊕ E)) (ρ : Silmaril.Isotope.Semantics.BoundEnv D β) :
    (callsTyped β fs).denote D J (fun x => x.elim) ρ = trace () false (visible fs) := by
  induction fs generalizing n with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | inl p =>
      change Tree.bind (Tree.bind (Tree.ret ()) (fun _ => Tree.ret ())) _ = _
      erw [Tree.ret_bind, Tree.ret_bind]
      exact ih (ρ.snoc (A := U) ())
    | inr e =>
      change Tree.bind (Tree.bind (Tree.ret ()) (fun _ => Tree.node (Sum.inr e : P ⊕ E) Tree.ret)) _ = _
      erw [Tree.ret_bind, Tree.bind_node]
      congr 1
      funext r
      erw [Tree.ret_bind]
      exact ih (ρ.snoc (A := U) r)

theorem denote_native (fs : List (P ⊕ E)) (s : Bool) (ρ : Silmaril.Isotope.Semantics.BoundEnv D β) :
    (typed β fs s).denote D J (fun x => x.elim) ρ = trace () s (visible fs) := by
  cases s
  · exact denote_calls fs ρ
  · change Tree.bind ((callsTyped β fs).denote D J (fun x => x.elim) ρ)
      (fun a => (M).iter (fun p =>
        Tree.bind (Tree.bind (Tree.ret p.2) (fun x => Tree.ret (.inr x))) Tree.ret) ((), a)) = _
    rw [denote_calls]
    apply trace_bind
    simp only [Tree.ret_bind]
    exact congrFun (Continuous.repeat_bot M Prod.snd) ((), ())

theorem necessary {fs gs : List (P ⊕ E)} {s t : Bool}
    (h : AbortEquiv false Γ₀ .nil (native fs s) (native gs t) U) :
    visible fs = visible gs ∧ s = t := by
  have he := LetIter.Semantics.Categorical.denote_eq_of_abortEquiv_nil Empty.elim J respects h
    (typed .nil fs s) (typed .nil gs t) (fun i => Fin.elim0 i)
  rw [denote_native, denote_native] at he
  exact trace_inj () he

theorem sufficient {fs gs : List (P ⊕ E)} {s t : Bool} (h : visible fs = visible gs ∧ s = t) :
    Equiv false Γ₀ .nil (native fs s) (native gs t) U := by
  obtain ⟨he, rfl⟩ := h
  exact (normalize .nil fs s).trans (he ▸ (normalize .nil gs s).symm)

end SSA.NativeEquations.Words.Proofs
