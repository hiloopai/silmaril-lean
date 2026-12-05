module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Calls.Defs

public section

/-! # The calls lane: dispatch and immediate laws -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Calls

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Elab.Calls Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Lower.Calls

theorem callForm?_returnForm? {i j : TInstr} (h : returnForm? i = some j) :
    callForm? j = some i := by
  cases i <;> simp [returnForm?] at h <;> subst h <;> rfl

theorem returnForm?_injective {i i' j : TInstr} (h : returnForm? i = some j)
    (h' : returnForm? i' = some j) : i = i' := by
  have := callForm?_returnForm? h
  rw [callForm?_returnForm? h'] at this
  exact (Option.some.inj this).symm

theorem classify_direct {ι : Type} {s : Scope} {c : Instr ι} {f : Ident}
    (h : classify s c = .direct f) :
    c.desc = .get f ∧ s.isFunc f.desc = true ∧ s.isLocal f.desc = false := by
  rcases c with ⟨d, _, _⟩
  simp only [classify, Instr.desc] at h ⊢
  split at h
  · split at h <;> simp_all
  all_goals (repeat' split at h) <;> simp_all

theorem classify_tableNamed {ι : Type} {s : Scope} {c : Instr ι} {tab ft : Ident}
    {idx : Instr ι} (h : classify s c = .tableNamed tab idx ft) :
    s.isLocal tab.desc = false ∧ ∃ n, s.table? tab.desc = some ⟨n, .type_ ft⟩ := by
  rcases c with ⟨d, _, _⟩
  simp only [classify, Instr.desc] at h ⊢
  split at h
  · split at h <;> simp_all
  all_goals (repeat' split at h) <;> simp_all

theorem unhint_withHints (r : String → String) (h : Hints) (code : List TInstr) :
    (withHints r h code).map unhint = code.map unhint := by
  unfold withHints
  split
  · rfl
  · split
    · rename_i last hl
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
      simp [unhint]
    · rfl

theorem lowerHints_values {r : String → String} (hr : Function.Injective r) {h₁ h₂ : Hints}
    (h : lowerHints r h₁ = lowerHints r h₂) : Hints.values h₁ = Hints.values h₂ := by
  have key : ∀ a b : List (Ident × Nat),
      a.map (fun (f, p) => (index r f, p)) = b.map (fun (f, p) => (index r f, p)) →
      a.map (fun (f, p) => (f.desc, p)) = b.map (fun (f, p) => (f.desc, p)) := by
    intro a
    induction a with
    | nil => intro b hb; cases b <;> simp_all
    | cons x a ih =>
      intro b hb
      cases b with
      | nil => simp at hb
      | cons y b =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq, index, TIdx.id.injEq] at hb ⊢
        exact ⟨⟨hr hb.1.1, hb.1.2⟩, ih b hb.2⟩
  rcases h₁ with ⟨b₁, f₁, t₁⟩
  rcases h₂ with ⟨b₂, f₂, t₂⟩
  simp only [lowerHints, Target.Hints.mk.injEq] at h
  obtain ⟨hb, hf, ht⟩ := h
  simp only [Hints.values, hb, hf, Prod.mk.injEq, true_and]
  cases t₁ <;> cases t₂ <;> simp_all
  exact key _ _ ht

theorem checkCarrier_targets {h : Hints} {code : List TInstr} {last : TInstr}
    (hc : checkCarrier h code = .ok ()) (ht : h.targets.isSome) (hl : code.getLast? = some last) :
    targetsCarrier last = true := by
  rcases h with ⟨b, f, t⟩
  cases t with
  | none => simp at ht
  | some t =>
    cases htc : targetsCarrier last
    · exfalso
      cases b <;> cases f <;> cases hf : freqCarrier last <;>
        simp_all [checkCarrier, Hints.isEmpty, bind, Except.bind, throw,
          throwThe, MonadExceptOf.throw]
    · rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Calls
