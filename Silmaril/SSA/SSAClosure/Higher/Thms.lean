module

public import Silmaril.SSA.SSAClosure.Higher.Defs
import Silmaril.Proofs.SSA.SSAClosure.Higher

/-! # Returning calls and typed elaboration of literal references -/

public section

namespace SSA.Closure

variable {M : Schema} {R : M.T} {Γ : Ctx M.sig} (I : Runtime M)

/-- A returning callee receives the actual argument and a return address
that captures the caller. `Program.next_close` applies when it returns. -/
theorem Body.apply_eval {k j : M.Kind} {A : M.T} (abi : .prod A (M.code j) = M.arg k)
    (f : Ord.Val M.sig Γ (M.code k)) (a : Ord.Val M.sig Γ A)
    {E : Ctx M.sig} (after : M.Site j E) (ρ : Ren E Γ) (γ : I.ctx Γ) :
    (Body.apply (R := R) abi f a after ρ).eval I γ =
      {Sum.inr (resume (I.model.interpP f.tm γ)
        (abi ▸ (I.model.interpP a.tm γ, I.close after ρ γ)))} :=
  Proofs.apply_eval I abi f a after ρ γ

namespace Scope

variable {B C : Type} [Fintype B] [DecidableEq B] {N : M.sig.Ty → Type}
  (P : Parameters.Higher.Program B C) (all : List (Option B)) (bind : Option B → Sigma N)
  {b : B} {n : Option B}

theorem fields_exact (covers : ∀ x, x ∈ all) (distinct : Function.Injective bind) (x : Option B) :
    bind x ∈ fields P all bind n ↔ x ∈ P.flow.live n :=
  Closure.Proofs.fields_exact P all bind covers distinct x

/-- In the parameter graph, live-ins plus the creating parameter suffice.
This uses neither reachability nor a layout premise. -/
theorem fields_sub (ref : Sum.inr b ∈ P.names n) :
    fields P all bind (some b) ⊆ bind n :: fields P all bind n :=
  Closure.Proofs.fields_sub P all bind ref

/-- When a reference layout exists, an external captured parameter's
owner strictly dominates the creation point. -/
theorem fields_owner {D : B → Option B} (layout : P.Layout D) (ref : Sum.inr b ∈ P.names n)
    (covers : ∀ x, x ∈ all) (distinct : Function.Injective bind)
    {x : Option B} (hx : bind x ∈ fields P all bind (some b)) :
    x = n ∨ Ord.Flow.SAnc D x n ∧ P.flow.SDom x n :=
  capture_owner (P.layout_iff.mp layout) ref ((fields_exact P all bind covers distinct x).mp hx) rfl

/-- Entry closure is equivalent to local parameter use at main and
dominance of each *creation* by every captured parameter's owner.
There is no condition on where a closure is invoked. -/
theorem closed_iff_dominates (covers : ∀ x, x ∈ all) (distinct : Function.Injective bind) :
    P.flow.live none = ∅ ↔
      (∀ x, Sum.inl x ∈ P.names none → x = none) ∧
      ∀ n b x, Sum.inr b ∈ P.names n → bind x ∈ fields P all bind (some b) → P.flow.Dom x n :=
  Closure.Proofs.closed_iff_dominates P all bind covers distinct

/-- On a reachable reference graph this condition is also equivalent
to a lexical layout. No layout search or order on dynamic calls is needed. -/
theorem layout_iff_dominates (covers : ∀ x, x ∈ all) (distinct : Function.Injective bind)
    (hr : ∀ b, P.flow.Reach (some b)) :
    (∃ D, P.Layout D) ↔
      (∀ x, Sum.inl x ∈ P.names none → x = none) ∧
      ∀ n b x, Sum.inr b ∈ P.names n → bind x ∈ fields P all bind (some b) → P.flow.Dom x n :=
  (P.exists_layout_iff hr).trans (closed_iff_dominates P all bind covers distinct)

/-- Generate a typed literal at a reference edge. Additional local bindings
can surround the parameter and incoming fields. -/
@[expose] def reference [DecidableEq (Sigma N)] {k : M.Kind} (ref : Sum.inr b ∈ P.names n)
    (i : M.Site k (ctx (fields P all bind (some b)))) (before after : List (Sigma N))
    (body : Body M R (M.code k :: ctx (before ++ (bind n :: fields P all bind n) ++ after))) :
    Body M R (ctx (before ++ (bind n :: fields P all bind n) ++ after)) :=
  literal _ _ i (fun _ h => List.mem_append_left after
    (List.mem_append_right before (fields_sub P all bind ref h))) body

end Scope

end SSA.Closure
