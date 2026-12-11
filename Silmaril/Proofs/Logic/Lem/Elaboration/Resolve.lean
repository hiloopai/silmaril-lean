module

public import Silmaril.Logic.Lem.Elaboration.Resolve.Defs
public import Silmaril.Logic.Lem.Inference.Thms

/-! Restore the source lowering derivation after rank-one inference. -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs
open Core
open Inference (forget)

variable {F : Fragment} {n d : Nat} {Γ : Ctx n d} {l : Linked F n d} {a : Ty n}

theorem type_tuple {ns : Namespace} {ps : List String} {a : Ty ps.length}
    (s : Surface.Span) (x last : Surface.Ty) (xs : List Surface.Ty) :
    TypeIn ns ps (.tuple ((x :: xs) ++ [last])) a ↔
      TypeIn ns ps ((x :: xs).foldr (fun t u => ⟨s, .tuple [t, u]⟩) last).val a := by
  induction xs generalizing x a with
  | nil => rfl
  | cons y ys ih =>
    constructor
    · intro h
      cases ys <;> cases h with
      | tuple hl hr => exact .prod hl ((ih y).mp hr)
    · intro h
      cases h with
      | prod hl hr =>
        cases ys <;> exact .tuple hl ((ih y).mpr hr)

theorem resolved_tuple {w : World} {ns : Namespace} {ls : List String} {a : Inference.Expr w.frag ls.length}
    (s : Surface.Span) (x last : Surface.Expr) (xs : List Surface.Expr) :
    Resolved w ns ls (.tuple ((x :: xs) ++ [last])) a ↔
      Resolved w ns ls ((x :: xs).foldr (fun t u => ⟨s, .tuple [t, u]⟩) last).val a := by
  induction xs generalizing x a with
  | nil => rfl
  | cons y ys ih =>
    constructor
    · intro h
      cases ys <;> cases h with
      | tuple hl hr => exact .pair hl ((ih y).mp hr)
    · intro h
      cases h with
      | pair hl hr =>
        cases ys <;> exact .tuple hl ((ih y).mpr hr)

private theorem isApp {f x} (h : HasType F Γ l a) (e : forget l = .app f x) :
    ∃ b t u, l = .app t u ∧ HasType F Γ t (.arr b a) ∧ forget t = f ∧
      HasType F Γ u b ∧ forget u = x := by
  cases h <;> cases e
  rename_i hx hf
  exact ⟨_, _, _, rfl, hf, rfl, hx, rfl⟩

private theorem isLam {f} (h : HasType F Γ l a) (e : forget l = .lam f) :
    ∃ b c t, l = .lam b t ∧ a = .arr b c ∧ HasType F (Γ.push b) t c ∧ forget t = f := by
  cases h <;> cases e
  rename_i ht
  exact ⟨_, _, _, rfl, rfl, ht, rfl⟩

private theorem isGlobal {s} {c : F.Const s} (h : HasType F Γ l a) (e : forget l = .global c) :
    ∃ args, l = .global ⟨s, c, args⟩ ∧ a = s.body.subst args := by
  cases h <;> cases e
  exact ⟨_, rfl, rfl⟩

private theorem one (σ : Fin 1 → Ty n) : σ = fun _ => σ 0 := by
  funext i
  rw [show i = 0 by omega]

private theorem two (σ : Fin 2 → Ty n) : σ = args₂ (σ 0) (σ 1) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  rw [show j = 0 by omega]
  rfl

variable {w : World} {ns : Namespace} {ps ls : List String} {e : Surface.ExprNode}
variable {u : Inference.Expr w.frag ls.length}

theorem recover (h : Resolved w ns ls e u) {Γ : Ctx ps.length ls.length}
    {l a} (typed : HasType w.frag Γ l a) (eq : forget l = u) : Lowers w ns ps ls Γ e a l := by
  induction h generalizing a with
  | var hp hi => cases typed <;> cases eq; exact .var hp hi
  | global c hl hk hc =>
    obtain ⟨σ, rfl, rfl⟩ := isGlobal typed eq
    exact .global ⟨_, c, σ⟩ hl hk hc
  | bool => cases typed <;> cases eq; exact .bool
  | paren _ ih => exact .paren (ih typed eq)
  | block _ ih => exact .block (ih typed eq)
  | binop _ ih => exact .binop (ih typed eq)
  | cons _ ih => exact .cons (ih typed eq)
  | app _ _ ih ik =>
    obtain ⟨_, _, _, rfl, hf, ef, hx, ex⟩ := isApp typed eq
    exact .app (ih hf ef) (ik hx ex)
  | lam hd hp _ _ ih =>
    obtain ⟨_, _, _, rfl, rfl, ht, et⟩ := isLam typed eq
    exact .lam hd ⟨_, _, hp, rfl, by simp⟩ (ih ht et)
  | letIn hb _ _ _ ih ik =>
    obtain ⟨_, _, _, rfl, hf, ef, hx, ex⟩ := isApp typed eq
    obtain ⟨_, _, _, rfl, ty, ht, et⟩ := isLam hf ef
    cases ty
    exact .letIn hb (ih hx ex) (ik ht et)
  | nil =>
    obtain ⟨σ, rfl, rfl⟩ := isGlobal typed eq
    rw [one σ]
    exact .nil
  | pair _ _ ih ik | tuple _ _ ih ik =>
    obtain ⟨_, _, _, rfl, hf, ef, hr, er⟩ := isApp typed eq
    obtain ⟨_, _, _, rfl, hg, eg, hl, el⟩ := isApp hf ef
    obtain ⟨σ, rfl, ty⟩ := isGlobal hg eg
    cases ty
    rw [two σ]
    first | exact .pair (ih hl el) (ik hr er) | exact .tuple (ih hl el) (ik hr er)
  | list _ _ ih ik =>
    obtain ⟨_, _, _, rfl, hf, ef, hr, er⟩ := isApp typed eq
    obtain ⟨_, _, _, rfl, hg, eg, hl, el⟩ := isApp hf ef
    obtain ⟨σ, rfl, ty⟩ := isGlobal hg eg
    cases ty
    rw [one σ]
    exact .list (ih hl el) (ik hr er)
  | ite _ _ _ ih ik im =>
    obtain ⟨_, _, _, rfl, hf, ef, hr, er⟩ := isApp typed eq
    obtain ⟨_, _, _, rfl, hg, eg, hl, el⟩ := isApp hf ef
    obtain ⟨_, _, _, rfl, hh, eh, hc, ec⟩ := isApp hg eg
    obtain ⟨σ, rfl, ty⟩ := isGlobal hh eh
    cases ty
    rw [one σ]
    exact .ite (ih hc ec) (ik hl el) (im hr er)

variable {w : World} {ns : Namespace} {ls : List String} {e : Surface.ExprNode}

theorem registered {u : Inference.Expr w.signatures.frag ls.length} (h : Resolved w.signatures ns ls e u) :
    Resolved w ns ls e u := by
  induction h with
  | var rest idx => exact .var rest idx
  | global c shadow known active => exact .global (w := w) c shadow known active
  | bool => exact .bool
  | paren _ ih => exact .paren ih
  | block _ ih => exact .block ih
  | app _ _ ih jh => exact .app ih jh
  | binop _ ih => exact .binop ih
  | cons _ ih => exact .cons ih
  | lam d p free _ ih => exact .lam d p free ih
  | letIn x free _ _ ih jh => exact .letIn x free ih jh
  | ite _ _ _ a b c => exact .ite a b c
  | pair _ _ ih jh => exact .pair ih jh
  | tuple _ _ ih jh => exact .tuple ih jh
  | nil => exact .nil
  | list _ _ ih jh => exact .list ih jh

end Silmaril.Logic.Lem.Elaboration.Proofs
