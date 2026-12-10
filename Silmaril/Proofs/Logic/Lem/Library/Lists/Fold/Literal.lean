module

public import Silmaril.Logic.Lem.Library.Lists.Fold.Literal.Defs

public section
namespace Silmaril.Logic.Lem.Library.Lists.Fold.Literal.Proofs
open Core Recursion.Spine
open scoped Shallow

/-- Recover the actual instance inferred by the elaborator. Its two
entries compute, but the entire function requires extensionality. -/
private def instance? {F : Fragment} {l} : Linked F 2 l → Option (Fin 2 → Ty 2)
  | .global r => if h : r.scheme.arity = 2 then
      some (cast (congrArg (fun n => Fin n → Ty 2) h) r.args) else none
  | .lam _ b => instance? b
  | .app f x => instance? f <|> instance? x
  | _ => none

private def args (d : Fold) := (instance? (arms d).cons.erase).get (by cases d <;> lem_rfl)

private theorem args_eq (d : Fold) : args d = Ty.param := by
  apply funext
  cases d <;> decide +kernel

private abbrev Sub (d : Fold) := {σ : Fin 2 → Ty 2 // (schemeTy d).subst σ = schemeTy d}

private def actual (d : Fold) : Sub d := ⟨args d, by rw [args_eq]; exact Ty.subst_id _⟩
private def canonical (d : Fold) : Sub d := ⟨Ty.param, Ty.subst_id _⟩

private def recur {l} {Γ : Ctx 2 l} {d : Fold} (u : Sub d) :
    Term (world.frag.sum (decl (schemeTy d))) Γ (schemeTy d) :=
  (Ref.mk (F := world.frag.sum (decl (schemeTy d))) ⟨2, schemeTy d⟩ (.inr .fresh) u.val).term u.property

private def branch (d : Fold) (u : Sub d) :
    Term (world.frag.sum (decl (schemeTy d))) (stepCtx (element d)) (schemeTy d) :=
  match d with
  | .right =>
    .lam (.lam (.lam (.app (.app (.var 2) (.var 4))
      (.app (.app (.app (recur u) (.var 2)) (.var 1)) (.var 3)))))
  | .left =>
    .lam (.lam (.lam (.app (.app (.app (recur u) (.var 2))
      (.app (.app (.var 2) (.var 1)) (.var 4))) (.var 3))))

private def template (d : Fold) (u : Sub d) : Arms world.frag (element d) (schemeTy d) :=
  ⟨d.pos _ _, d.seed _ _, branch d u⟩

private theorem arms_eq (d : Fold) : arms d = template d (canonical d) := by
  have h : arms d = template d (actual d) := by cases d <;> lem_rfl
  exact h.trans (congrArg (template d) (Subtype.ext (args_eq d)))

private def compiled (d : Fold) : Compiled (template d (canonical d)) :=
  (compile _).get (by cases d <;> lem_rfl)

theorem certified (d : Fold) : ∃ q : Compiled (arms d), compile (arms d) = some q ∧ d.Matches q := by
  rw [arms_eq]
  refine ⟨compiled d, (Option.some_get _).symm, ?_⟩
  exact ((d.certify (compiled d)).get (by cases d <;> lem_rfl)).down

private theorem hasSite (d : Fold) (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle) :
    (site d t).isSome = true := by
  rcases ht with rfl | rfl <;> cases d <;> lem_rfl

theorem recorded (d : Fold) (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle)
    (q : Compiled (arms d)) :
    ∃ decl, site d t = some decl ∧
      Records t (installed d q).frame ((scope d).bind (name d)) decl.val (publication (key d)) := by
  let decl := (site d t).get (hasSite d t ht)
  refine ⟨decl, (Option.some_get _).symm, ?_⟩
  let checked := check t (installed d q).frame ((scope d).bind (name d)) (publication (key d)) decl
  have ok : checked.toOption.isSome = true := by
    rcases ht with rfl | rfl <;> cases d <;> lem_rfl
  exact (Shallow.success checked ok).val.down

end Silmaril.Logic.Lem.Library.Lists.Fold.Literal.Proofs
