module

public import Silmaril.Logic.Lem.Directives.Linker.External.Meaning

public section
namespace Silmaril.Logic.Lem.Directives.Linker.External.Proofs
open Core Elaboration

variable {w : Frame} {t : Surface.Target} {s : Scope} {d : Surface.DeclNode}
  {a : Special t s d} (p : Printer w a) (body : p.Recipe)

theorem factors (b : Body w.frag ⟨p.params.length, Ty.arrows p.domains p.result⟩)
    (hb : ∀ δ, w.runtime _ p.symbol δ = @Term.value _ w.types _ _ w.runtime b δ)
    (syntaxEq : (beta (Inline.subst p.args body)).erase = (beta (p.applyBody b)).erase) :
    p.Factors body := by
  let _ := w.types
  intro δ ρ
  rw [← eval_beta, Term.erase_injective syntaxEq, eval_beta, Printer.applyBody, Term.eval_apps,
    Inline.eval_subst, Printer.source, hb]
  have empty : (fun (i : Fin 0) => (i.elim0 : Term w.frag p.domains (Fin.elim0 i)).eval w.runtime δ ρ) =
      (fun i : Fin 0 => i.elim0) := funext fun i => i.elim0
  rw [empty]
  rfl

theorem eval_use (u : Inputs w a) (recipe : u.Recipe) {m} {Γ : Ctx u.params.length m}
    (f : Formats w.types) (args : Inline.Sub w.frag u.domains Γ) (δ : TyEnv u.params.length)
    (ρ : @Env _ _ w.types δ Γ) (backend : u.Interprets f δ recipe) :
    letI := w.types
    u.use f args δ ρ = some ((Inline.subst args (Inline.subst u.args recipe)).eval w.runtime δ ρ) := by
  let _ := w.types
  unfold Inputs.Interprets at backend
  simp only [Inputs.use, backend, Option.map_some, Inline.eval_subst]

end Silmaril.Logic.Lem.Directives.Linker.External.Proofs
