module

public import Silmaril.Logic.Lem.Directives.Linker.External.Check
public import Silmaril.Logic.Lem.Directives.Linker.External.Meaning
public import Silmaril.Logic.Lem.Directives.Linker.External.Sorts
import Silmaril.Proofs.Logic.Lem.Directives.Linker.External.Format
import Silmaril.Proofs.Logic.Lem.Directives.Linker.External.Meaning
import Silmaril.Proofs.Logic.Lem.Directives.Linker.External.Sorts

/-! # Source checks and conditional backend soundness -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.External
open Core Elaboration

theorem Format.split_spec (cs : List Char) (parts : Format.Chunks) :
    Format.split cs = parts ↔ Format.Segments cs parts :=
  ⟨fun h => h ▸ Format.Proofs.segments cs, Format.Proofs.specified⟩

variable {t : Surface.Target} {s : Scope} {d : Surface.DeclNode} {a : Special t s d}

theorem Inputs.chunks {w} (p : Inputs w a) {parts} (h : Format.Segments a.format.toList parts) :
    parts.2.length = p.holes.length := by
  rw [← (Format.split_spec _ _).mpr h, a.formatOK.2, ← p.ordered, List.length_map]

theorem Inputs.lowered {w : World} (p : Inputs w.frame a) (checked : p.Checked)
    (i : Fin p.holes.length) :
    Lowers w s.visible p.params a.locals p.domains (p.holes.get i).expr.val (p.types i) (p.args i).erase :=
  checked _ (List.mem_map_of_mem (List.get_mem p.holes i))

/-- The format meaning composes with substitution in any caller.
This step needs no agreement with the source subject. -/
theorem Inputs.eval_use {w} (u : Inputs w a) (body : u.Recipe) {m} {Γ : Ctx u.params.length m}
    (f : Formats w.types) (args : Inline.Sub w.frag u.domains Γ) (δ : TyEnv u.params.length)
    (ρ : @Env _ _ w.types δ Γ) (backend : u.Interprets f δ body) :
    letI := w.types
    u.use f args δ ρ = some ((Inline.subst args (Inline.subst u.args body)).eval w.runtime δ ρ) :=
  Proofs.eval_use u body f args δ ρ backend

namespace Printer
variable {w : Frame} (p : Printer w a) (body : p.Recipe)

theorem factors_of_syntax (b : Body w.frag ⟨p.params.length, Ty.arrows p.domains p.result⟩)
    (hb : ∀ δ, w.runtime _ p.symbol δ = @Term.value _ w.types _ _ w.runtime b δ)
    (eq : (beta (Inline.subst p.args body)).erase = (beta (p.applyBody b)).erase) :
    p.Factors body := Proofs.factors p body b hb eq

/-- Compare against the original body, including its canonical symbol
and all global type instances. Failure is inconclusive. -/
def factors? (cmp : SymbolEq w.frag) : Option (PLift (p.Factors body)) := do
  let ⟨_, _, found, b, agrees⟩ ← w.bodyAt a.key
  (by
    cases Option.some.inj (found.symm.trans p.found)
    exact (sameSyntaxWith cmp (beta (Inline.subst p.args body)).erase (beta (p.applyBody b)).erase).map
      fun h => ⟨p.factors_of_syntax body b agrees h.down⟩)

/-- The source check is uniform. Backend agreement is needed only
at this type instance. Caller locals cannot capture template binders. -/
theorem sound {m} {Γ : Ctx p.params.length m} (f : Formats w.types)
    (args : Inline.Sub w.frag p.domains Γ) (δ : TyEnv p.params.length)
    (ρ : @Env _ _ w.types δ Γ) (factor : p.Factors body) (backend : p.Interprets f δ body) :
    letI := w.types
    p.use f args δ ρ = some (p.source δ (fun i => (args i).eval w.runtime δ ρ)) := by
  let _ := w.types
  rw [p.toInputs.eval_use body f args δ ρ backend, Inline.eval_subst, factor]

end Printer

namespace Sorts

variable (a : Sorts t s d) {n} (ν : Fin a.head.numArity → Nat) (σ : Fin a.head.arity → Ty n)
  (env : SortEnv) (δ : TyEnv n)

/-- Every source position has its declared kind, with no omitted positions. -/
theorem kind_iff (j : Nat) :
    ((∃ i, a.typeIndex i = j) ↔ a.kinds[j]? = some .ty) ∧
    ((∃ i, a.sizeIndex i = j) ↔ a.kinds[j]? = some .length) :=
  Proofs.kind_iff a j

theorem satisfied_iff : a.satisfied env δ (a.annotate ν σ) ↔ a.requires ν σ env δ :=
  Proofs.satisfied a env δ ν σ

/-- Sort membership and the interpretation of a carrier replacement
are separate obligations. Missing named sorts admit no denotation. -/
theorem sound {D : TypeModel} {r : Carriers.Expansion.Table} (ok : Carriers.Expansion.Agrees r D)
    (v : HOL.Pointed) :
    a.denotes env δ D r (a.annotate ν σ) v ↔
      a.requires ν σ env δ ∧ @Ty.denote _ D δ (.named a.head ν σ) = v := by
  rw [denotes, satisfied_iff, erase, Carriers.Expansion.denote ok _ δ]

end Sorts
end Silmaril.Logic.Lem.Directives.Linker.External
