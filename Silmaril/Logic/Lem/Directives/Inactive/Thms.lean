module

public import Silmaril.Logic.Lem.Directives.Inactive.Check
public import Silmaril.Logic.Lem.CrossTarget.Replay.Thms
import Silmaril.Proofs.Logic.Lem.Directives.Inactive

/-! # Meaning of a privately checked candidate at one use -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives
namespace Inactive
open Core Elaboration CrossTarget
variable {ss t path l} {d : Spine t ss} {a : Site d path l} {k req rhs fuel}
    (c : Candidate a k req rhs fuel)

theorem Candidate.typed : Private.TypedBody d a.world a.info.context a.scope k req.1 req.2 rhs fuel ∨
    Inserted a k req rhs c.term :=
  c.lowered.imp_left fun h => ⟨c.installed, c.term, h⟩

/-- Abstract exactly the ordered class arguments before specializing the template. -/
def Candidate.closed : Elaboration.Body (a.view k fuel).frag req.2.lower :=
  Classes.abstractArgs (req.2.domains Ty.param) c.term

/-- No meaning for private imports is inferred from a backend token.
The equation holds for every supplied interpretation. -/
theorem Candidate.eval_closed {T : TypeModel} (M : Model (a.view k fuel).frag)
    (δ : TyEnv req.2.plain.arity) (ds : Env δ (req.2.domains Ty.param)) :
    Curried.uncurry δ _ _ (c.closed.value M δ) ds =
      c.term.eval M δ (Indreln.Binders.extend (fun i => i.elim0) ds) :=
  Classes.eval_abstractArgs M δ c.term _ ds

/-- Align the ordered instances available at this occurrence, even
when the final development installs additional factories. -/
theorem Candidate.factories (c : Candidate a k req rhs fuel) {v} {d' : Spine v ss}
    {a' : Site d' path l} {k' req' rhs' fuel'}
    (c' : Candidate a' k' req' rhs' fuel') (eq : a.info.context.factories = a'.info.context.factories) :
    Nonempty (Factories.Table a.world a'.world a.info.context.factories) := by
  obtain ⟨xs, hx⟩ := c.installed
  obtain ⟨ys, hy⟩ := c'.installed
  exact Factories.aligned (xs := xs) (ys := ys) hx (by rw [eq]; exact hy)

theorem Pair.factories {h : Spine .hol ss} {i : Spine .isabelle ss} {ts b} (p : Pair h i path l ts b) :
    Nonempty (Factories.Table p.val.1.site.world p.val.2.site.world p.val.1.site.info.context.factories) :=
  p.val.1.body.factories p.val.2.body p.property.2.2.2

end Inactive

namespace Linker
open Core Elaboration
variable {F : Fragment} {T : TypeModel} {n d k : Nat} {Γ : Ctx n d}

theorem eval_insertBody_value (M : Model F) (r : Ref F n) (b : Body F r.scheme) (δ : TyEnv n) (ρ : Env δ Γ) :
    (insertBody r b).eval M δ ρ = instanceValue M r b δ :=
  Proofs.instance_value M r b δ ρ

/-- Exact criterion for substitution at a partial or fully applied use.
It compares the original closed function and symbol on these arguments
only. An empty list compares the function values themselves. -/
theorem insertBody_apps_iff (M : Model F) (r : Ref F n) (b : Body F r.scheme) (δ : TyEnv n) (ρ : Env δ Γ)
    (args : Ctx n k) (result : Ty n) (e : r.type = Ty.arrows args result) (xs : ∀ i, Term F Γ (args i)) :
    (beta (Term.apps (e ▸ insertBody r b) xs)).eval M δ ρ = (Term.apps (e ▸ Term.global r) xs).eval M δ ρ ↔
      Curried.uncurry δ args result (e ▸ instanceValue M r b δ) (fun i => (xs i).eval M δ ρ) =
      Curried.uncurry δ args result (e ▸ r.eval M δ) (fun i => (xs i).eval M δ ρ) :=
  Proofs.use_iff M r b δ ρ args result e xs

end Linker
end Silmaril.Logic.Lem.Directives
