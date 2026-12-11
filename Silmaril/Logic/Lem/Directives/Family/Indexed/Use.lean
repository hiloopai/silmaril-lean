module

public import Silmaril.Logic.Lem.Directives.Family.Indexed.Check
public import Silmaril.Logic.Lem.Classes.Reconstruction.Read
public import Silmaril.Logic.Lem.Numeric.Shallow.Thms

/-! # The constructor injection at one length, type and dictionary assignment -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Family.Indexed
open Core Elaboration
open Indreln.Source.Sized (domains)
variable {n m b : Nat}

private theorem arrow (t : Numeric.Ty n b) (μ : Numeric.Assignment b) (τ : Fin n → Ty m) :
    (t.erase μ).subst τ = Ty.arrows (fun j => (((domains t).get j).erase μ).subst τ)
      (((result t).erase μ).subst τ) := by
  induction t <;> try rfl
  case arr x _ _ ih => exact congrArg (Ty.arr ((x.erase μ).subst τ)) ih

theorem Member.typed {w i ns p} {a : Numeric.Ty n b} (u : Member (w := w) i ns p a)
    (ν : Numeric.Assignment b) (σ : Fin n → Ty m) :
    (u.ref ν σ).type = Ty.arrows (u.fields ν σ) ((a.erase ν).subst σ) := by
  have eq := u.fit.agrees ν (by simp [Numeric.Satisfies]) _ (List.mem_singleton_self _)
  exact (arrow _ _ _).trans (congrArg (Ty.arrows _) ((Ty.subst_comp ..).symm.trans (congrArg (Ty.subst σ) eq)))

/-- Preserve a whole indexed family, including phantom indices, across
the same extension that carries the winner to the match. -/
theorem sized_after {w z : World} {k} (f : Numeric.Family w.frag) (found : w.familyAt k = some f)
    (e : Extension w z) :
    z.familyAt k = some (f.map e.hom) ∧
    (f.map e.hom).denote (z.runtimeAt e.types_eq) = f.denote w.runtime :=
  ⟨e.family found, (f.denote_map e.hom _).trans (congrArg f.denote e.runtime_reduct)⟩

def bindings (l : Pattern.Locals m) : Classes.Bindings l.ctx :=
  let s := Pattern.Linker.scope l
  cast (congrArg (fun ts : Pattern.Linker.Telescope m => Classes.Bindings ts.2) s.property.types.symm)
    (Classes.Adapter.dictionaries (l.map Prod.fst) s.val)

namespace Winner
variable {ns ty pats t z i hist} {l : Pattern.Locals m} {c : Priority.Column ns (l.map Prod.fst) ty pats}
  (a : Winner (z := z) c t i hist)
  (ν : Numeric.Assignment a.registered.params.sizes.length)
  (σ : Fin a.registered.params.types.length → Ty m)

abbrev layout := a.registered.layout ν σ

/-- Reuse the original symbols even if their spellings have been shadowed. -/
def ref (j : Fin a.registered.paths.length) : Ref (Classes.source z.frag) m :=
  ((a.registered.members j).ref ν σ).map (Classes.Symbol.map a.site.through.hom)

theorem typed (j : Fin a.registered.paths.length) :
    (a.ref ν σ j).type = Ty.arrows ((a.layout ν σ).fields j) (a.layout ν σ).carrier :=
  (a.registered.members j).typed ν σ

def clear (j : Fin a.registered.paths.length) : Bool :=
  let r := a.ref ν σ j
  TupleShape.clear r.type && Classes.Adapter.clearCall r.sym r.args

/-- Select in the preceding instance table at the use, before binding
any pattern variables. Keep the exact trees, including local dictionary slots. -/
structure Use where
  entries : List (Classes.Entry z.frag)
  installed : Classes.Adapter.Installed z (i.inventory ns).context.factories entries
  clear : ∀ j, a.clear ν σ j
  dicts : ∀ j, Classes.Reconstruction.Arguments (bindings l) (a.ref ν σ j).sym (a.ref ν σ j).args
  selected : ∀ j u, Classes.Selected entries ((dicts j).tree u)

def use? (depth := 128) : Option (Use a ν σ) := do
  let ⟨rs, hr⟩ ← Classes.Adapter.load z (i.inventory ns).context.factories
  if h : ∀ j, a.clear ν σ j then
    let ds ← Classes.collect fun j => Classes.Reconstruction.arguments? (bindings l) rs depth
      (a.ref ν σ j).sym (a.ref ν σ j).args
    return ⟨rs, hr, h, fun j => (ds j).val, fun j => (ds j).property⟩
  else none

namespace Use
variable {a ν σ} (u : Use a ν σ) {D : TypeModel} (M : Model z.frag) (δ : TyEnv m) (ρ : Env δ l.ctx)

def ctor (j : Fin a.registered.paths.length) :
    Term z.frag l.ctx (Ty.arrows ((a.layout ν σ).fields j) (a.layout ν σ).carrier) :=
  (a.typed ν σ j) ▸ (u.dicts j).code z.data

/-- The source injection applies the member to the interpreted evidence
and then the visible fields, in declaration order. -/
def make (p : (a.layout ν σ).Payload (D := D) δ) : Val δ (a.layout ν σ).carrier :=
  Curried.uncurry δ _ _ (cast (congrArg (Val δ) (a.typed ν σ p.1)) ((u.dicts p.1).meaning M δ ρ)) p.2

end Use
end Winner
end Silmaril.Logic.Lem.Directives.Family.Indexed
