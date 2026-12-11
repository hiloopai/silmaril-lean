module

public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Constructor
public import Silmaril.Logic.Lem.Pattern.Linker.Expression.Guard
public import Silmaril.Logic.Lem.Directives.Linker.Agreement

/-! # Authenticate a pattern introduction at a scoped constructor use -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Runtime
open Core Elaboration Pattern.Linker

variable {P : Prepared} {w : World}

theorem same_eval {I : TypeModel} {F : Fragment} {n d} {Γ : Ctx n d} {a b : Ty n}
    (M : Model F) {u : Term F Γ a} {v : Term F Γ b} (ty : a = b) (e : u.erase = v.erase)
    (δ : TyEnv n) (ρ : Env δ Γ) : HEq (u.eval M δ ρ) (v.eval M δ ρ) := by
  cases ty; rw [Term.erase_injective e]

/-- Use the existing lexical constructor checker. Compare its specialized
introduction and the pattern's maker with the same allocated branch.
Uncomparable symbols, shadowing or a different tag cannot supply evidence. -/
def maker (C : Runtime P w) : Maker w := fun ns ps l _ path b a make =>
  letI := w.types
  do
  let ⟨g, i, c⟩ ← ctorKey ns path >>= P.lookupCtor C.types
  let inst ← arguments? (g.law.head i) a
  let branch := g.focus i c inst.sizes inst.args
  let f := C.use branch
  let shape : Pattern.Closed _ _ := branch.useOp f .make
  let ctor : Term _ l.ctx _ := branch.intro f
  if h : (branch.group.layout branch.index branch.tag).arity = 1 ∧
      Ty.arrows branch.arg branch.self = .arr b a ∧
      Ty.arr ((Payload.type branch.fields).subst branch.args) branch.self = .arr b a then
    let ⟨he⟩ ← Directives.Linker.sameSyntaxWith w.symbolEq shape.erase make.erase
    let s := (scope l).property
    let raw ← (C.constructor (ns := ns) (ps := ps) (scope l).val path (some (.arr b a))).toOption
    let t ← (requireType path.root.span (.arr b a) raw).toOption
    let v := s.inward t.term
    let ⟨hc⟩ ← Directives.Linker.sameSyntaxWith w.symbolEq ctor.erase v.erase
    return ⟨v, by simpa only [Justified, child, v, SameScope.out_in] using t.lowers, fun δ ρ =>
      eq_of_heq ((same_eval w.runtime h.2.1 hc δ ρ).symm.trans ((branch.unary_intro f δ ρ h.1).symm.trans
        (same_eval w.runtime h.2.2 he δ (fun j => j.elim0))))⟩
  else none

end Silmaril.Logic.Lem.Datatype.Adapter.Runtime
