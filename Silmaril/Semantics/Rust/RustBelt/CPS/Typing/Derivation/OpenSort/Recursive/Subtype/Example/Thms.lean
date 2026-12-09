module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Example.Defs

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveSubtypeExample

open Iris Iris.Std Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]

theorem bodies_distinct : body long ≠ body short := by
  simp [body, long, short]

theorem body_subtype : RecursiveBodySubtype external locals parameters parameters .positive (body long) (body short) :=
  .product (.cons (.parameter 0 0 rfl)
    (.cons (.shared (.externalEdge List.mem_cons_self) .self) .nil))

/-- The open step consumes the directed subtype hypothesis on the two
arbitrary self substitutions. The outer type is held fixed by `env`. -/
theorem instantiated_step (env : Env GF Scope) (x y : TypeMeaning GF)
    (self : subtype (external.interp env) (locals.interp env) x.ty y.ty) :
    subtype (external.interp env) (locals.interp env)
      (packedProduct [(outer.interp env).ty, sharedRef (env.resolveLft long) x.ty])
      (packedProduct [(outer.interp env).ty, sharedRef (env.resolveLft short) y.ty]) :=
  body_subtype.interp env self

theorem fixed_subtype (env : Env GF Scope) :
    subtype (external.interp env) (locals.interp env)
      ((recursive long).interp env).ty ((recursive short).interp env).ty :=
  body_subtype.fixed env (guarded long) (guarded short)

/-- Exercise the declared outlives edge at a singleton lifetime and static. -/
theorem singleton_shortening (a : AtomicLft) (ty : TypeMeaning GF) :
    let env := environment {a} static ty
    subtype [({a}, static)] [({a}, [])]
      ((recursive long).interp env).ty ((recursive short).interp env).ty :=
  fixed_subtype (environment {a} static ty)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveSubtypeExample
