module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Product.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutProduct

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]

theorem LayoutType.width_interp (ty : LayoutType Γ) (env : Env GF Γ) :
    ty.width.interp env = (ty.interp env).size :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_type_width ty env

/-- Frozen [C-split-own and C-split-bor](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=10)
and the one-way empty split supplied by the artifact. The interpreted
fields retain the original allocation denominator or borrow lifetime. -/
theorem LayoutProductMode.split (mode : LayoutProductMode Γ) (base : LayoutPath Γ)
    (fields : LayoutTypes Γ) (E : Edges Γ) (L : LocalLifetimes Γ) (env : Env GF Γ) :
    TypeCtxIncl (E.interp env) (L.interp env) (LayoutResources.interp env [mode.whole base fields])
      ((mode.fields base fields).interp env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_product_split mode base fields E L env

/-- The reverse directions of the frozen [owning, unique, and shared rules](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L121-234).
A nonempty field list supplies evidence of the original path. -/
theorem LayoutProductMode.merge (mode : LayoutProductMode Γ) (base : LayoutPath Γ)
    (fields : LayoutTypes Γ) (E : Edges Γ) (L : LocalLifetimes Γ) (env : Env GF Γ)
    (nonempty : fields.Nonempty) :
    TypeCtxIncl (E.interp env) (L.interp env) ((mode.fields base fields).interp env)
      (LayoutResources.interp env [mode.whole base fields]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_product_merge mode base fields E L env nonempty

/-- Extract one indexed field directly from the whole product. The other
fields remain in order ahead of the original frame. -/
theorem LayoutProductMode.extract (mode : LayoutProductMode Γ) (base : LayoutPath Γ)
    (fields : LayoutTypes Γ) (E : Edges Γ) (L : LocalLifetimes Γ) (env : Env GF Γ)
    (index : Fin (mode.fields base fields).length) (frame : LayoutResources Γ) :
    TypeCtxExtractCtx (E.interp env) (L.interp env)
      (LayoutResources.interp env [(mode.fields base fields)[index.val]]) (LayoutResources.interp env (mode.whole base fields :: frame))
      (LayoutResources.interp env ((mode.fields base fields).eraseIdx index.val ++ frame)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_product_extract mode base fields E L env index frame

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
