module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Inclusion.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

variable {Γ Δ : List VarSort} {m n : Nat}

/-- At an ordinary path keep the ordinary resource representation. This
also lets an instruction result feed a call directly from its value slot. -/
def LayoutPath.hasty (path : LayoutPath Γ) (ty : Ty Γ) : LayoutResource Γ :=
  match path.offset with
  | none => .plain (.hasty path.base ty)
  | some _ => .hasty path ty

structure LayoutCallSite (Γ : List VarSort) (lifetimes arity : Nat) where
  callee : LayoutPath Γ
  args : Vector (LayoutPath Γ) arity
  target : Val Γ
  selected : Vector (LftTerm Γ) lifetimes

def LayoutCallSite.code (site : LayoutCallSite Γ m n) : LayoutCode Γ :=
  .call site.callee site.args site.target

def LayoutCallSite.subst (site : LayoutCallSite Γ m n) (σ : Substitution Γ Δ) : LayoutCallSite Δ m n :=
  ⟨site.callee.subst σ, site.args.map (LayoutPath.subst σ), site.target.replace σ,
    site.selected.map (Atom.replace σ)⟩

def LayoutCallSite.inputs (site : LayoutCallSite Γ m n) (sig : CallSignature Γ m n) :
    LayoutResources Γ :=
  site.args.toList.zipWith (fun p ty => p.hasty (.box ty))
    (sig.args.subst (Substitution.selectLfts site.selected)).toList

def LayoutCallSite.result (site : LayoutCallSite Γ m n) (sig : CallSignature Γ m n) :
    LayoutResource (.val :: Γ) :=
  .plain (.hasty (.root (.var .here))
    (.box ((sig.specializeResult site.selected).subst Substitution.weakenVal)))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
