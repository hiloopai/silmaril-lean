module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Dictionaries
public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Profiles

/-! # A constrained reference in the original expression tree -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction
open Core Lem.Reconstruction.Expression
open Elaboration (World Namespace Key)

variable {w : World} {ctx : Adapter.Context} {ns : Namespace} {ps ls : List String}
    {Γ : Ctx ps.length ls.length}

/-- A source use. It names a canonical method or constrained value and
one simultaneous specialization of its plain type and all obligations. -/
structure Reference (w : World) (ctx : Adapter.Context) (ns : Namespace)
    (ps ls : List String) (Γ : Ctx ps.length ls.length) (p : Surface.Path) where
  key : Key
  free : ls.finIdxOf? p.root.val = none
  resolved : ns.Resolves (Elaboration.components p) key
  scheme : Scheme
  symbol : Symbol w.frag scheme
  exposed : Adapter.Exposes w ctx key ⟨scheme, symbol⟩
  constrained : symbol.needs ≠ []
  args : Fin scheme.arity → Ty ps.length
  entries : List (Entry w.frag)
  installed : Adapter.Installed w ctx.factories entries
  dicts : Arguments (Adapter.dictionaries ls Γ) symbol args

/-- Authorization for an isolated head. Ambiguous tuple carriers need
the enclosing operand keys. Never discharge them by erased search. -/
def Reference.Separate {p} (r : Reference w ctx ns ps ls Γ p) : Prop :=
  Adapter.clearCall r.symbol r.args ∧ ∀ i, Selected r.entries (r.dicts.tree i)

/-- The head is a leaf. Ordinary application, grouping and binding
nodes retain their source locations and can have arbitrary other
forms as operands. -/
inductive Form (w : World) (ctx : Adapter.Context) (ns : Namespace) (ps : List String) :
    Site ps → {n : Nat} → (Fin n → Site ps) → Type 1 where
  | ref {ls Γ p} (r : Reference w ctx ns ps ls Γ p) (h : r.Separate) :
      Form w ctx ns ps ⟨ls, Γ, .ident p, r.scheme.body.subst r.args⟩ Fin.elim0

/-- The resolver used for this world's overloads must expose this
exact symbol. Selection and local coverage already hold in the tag. -/
def ready {F : Fragment} : Condition (Form w ctx ns ps) F
  | _, _, _, .ref r _, _ => ctx.names w r.key = some ⟨r.scheme, r.symbol⟩

def code : Handler (Form w ctx ns ps) (Site.Code w.frag)
  | _, _, _, .ref r _, _ => r.dicts.code w.data

def meaning {T : TypeModel} (M : @Model T w.frag) (δ : TyEnv ps.length) :
    Handler (Form w ctx ns ps) (Site.Value δ)
  | _, _, _, .ref r _, _ => r.dicts.meaning M δ

/-- Keep the original choice even when later files install new instances. -/
def mapped {F : Fragment} (f : Hom w.frag F) : Handler (Form w ctx ns ps) (Site.Code F)
  | _, _, _, .ref r _, _ => (r.dicts.code w.data).map f

end Silmaril.Logic.Lem.Classes.Reconstruction
