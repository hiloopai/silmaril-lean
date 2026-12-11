module

public import Silmaril.Logic.Lem.Indreln.Source.Qualified.Methods
public import Silmaril.Logic.Lem.Indreln.Source.Positive.Thms
public import Silmaril.Logic.Lem.Indreln.Positive.Compile.Inputs
public import Silmaril.Logic.Lem.Numeric.Link.Symbols

/-! # Class-qualified simultaneous predicates -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Qualified
open Core
open Elaboration (World Namespace)
variable {w : World} {ns : Namespace} {c : Context w} {ms : List Surface.Relation} {rs : List Surface.Rule}
  {T : TypeModel}

namespace Headers
variable (b : Headers ns (c.lookup ns) ms)

/-- Keep the member and numeric assignment even when erased types coincide. -/
def fragment : Fragment := ⟨fun s => (i : Fin ms.length) × (b.spec i).lower.scheme.Instance s⟩

def family (i : Fin ms.length) : Numeric.Family b.fragment :=
  ⟨_, _, (b.spec i).lower.scheme, fun _ a => ⟨i, a⟩⟩

def symbolEq : b.fragment.SymbolEq
  | _, ⟨i, x⟩, ⟨j, y⟩ =>
    if eq : i = j then by
      subst j
      exact ((b.spec i).lower.scheme.symbolEq _ x y).map fun e => ⟨congrArg (Sigma.mk i) e.down⟩
    else none

variable (v : b.Index) (δ : TyEnv b.params.types.length)
abbrev Dictionaries := @Env _ _ T δ (b.inputs v).tel.types

def observe (Y : @Model T b.fragment) (ds : b.Dictionaries (T := T) v δ) (i : Fin ms.length) :
    Val δ (predicateTypes (b.sig v) i) :=
  Curried.uncurry δ _ _ (b.specializes v i ▸ Y _ ((b.family i).symbol v.val v.property) δ) ds

end Headers

/-- Exact operands in the common positive judgment. Trees and
lexical choices are fixed before selecting a model or dictionaries. -/
structure Family (w : World) (c : Context w) (ns : Namespace)
    (ms : List Surface.Relation) (rs : List Surface.Rule) where
  header : Headers ns (c.lookup ns) ms
  populated : Nonempty header.Index
  group : ∀ v, Positive.Group w ns header.params.types ms rs (header.sig v)
    (header.annotation v) (header.forms v) (header.code v) (header.inputs v)
  meets : ∀ v, (group v).Meets (header.ready v)

namespace Family
variable (f : Family w c ns ms rs)

def Admitted (M : @Model T w.frag) : Prop :=
  ∀ v δ ds, Monotone (Indreln.Positive.consequencesAt M δ ds (f.group v).clauses)

/-- Independent source specification. The candidate may be used as
a function anywhere in a premise or head. -/
def Specifies (M : @Model T w.frag) (Y : Model f.header.fragment) : Prop :=
  ∀ v δ ds, IsLeast {X | (f.group v).ClosedAt M δ (f.header.value v M δ) ds X}
    (relations (f.header.observe v δ Y ds))

def term (v : f.header.Index) (i : Fin ms.length) :=
  Indreln.Positive.Compile.withInputs (f.group v).clauses i

def definitions : Definitions (Compile.language w.frag) f.header.fragment
  | _, ⟨i, .mk ν ok⟩ => (f.header.specializes ⟨ν, ok⟩ i).symm ▸ f.term ⟨ν, ok⟩ i

noncomputable def model (M : @Model T w.frag) (h : f.Admitted M) : Model f.header.fragment
  | _, ⟨i, .mk ν ok⟩, δ =>
    let v : f.header.Index := ⟨ν, ok⟩
    (f.header.specializes v i).symm ▸ Curried.curry δ (f.header.inputs v).tel.types (predicateTypes (f.header.sig v) i)
      (fun ds => characteristic (Indreln.Positive.denotesAt M δ ds (f.group v).clauses (h v δ ds)) i)

end Family
end Silmaril.Logic.Lem.Indreln.Source.Qualified
