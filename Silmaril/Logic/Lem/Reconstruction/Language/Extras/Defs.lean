module

public import Silmaril.Logic.Lem.Reconstruction.Language.Extras.Binders
public import Silmaril.Logic.Lem.Reconstruction.Language.Extras.Records
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Defs
public import Silmaril.Logic.Lem.Classes.Adapter.Defs

/-! # Scalar, numeric and foreign sites in the closed expression rules -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Extras
open Core Elaboration Expression
open Library
open Classes.Adapter (inventory hasMetadata numeralClass conversion conversionKey)

/-- The implicit call must select the absolute library method. Choose a
visible spelling that is not shadowed and type its dictionary application
in the original locals. -/
def Conversion (g : Store) (ns : Namespace) (ls : List String) (p : Surface.Path) : Prop :=
  hasMetadata numeralClass.path ns = true ∧
  (inventory g.ordinary ns).context.methods.lookup conversionKey = some ⟨numeralClass, conversion⟩ ∧
  ls.finIdxOf? p.root.val = none ∧ ns.Resolves (components p) conversionKey

/-- Backend symbols are closed references with an independently declared
scheme. A quotation cannot capture a formal on the surrounding template. -/
inductive DeclaredToken (g : Store) (text : String) : Scheme → Prop where
  | plain {s} : (text, s) ∈ g.tokens → DeclaredToken g text s
  | indexed {sig : Numeric.Source.Signature} (ν : Numeric.Assignment sig.params.sizes.length) :
      (text, sig) ∈ g.tokenFamilies → Numeric.Satisfies sig.scheme.ranges ν →
      DeclaredToken g text ⟨sig.params.types.length, sig.scheme.body.erase ν⟩

/-- At the same spelling and specialized scheme the interpretation is
shared, including when different width assignments erase identically. -/
def tokens (g : Store) : Fragment := ⟨fun s => {text : String // DeclaredToken g text s}⟩

inductive Atoms (g : Store) (ns : Namespace) (ps : List String)
    (sizes : List (String × Nat)) (foreign : Bool) : Forms ps where
  | unit {ls Γ} : Atoms g ns ps sizes foreign ⟨ls, Γ, .lit .unit, Scalar.unit⟩ Fin.elim0
  | char {ls Γ raw k} : k < 256 →
      Atoms g ns ps sizes foreign ⟨ls, Γ, .lit (.char raw k), Scalar.char⟩ Fin.elim0
  | string {ls Γ raw s} :
      Atoms g ns ps sizes foreign ⟨ls, Γ, .lit (.str raw s), Scalar.string⟩ Fin.elim0
  | number {ls Γ raw k a p} : Conversion g ns ls p → Classes.isParam a = false →
      Atoms g ns ps sizes foreign ⟨ls, Γ, .lit (.num raw k), a⟩
        (fun _ : Fin 1 => ⟨ls, Γ, .ident p, .arr Scalar.numeral a⟩)
  | size {ls Γ x v} : sizes.lookup x = some v →
      Atoms g ns ps sizes foreign ⟨ls, Γ, .lengthVar x, .nat⟩ Fin.elim0
  | typed {ls Γ e ty a} : Patterns.Annotation ns ps sizes ty a →
      Atoms g ns ps sizes foreign ⟨ls, Γ, .typed e ty, a⟩ (fun _ : Fin 1 => ⟨ls, Γ, e.val, a⟩)
  | backend {ls Γ} (r : Ref (tokens g) ps.length) : foreign = true →
      Atoms g ns ps sizes foreign ⟨ls, Γ, .backend r.sym.val, r.type⟩ Fin.elim0

abbrev Vectors (ps : List String) (sizes : List (String × Nat)) :=
  Numeric.Source.Meaning.Vectors (sizes.map Prod.fst) (Patterns.assignment sizes) ps

/-- No extension parameter or lowering certificate is needed at a source site. -/
def Form (g : Store) (ns : Namespace) (ps : List String)
    (sizes : List (String × Nat)) (foreign : Bool) : Forms ps :=
  Forms.sum (Forms.sum (Atoms g ns ps sizes foreign) (Vectors ps sizes))
    (Forms.sum (Records ns ps) (Binders g ns ps sizes))

end Silmaril.Logic.Lem.Reconstruction.Language.Extras
