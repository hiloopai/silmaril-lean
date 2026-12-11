module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Thms
public import Silmaril.Logic.HOL4.FromLem.Mapping.Directives

@[expose] public section

/-! # Direct representations of imported variant types and constructors -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype

open Lem
open Lem.Datatype (Group Header Sizes)
open Elaboration (Key)

def spells (text : String) (q : QName) : Bool :=
  text == q.name || text == q.thy ++ "$" ++ q.name

/-- A bare quotation requires a *unique* match in the supplied inventory.
The type and constant namespaces have separate inventories. -/
def resolve (names : List QName) (text : String) :
    Option {q // names.filter (spells text) = [q] ∧ Mapping.allowed q} :=
  match names.filter (spells text) with
  | [q] => if h : Mapping.allowed q then some ⟨q, rfl, h⟩ else none
  | _ => none

variable (us : List Directives.Update)

def ctorRep (names : List QName) (k : Key) : Option QName := do
  let slot ← (Directives.collect .hol ⟨.function, k⟩ us).toOption
  guard slot.presentation.renamed.isNone
  let some ⟨_, .targetRep, false, [], .replacement ⟨_, .backend text⟩⟩ := slot.obligations.term | none
  return (← resolve names text).val

/-- Accept a bare operator or an operator applied to the same type
parameters in order. Length arguments and arbitrary templates are excluded. -/
def typeRep (names : List QName) (k : Key) (arity : Nat) : Option QName := do
  let slot ← (Directives.collect .hol ⟨.ty, k⟩ us).toOption
  guard (slot.presentation.renamed.isNone && slot.obligations.sorts.isNone)
  let some ⟨_, ps, ⟨_, .backend text args⟩⟩ := slot.obligations.typeRep | none
  let params ← ps.mapM fun x => match x with | .ty v => some v.val | .length _ => none
  let vars ← args.mapM fun x => match x.val with | .var v => some v | _ => none
  guard (params = vars ∧ params.Nodup ∧ (params = [] ∨ params.length = arity))
  return (← resolve names text).val

variable {H : Header} {G : Group H} {ν : Sizes H.lengths} {O : TypeOps}
  {p : Mapping.Plan} {B : Library O} {S : Signature O}

def Imported (types constants : List QName) (b : Bindings G ν p B S) : Prop :=
  H.lengths = 0 ∧
    (∀ i, typeRep us types (H.modulePath ++ [(H.head i).name]) H.params = some (B.name ⟨H.head i, ν⟩)) ∧
    ∀ i c, (b i c).route.origin = .imported ∧
      ctorRep us constants (b i c).route.source = some (b i c).route.target

instance (types constants : List QName) (b : Bindings G ν p B S) :
    Decidable (Imported us types constants b) := by unfold Imported; infer_instance

/-- Check the source identity, full target scheme, operator identity and
all active direct representations for the supplied group in one pass. -/
def checkImports (types constants : List QName) (G : Group H) (ν : Sizes H.lengths)
    (p : Mapping.Plan) (B : Library O) (S : Signature O) :
    Option {b : Bindings G ν p B S // Imported us types constants b} := do
  let b ← (bind G ν p B S).toOption
  if h : Imported us types constants b then return ⟨b, h⟩ else none

end Silmaril.Logic.HOL4.FromLem.Datatype
