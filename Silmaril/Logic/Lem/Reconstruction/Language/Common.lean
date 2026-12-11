module

public import Silmaril.Logic.Lem.Numeric.Class.Instance
public import Silmaril.Logic.Lem.Reconstruction.Whole.Syntax

/-! # Signatures and operand domains before choosing any Lem interpretation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration

/-- Canonical identities. A namespace separately controls which spellings
resolve to them. Dictionary-passing and size-indexed schemes are kept
out of ordinary lookup. Foreign tokens require an explicit signature. -/
structure Store where
  values : List (Key × Scheme) := []
  ordinary : List Classes.Adapter.Note := []
  numeric : List Numeric.Class.Note := []
  /-- Generated families with rigid type, size and dictionary inputs. -/
  rigidModes : List Key := []
  tokens : List (String × Scheme) := []
  tokenFamilies : List (String × Numeric.Source.Signature) := []

def Store.add (g : Store) (vs : List (Key × Scheme)) : Store :=
  {g with values := vs ++ g.values}

def Store.known (g : Store) (k : Key) (s : Scheme) : Prop :=
  g.values.lookup k = some s

/-- Symbols are the source identities themselves. -/
def Store.frag (g : Store) : Fragment := ⟨fun s => {k : Key // g.known k s}⟩

def Store.lookup (g : Store) : Expression.Lookup g.frag := fun k =>
  (g.values.lookup k).attach.map fun s => ⟨s.val, ⟨k, s.property⟩⟩

abbrev TokenEnv (D : TypeModel) :=
  String → (s : Scheme) → (δ : TyEnv s.arity) → @Val _ D δ s.body

/-- One occurrence at one allowed assignment. Its rule fixes all binders,
the expected type, and whether backend notation is in scope. -/
structure Demand where
  params : List String
  locals : List String
  ctx : Ctx params.length locals.length
  type : Ty params.length
  sizes : List (String × Nat) := []
  foreign : Bool := false

abbrev Demand.Value {D : TypeModel} (c : Demand) :=
  (δ : TyEnv c.params.length) → @Env _ _ D δ c.ctx → @Val _ D δ c.type

structure Family where
  Index : Type
  populated : Nonempty Index
  context : Index → Demand

def Family.single (c : Demand) : Family := ⟨Unit, ⟨()⟩, fun _ => c⟩

/-- The index comes directly from the original declaration. -/
abbrev Plan (d : Surface.Decl) := Fin (Whole.operands d.val).length → Family

def Plan.empty (d : Surface.Decl) (h : Whole.operands d.val = []) : Plan d :=
  fun i => (i.cast (congrArg List.length h)).elim0

abbrev Plan.Value {D : TypeModel} {d} (p : Plan d) :=
  ∀ i (j : (p i).Index), ((p i).context j).Value (D := D)

end Silmaril.Logic.Lem.Reconstruction.Language
