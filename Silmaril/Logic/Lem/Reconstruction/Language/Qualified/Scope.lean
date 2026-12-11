module

public import Silmaril.Logic.Lem.Reconstruction.Language.Common

/-! # Frozen class identities, ordered hidden arguments and admitted instances -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Qualified
open Core
open Elaboration (Key Namespace World)

def inventory (g : Store) : Classes.Adapter.Inventory :=
  Classes.Adapter.inventory g.ordinary (.mk [] [] [])

def classes (g : Store) (ns : Namespace) : Numeric.Class.Qualified.Lookup where
  types := (inventory g).constraints ns
  lengths p := (Classes.Adapter.classKey ns (Elaboration.components p)).bind
    fun k => (Numeric.Class.headers g.numeric).lookup k

/-- Uniformly includes the empty, ordinary and mixed prefixes. -/
def Specifies (g : Store) (ns : Namespace) (ty : Surface.Scheme)
    (q : Numeric.Class.Qualified) : Prop :=
  Numeric.Source.SpecifiesIn ns (Classes.Source.withoutClasses ty) q.plain ∧
  Numeric.Class.Qualified.Constraints (classes g ns) q.plain (Classes.Source.predicates ty) q.needs ∧
  (q.needs.map Numeric.Class.Need.key).Nodup

/-- In source order, before reversing under the nested abstractions. -/
def ordinary (ps : List String) (q : Classes.Qualified) (align : q.plain.arity = ps.length) :
    List (String × Ty ps.length) :=
  q.needs.map fun r => (Classes.Adapter.dictionaryName r, align ▸ r.goal.dict)

def numeric (q : Numeric.Class.Qualified) (ν : Numeric.Assignment q.plain.params.sizes.length) :
    List (String × Ty q.plain.params.types.length) :=
  q.needs.map fun r => (r.name, r.dict.erase ν)

def sizes (q : Numeric.Class.Qualified) (ν : Numeric.Assignment q.plain.params.sizes.length) :
    List (String × Nat) :=
  q.plain.params.sizes.zip (List.ofFn ν)

abbrev Width (q : Numeric.Class.Qualified) :=
  {ν : Numeric.Assignment q.plain.params.sizes.length // Numeric.Satisfies q.plain.scheme.ranges ν}

/-- No facts about implementations enter the symbol space. Two admitted
widths with identical erased types still denote distinct symbols. -/
inductive Slot (g : Store) : Scheme → Type where
  | value (key : Key) (q : Classes.Qualified)
      (h : (inventory g).context.qualified.lookup key = some q) : Slot g q.lower
  | method (c : Classes.Class) (i : c.Field)
      (h : (inventory g).context.methods.lookup (Classes.Adapter.methodKey c i) = some ⟨c, i⟩) :
      Slot g (c.signature i).lower
  | factory (key : Key) (r : Classes.Profile)
      (h : (key, r) ∈ (inventory g).context.factories) : Slot g r.builder.lower
  | family (key : Key) (q : Numeric.Class.Qualified)
      (h : (Numeric.Class.signatures g.numeric).lookup key = some q)
      (ν : Numeric.Assignment q.plain.params.sizes.length)
      (ok : Numeric.Satisfies q.plain.scheme.ranges ν) : Slot g ⟨_, q.lower.scheme.body.erase ν⟩
  | lengthFactory (key : Key) (c : Numeric.Class.Header) (width : Nat)
      (h : (Numeric.Class.headers g.numeric).lookup c.path = some c)
      (registered : ((c.path, width), key) ∈ Numeric.Class.factories g.numeric) :
      Slot g (c.factory width)

def fragment (g : Store) : Fragment := ⟨Slot g⟩

def Slot.Found {g} (w : World) (f : Hom (fragment g) w.frag) :
    {s : Scheme} → Slot g s → Prop
  | _, .value k q h => w.lookup k = some ⟨_, f _ (.value k q h)⟩
  | _, .factory k r h => w.lookup k = some ⟨_, f _ (.factory k r h)⟩
  | _, .lengthFactory k c u h wk => w.lookup k = some ⟨_, f _ (.lengthFactory k c u h wk)⟩
  | _, .method c i h => w.lookup (Classes.Adapter.methodKey c i) = some ⟨_, f _ (.method c i h)⟩
  | _, .family k q seen ν ok =>
    ∃ h : Hom q.lower.scheme.fragment w.frag,
      w.familyAt k = some ⟨_, _, q.lower.scheme, h⟩ ∧ h _ (.mk ν ok) = f _ (.family k q seen ν ok)

def Fits {g : Store} (w : World) (f : Hom (fragment g) w.frag) : Prop :=
  ∀ s (x : Slot g s), x.Found w f

end Silmaril.Logic.Lem.Reconstruction.Language.Qualified

namespace Silmaril.Logic.Lem.Reconstruction.Language

/-- A fresh public implementation must be absent from every source
channel, including selectors with implicit dictionaries. -/
def Store.Vacant (g : Store) (k : Elaboration.Key) : Prop :=
  g.values.lookup k = none ∧ (Qualified.inventory g).context.qualified.lookup k = none ∧
  (Qualified.inventory g).context.methods.lookup k = none ∧
  (Numeric.Class.signatures g.numeric).lookup k = none

end Silmaril.Logic.Lem.Reconstruction.Language
