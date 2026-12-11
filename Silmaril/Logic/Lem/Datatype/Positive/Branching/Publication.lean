module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Source
public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Patterns
public import Silmaril.Logic.Lem.Datatype.Adapter.Declaration.Defs
public import Silmaril.Logic.Lem.Pattern.Linker.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Positive.Branching.Schema

/-! # Public constructor names and numeric families at their original arities -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching
open Core Elaboration
variable {H : Header} {G : Group H}

def Schema.layout {U} {C : Description U} (s : Schema C) : Adapter.Schema := ⟨s.header, s.group⟩

/-- The recipe fixes the external templates and all recursive indices.
One specialization distinguishes each power from a product. -/
theorem Schema.ext {s t : Schema} (l : s.layout = t.layout) (e : s.slots = t.slots) : s = t :=
  Proofs.schema_eq l e

instance : DecidableEq Schema := fun s t =>
  letI : DecidableEq Adapter.Schema := Adapter.Schema.layoutEq
  decidable_of_iff (s.layout = t.layout ∧ s.slots = t.slots)
    ⟨fun h => Schema.ext h.1 h.2, by rintro rfl; exact ⟨rfl, rfl⟩⟩

namespace Labels
variable {U : Profiles} {C : Description U} (L : Labels G C)

def ctor (i : H.Index) (c : G.Tag i) : Entry L.fragment := ⟨_, .op i Adapter.anchor c .ctor⟩

def named : Fragment := ⟨fun s => Key × L.Sym s⟩

def keyed (k : Key) : Hom L.fragment L.named := fun _ z => (k, z)

def names (ks : List Key) (k : Key) : Option (Entry L.named) :=
  if k ∈ ks then (G.constructor? k).map fun id => (L.ctor id.1 id.2).map (L.keyed k)
  else none

theorem names_key (ks : List Key) (k : Key) (z : Entry L.named) (hz : L.names ks k = some z) :
    k = z.2.1 := by
  simp [names] at hz
  obtain ⟨_, _, _, _, rfl⟩ := hz
  rfl

variable [Carriers C] [View C]

def family? (k : Key) : Option (Numeric.Family L.named) :=
  (G.constructor? k).map fun id => (L.ctorFamily id.1 id.2).map (L.keyed k)

def primitives (ks fs : List Key) (w : World) (fresh : ∀ k ∈ ks, (w.lookup k).isNone)
    (h : L.Realizes w.types) : Primitives w where
  frag := L.named
  symbolEq := .ofDecidable (fun s => (inferInstance : DecidableEq (Key × L.Sym s)))
  names := L.names ks
  families := Adapter.publishKeys fs L.family?
  fresh k _ hz := by simp [names] at hz; exact Option.isNone_iff_eq_none.mp (fresh k hz.1)
  unique k l z hx hy := (L.names_key ks k z hx).trans (L.names_key ks l z hy).symm
  reference s z := h.model s z.2
  implementation s z := h.model s z.2
  correct := rfl
  abstractModel := fun [_] s _ δ => (s.body.denote δ).point

/-- Require the actual public lookup and a model-preserving inclusion,
so the constructor law holds at every type argument. -/
def Exports (v : Frame) (h : L.Realizes v.types) (i : H.Index) (c : G.Tag i) (x : String) : Prop :=
  letI := v.types
  ∃ f : @Pattern.Includes v.types _ _ v.runtime h.model,
    v.lookup (H.modulePath ++ [x]) = some ((L.ctor i c).map f.hom)

/-- Use the channel indicated by this member's actual numeric arity. -/
def Published (v : Frame) (h : L.Realizes v.types) (i : H.Index) (c : G.Tag i) (x : String) : Prop :=
  letI := v.types
  ∃ f : @Pattern.Includes v.types _ _ v.runtime h.model,
    if (U.head H i).numArity = 0 then v.lookup (H.modulePath ++ [x]) = some ((L.ctor i c).map f.hom)
    else v.familyAt (H.modulePath ++ [x]) = some ((L.ctorFamily i c).map f.hom)

variable {L : Labels G C} {v : Frame} {h : L.Realizes v.types} {i : H.Index} {c : G.Tag i} {x : String}

theorem Published.ordinary (e : L.Published v h i c x) (z : (U.head H i).numArity = 0) :
    L.Exports v h i c x := by
  simpa only [Published, Exports, ite_eq_left z] using e

/-- The family at the published name computes the W-type constructor
for every width and pointed parameter assignment. -/
theorem Published.family_eval (e : L.Published v h i c x) (sized : (U.head H i).numArity ≠ 0) :
    letI := v.types
    ∃ f : Hom L.fragment v.frag, v.familyAt (H.modulePath ++ [x]) = some ((L.ctorFamily i c).map f) ∧
      ∀ ν ok δ, HEq (v.runtime _ (((L.ctorFamily i c).map f).symbol ν ok) δ)
        (Curried.curry δ _ _ (h.makeAt i ν δ c)) := by
  let _ := v.types; obtain ⟨p, hp⟩ := e
  refine ⟨p.hom, by simpa only [ite_eq_right sized] using hp, fun ν ok δ => ?_⟩
  rw [Numeric.Family.eval_map (L.ctorFamily i c) _ _ _ p.agrees ν ok δ]; exact h.ctorFamily_eval i ν c δ ok

end Labels
end Silmaril.Logic.Lem.Datatype.Positive.Branching
