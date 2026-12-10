module

public import Silmaril.Logic.Lem.Datatype.Adapter.Declaration.Defs

/-! # Named constructor symbols in a conservative world extension -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration
variable (ks : List Key) {H : Header} (G : Group H)

theorem names_key (k : Key) (z : Entry (named G)) (hz : names ks G k = some z) :
    k = z.2.1 := by
  simp [names] at hz
  obtain ⟨_, _, _, _, rfl⟩ := hz
  rfl

def keyed (k : Key) : Hom G.fragment (named G) := fun _ c => (k, c)

def familyNames : FamilyTable (named G) :=
  publishKeys ks fun k => (G.constructor? k).map fun id =>
    (G.ctorFamily id.1 id.2).map (keyed G k)

def primitives (w : World) (fresh : ∀ k ∈ ks, (w.lookup k).isNone)
    (h : G.Realizes w.types) (sized : List Key := []) : Primitives w where
  frag := named G
  names := names ks G
  families := familyNames sized G
  fresh k _ hz := by simp [names] at hz; exact Option.isNone_iff_eq_none.mp (fresh k hz.1)
  unique k l z hx hy := (names_key ks G k z hx).trans (names_key ks G l z hy).symm
  reference s z := h.model s z.2
  implementation s z := h.model s z.2
  correct := rfl
  abstractModel := fun [_] s _ δ => (s.body.denote δ).point

end Silmaril.Logic.Lem.Datatype.Adapter
