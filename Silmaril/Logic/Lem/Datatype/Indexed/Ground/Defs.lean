module

public import Silmaril.Logic.Lem.Datatype.Indexed.Fold.Thms
public import Silmaril.Logic.Lem.Datatype.Induction.Thms
public import Silmaril.Logic.Lem.Datatype.Link.Defs

/-! # Finite ground instances of an indexed declaration

The caller chooses the target names and instances. Each field carries a
derivation from the original label to a regular field. There is no search
for a finite closure.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground
open Core

variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor} {p : TypeCtor}

structure Point (p : TypeCtor) where
  widths : Sizes p.numArity
  args : Fin p.arity → Ty 0

def Point.type (x : Point p) : Ty 0 := .named p x.widths x.args

def Point.apply (x : Point p) (a : Template p.arity p.numArity) : Ty 0 :=
  (a.erase x.widths).subst x.args

def Point.denote (x : Point p) (D : TypeModel) : Instance p :=
  (x.widths, fun j => @Ty.denote _ D Fin.elim0 (x.args j))

def Point.next (x : Point p) (i : H.Index) (ws : Fin (heads i).numArity → NumExpr p.numArity)
    (ts : Fin (heads i).arity → External H p) : Point (heads i) :=
  ⟨fun j => (ws j).eval x.widths, fun j => x.apply (ts j).val⟩

abbrev Site (heads : H.Index → TypeCtor) := Σ i, Point (heads i)

structure Plan (heads : H.Index → TypeCtor) where
  path : List String
  names : List String
  site : Fin names.length → Site heads
  suffix : Fin names.length → String

namespace Plan
variable (P : Plan heads)

abbrev header : Header := ⟨P.path, P.names, 0, 0, H.old⟩
abbrev origin (k : P.header.Index) := (P.site k).1
abbrev point (k : P.header.Index) := (P.site k).2
abbrev inst (D : TypeModel) (k : P.header.Index) := (P.point k).denote D
abbrev Source (D : TypeModel) (k : P.header.Index) := Carrier D (heads (P.origin k)) (P.inst D k)

def namesOf (G : Group H) (k : P.header.Index) :=
  List.ofFn fun c : G.Tag (P.origin k) =>
    ((G.body (P.origin k)).constructorName c).getD "" ++ P.suffix k

def tags (G : Group H) (k : P.header.Index) : Fin (P.namesOf G k).length ≃ G.Tag (P.origin k) :=
  finCongr (List.length_ofFn)

end Plan

variable (P : Plan heads) (x : Point p)

/-- A child has exactly the indicated member, widths and closed type
arguments. An external field retains its entire specialized Core type. -/
inductive Route : {s : Field H} → Label heads p s → Field P.header → Type where
  | atom (t : External H p) (b : P.header.Atom) (eq : b.val.erase Fin.elim0 = x.apply t.val) :
      Route (.atom t) (.atom b)
  | child (i ws ts) (k : P.header.Index) (eq : P.site k = ⟨i, x.next i ws ts⟩) :
      Route (.child i ws ts) (.member k)
  | prod {a b y z} : Route a y → Route b z → Route (.prod a b) (.prod y z)
  | list {a y} : Route a y → Route (.list a) (.list y)

variable (L : Labels G heads)

abbrev Fields := (k : P.header.Index) → (c : G.Tag (P.origin k)) → (j : G.Slot (P.origin k) c) →
  Σ f, Route P (P.point k) (L.slot (P.origin k) c j) f

variable {P L}

def Fields.group (F : Fields P L) : Group P.header :=
  ⟨fun k => .variant (P.namesOf G k) fun c =>
    ⟨_, fun j => (F k (P.tags G k c) j).1⟩⟩

theorem Fields.name (F : Fields P L) (k : P.header.Index) (c : F.group.Tag k) {x : String}
    (orig : (G.body (P.origin k)).constructorName (P.tags G k c) = some x) :
    (F.group.body k).constructorName c = some (x ++ P.suffix k) := by
  change some ((P.namesOf G k).get c) = _
  erw [List.get_ofFn]
  erw [orig]; rfl

/-- Expose the closure witness for any constructor slot of the generated group. -/
def Fields.route (F : Fields P L) (k : P.header.Index) (c : F.group.Tag k) (j : F.group.Slot k c) :
    Route P (P.point k) (L.slot (P.origin k) (P.tags G k c) j) (F.group.field k c j) :=
  (F k (P.tags G k c) j).2

end Silmaril.Logic.Lem.Datatype.Indexed.Ground
