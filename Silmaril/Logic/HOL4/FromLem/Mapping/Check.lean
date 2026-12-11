module

public import Silmaril.Logic.HOL4.FromLem.Mapping.Defs

@[expose] public section

/-! # Checking qualified references against the linked source and target -/

namespace Silmaril.Logic.HOL4.FromLem.Mapping

open Lem
open Elaboration (World Key)

variable {O : TypeOps} (p : Plan) (w : World) (B : Library O) (S : Signature O)

/-- A symbol available now, either imported or already installed.
The two lookups check the canonical source identity and the whole target
scheme, including parameter order. -/
structure Visible (s : Core.Scheme) where
  sym : w.frag.Const s
  route : Route
  listed : route ∈ p.val
  resolved : w.lookup route.source = some ⟨s, sym⟩
  covers : ∀ i, i ∈ (ty B s.body).vars
  declared : S.lookup route.target = some (scheme B s covers)

def fragment : Core.Fragment := ⟨Visible p w B S⟩

def forget : Core.Hom (fragment p w B S) w.frag := fun _ c => c.sym

def link : Link B (fragment p w B S) S :=
  ⟨fun _ c => c.route.target, fun _ c => c.covers, fun _ c => c.declared⟩

/-- No enumeration of an ambient world is needed. A linker can supply
the lookup directly or use its certified reverse name map. -/
abbrev Lookup := ∀ s (c : w.frag.Const s),
  Option {x : Visible p w B S s // x.sym = c}

abbrev Identities := ∀ s (c : w.frag.Const s), Option {k : Key // w.lookup k = some ⟨s, c⟩}

def lookup (identify : Identities w) : Lookup p w B S := fun s c => do
  let ⟨key, id⟩ ← identify s c
  p.val.attach.findSome? fun ⟨r, listed⟩ =>
    if same : key = r.source then
      if covered : ∀ i, i ∈ (ty B s.body).vars then
        if decl : S.lookup r.target = some (scheme B s covered) then
          some ⟨⟨c, r, listed, same ▸ id, covered, decl⟩, rfl⟩
        else none
      else none
    else none

variable {p w B S} {n d : Nat} {Γ : Core.Ctx n d} {a : Core.Ty n}

/-- Traverse the actual checked term. Forgetting the annotations must
recover that very term, including all resolved symbols and type arguments. -/
abbrev Annotated (p : Plan) (B : Library O) (S : Signature O) (t : Core.Term w.frag Γ a) :=
  {u : Core.Term (fragment p w B S) Γ a // u.map (forget p w B S) = t}

/-- Recover each original symbol through the supplied erasure. The same
traversal serves direct declarations and typed inline replacements. -/
def annotateWith {F G : Core.Fragment} (erase : Core.Hom G F)
    (find : ∀ s (c : F.Const s), Option {x : G.Const s // erase s x = c})
    {d : Nat} {Γ : Core.Ctx n d} {a : Core.Ty n} (t : Core.Term F Γ a) :
    Option {u : Core.Term G Γ a // u.map erase = t} :=
  match t with
  | .var i => some ⟨.var i, rfl⟩
  | .bool b => some ⟨.bool b, rfl⟩
  | .global ⟨s, c, args⟩ => do
      let ⟨x, hx⟩ ← find s c
      return ⟨.global ⟨s, x, args⟩, by cases hx; rfl⟩
  | .lam t => do
      let ⟨u, hu⟩ ← annotateWith erase find t
      return ⟨.lam u, congrArg Core.Term.lam hu⟩
  | .app f x => do
      let ⟨g, hg⟩ ← annotateWith erase find f
      let ⟨y, hy⟩ ← annotateWith erase find x
      return ⟨.app g y, congrArg₂ Core.Term.app hg hy⟩

def annotate (find : Lookup p w B S) (t : Core.Term w.frag Γ a) : Option (Annotated p B S t) :=
  annotateWith (forget p w B S) find t

/-- Check a fresh local in both worlds. An imported representation can
never be authorized as a definition. -/
structure Fresh (p : Plan) (w : World) (B : Library O) (S : Signature O) (s : Core.Scheme) where
  route : Route
  listed : route ∈ p.val
  localName : route.origin ≠ .imported
  external : route.target.external
  sourceFresh : w.lookup route.source = none
  targetFresh : S.lookup route.target = none
  covers : ∀ i, i ∈ (ty B s.body).vars

def newLocal (p : Plan) (w : World) (B : Library O) (S : Signature O) (s : Core.Scheme)
    (r : Route) : Option (Fresh p w B S s) :=
  if h : r ∈ p.val ∧ r.origin ≠ .imported ∧ r.target.external ∧ w.lookup r.source = none ∧
      S.lookup r.target = none ∧ ∀ i, i ∈ (ty B s.body).vars then
    some ⟨r, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  else none

def Fresh.define {s : Core.Scheme} (f : Fresh p w B S s) {t : Elaboration.Body w.frag s}
    (u : Annotated p B S t) : Definition S :=
  definition (link p w B S) f.route.target f.external f.targetFresh s f.covers u.val

/-- The same route now resolves in both extended signatures. -/
def Fresh.installed {s : Core.Scheme} (f : Fresh p w B S s) {t : Elaboration.Body w.frag s}
    (u : Annotated p B S t) :
    Visible p (w.extend f.route.source s t) B (f.define u).target s :=
  ⟨.inr .fresh, f.route, f.listed, by simp [World.extend], f.covers, (f.define u).declared⟩

end Silmaril.Logic.HOL4.FromLem.Mapping
