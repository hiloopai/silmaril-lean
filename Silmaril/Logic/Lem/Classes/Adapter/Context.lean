module

public import Silmaril.Logic.Lem.Classes.Adapter.Projection
public import Silmaril.Logic.Lem.Elaboration.Adapter.Defs

/-! # Recovering executable class symbols from canonical keys -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Core
open Elaboration (World Key Namespace Check reject)

/-- Information retained at the declaration site, before any later opens
or shadowing. Factories are ordered by registration, newest first. -/
structure Context where
  methods : List (Key × (Σ c : Class, c.Field)) := []
  qualified : List (Key × Qualified) := []
  inferred : List (Key × Elaboration.Shape.Binding) := []
  factories : List (Key × Profile) := []
  inactive : List (Key × (Σ c : Class, c.Field)) := []
  erased : List Class := []
  replacements : List (Key × Key) := []

/-- A class with no methods on the target still identifies a distinct
constraint. Its dictionary has only the ordinary empty Boolean tail. -/
def emptyClass (c : Class) : Class := { c with methods := [] }

def Context.carrierClass (ctx : Context) (c : Class) : Class :=
  if ctx.erased.contains c then emptyClass c else c

def Context.preferred (ctx : Context) (k : Key) : Key :=
  (ctx.replacements.lookup k).getD k

/-- Inference may see a plain symbol only when its key has no overload
metadata. Both kinds of overload require the exact lowered global. -/
inductive Exposes (w : World) (ctx : Context) (k : Key) : Elaboration.Entry (source w.frag) → Prop where
  | plain {s} (c : w.frag.Const s) :
      ctx.methods.lookup k = none → ctx.qualified.lookup k = none → w.lookup k = some ⟨s, c⟩ →
      Exposes w ctx k ⟨_, .plain c⟩
  | qualified (q : Qualified) (c : w.frag.Const q.lower) :
      ctx.methods.lookup k = none → ctx.qualified.lookup k = some q →
      w.lookup (ctx.preferred k) = some ⟨q.lower, c⟩ → Exposes w ctx k ⟨_, .qualified q c⟩
  | method (c : Class) (i : c.Field) (sym : w.frag.Const (c.signature i).lower) :
      ctx.methods.lookup k = some ⟨c, i⟩ → k = methodKey c i →
      ctx.replacements.lookup k = none → w.lookup k = some ⟨_, sym⟩ → Exposes w ctx k ⟨_, .method c i⟩
  | inlineMethod (c : Class) (i : c.Field) (alt : w.frag.Const (c.signature i).lower) {dest} :
      ctx.methods.lookup k = some ⟨c, i⟩ → k = methodKey c i → ctx.replacements.lookup k = some dest →
      w.lookup dest = some ⟨_, alt⟩ → Exposes w ctx k ⟨_, .inlineMethod c i alt⟩

def expose (w : World) (ctx : Context) (k : Key) : Option {g // Exposes w ctx k g} :=
  match hm : ctx.methods.lookup k with
  | some ⟨c, i⟩ =>
    if hk : k = methodKey c i then do
      match h : ctx.replacements.lookup k with
      | none =>
        let sym ← Link.qualified? w k (c.signature i)
        return ⟨_, .method c i sym.val hm hk h sym.property⟩
      | some dest =>
        let sym ← Link.qualified? w dest (c.signature i)
        return ⟨_, .inlineMethod c i sym.val hm hk h sym.property⟩
    else none
  | none =>
    match hq : ctx.qualified.lookup k with
    | some q => do
      let sym ← Link.qualified? w (ctx.preferred k) q
      return ⟨_, .qualified q sym.val hm hq sym.property⟩
    | none =>
      match hs : w.lookup k with
      | none => none
      | some ⟨_, c⟩ => some ⟨_, .plain c hm hq hs⟩

def Context.names (ctx : Context) (w : World) : Link.Globals w.frag :=
  fun k => (expose w ctx k).map Subtype.val

/-- One symbol per factory, preserving order and all prerequisites.
A missing or mistyped factory cannot be silently skipped. -/
inductive Installed (w : World) : List (Key × Profile) → List (Entry w.frag) → Prop where
  | nil : Installed w [] []
  | cons (k : Key) (r : Entry w.frag) {ps rs} :
      w.lookup k = some ⟨_, r.factory⟩ → Installed w ps rs →
      Installed w ((k, r.profile) :: ps) (r :: rs)

def load (w : World) : (ps : List (Key × Profile)) → Option {rs // Installed w ps rs}
  | [] => some ⟨[], .nil⟩
  | (k, p) :: ps => do
    if h : p.Valid then
      let sym ← Link.qualified? w k p.builder
      let ⟨rs, hs⟩ ← load w ps
      let r : Entry w.frag := ⟨p, h, sym.val⟩
      return ⟨r :: rs, .cons k r sym.property hs⟩
    else none

end Silmaril.Logic.Lem.Classes.Adapter
