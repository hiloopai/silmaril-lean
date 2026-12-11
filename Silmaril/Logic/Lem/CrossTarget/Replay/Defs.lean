module

public import Silmaril.Logic.Lem.CrossTarget.Defs
public import Silmaril.Logic.Lem.Classes.Interpretation.Defs

/-! # Rechecking one Lem definition against the final instance table -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration
open Classes.Adapter (Inventory binding Retranslated retranslate)
open Directives.Linker (compareBodiesWith)

variable {ss : Sources} {t : Surface.Target} {manual : Bool}

namespace Spine

/-- Factory choices use the entire batch, newest first. Ordinary name
resolution continues to use the lexical scope saved with the job. -/
def finalInventory (d : Spine t ss) : Inventory :=
  (classNotes d).foldr (fun n info => info.add n) {}

/-- One original installation checked a second time by the existing
class adapter. The returned body can be inspected even when it differs
from the one installed during linking. -/
structure Replay (d : Spine t ss) (k : Key) where
  scope : Scope
  decl : Surface.Decl
  pub : Publication
  job : Job.install scope decl pub ∈ jobs d
  publishes : k ∈ pub.values.map scope.key
  owner : (binding decl.val).map (fun p => scope.key (Classes.Adapter.primary scope p.1)) = some k
  out : Classes.Backend.Declaration (world d).frag
  translated : Retranslated (world d) (finalInventory d) scope decl out

open Core in
/-- Denotation of the original source at the final instance table
and the name resolution saved with the installation. -/
def Replay.SourceValue {d : Spine t ss} {k : Key} (r : Replay d k)
    (f : (δ : TyEnv r.out.1.lower.arity) → @Val _ d.world.types δ r.out.1.lower.body) : Prop :=
  let w := d.world
  let info := d.finalInventory
  let q := r.out.1
  letI := w.types
  ∃ (x : Surface.Name) (rhs : Surface.Expr) (ps : List String) (B : Classes.Backend w.frag)
      (src : Body (Classes.source w.frag) q.plain),
    Classes.Adapter.binding r.decl.val = some (x, rhs) ∧ r.scope.key (Classes.Adapter.primary r.scope x) = k ∧
    info.original r.scope k = some (ps, q) ∧ Classes.Adapter.Installed w info.context.factories B.instances ∧
    Classes.Adapter.Admitted w info.context r.scope.visible rhs (some (ps, q)) B q src ∧
    ∀ (δ : TyEnv q.plain.arity) (ds : Env δ (q.domains Ty.param)) v,
      Classes.Denotes w.runtime B.instances δ (q.arguments ds) src (fun i => i.elim0) v ↔
      v = Curried.uncurry δ (q.domains Ty.param) q.plain.body (f δ) ds

def replay (d : Spine t ss) (k : Key) (fuel := 512) : Check (Replay d k) :=
  let attempt : {j // j ∈ jobs d} → Option (Check (Replay d k))
    | ⟨.install s x p, h⟩ =>
      if pub : k ∈ p.values.map s.key then
        if key : (binding x.val).map (fun b => s.key (Classes.Adapter.primary s b.1)) = some k then
          some <| (retranslate (world d) (finalInventory d) s x fuel).map fun a =>
            ⟨s, x, p, h, pub, key, a.val, a.property⟩
        else none
      else none
    | _ => none
  ((jobs d).attach.findSome? attempt).getD (reject default s!"no value installation to replay for {repr k}")

end Spine

/-- Evidence of a successful typed comparison with the actual stored
body. The check can decline opaque symbols and unequal syntax. -/
structure Compared (w : World) (k : Key) {s : Core.Scheme} (body : Body w.frag s) where
  saved : SavedBody w.runtime w.lookup k
  stored : w.bodyAt k = some saved
  scheme : saved.scheme = s
  matched : (compareBodiesWith w.symbolEq (scheme ▸ saved.term) body).isSome

def Compared.symbol {w : World} {k s} {b : Body w.frag s} (c : Compared w k b) : w.frag.Const s :=
  c.scheme ▸ c.saved.sym

namespace Spine

variable {d : Spine t ss} {k : Key}

/-- Evaluate a closed Boolean replay in the actual final runtime. -/
def Replay.boolean? (r : Replay d k) : Option Bool :=
  if h : r.out.1.lower = ⟨0, .bool⟩ then
    let b : Body (world d).frag ⟨0, .bool⟩ := h ▸ r.out.2
    some (@Core.Term.value _ (world d).types _ _ (world d).runtime b Fin.elim0)
  else none

def Replay.check (r : Replay d k) : Check (Compared (world d) k r.out.2) :=
  match hb : (world d).bodyAt k with
  | none => reject r.decl.span s!"missing saved body for {repr k}"
  | some b =>
    if e : b.scheme = r.out.1.lower then
      if ok : (compareBodiesWith (world d).symbolEq (e ▸ b.term) r.out.2).isSome then
        .ok ⟨b, hb, e, ok⟩
      else reject r.decl.span s!"cannot confirm {repr k} using the final instance table"
    else reject r.decl.span s!"incompatible replay signature for {repr k}"

abbrev CheckedReplay (d : Spine t ss) (k : Key) :=
  (r : Replay d k) × Compared (world d) k r.out.2

def checkReplay (d : Spine t ss) (k : Key) (fuel := 512) : Check (CheckedReplay d k) := do
  let r ← replay d k fuel
  return ⟨r, ← r.check⟩

end Spine

abbrev finalInventory (d : Standard.Linked t ss) := (Spine.standard d).finalInventory
abbrev Replay (d : Standard.Linked t ss) := Spine.Replay (Spine.standard d)
abbrev replay (d : Standard.Linked t ss) := (Spine.standard d).replay
abbrev Replay.boolean? {d : Standard.Linked t ss} {k : Key} (r : Replay d k) := Spine.Replay.boolean? r
abbrev Replay.check {d : Standard.Linked t ss} {k : Key} (r : Replay d k) := Spine.Replay.check r
abbrev CheckedReplay (d : Standard.Linked t ss) (k : Key) :=
  (r : Replay d k) × Compared (world d) k r.out.2
abbrev checkReplay (d : Standard.Linked t ss) := (Spine.standard d).checkReplay

/-- Optional on the joint result. Each selection compares its own
original body with its own final choice. Unsupported bodies fail. -/
def Spine.checkFinal (h : Spine .hol ss) (i : Spine .isabelle ss) (name : Key) (fuel := 512) :
    Check ((x : Shared h.world i.world h.exports i.exports name) ×
      Spine.CheckedReplay h x.key × Spine.CheckedReplay i x.key) := do
  let x ← CrossTarget.require h.world i.world h.exports i.exports name default
  let h ← (h.checkReplay x.key fuel).mapError fun e => {e with message := "HOL4: " ++ e.message}
  let i ← (i.checkReplay x.key fuel).mapError fun e => {e with message := "Isabelle/HOL: " ++ e.message}
  return ⟨x, h, i⟩

def Linked.checkFinal (d : Linked ss manual) (name : Key) (fuel := 512) :
    Check ((x : Shared (world d.hol) (world d.isa) (exports d.hol) (exports d.isa) name) ×
      CheckedReplay d.hol x.key × CheckedReplay d.isa x.key) :=
  Spine.checkFinal (Spine.standard d.hol) (Spine.standard d.isa) name fuel

namespace Factories
open Core

variable {l r : World}

/-- Factory symbols with the same registered name and scheme in both worlds. -/
structure Common (l r : World) (s : Core.Scheme) where
  key : Key
  left : l.frag.Const s
  right : r.frag.Const s
  hol : l.lookup key = some ⟨s, left⟩
  isa : r.lookup key = some ⟨s, right⟩

def fragment (l r : World) : Fragment := ⟨Common l r⟩
def left : Hom (fragment l r) l.frag := fun _ c => c.left
def right : Hom (fragment l r) r.frag := fun _ c => c.right
def label (e : Classes.Entry (fragment l r)) := (e.factory.key, e.profile)

/-- A single ordered list that loads to the two actual typed instance tables. -/
structure Table (l r : World) (ps : List (Key × Classes.Profile)) where
  entries : List (Classes.Entry (fragment l r))
  labels : entries.map label = ps
  hol : Classes.Adapter.Installed l ps (entries.map (Classes.Entry.map left))
  isa : Classes.Adapter.Installed r ps (entries.map (Classes.Entry.map right))

end Factories

end Silmaril.Logic.Lem.CrossTarget
