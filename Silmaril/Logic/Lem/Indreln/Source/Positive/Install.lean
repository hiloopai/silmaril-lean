module

public import Silmaril.Logic.Lem.Indreln.Positive.Compile.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Positive.Batch
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Positive.Names

/-! # Install the compiled definitions at the original lexical keys -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Positive
open Core
open Elaboration (Frame Scope World Entry Rules Publication Extension)

variable {n m : Nat} {σ : Signature n m}

def index : {ty : Scheme} → Symbol σ ty → Fin m
  | _, .rel i => i

theorem eq_index {a b} (x : Symbol σ a) (y : Symbol σ b) (h : index x = index y) : HEq x y := by
  cases x; cases y; cases h; rfl

def symbolEq (σ : Signature n m) : (declarations σ).SymbolEq := fun _ x y =>
  if h : index x = index y then some ⟨eq_of_heq (eq_index x y h)⟩ else none

variable {T : TypeModel} {L : Dialect T} {t : Surface.Target} {w v : World}
  {s : Scope} {d : Surface.Decl} {pub : Publication} (b : Batch L t w s d pub)

namespace Batch

theorem lookup_key (i : Fin b.ms.length) : b.lookup (b.key i) = some (b.symbol i) :=
  Proofs.lookup b i

theorem key_of_lookup {k c} (h : b.lookup k = some c) : k = b.key (index c.2) := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  have hk := List.find?_some hi
  exact (eq_of_beq hk).symm

/-- The generic model always uses the quantified Core definition.
Its leastness at another input requires monotonicity there. -/
noncomputable def package : Elaboration.Primitives w where
  frag := declarations b.sig
  symbolEq := symbolEq b.sig
  names := b.lookup
  fresh _ c h := (b.key_of_lookup h).symm ▸ (b.fresh (index c.2)).1
  unique _ _ _ h g := (b.key_of_lookup h).trans (b.key_of_lookup g).symm
  reference := b.table
  implementation := letI := w.types
    (Indreln.Positive.Compile.definitions b.group.clauses).model (Compile.model w.runtime)
  correct := letI := w.types
    Indreln.Positive.Compile.definitions_model w.runtime _ b.mono
  abstractModel := fun [_] =>
    (Indreln.Positive.Compile.definitions b.group.clauses).model (Compile.model w.model)

theorem installed (i : Fin b.ms.length) :
    (w.install b.package).lookup (b.key i) = some ((b.symbol i).map Hom.right) := by
  simp only [World.install, World.batch, package, lookup_key]

end Batch

/-- The rule constrains both frames. An installation cannot silently
add witnesses, change earlier definitions or publish a different body. -/
structure Evidence (L : Dialect T) (t : Surface.Target) (before after : Frame)
    (s : Scope) (d : Surface.Decl) (p : Publication) where
  prev : World
  enabled : prev.rules.isSome
  same : prev.frame = before
  batch : Batch L t prev s d p
  output : (prev.install batch.package).frame = after

def policy (L : Dialect T) (t : Surface.Target) : Rules where
  target := t
  declaration w s d pub v := Nonempty (Evidence L t w v s d pub)

variable {r : Rules}

noncomputable def Batch.install (inc : (policy L t).Included r) (on : w.rules = some r) :
    Elaboration.Installation w s d pub where
  world := w.install b.package
  extension := .install w b.package (by simp [on])
  justified := ⟨r, on, inc.2.2.1 _ _ _ _ _ ⟨w, by simp [on], rfl, b, rfl⟩⟩

/-- Opt-in per declaration. A supplier sees the compiler's preceding
world and expression checker. Returning none delegates to the next hook. -/
abbrev Supply (L : Dialect T) (t : Surface.Target) (r : Rules) :=
  (w : World) → w.rules = some r → w.types = T → (s : Scope) → (d : Surface.Decl) →
    (pub : Publication) → Source.Reader w s.visible → Option (Batch L t w s d pub)

noncomputable def hooks (inc : (policy L t).Included r) (supply : Supply L t r) :
    Elaboration.Hooks (some r) T where
  plan := Adapter.plan
  install w on ht s d pub go :=
    (supply w on ht s d pub go).map fun b => .ok (b.install inc on)

end Silmaril.Logic.Lem.Indreln.Source.Positive
