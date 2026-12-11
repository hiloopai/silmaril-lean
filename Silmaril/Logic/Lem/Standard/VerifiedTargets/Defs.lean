module

public import Silmaril.Logic.Lem.Development.Source.Defs

/-! # Inputs of a linked history with definitions and primitive installations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets

open Core Directives
open Elaboration (World Extension)

variable {u v : World} {F : Fragment} {n d : Nat} {Γ : Ctx n d} {a : Ty n}

/-- Retain selected *canonical* definition keys for native linking. By
default only the starting vocabulary and primitive batches are kept. -/
abbrev Selection := Elaboration.Key → Bool

def primitivesOnly : Selection := fun _ => false

def inputs {u v : World} (e : Extension u v) (F : Fragment) (retain : Selection) : Fragment :=
  match e with
  | .id .. | .note .. | .replace .. => F
  | .add _ k s .. => bif retain k then F.sum (Elaboration.single s) else F
  | .install _ p _ => F.sum p.frag
  | .comp f g => inputs g (inputs f F retain) retain

def keepBatch {F G H : Fragment} (i : Hom F G) : Hom (F.sum H) (G.sum H) :=
  fun s => Sum.map (i s) id

/-- Locate each retained symbol at its actual identity in the final frame. -/
def keep {u v : World} {F : Fragment} (e : Extension u v) (i : Hom F u.frag) (retain : Selection) :
    Hom (inputs e F retain) v.frag :=
  match e with
  | .id .. | .note .. | .replace .. => i
  | .add _ k s .. =>
    Bool.rec (motive := fun b => Hom (bif b then F.sum (Elaboration.single s) else F) _)
      (i.comp Hom.left) (keepBatch i) (retain k)
  | .install .. => keepBatch i
  | .comp f g => keep g (keep f i retain) retain

/-- Lift earlier templates, preserving the new references at their exact type arguments. -/
def liftBatch {F G H : Fragment} (b : Inline.Templates G F n) :
    Inline.Templates (G.sum H) (F.sum H) n
  | ⟨s, .inl c, σ⟩ => (b ⟨s, c, σ⟩).map Hom.left
  | ⟨s, .inr c, σ⟩ => .global (F := F.sum H) ⟨s, .inr c, σ⟩

/-- Substitute checked definitions up to the chosen keys. A replacement
preference never changes a definition's original equation. -/
def templates {u v : World} {F : Fragment} (e : Extension u v) (b : Inline.Templates u.frag F n)
    (retain : Selection) : Inline.Templates v.frag (inputs e F retain) n :=
  match e with
  | .id .. | .note .. | .replace .. => b
  | .add _ k s t .. =>
    Bool.rec (motive := fun x => Inline.Templates _ (bif x then F.sum (Elaboration.single s) else F) n)
      (fun r => Inline.expand b (Inline.definitions (Elaboration.define t) r)) (liftBatch b) (retain k)
  | .install .. => liftBatch b
  | .comp f g => templates g (templates f b retain) retain

abbrev Imports (e : Extension u v) := inputs e u.frag primitivesOnly

def includeImports (e : Extension u v) : Hom (Imports e) v.frag := keep e (.id _) primitivesOnly

/-- After complete inlining, only inputs can appear in the reference list. -/
def residual (e : Extension u v) (t : Term v.frag Γ a) : Term (Imports e) Γ a :=
  Inline.expand (templates e Term.global primitivesOnly) t

/-- Keep keys provided by the backend, so it can reuse named native
certificates even for definitions that wrap anonymous basis symbols. -/
def unfoldTerm (e : Extension u v) (retain : Selection) (t : Term v.frag Γ a) : Term v.frag Γ a :=
  (Inline.expand (templates e Term.global retain) t).map (keep e (.id _) retain)

variable (e : Extension u v)

def reduce (p : Sentence v.frag) : Sentence (Imports e) := (residual e p.body).close

/-- Evaluate each declaration at its own telescope, even at phantom arguments.
This reconstructs an admitted model from the retained inputs. On arbitrary
tables the result still has to meet the import and installation contracts. -/
def restore (I : Interpretation (Imports e)) : Interpretation v.frag :=
  letI := I.types
  ⟨I.types, fun s c δ => (residual e (Indreln.Binders.global (n := s.arity) c)).value I.terms δ⟩

/-- A computable test of a single named reference, including phantom
arguments. A partial reverse table suffices. -/
def instance? {w : World} (ids : w.Identities) : Core.Linked w.frag n d → Option (Elaboration.Key × List (Ty n))
  | .global r => (ids _ r.sym).map fun k => (k.val, List.ofFn r.args)
  | _ => none

end Silmaril.Logic.Lem.Standard.VerifiedTargets
