module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Translate

/-! # Check an exact, previously linked pair of monomorphic definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
open Core Elaboration

structure Saved (w : World) (k : Key) (a : Ty 0) where
  sym : w.frag.Const ⟨0, a⟩
  body : Elaboration.Body w.frag ⟨0, a⟩
  found : w.lookup k = some ⟨_, sym⟩
  agrees : ∀ δ, w.runtime _ sym δ = @Term.value _ w.types _ _ w.runtime body δ
  stored : w.bodyAt k = some ⟨_, sym, found, body, agrees⟩

/-- Keep the actual type until after syntax comparison. Equality of
nominal argument vectors need not be definitional. -/
def load? (w : World) (k : Key) : Option (Σ a, Saved w k a) :=
  match h : w.bodyAt k with
  | some ⟨⟨0, a⟩, x, f, t, ok⟩ => some ⟨a, x, t, f, ok, h⟩
  | _ => none

variable {w v : World} {k : Key} {a : Types w.types v.types}

structure Certificate (w v : World) (k : Key) (a : Types w.types v.types) where
  src : Saved w k a.src
  dst : Saved v k a.dst
  valid : Elaborates w v .empty a src.body.erase dst.body.erase

/-- Use the actual saved terms as the program, without a choice of
an observationally equivalent body. -/
def Certificate.program (c : Certificate w v k a) : Program w.runtime v.runtime .empty a :=
  c.valid.program

theorem Certificate.symbols (c : Certificate w v k a) :
    a.back (v.runtime _ c.dst.sym Fin.elim0) = w.runtime _ c.src.sym Fin.elim0 := by
  rw [c.src.agrees, c.dst.agrees]
  exact (c.program.commutes (fun i => i.elim0)).trans
    (congrArg (run w.runtime c.src.body) (funext fun i => i.elim0))

theorem Saved.erase_move {x y : Ty 0} (h : x = y) (s : Saved w k x) :
    (h ▸ s : Saved w k y).body.erase = s.body.erase := by cases h; rfl

variable {n : Nat}

/-- A translation of closed linked syntax into ordinary checked programs. -/
abbrev Translator (ids : Names w.types v.types n) :=
  (s : Linked w.frag 0 0) → Option (Translation (w := w) (v := v) ids Fin.elim0 s)

/-- The supplied destination is the exact syntax produced by running
the supplied translator on the source alone. -/
def GeneratedBy (ids : Names w.types v.types n) (go : Translator (w := w) (v := v) ids) (a : Shape n)
    (s : Linked w.frag 0 0) (t : Linked v.frag 0 0) : Prop :=
  ∃ p, go s = some p ∧ p.shape = a ∧ p.term = t

theorem GeneratedBy.elaborates {ids : Names w.types v.types n} {go : Translator (w := w) (v := v) ids}
    {a : Shape n} {s t} (h : GeneratedBy ids go a s t) : Elaborates w v .empty (a.types ids.maps) s t := by
  obtain ⟨p, _, rfl, rfl⟩ := h
  exact p.valid .empty (fun i => i.elim0)

/-- Match a proposed destination with the translation of a closed term. -/
def checkTermsWith? (ids : Names w.types v.types n) (go : Translator (w := w) (v := v) ids) (a : Shape n)
    (s : Linked w.frag 0 0) (t : Linked v.frag 0 0) : Option (PLift (GeneratedBy ids go a s t)) :=
  match h : go s with
  | none => none
  | some p =>
    if e : p.shape = a then do
      let ⟨eq⟩ ← Directives.Linker.sameSyntaxWith v.symbolEq p.term t
      return ⟨p, h, e, eq⟩
    else none

/-- Require the expected complete schemes at one qualified key. Generate
the destination from the source, then compare exact linked syntax. -/
def checkSavedWith? (ids : Names w.types v.types n) (go : Translator (w := w) (v := v) ids) (k : Key) (a : Shape n) :
    Option (Certificate w v k (a.types ids.maps)) := do
  let ⟨x, s⟩ ← load? w k
  let ⟨y, t⟩ ← load? v k
  if h : x = a.type ids.src ∧ y = a.type ids.dst then
    let proof ← checkTermsWith? ids go a s.body.erase t.body.erase
    return ⟨h.1.trans (ids.left a) ▸ s, h.2.trans (ids.right a) ▸ t, by
      rw [Saved.erase_move, Saved.erase_move]; exact proof.down.elaborates⟩
  else none

variable (ids : Names w.types v.types n) (rs : List (Binding w v ids))

abbrev Generated := GeneratedBy ids (translate? ids rs Fin.elim0)
abbrev checkTerms? := checkTermsWith? ids (translate? ids rs Fin.elim0)
abbrev checkSaved? := checkSavedWith? ids (translate? ids rs Fin.elim0)

theorem Generated.elaborates {ids : Names w.types v.types n} {rs : List (Binding w v ids)}
    {a : Shape n} {s t} (h : Generated ids rs a s t) : Elaborates w v .empty (a.types ids.maps) s t :=
  GeneratedBy.elaborates h

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
