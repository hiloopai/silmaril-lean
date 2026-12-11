module

public import Silmaril.Logic.HOL4.FromLem.Mapping.Defs
public import Silmaril.Logic.Lem.Directives.Elaborate

@[expose] public section

/-! # Reading HOL4 names from the shared Lem directive processor -/

namespace Silmaril.Logic.HOL4.FromLem.Mapping

open Lem
open Elaboration (Key)

/-- A foreign representation must be a single qualified kernel name.
Renaming and replacing the same symbol is outside this profile. -/
inductive Selection (thy : String) (k : Key) :
    Option (Surface.Located Directives.Template) → Option String → Option Route → Prop where
  | automatic : Selection thy k none none none
  | rename {x} : allowed ⟨thy, x⟩ = true →
      Selection thy k none (some x) (some ⟨k, ⟨thy, x⟩, .renamed⟩)
  | imported {l span text q} : qualified text = some q →
      Selection thy k (some ⟨l, .targetRep, false, [], .replacement ⟨span, .backend text⟩⟩) none
        (some ⟨k, q, .imported⟩)

def select (thy : String) (k : Key) (t : Option (Surface.Located Directives.Template))
    (x : Option String) : Option {r // Selection thy k t x r} :=
  match t, x with
  | none, none => some ⟨none, .automatic⟩
  | none, some name =>
    if h : allowed ⟨thy, name⟩ then some ⟨_, .rename h⟩ else none
  | some ⟨_, .targetRep, false, [], .replacement ⟨_, .backend text⟩⟩, none =>
    match he : qualified text with
    | none => none
    | some q => some ⟨some ⟨k, q, .imported⟩, .imported he⟩
  | _, _ => none

def Requested (thy : String) (us : List Directives.Update) (k : Key) (r : Option Route) : Prop :=
  ∃ slot, Directives.collect .hol ⟨.function, k⟩ us = .ok slot ∧
    Selection thy k slot.obligations.term slot.presentation.renamed r

/-- Outer failure means rejection. Success without a fixed route
allows generation. Unsupported active templates never fall back. -/
def request (thy : String) (us : List Directives.Update) (k : Key) :
    Option {r // Requested thy us k r} :=
  match e : Directives.collect .hol ⟨.function, k⟩ us with
  | .error _ => none
  | .ok slot => (select thy k slot.obligations.term slot.presentation.renamed).map
      fun r => ⟨r.val, slot, e, r.property⟩

abbrev LocalNames := List (Key × String)

/-- Source order within each part of a batch. Only the supplied subjects
are visited. The named term checker rejects any missing uses. -/
inductive Requests (thy : String) (us : List Directives.Update) :
    LocalNames → List Route → LocalNames → Prop where
  | nil : Requests thy us [] [] []
  | fixed {k x ks r rs ps} : Requested thy us k (some r) → Requests thy us ks rs ps →
      Requests thy us ((k, x) :: ks) (r :: rs) ps
  | auto {k x ks rs ps} : Requested thy us k none → Requests thy us ks rs ps →
      Requests thy us ((k, x) :: ks) rs ((k, x) :: ps)

def requests (thy : String) (us : List Directives.Update) (keys : LocalNames) :
    Option {pair : List Route × LocalNames // Requests thy us keys pair.1 pair.2} :=
  match keys with
  | [] => some ⟨([], []), .nil⟩
  | (k, x) :: rest => do
    let r ← request thy us k
    let ⟨(rs, ps), h⟩ ← requests thy us rest
    match r with
    | ⟨some fixed, hr⟩ => return ⟨(fixed :: rs, ps), .fixed hr h⟩
    | ⟨none, hr⟩ => return ⟨(rs, (k, x) :: ps), .auto hr h⟩

def fromUpdates (thy : String) (occupied : List QName) (us : List Directives.Update)
    (keys : LocalNames) :
    Option {p // ∃ rs ps, Requests thy us keys rs ps ∧ Planned thy occupied rs ps p} := do
  let ⟨(rs, ps), h⟩ ← requests thy us keys
  let ⟨p, done⟩ ← plan thy occupied rs ps
  return ⟨p, rs, ps, h, done⟩

end Silmaril.Logic.HOL4.FromLem.Mapping
