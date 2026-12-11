module

public import Silmaril.Logic.Lem.Library.Strings.Emitted.Claims
public import Mathlib.Data.List.Forall2

/-! # Ordered coverage of the string and display files -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.Emitted
open Elaboration
open Standard.VerifiedTargets.Emitted (Fields)

def included : Key → Bool
  | [owner,_] => ["String","String_extra","Show","Show_extra"].contains owner
  | _ => false

variable {r I fs base} (d : DevelopmentWith r I fs) (s : Source.Inputs d.world base)

/-- Schedule by obligations so a schema cannot silently disappear. -/
def obligations := d.obligations.filter fun x => included x.key
def keys := (obligations d).map Obligation.key

def Verified (k : Key) (xs : Fields) : Prop := ∃ o : Observation d s k xs, eval o.term = true

def verifyRows : (ks : List Key) → (rows : List Fields) → Except String (PLift (List.Forall₂ (Verified d s) ks rows))
  | [], [] => .ok ⟨.nil⟩
  | [], _ :: _ => .error "unexpected trailing string readback"
  | k :: _, [] => .error s!"missing {k}"
  | k :: ks, xs :: rows => do
    let some o := observe? d s k xs | .error s!"failed comparison for {k}"
    if yes : (show Bool from eval o.term) = true then
      let tail ← verifyRows ks rows
      return ⟨.cons ⟨o,yes⟩ tail.down⟩
    else .error s!"false assertion {k}"

def check (rows : List Fields) :
    Except String (PLift ((keys d).Nodup ∧ List.Forall₂ (Verified d s) (keys d) rows)) :=
  if h : (keys d).Nodup then
    (verifyRows d s (keys d) rows).map fun p => ⟨h,p.down⟩
  else .error "duplicate string assertion key"

theorem ordered {rows} (ok : (check d s rows).isOk) :
    (keys d).Nodup ∧ List.Forall₂ (Verified d s) (keys d) rows := by
  cases e : check d s rows with
  | error _ => rw [e] at ok; cases ok
  | ok v => exact v.down

end Silmaril.Logic.Lem.Library.Strings.Emitted
