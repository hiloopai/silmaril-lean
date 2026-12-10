module

public import Silmaril.Calculi.ForspMaps.Thms
public import Silmaril.Calculi.Forsp.Examples
import Silmaril.Calculi.Forsp.Thms

/-!
# Two applications of Forsp maps

The first reuses a handler via a decoder. The second uses independent
handlers, a new primitive and an extra state bit.
-/

@[expose] public section
namespace Silmaril.Calculi.Forsp.Map.Examples

/-! ## Transport the entire reference handler -/

/-- The I/O world retains its original object representation. -/
def tagged : Map String Int64 Reference.Prim Reference.World
    (Option String) Int64 Reference.Prim Reference.World :=
  tagQuote Reference.rules.quote

def taggedRules : Rules (Option String) Reference.World := ⟨none, Reference.rules.alloc⟩

def taggedHandler := tagged.transport (untagQuote Reference.rules.quote) Reference.handler

theorem tagged_respects : tagged.Respects Reference.rules taggedRules :=
  tagQuote_respects Reference.rules

theorem tagged_commutes : tagged.Commutes Reference.handler taggedHandler :=
  commutes_transport (untagQuote_comp Reference.rules.quote) Reference.handler

/-- Includes input, printed output and fresh labels. The initial configuration
is mapped after the reference profile assigns labels to the program. -/
theorem tagged_run (n : Nat) (body : Reference.Value) (input : List Reference.Value) :
    run taggedRules taggedHandler n (tagged.config (Reference.start body input)) =
      tagged.result (Reference.run n body input) :=
  tagged_respects.run tagged_commutes n _

/-- Reuse the reference derivation, including its exact cost. -/
theorem tagged_factorial_five :
    ∃ st, Runs taggedRules (graph taggedHandler) 607
      (tagged.config (Reference.start (Forsp.Examples.factorial 5))) (.done st) ∧
      st.stack = [] ∧ st.world.output = [.data 120] := by
  obtain ⟨st, h, hs, ho⟩ := Forsp.Examples.factorial_five
  exact ⟨tagged.store st, tagged_respects.map_runs tagged_commutes.preserves h,
    by simp [store, hs], ho⟩

theorem tagged_omega_diverges :
    Diverges taggedRules (graph taggedHandler)
      (tagged.config (Reference.start Forsp.Examples.omega)) :=
  tagged_respects.map_diverges tagged_commutes.preserves Forsp.Examples.omega_diverges

/-! ## Extend a language with lexical binding -/

inductive Binding where
  | push | pop
  deriving Repr, BEq, DecidableEq

abbrev Source := ListConfig String Nat Binding Nat
abbrev Target := ListConfig (Option String) Int (Option Binding) (Nat × Bool)

def sourceRules : Rules String Nat := ⟨"quote", fun n => (n, n + 1)⟩
def targetRules : Rules (Option String) (Nat × Bool) :=
  ⟨none, fun (n, b) => (n, (n + 1, b))⟩

def source : ListHandler String Nat Binding Nat
  | .push => pushName
  | .pop => popName

/-- The new primitive toggles a flag. Old primitives work directly on
target objects, including names and values outside the source image. -/
def target : ListHandler (Option String) Int (Option Binding) (Nat × Bool)
  | some .push => pushName
  | some .pop => popName
  | none => fun st => (.next, { st with world := (st.world.1, !st.world.2) })

def embed : Map String Nat Binding Nat (Option String) Int (Option Binding) (Nat × Bool) :=
  { sym := (tagQuote (D := Nat) (P := Binding) (W := Nat) sourceRules.quote).sym
    data := Int.ofNat, prim := some, world := fun w => (w, false) }

theorem respects : embed.Respects sourceRules targetRules :=
  ⟨tagQuote_injective (D := Nat) (P := Binding) (W := Nat) _, by simp [embed, tagQuote, targetRules],
    fun _ => rfl⟩

theorem commutes : embed.Commutes source target := by
  intro p st
  cases p
  · exact embed.pushName_map respects.injective st
  · exact embed.popName_map st

theorem embed_run (n : Nat) (c : Source) :
    run targetRules target n (embed.config c) = embed.result (run sourceRules source n c) :=
  respects.run commutes n c

theorem embed_runs_iff (n : Nat) (c : Source) (u : ListResult String Nat Binding Nat) :
    Runs targetRules (graph target) n (embed.config c) (embed.result u) ↔
      Runs sourceRules (graph source) n c u :=
  respects.runs_iff commutes.preserves commutes.lifts
    (embed.result_injective respects.injective (fun _ _ => Int.ofNat.inj)
      (fun _ _ => Option.some.inj) (fun _ _ he => congrArg Prod.fst he))

/-- Capture the newer of two bindings of `x`, then shadow it in the caller. -/
def capture : Source :=
  .start (.list [.list [.sym "x"], .sym "quote", .sym "f", .sym "pop",
    .data 17, .sym "quote", .sym "x", .sym "pop", .sym "f", .sym "x"])
    [("x", .data 4), ("x", .data 3), ("pop", .prim .pop)] [] 41

def capturedRun (n : Nat) := run targetRules target n (embed.config capture)

/-- The first transition preserves the allocated closure's label and captured history. -/
example : (match capturedRun 1 with
    | .more c => c.store.stack
    | _ => []) = [.closure (.list [.sym (some "x")]) (embed.env capture.store.env) 41] := by
  rfl

/-- Inside the call, the continuation holds the environment with the new binding. -/
example : (match capturedRun 10 with
    | .more c => c.kont.head?.map fun frame => lookup (some "x") frame.2
    | _ => none) = some (some (.data 17)) := by
  rfl

example : (match capturedRun 16 with
    | .done st => some (st.stack, st.world)
    | _ => none) = some ([.data 17, .data 4], (42, false)) := by
  rfl

/-- This target program is outside the image. It quotes the ordinary
name `some "quote"`, then calls the extra primitive through that name. -/
def ordinaryQuote : Target :=
  .start (.list [.sym none, .sym (some "quote"), .sym (some "quote")])
    [(some "quote", .prim none)] [] (1, false)

example : run targetRules target 4 ordinaryQuote =
    .done ⟨ordinaryQuote.store.env, [.sym (some "quote")], (1, true)⟩ := by
  rfl

end Silmaril.Calculi.Forsp.Map.Examples
