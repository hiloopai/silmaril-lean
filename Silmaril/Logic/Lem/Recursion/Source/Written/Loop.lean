module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Examples

/-! # The original self-demanding conditional, before termination checking -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Examples.Loop
open Core
open Elaboration (Scope)

def span (i j : Nat) : Surface.Span :=
  ⟨⟨"example.lem", i, 2, i-28⟩, ⟨"example.lem", j, 2, j-28⟩⟩

def arg : Surface.Pattern := ⟨span 42 44, .app ⟨⟨span 42 44, "xs"⟩, []⟩ []⟩
def ref (i j : Nat) (x : String) : Surface.Expr := ⟨span i j, .ident ⟨⟨span i j, x⟩, []⟩⟩

def src : Binding :=
  ⟨.function ⟨span 37 41, "loop"⟩ [arg], none,
    ⟨span 47 78, .ite ⟨span 50 57, .app (ref 50 54 "loop") (ref 55 57 "xs")⟩
      ⟨span 63 68, .lit (.bool false)⟩ ⟨span 74 78, .lit (.bool true)⟩⟩⟩

abbrev sig : Signature 0 1 := ⟨fun _ => .list .bool, fun _ => .bool⟩
abbrev ctx := one (.list .bool : Ty 0)

def body : Body start.frag sig ctx .bool :=
  (Body.tail (Γ := ctx) (S := sig) 0 (.var 0)).choose (.ret (.bool false)) (.ret (.bool true))

def group : Group start.frag sig := ⟨fun _ => .plain body⟩

def Eligible (s : Scope) : Prop :=
  s.pending.lookup "loop" = some ⟨[], .arr (.list .bool) .bool⟩ ∧
  start.lookup (s.key "loop") = none ∧ ("loop" ∉ s.defined ∧ "loop" ∉ s.aliases) ∧
  s.visible.values.lookup "loop" = some (s.key "loop") ∧ s.visible.constructorAt ["xs"] = none

instance (s : Scope) : Decidable (Eligible s) := by unfold Eligible; infer_instance

def table (s : Scope) (ok : Eligible s) : Header start s [src] where
  names := ["loop"]
  nonempty := by simp
  covers := by simp [name, src]
  member i := {
    dom := .list .bool, cod := .bool
    spec := by simpa using ok.1
    fresh := by simpa using ok.2.1
    unbound := by simpa using ok.2.2.1
    slot := by have : i = 0 := Fin.eq_zero i; subst i; simp [index, List.finRange_succ]
    visible := by simpa using ok.2.2.2.1 }

def Rejected : Prop :=
  ∃ fs s, parsed negative = .ok fs ∧ prepare fs = some (s, decl (span 29 78) .all [src], {values := ["loop"]}) ∧
    ∃ ok : Eligible s, (Source.check start s .hol 100 (decl (span 29 78) .all [src])).isOk = false ∧
      Nonempty (Job (table s ok) group src) ∧
      letI := start.types
      (∀ δ x, ¬(group.denote start.runtime δ x).Dom) ∧
      ¬ ∃ N, N.reduct Hom.left = start.runtime ∧ Equations (h := table s ok) s.visible group N

end Silmaril.Logic.Lem.Recursion.Source.Written.Examples.Loop
