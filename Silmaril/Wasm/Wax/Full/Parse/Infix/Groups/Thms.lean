module

public import Silmaril.Wasm.Wax.Full.Parse.Infix.Groups.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Parse.Infix.Groups
import Silmaril.Proofs.Wasm.Wax.Full.Parse.Infix.Balanced

/-! # Full Wax infix expressions with balanced groups

`Grouped` adds tier-11 grouping to the frozen grammar. All 28 operators,
integer and identifier atoms, arbitrary depth. `Balanced` does not filter out
chained comparisons. The two iff theorems characterize success and failure at
an explicit delimiter on the original array. The parser returns the inner AST
unchanged across parentheses, but counts the delimiters in enclosing spans.
No claims about casts, comma sequences, dispatch or general malformed input.
-/

public section

namespace Silmaril.Wasm.Wax.Full.Parse.Infix.Groups

variable {ts : Array LToken} {i j q : Nat} {l m : Loc} {t : Token} {x : Instr Loc}

theorem embed (g : Tree ts i j q l x) : Grouped ts i j q l x :=
  Proofs.Wasm.Wax.Full.Parse.Infix.Groups.embed g

theorem complete (g : Grouped ts i j q l x) (ht : ts[j]? = some ⟨t,m⟩) (he : End t) :
    (expr ts (64*(ts.size+1)) 0 false).run i = .ok ((x,.plain),j) :=
  Proofs.Wasm.Wax.Full.Parse.Infix.Groups.complete g ht he

/-- Prefix failure, including mismatched or missing `)` and errors nested
inside an operand. No end delimiter is needed after the offending token. -/
theorem reject {e : ParseError} (g : Fault ts i q e) :
    (expr ts (64*(ts.size+1)) 0 false).run i = .error e :=
  Proofs.Wasm.Wax.Full.Parse.Infix.Groups.reject g

theorem parse_iff (g : Balanced ts i j) (ht : ts[j]? = some ⟨t,m⟩) (he : End t)
    (result : (Instr Loc × Kind) × Nat) :
    (expr ts (64*(ts.size+1)) 0 false).run i = .ok result ↔
      ∃ q l x, Grouped ts i j q l x ∧ result = ((x,.plain),j) :=
  Proofs.Wasm.Wax.Full.Parse.Infix.Groups.parse_iff g ht he result

/-- On balanced candidates the only possible failure is non-associativity
at an exposed second comparison (possibly inside a nested group). -/
theorem error_iff (g : Balanced ts i j) (ht : ts[j]? = some ⟨t,m⟩) (he : End t)
    (err : ParseError) : (expr ts (64*(ts.size+1)) 0 false).run i = .error err ↔
      ∃ q e, Fault ts i q (chainError e) ∧ err = chainError e :=
  Proofs.Wasm.Wax.Full.Parse.Infix.Groups.error_iff g ht he err

end Silmaril.Wasm.Wax.Full.Parse.Infix.Groups
