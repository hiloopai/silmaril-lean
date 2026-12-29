module

public import Silmaril.Wasm.Wax.Full.Parse.Infix.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Parse.Infix.Groups

/-- The frozen infix grammar with a new tier-11 operand. The interval and
surface span include grouping delimiters; the returned instruction does not
acquire a wrapper or a wider location. Enclosing binary nodes use the surface
spans of their children, not necessarily the children's instruction locations. -/
inductive Grouped (ts : Array LToken) : Nat → Nat → Nat → Loc → Instr Loc → Prop where
  | int {i s l} : ts[i]? = some ⟨.int s,l⟩ → Grouped ts i (i+1) 11 l (.ofDesc (.int s) l)
  | name {i s l} : ts[i]? = some ⟨.ident s,l⟩ →
      Grouped ts i (i+1) 11 l (.ofDesc (.get ⟨s,l⟩) l)
  | par {i j q a b l x} : ts[i]? = some ⟨.lparen,a⟩ → Grouped ts (i+1) j q l x →
      ts[j]? = some ⟨.rparen,b⟩ → Grouped ts i (j+1) 11 ⟨a.start,b.stop⟩ x
  | bin {i k j a b q l r x y t o m} : Grouped ts i k a l x →
      ts[k]? = some ⟨t,m⟩ → Op t q o → Grouped ts (k+1) j b r y →
      q ≤ a → (q = 4 → q < a) → q < b →
      Grouped ts i j q ⟨l.start,r.stop⟩ (.ofDesc (.binOp ⟨o,m⟩ x y) ⟨l.start,r.stop⟩)

/-- Balanced candidates: `unit (op unit)*`, where `unit` is an atom or a
parenthesized candidate. No precedence constraints; includes comparison chains. -/
inductive Balanced (ts : Array LToken) : Nat → Nat → Prop where
  | atom {i} : Atom ts i → Balanced ts i (i+1)
  | par {i j a b} : ts[i]? = some ⟨.lparen,a⟩ → Balanced ts (i+1) j →
      ts[j]? = some ⟨.rparen,b⟩ → Balanced ts i (j+1)
  | more {i k t m q o} : Balanced ts i k → ts[k]? = some ⟨t,m⟩ → Op t q o →
      Atom ts (k+1) → Balanced ts i (k+2)
  | morePar {i k j t m q o a b} : Balanced ts i k → ts[k]? = some ⟨t,m⟩ → Op t q o →
      ts[k+1]? = some ⟨.lparen,a⟩ → Balanced ts (k+2) j → ts[j]? = some ⟨.rparen,b⟩ →
      Balanced ts i (j+1)

def chainError (e : Loc) : ParseError :=
  ⟨e,"Comparison operators are not associative; add parentheses."⟩

/-- Error prefixes. A chain has two exposed comparisons at one level. A pair
of parentheses hides a successful comparison, not an error inside the group.
Comma and colon can continue other operand productions, so are not mismatches. -/
inductive Fault (ts : Array LToken) : Nat → Nat → ParseError → Prop where
  | chain {i k j a b l r x y t m o u e v} :
      Grouped ts i k a l x → 4 < a → ts[k]? = some ⟨t,m⟩ → Op t 4 o →
      Grouped ts (k+1) j b r y → 4 < b → ts[j]? = some ⟨u,e⟩ → Op u 4 v →
      Fault ts i 4 (chainError e)
  | mismatch {i j q a l x t e} : ts[i]? = some ⟨.lparen,a⟩ → Grouped ts (i+1) j q l x →
      ts[j]? = some ⟨t,e⟩ → End t → t ≠ .rparen → t ≠ .comma →
      Fault ts i 11 ⟨e,"Expecting ')', ':' or ','."⟩
  | par {i a q e} : ts[i]? = some ⟨.lparen,a⟩ → Fault ts (i+1) q e → Fault ts i 11 e
  | bin {i k a b q l x t o m e} : Grouped ts i k a l x → ts[k]? = some ⟨t,m⟩ →
      Op t q o → Fault ts (k+1) b e → q ≤ a → (q = 4 → q < a) → q < b → Fault ts i q e

end Silmaril.Wasm.Wax.Full.Parse.Infix.Groups
