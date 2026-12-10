module

public import Silmaril.Logic.Lem.Surface.Parser.Types.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Types
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Names

/-! # Soundness of the Lem name, path and type parsers -/

public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

/-- A separator test can advance on success. This rule assumes a negative
test leaves the cursor unchanged. -/
theorem many_series {α : Type} {test : P Bool} {p : P α} {sep : Nat → Nat → Prop}
    {item : Nat → α → Nat → Prop}
    (ht : ∀ i b u, test.run ⟨ts,i⟩ = .ok (b,u) → u.tokens = ts ∧
      (if b then sep i u.index else i = u.index))
    (hp : ∀ i x u, p.run ⟨ts,i⟩ = .ok (x,u) → u.tokens = ts ∧ item i x u.index)
    {xs} (h : (many test p).run ⟨ts,i⟩ = .ok (xs,u)) :
    u.tokens = ts ∧ Series sep item i xs u.index ∧ (xs = [] → Reads test ts i false i) :=
  Proofs.Logic.Lem.Surface.Parser.many_series ht hp h

theorem name_sound {x} (h : name.run ⟨ts,i⟩ = .ok (x,u)) :
    u.tokens = ts ∧ NameSyntax ts i x u.index :=
  Proofs.Logic.Lem.Surface.Parser.name_sound h

theorem path_sound {x} (h : path.run ⟨ts,i⟩ = .ok (x,u)) :
    u.tokens = ts ∧ PathSyntax ts i x u.index :=
  Proofs.Logic.Lem.Surface.Parser.path_sound h

/-- Every successful type has a derivation over exactly the consumed interval. -/
theorem ty_sound {t} (h : ty.run ⟨ts,i⟩ = .ok (t,u)) :
    u.tokens = ts ∧ TypeSyntax ts .ty i t u.index ∧ ¬ SymbolAt ts u.index "->" :=
  Proofs.Logic.Lem.Surface.Parser.ty_sound h

theorem NameSyntax.covers {x} (h : NameSyntax ts i x j) : Covers ts i j x.span :=
  Proofs.Logic.Lem.Surface.Parser.name_covers h

theorem PathSyntax.covers {x} (h : PathSyntax ts i x j) :
    ∃ r, Covers ts i j ⟨x.root.span.start,r⟩ :=
  Proofs.Logic.Lem.Surface.Parser.path_covers h

theorem TypeSyntax.covers {level t} (h : TypeSyntax ts level i t j) : Covers ts i j t.span :=
  Proofs.Logic.Lem.Surface.Parser.type_covers h

/-- On lexed input the span is nonempty and physically in bounds.
The ending index still points to a token, possibly EOF. -/
theorem Covers.bounds {source : String} {s} (h : Covers ts i j s)
    (hs : Lexer.Stream 0 source.toList ts.toList) :
    j < ts.size ∧ s.start.offset < s.stop.offset ∧ s.stop.offset ≤ source.utf8ByteSize :=
  Proofs.Logic.Lem.Surface.Parser.covers_bounds hs h

end Silmaril.Logic.Lem.Surface.Parser
