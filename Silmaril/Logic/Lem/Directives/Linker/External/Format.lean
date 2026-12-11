module

/-! # Literal %e holes in Lem target representations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.External.Format

/-- Empty chunks at either end or between adjacent holes are significant. -/
abbrev Chunks := List Char × List (List Char)

def split : List Char → Chunks
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: zs =>
    if x = '%' ∧ y = 'e' then
      let (a, rest) := split zs
      ([], a :: rest)
    else
      let (a, rest) := split (y :: zs)
      (x :: a, rest)

/-- The first two characters determine whether a hole begins here.
No other escape or formatting instruction is evaluated. -/
inductive Segments : List Char → Chunks → Prop where
  | empty : Segments [] ([], [])
  | last (x) : Segments [x] ([x], [])
  | hole {zs a rest} : Segments zs (a, rest) → Segments ('%' :: 'e' :: zs) ([], a :: rest)
  | literal {x y zs a rest} : ¬(x = '%' ∧ y = 'e') →
      Segments (y :: zs) (a, rest) → Segments (x :: y :: zs) (x :: a, rest)

end Silmaril.Logic.Lem.Directives.Linker.External.Format
