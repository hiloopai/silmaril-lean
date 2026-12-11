module

public import Silmaril.Logic.HOL4.FromLem.Basic.Comparison
public import Silmaril.Logic.Lem.Datatype.Indexed.Coordinates.Image
public import Silmaril.Logic.Lem.Indreln.Binders.Defs

/-! # Sorted HOL4 equations for a packed indexed match

The symbols refer to the actual mapped pattern operations. One open
payload variable ranges over all the fields of the constructed tag. -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Elimination

open Lem Lem.Datatype
open Lem.Datatype.Indexed (Carrier Labels)
open Lem.Indreln.Binders (global)

variable {H : Header} {G : Group H} {heads : H.Index → Core.TypeCtor} {L : Labels G heads}
  {F : Core.Fragment} (f : Core.Hom L.fragment F)
  (i : H.Index) (ν : Sizes (heads i).numArity) (a c : G.Tag i)

/-- The packed constructor, applied to the entire payload. -/
def node : Core.Term F (fun _ : Fin 1 => Payload.type (L.args i ν a)) (Labels.self (heads i) ν) :=
  .app (global (f _ (.op i a ν .make))) (.var 0)

def tag (V : Family.Supply) : Family.family.Assertion F :=
  Basic.comparison (V _) (.app (global (f _ (.op i c ν .test))) (node f i ν a)) (.bool (decide (a = c)))

def payload (V : Family.Supply) : Family.family.Assertion F :=
  Basic.comparison (V _) (.app (global (f _ (.op i a ν .select))) (node f i ν a)) (.var 0)

/-- Empty payloads have a dummy Boolean carrier. There is no field
to recover on a nullary constructor. -/
structure Laws (V : Family.Supply) (M : Core.Interpretation F) : Prop where
  test : ∀ i ν a c, Family.family.holds M (tag f i ν a c V)
  select : ∀ i ν a, (G.layout i a).arity ≠ 0 → Family.family.holds M (payload f i ν a V)

variable (M : Core.Interpretation F) (h : L.Realizes M.types)

/-- The explicit constructor obligation on the supplied interpretation. -/
def Builds : Prop :=
  letI := M.types
  ∀ i (q : Lem.Datatype.Indexed.Instance (heads i)) a y, M.terms _ (f _ (.op i a q.1 .make)) q.2 y =
    h.make i q a (Payload.decode q.2 _ y)

/-- Read a selector only after testing the same scrutinee. -/
def observe (i : H.Index) (q : Lem.Datatype.Indexed.Instance (heads i)) (c : G.Tag i)
    (x : Carrier M.types (heads i) q) :
    Option (@Core.Curried.Args _ M.types _ q.2 (L.args i q.1 c)) :=
  letI := M.types
  let hit : Bool := M.terms _ (f _ (.op i c q.1 .test)) q.2 x
  if hit then
    some (Payload.decode q.2 _ (M.terms _ (f _ (.op i c q.1 .select)) q.2 x))
  else none

/-- Correct recognition and recovery. Miss values are unconstrained. -/
def Matches : Prop :=
  ∀ i q c x, observe f M i q c x =
    if h.test i q c x then some (h.select i q c x) else none

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Elimination
