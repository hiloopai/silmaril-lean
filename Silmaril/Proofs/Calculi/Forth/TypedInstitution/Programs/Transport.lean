module

public import Silmaril.Calculi.Forth.TypedInstitution.Programs.Defs

public section

namespace Silmaril.Proofs.Calculi.Forth.TypedInstitution

open CategoryTheory Silmaril.Calculi.Forth Silmaril.Calculi.Forth.Typed
open Silmaril.Calculi.Forth.TypedInstitution

variable {T : Type} {X Y : Signature T} (f : X ⟶ Y) {i j o : Shape T}

private def profile {a b : Effect T → Prop} (h : ∀ e, a e → b e) (p : Profile a i o) : Profile b i o :=
  ⟨p.effect, h _ p.valid, p.tail, p.input, p.output⟩

private theorem instruction {w} (p : Instruction X.spec X.calls w i o) :
    Nonempty (Instruction Y.spec Y.calls (Alphabet.mapWord f.map w) i o) := by
  cases p with
  | lit a => rw [← f.lit a]; exact ⟨.lit _⟩
  | prim h => exact ⟨.prim (profile (f.prim _) h)⟩
  | call h => exact ⟨.call (profile (f.call _) h)⟩
  | branch ok l r => exact ⟨.branch (f.flag _ ok) (profile (f.call _) l) (profile (f.call _) r)⟩

theorem typed {ws} (p : HasType X.spec X.calls ws i o) :
    Nonempty (HasType Y.spec Y.calls (Alphabet.mapCode f.map ws) i o) := by
  induction p with
  | nil => exact ⟨.nil⟩
  | cons p _ ih => exact (instruction f p).elim fun a => ih.map (HasType.cons a)

theorem finite {ws} (p : Finite X.spec X.bodies ws i o) :
    Nonempty (Finite Y.spec Y.bodies (Alphabet.mapCode f.map ws) i o) := by
  induction p with
  | skip => exact ⟨.skip⟩
  | seq _ _ ih ig => rw [Alphabet.mapCode_append]; exact ih.elim fun a => ig.map (Finite.seq a)
  | lit a => rw [← f.lit a]; exact ⟨.lit _⟩
  | prim h => exact ⟨.prim (profile (f.prim _) h)⟩
  | call found _ ih => exact ih.map (Finite.call (f.body _ _ found))
  | branch ok _ _ ih ig => exact ih.elim fun a => ig.map (Finite.branch (f.flag _ ok) a)

end Silmaril.Proofs.Calculi.Forth.TypedInstitution
