module

public import Silmaril.Logic.ACL2.Recursive.Defs

@[expose] public section

/-!
Weakening a recursive block along a signature inclusion `σ : S ⟶ T`.

`Body.mapOld σ` maps the old-world terms of a body (tests, base terms, contexts and call arguments)
along `σ` and leaves the calls to members unchanged. Signature arrows are inclusions of names, so the
map renames nothing. `Block.mapOld` moves a block over `S` to a block over `T`. Its side condition is
that the members are fresh in `T` too, since `T` may declare names `S` does not.

This is weakening only: a transported body calls exactly the old functions it called over `S`. Calling
functions that `T` adds needs a body built over `T`.
-/

namespace Silmaril.Logic.ACL2.Recursive

open CategoryTheory

variable {S T R : Signature} {n : Nat}

/-- Map the old-world terms of a body along a signature inclusion. Member calls are unchanged. -/
def Body.mapOld (σ : S ⟶ T) : Body S R n → Body T R n
  | .base t => .base (t.map σ)
  | .call g args => .call g (fun i => (args i).map σ)
  | .apply t args => .apply (t.map σ) (fun i => mapOld σ (args i))
  | .ite test yes no => .ite (test.map σ) (mapOld σ yes) (mapOld σ no)

namespace Block

/-- The members of `B` are fresh in `T`. -/
abbrev MembersFreshIn (B : Block S) (T : Signature) : Prop :=
  ∀ {name k}, B.members.arity name = some k → T.arity name = none

/-- The same members and bodies, with old-world terms over `T`. -/
def mapOld (B : Block S) (σ : S ⟶ T) (fresh : B.MembersFreshIn T) : Block T where
  members := B.members
  fresh := fresh
  body f := (B.body f).mapOld σ

/-- The extended signature of `B` includes in that of the moved block. -/
def mapOldHom (B : Block S) (σ : S ⟶ T) (fresh : B.MembersFreshIn T) :
    B.signature ⟶ (B.mapOld σ fresh).signature where
  preserve {f m} h := by
    change (B.members.arity f).or (S.arity f) = some m at h
    change (B.members.arity f).or (T.arity f) = some m
    cases hm : B.members.arity f with
    | some k => simpa [hm] using h
    | none => simpa [hm] using σ.preserve (by simpa [hm] using h)

end Block

end Silmaril.Logic.ACL2.Recursive
