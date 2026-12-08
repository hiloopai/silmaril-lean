module

public import Mathlib.Logic.Equiv.Prod
public import Silmaril.Machine.RegisterFile

/-!
# Register frames: a state split into touched registers and an untouched rest

ISA-neutral and register-only: no memory, no addresses, no instruction set.

* `RegisterFrame S R`: a state `S` that contains the registers `R` of a fragment, as a
  very well-behaved lens (`get`, `put` and the three lens laws). Frames compose strictly
  (`RegisterFrame.comp`, with `RegisterFrame.id`), so that they can be the arrows of a
  category without choosing products up to isomorphism.
* `RegisterFrame.ofEquiv e`: the frame of a split `e : S ≃ R × U`; `U` is untouched.
* `RegisterFrame.Untouched`, `RegisterFrame.equiv`: every frame is one of these. Its canonical
  untouched part is the map `put s : R → S` that puts registers back into `s`, and
  `L.equiv : S ≃ R × L.Untouched`.
* `RegisterFrame.lift f`: run a total register map `f : R → R` on `S`, keeping the untouched
  rest. `RegisterFrame.liftM f` does the same for a step `f : R → M R` with any functor `M`
  of outcomes (`Option`, `Silmaril.UB`, `Set`, …): every outcome is framed by `put s`.
* `RegisterFrame.subset V P`: the registers named by a decidable predicate `P` of a
  dependent register file `∀ r, V r` (per-register value kinds), split off by Mathlib's
  `Equiv.piEquivPiSubtypeProd`; `RegisterFrame.fileSubset` is the case of a
  `Silmaril.Machine.RegisterFile`. These are the generic frames that finite name and kind
  layouts of a later `RegisterSubset` instantiate.
* `RegisterFrame.fst`, `RegisterFrame.snd`: the two projections of a product.

## Orthogonal storage

A frame says the fragment's registers are stored **orthogonally** to the rest: `put` changes
nothing outside them (`put_put`, and `RegisterFrame.untouched_put` in `Thms`), and reading back
gives exactly what was put (`get_put`). Aliased views are not orthogonal: on x86, `AL`, `AX`,
`EAX` and `RAX` share storage, and writing `EAX` also zeroes the top of `RAX`. Such views are
not separate frames of one state; frame the containing register (`RAX`) and express the view
in the fragment's own step. Likewise a hard-wired register (RISC-V `x0`) is not a frame of a
file whose `x0` can be written; keep it out of `R` and give it in the semantics.

The laws (identity, associativity, untouched preservation, composition of lifts) are in
`RegisterFrame/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Machine

universe u v w x

/-- A split of a state `S` into the registers `R` of a fragment and an untouched rest: a very
well-behaved lens. `RegisterFrame.equiv` recovers a split `S ≃ R × Untouched`. -/
@[ext]
structure RegisterFrame (S : Type u) (R : Type v) where
  /-- The registers of the fragment in a state. -/
  get : S → R
  /-- Replace the registers of the fragment, keeping the rest of the state. -/
  put : S → R → S
  /-- Reading back what was put. -/
  get_put : ∀ s r, get (put s r) = r
  /-- Putting back what was read changes nothing. -/
  put_get : ∀ s, put s (get s) = s
  /-- A second put overrides the first. -/
  put_put : ∀ s r r', put (put s r) r' = put s r'

namespace RegisterFrame

variable {S : Type u} {T : Type w} {R : Type v}

/-- The frame of a whole state: every register is touched. -/
protected def id (S : Type u) : RegisterFrame S S where
  get s := s
  put _ r := r
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

/-- Frame inside a frame: the registers `R` of `T`, where `T` is itself framed in `S`. -/
def comp (outer : RegisterFrame S T) (inner : RegisterFrame T R) : RegisterFrame S R where
  get s := inner.get (outer.get s)
  put s r := outer.put s (inner.put (outer.get s) r)
  get_put s r := by
    show inner.get (outer.get (outer.put s _)) = r
    rw [outer.get_put, inner.get_put]
  put_get s := by
    show outer.put s (inner.put (outer.get s) (inner.get (outer.get s))) = s
    rw [inner.put_get, outer.put_get]
  put_put s r r' := by
    show outer.put (outer.put s _) (inner.put (outer.get (outer.put s _)) r') = _
    rw [outer.put_put, outer.get_put, inner.put_put]

/-- The frame of an explicit split `S ≃ R × U`: `U` is the untouched part. -/
def ofEquiv {U : Type x} (e : S ≃ R × U) : RegisterFrame S R where
  get s := (e s).1
  put s r := e.symm (r, (e s).2)
  get_put s r := by
    show (e (e.symm (r, (e s).2))).1 = r
    rw [Equiv.apply_symm_apply]
  put_get s := by
    show e.symm ((e s).1, (e s).2) = s
    exact e.symm_apply_apply s
  put_put s r r' := by
    show e.symm (r', (e (e.symm (r, (e s).2))).2) = e.symm (r', (e s).2)
    rw [Equiv.apply_symm_apply]

/-- The first component of a product is the touched part. -/
def fst (R : Type v) (U : Type x) : RegisterFrame (R × U) R where
  get p := p.1
  put p r := (r, p.2)
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

/-- The second component of a product is the touched part. -/
def snd (U : Type x) (R : Type v) : RegisterFrame (U × R) R where
  get p := p.2
  put p r := (p.1, r)
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

/-- The untouched part of a state, canonically: the map that puts registers back into it.
Two states have the same untouched part exactly when they differ only in the registers. -/
def Untouched (L : RegisterFrame S R) : Type (max u v) := {f : R → S // ∃ s, f = L.put s}

/-- The untouched part of a state. -/
def untouched (L : RegisterFrame S R) (s : S) : L.Untouched := ⟨L.put s, s, rfl⟩

/-- Every frame is a split `S ≃ R × Untouched`. -/
def equiv (L : RegisterFrame S R) : S ≃ R × L.Untouched where
  toFun s := (L.get s, L.untouched s)
  invFun p := p.2.1 p.1
  left_inv s := L.put_get s
  right_inv := by
    rintro ⟨r, f, s, rfl⟩
    exact Prod.ext (L.get_put s r) (Subtype.ext (funext fun r' => L.put_put s r r'))

/-- Run a total register map on the registers of the frame, keeping the rest. -/
def lift (L : RegisterFrame S R) (f : R → R) : S → S := fun s => L.put s (f (L.get s))

/-- Run a register step with outcomes in a functor `M` on the registers of the frame: each
outcome is put back into the state, which keeps the rest. For `M = Id` this is `lift`. -/
def liftM {M : Type u → Type u} [Functor M] {S R : Type u} (L : RegisterFrame S R)
    (f : R → M R) : S → M S :=
  fun s => L.put s <$> f (L.get s)

/-! ## Register files -/

/-- The registers named by `P` in a register file with per-register value kinds `V`. The other
registers are untouched (`(∀ r : {r // ¬ P r}, V r)`). -/
def subset {Reg : Type u} (V : Reg → Type v) (P : Reg → Prop) [DecidablePred P] :
    RegisterFrame (∀ r, V r) (∀ r : {r // P r}, V r) :=
  ofEquiv (Equiv.piEquivPiSubtypeProd P V)

/-- The registers named by `P` in a `RegisterFile`: the subset frame with one value kind. -/
def fileSubset {Register : Type u} (Value : Type v) (P : Register → Prop) [DecidablePred P] :
    RegisterFrame (RegisterFile Register Value) (RegisterFile {r // P r} Value) :=
  subset (fun _ => Value) P

end RegisterFrame
end Silmaril.Machine
