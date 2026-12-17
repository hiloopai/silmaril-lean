module

public import Silmaril.SSA.Krishnaswami.Thread.Held.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril proofs at a common obligation token. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

universe u

namespace SSA.Pool.SameToken

variable {A W F : Type u}

/-- Every resource of a given lock or fork formula has the same lock map.
The base state may vary. -/
def FixedLocks (sem : F → Set (Part A W F)) : Prop :=
  ∀ {φ p q}, p ∈ sem φ → q ∈ sem φ → p.2.2.1 = q.2.2.1

/-- A resource satisfying the formula can contain a share of ℓ, directly
or behind finitely many other lock invariants. -/
inductive ContainsLock (sem : F → Set (Part A W F)) (ℓ : A) : F → Prop
  | direct {φ p cl} : p ∈ sem φ → p.2.2.1.val ℓ = some cl → ContainsLock sem ℓ φ
  | nested {φ p a cl} : p ∈ sem φ → p.2.2.1.val a = some cl →
      ContainsLock sem ℓ cl.fml → ContainsLock sem ℓ φ

/-- No lock is held or hides a share of ℓ. Any direct share of ℓ has formula R. -/
def Exposed (sem : F → Set (Part A W F)) (ℓ : A) (R : F) (p : Part A W F) : Prop :=
  ∀ a cl, p.2.2.1.val a = some cl →
    cl.held = false ∧ ¬ ContainsLock sem ℓ cl.fml ∧ (a = ℓ → cl.fml = R)

/-- Relate *alternative inputs* by changing only the formula of a
direct share of ℓ. This is not a machine action. -/
def retag [DecidableEq A] (ℓ : A) (R : F) (p : Part A W F) : Part A W F :=
  let ls := p.2.2.1
  let changed : FMap A (LCell F) :=
    ⟨ls.dom, fun a => (ls.val a).map fun cl => if a = ℓ then {cl with fml := R} else cl,
     fun a => by rw [ls.hdom, ne_eq, ne_eq, Option.map_eq_none_iff]⟩
  (p.1, p.2.1, changed, p.2.2.2)

end SSA.Pool.SameToken
