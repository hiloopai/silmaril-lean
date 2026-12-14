module

public import Silmaril.Calculi.Forth.TypedInstitution.Recursive.Thms

/-! Forgetting a recursive prefix implementation to independent open execution. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution.Recursive

open CategoryTheory Elgot
open scoped Elgot.Nondet
open Typed (Shape)

variable {T : Type} {m : Type → Type} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
  (φ : ForspElgot.IterHom m SetM)

def support : Effects.Support m where
  returns x a := a ∈ₘ φ.map x
  pure_iff a b := by rw [φ.map_pure, Nondet.mem_pure_iff, eq_comm]
  bind_iff x f a := by rw [φ.map_bind, Nondet.mem_bind_iff]

/-- Observe the primitive effects, retaining the dictionary and its interface. -/
def system (d : Recursive T m) : OpenSystem T where
  system := ⟨d.sig.alphabet, d.World, d.rules, (support φ).spec d.raw⟩
  typing := d.sig.spec
  calls := d.sig.calls
  policy := .safe
  checked n e ok := ⟨_, d.definitions.found n e ok, ⟨d.definitions.typing n e ok⟩⟩
  preserves := d.encodes.preserves (support φ)

variable {X : Signature T} (M : Model X (sig (T := T) (m := m))) {i o : Shape T}

def forget : Model X OpenSystem.sig := ⟨system φ M.target, M.names⟩

/-- Possible observations in raw coordinates with the entire final store. -/
def possible (d : Recursive T m) (i _o : Shape T) (f : d.Action i) :
    Set (Effects.Store d.sig.alphabet.Atom d.World × Effects.Reply d.sig.alphabet.Atom d.World) :=
  {io | ∃ hx : Typed.Fits d.sig.spec i io.1.stack, io.2 ∈ₘ φ.map (f ⟨io.1.stack, hx⟩ io.1.world)}

/-- Possible typed results of the recursive arrow, retaining the final world. -/
noncomputable def outputs (a : Arrow .general X i o)
    (x : Typed.Stack M.target.sig.spec i) (w : M.target.World) :
    Set (Typed.Stack M.target.sig.spec o × M.target.World) :=
  (φ.map (((meaning M a).of x).run w)).run

theorem adequate (a : Arrow .general X i o) :
    M.behavior (categorical (possible φ)) a =
      (forget φ M).behavior (OpenSystem.operational T) a := by
  rw [behavior_eq]; apply Set.ext; rintro ⟨s, r⟩
  have e := Denotation.observed_denote φ M.target.rules M.target.raw ((support φ).spec M.target.raw)
    rfl (.start (a.map M.names).code s.stack s.world) r
  exact ⟨fun ⟨h, run⟩ => ⟨⟨h, trivial⟩, e.mp run⟩, fun ⟨h, run⟩ => ⟨h.1, e.mpr run⟩⟩

theorem execution_iff (s : Sentence .general X) :
    M.Sat (categorical (possible φ)) s ↔ (forget φ M).Sat (OpenSystem.operational T) s := by
  rcases s with ⟨_, _, a | a⟩ <;>
    simp only [Model.Sat, Silmaril.Logic.Institution.Observational.Sentence.Holds, adequate] <;> rfl

/-- Keep sentences and forget the implementation. General open systems
may admit faults on legal inputs and need not have a prefix realization. -/
noncomputable def toOpen (T : Type) : Silmaril.Logic.Institution.Inst.Hom
    (categorical (possible (T := T) φ)).institution (OpenSystem.operational T).institution where
  Φ := 𝟭 (Signature T)
  η.app _ := ⟨id, Discrete.functor (fun M => Discrete.mk (forget φ M)), fun M s => execution_iff φ M.as s⟩
  η.naturality _ _ _ := Silmaril.Logic.Institution.Corridor.ext rfl (Discrete.functor_ext fun _ => rfl)

end Silmaril.Calculi.Forth.TypedInstitution.Recursive
