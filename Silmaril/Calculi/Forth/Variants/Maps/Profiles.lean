module

public import Silmaril.Calculi.Forth.Variants.Maps.Thms
public import Silmaril.Calculi.Forth.Variants.Thms
public import Silmaril.Calculi.Forth.Variants.Device.Thms
public import Silmaril.Calculi.Forth.Variants.Instrument
import Silmaril.Proofs.Calculi.Forth.Variants.Maps.Profiles

/-! # Concrete arrows between Forth interpreters -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Variants

open CategoryTheory

def integer (p : Concrete.Program) : Presentation := ⟨⟨Int, Nat, Concrete.Prim⟩, p.machine⟩

namespace Device

def dialect (p : Program Int Op) : Dialect Id := ⟨⟨Int, Nat, Op⟩, World, rules p, handler⟩

variable (p : Concrete.Program)

/-- Inject the core instructions. This compares compiled programs, with no
assumption about the names a reader may have shadowed. -/
def inclusion : Dialect.pure (integer p) World ⟶ dialect (lift p) where
  map := Program.alphabetMap id .core
  world := id
  dict n := (Program.ofConcrete p).dict_map _ _ n
  test _ := rfl
  prim := by exact Maps.Proofs.includePrim p

theorem lift_start (st : Store) :
    Effects.Config.start (lift p).main st.stack st.world =
      Transport.config (inclusion p).map id (.start p.main st.stack st.world) := by
  have e := (Program.ofConcrete p).start_map id Op.core st.stack
  rw [List.map_id] at e
  exact congrArg (fun x => Effects.Config.mk x st.world) e

theorem lift_run (n : Nat) (st : Store) :
    run (lift p) n st = Transport.result (inclusion p).map id
      (Effects.run (.ofMachine p.machine) (Effects.pureHandler p.machine) n
        (.start p.main st.stack st.world)) := by
  rw [run, lift_start]
  exact Dialect.runM_map (inclusion p) _ n

/-- Even on timeout or failure, embedded integer code leaves the device alone. -/
theorem lift_conservative (n : Nat) (st : Store) :
    (run (lift p) n st).observe = p.run n st.stack ∧ (run (lift p) n st).world = st.world := by
  rw [lift_run]
  obtain ⟨ho, hw⟩ := Effects.run_ofMachine p.machine (.start p.main st.stack st.world) n
  exact ⟨(Maps.Proofs.liftObserve Op.core _).1.trans ho, (Maps.Proofs.liftObserve Op.core _).2.trans hw⟩

end Device

namespace Dialect

universe v
variable {m : Type → Type v} [Functor m] [LawfulFunctor m] (D : Dialect m) {S : Type}
  (record : D.sig.Op → Effects.Store D.sig.Atom D.World → D.Reply → S → S)

def recorded : Dialect m :=
  ⟨D.sig, D.World × S, D.rules, instrument D.handler record⟩

/-- Drop a meter, operation log, or other private state from observations. -/
def eraseRecord : D.recorded record ⟶ D where
  map := 𝟙 D.sig
  world := Prod.fst
  dict n := by
    change D.rules.dict n = (D.rules.dict n).map (Alphabet.mapCode (𝟙 D.sig))
    cases D.rules.dict n <;> simp
  test _ := rfl
  prim := by exact Maps.Proofs.erasePrim D record

end Dialect
end Silmaril.Calculi.Forth.Variants
