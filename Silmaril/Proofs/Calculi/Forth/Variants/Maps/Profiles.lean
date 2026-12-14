module

public import Silmaril.Calculi.Forth.Variants.Maps.Thms
public import Silmaril.Calculi.Forth.Variants.Instrument
public import Silmaril.Calculi.Forth.Variants.Device.Thms
public import Silmaril.Calculi.Forth.Variants.Thms

public section

namespace Silmaril.Calculi.Forth.Variants.Maps.Proofs

open Transport

theorem includePrim (p : Concrete.Program) (op : Concrete.Prim) (st : Device.Store) :
    Device.handler (.core op) (store id id st) =
      reply id id (Effects.pureHandler p.machine op st) := by
  cases e : op.apply st.stack <;>
    simp [Device.handler, Effects.pureHandler, Concrete.Program.machine, e, reply, store]

theorem liftObserve {A P Q W : Type} (op : P → Q) (r : Effects.Result A Nat P W) :
    let t := result (Program.alphabetMap id op) id r
    t.observe = r.observe ∧ t.world = r.world := by
  rcases r with (s | ⟨e, st⟩) | c <;>
    simp [Effects.Result.observe, Effects.Reply.outcome, Effects.Result.world, result,
      config, reply, store, Program.alphabetMap]

universe v
variable {m : Type → Type v} [Functor m] [LawfulFunctor m] (D : Dialect m) {S : Type}
  (record : D.sig.Op → Effects.Store D.sig.Atom D.World → D.Reply → S → S)

theorem erasePrim (op : D.sig.Op) (st : Effects.Store D.sig.Atom (D.World × S)) :
    D.handler op (store id Prod.fst st) =
      reply id Prod.fst <$> instrument D.handler record op st := by
  simp only [instrument, store, List.map_id, Functor.map_map]
  conv_lhs => rw [← id_map (D.handler op _)]
  congr 1
  funext r
  cases r <;> simp [reply, store]

end Silmaril.Calculi.Forth.Variants.Maps.Proofs
