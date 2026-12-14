module

public import Silmaril.Calculi.Forth.Variants.Semantics.Kleisli
public import Silmaril.Calculi.Forth.Variants.Maps.Profiles
public import Silmaril.Calculi.Forth.Variants.Indexed.Resources

/-! # Concrete models and changes of interpretation -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Variants

open CategoryTheory Institution

namespace Dialect

universe v

/-- Regard a deterministic reply as a pure effect. All dialect arrows lift. -/
def embed (m : Type → Type v) [Monad m] [LawfulMonad m] : Dialect Id ⥤ Dialect m where
  obj D := ⟨D.sig, D.World, D.rules, fun p st => Pure.pure (D.handler p st)⟩
  map f := {
    map := f.map
    world := f.world
    dict := f.dict
    test := f.test
    prim p st := by
      rw [map_pure]
      exact congrArg Pure.pure (f.prim p st) }

variable {m : Type → Type v} [Monad m] [LawfulMonad m] (D : Dialect m) {S : Type}
  (record : D.sig.Op → D.Store → D.Reply → S → S)

/-- Any initial private state suffices to lift every public store. -/
theorem eraseRecord_cover (init : S) :
    Function.Surjective (Transport.store (D.eraseRecord record).map.atom
      (D.eraseRecord record).world) := by
  rintro ⟨s, w⟩
  refine ⟨⟨s, (w, init)⟩, ?_⟩
  exact congrArg (fun t => Effects.Store.mk t w) (List.map_id s)

end Dialect

namespace Device

variable (p : Program Int Op)

def model := Model.concrete (Dialect.sig (m := Id)) (dialect p)

/-- The all-budgets institution can be witnessed by a single indexed run. -/
theorem mem_model (st : Store) (o : Effects.Reply Int World) :
    (st, o) ∈ (model p).behavior (Dialect.indexed Effects.Support.identity) p.main ↔
      ∃ n, runIndexed p n st = .inl o :=
  (Set.ext_iff.mp (Model.behavior_concrete (Dialect.indexed Effects.Support.identity)
    (dialect p) p.main) (st, o)).trans
    (Dialect.compiled_iff Effects.Support.identity p (rules p).test handler st o)

theorem mem_approx (st : Store) (o : Effects.Reply Int World) :
    (st, o) ∈ (model p).behavior (Dialect.indexed Effects.Support.identity) p.main ↔
      ∃ n, (Indexed.approx p (rules p).test handler n).run st = some o := by
  simp only [mem_model, runIndexed, Indexed.terminal_iff, Indexed.approx_run]

/-- On embedded programs, even the input and fault stores are observable. -/
def coreModel (q : Concrete.Program) :=
  Model.concrete (Dialect.sig (m := Id)) (Dialect.pure (integer q) World)

private theorem mapInput (q : Concrete.Program) (st : Store) :
    Transport.store (inclusion q).map.atom (inclusion q).world st = st :=
  congrArg (fun t => Effects.Store.mk t st.world) (List.map_id st.stack)

private theorem mapIO (q : Concrete.Program) (io : Store × Effects.Reply Int World) :
    Dialect.observation (inclusion q) io = io := by
  rcases io with ⟨st, s | ⟨e, s⟩⟩ <;>
    simp only [Dialect.observation, Prod.map, Transport.reply, mapInput] <;> rfl

theorem inclusion_sat_iff (q : Concrete.Program) (φ : Sentence (integer q).sig) :
    ((coreModel q).retarget (dialect (lift q)) (inclusion q).map).Sat
        (Dialect.indexed Effects.Support.identity) φ ↔
      (coreModel q).Sat (Dialect.indexed Effects.Support.identity) φ :=
  Dialect.sat_retarget_iff Effects.Support.identity (coreModel q) (inclusion q)
    (fun st => ⟨st, mapInput q st⟩) (fun x y e => (mapIO q x).symm.trans (e.trans (mapIO q y))) φ

end Device
end Silmaril.Calculi.Forth.Variants
