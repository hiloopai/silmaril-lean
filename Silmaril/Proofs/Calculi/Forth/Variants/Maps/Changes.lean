module

public import Silmaril.Calculi.Forth.Variants.Maps.Defs
public import Silmaril.Calculi.Forth.Effects.Thms

public section

namespace Silmaril.Calculi.Forth.Variants.Maps.Proofs

open CategoryTheory Alphabet Transport

universe v
variable {m : Type → Type v} {D E F : Dialect m}

section Category

variable [Functor m] [LawfulFunctor m]

theorem primId (p : D.sig.Op) (s : Effects.Store D.sig.Atom D.World) :
    D.handler p (store id id s) = reply id id <$> D.handler p s := by
  have h : reply id id = (id : D.Reply → D.Reply) := by
    funext r; cases r <;> simp [reply, store]
  simp [store, h]

variable (f : Dialect.Hom D E) (g : Dialect.Hom E F)

theorem primComp (p : D.sig.Op) (s : Effects.Store D.sig.Atom D.World) :
    F.handler (g.map.opcode (f.map.opcode p)) (store (g.map.atom ∘ f.map.atom) (g.world ∘ f.world) s)
      = reply (g.map.atom ∘ f.map.atom) (g.world ∘ f.world) <$> D.handler p s := by
  rw [show store _ _ s = store g.map.atom g.world (store f.map.atom f.world s) by
    simp [store], g.prim, f.prim, Functor.map_map]
  congr 1
  funext r
  cases r <;> simp [reply, store]

end Category

theorem purePrim {X Y : Presentation} (f : X ⟶ Y) {W V : Type} (g : W → V)
    (p : X.sig.Op) (st : Effects.Store X.sig.Atom W) :
    Effects.pureHandler Y.machine (f.map.opcode p) (store f.map.atom g st) =
      reply f.map.atom g (Effects.pureHandler X.machine p st) := by
  unfold Effects.pureHandler
  simp only [store, f.prim]
  cases X.machine.applyPrim p st.stack <;> rfl

section Machine

variable [Monad m] [LawfulMonad m] (f : Dialect.Hom D E)

theorem stepMap (c : D.Config) :
    Effects.stepM E.rules E.handler (config f.map f.world c) =
      result f.map f.world <$> Effects.stepM D.rules D.handler c := by
  rcases c with ⟨⟨ws, s, ks⟩, w⟩
  cases ws with
  | nil => cases ks <;> simp [Effects.stepM, Effects.dispatch, config, mapState, mapCode,
      result, reply, store]
  | cons wd ws =>
    cases wd with
    | lit a => simp [Effects.stepM, Effects.dispatch, config, mapState, mapCode, mapWord, result]
    | call n =>
      cases e : D.rules.dict n <;>
        simp [Effects.stepM, Effects.dispatch, config, mapState, mapCode, mapWord, f.dict, e,
          result, reply, store]
    | branch y n =>
      cases s with
      | nil => simp [Effects.stepM, Effects.dispatch, config, mapState, mapCode, mapWord,
          result, reply, store]
      | cons a s =>
        cases e : D.rules.test a <;> simp [Effects.stepM, Effects.dispatch, config, mapState,
          mapCode, mapWord, result, f.test, e]
    | prim p =>
      simp only [Effects.stepM, config, mapState, mapCode, List.map_cons, mapWord,
        Effects.dispatch, Effects.Config.store, map_bind]
      have hp := f.prim p ⟨s, w⟩
      simp only [store] at hp
      rw [hp, map_eq_pure_bind, bind_assoc]
      apply bind_congr
      intro r
      cases r <;> simp [result, reply, store, config, Effects.resume, mapState, mapCode]

theorem runMap (n : Nat) (c : D.Config) :
    Effects.runM E.rules E.handler n (config f.map f.world c) =
      result f.map f.world <$> Effects.runM D.rules D.handler n c := by
  induction n generalizing c with
  | zero => simp [Effects.runM, result]
  | succ n ih =>
    rw [Effects.runM, Effects.runM, map_bind, stepMap f, map_eq_pure_bind, bind_assoc]
    apply bind_congr
    intro r
    rw [pure_bind]
    cases r with
    | inl _ => simp [result]
    | inr d => exact ih d

theorem withinMap (c : D.Config) (O : Effects.Support m) (n : Nat)
    (r : Effects.Result E.sig.Atom E.sig.Name E.sig.Op E.World) :
    Effects.Within E.rules (O.spec E.handler) n (config f.map f.world c) r ↔
      ∃ t, Effects.Within D.rules (O.spec D.handler) n c t ∧ result f.map f.world t = r := by
  rw [Effects.runM_iff O, runMap, map_eq_pure_bind, O.bind_iff]
  simp only [O.pure_iff, Effects.runM_iff O]

theorem execMap (c : D.Config) (O : Effects.Support m) (o : E.Reply) :
    Effects.Exec E.rules (O.spec E.handler) (config f.map f.world c) o ↔
      ∃ t, Effects.Exec D.rules (O.spec D.handler) c t ∧ reply f.map.atom f.world t = o := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨t, ht, eq⟩ := (withinMap f c O n (.inl o)).mp ⟨n, le_rfl, hn⟩
    cases t with
    | inr _ => cases eq
    | inl r =>
      obtain ⟨k, _, hk⟩ := ht
      exact ⟨r, ⟨k, hk⟩, Sum.inl.inj eq⟩
  · rintro ⟨t, ⟨n, hn⟩, rfl⟩
    obtain ⟨k, _, hk⟩ := (withinMap f c O n (.inl (reply f.map.atom f.world t))).mpr
      ⟨.inl t, ⟨n, le_rfl, hn⟩, rfl⟩
    exact ⟨k, hk⟩

end Machine
end Silmaril.Calculi.Forth.Variants.Maps.Proofs
