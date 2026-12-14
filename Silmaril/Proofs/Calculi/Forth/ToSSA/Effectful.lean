module

public import Silmaril.Calculi.Forth.ToSSA.Effectful.Defs
public import Silmaril.Calculi.Forth.ToSSA.Thms
public import Silmaril.Calculi.Forth.Typed.Interpretation.Thms

/-! Sequencing an observed Forth reply acts by bind in the exception transformer. -/

public section
namespace Silmaril.Calculi.Forth.ToSSA.Effectful.Proofs

open Typed Effects Isotope Isotope.LambdaSSA.Semantics

universe v
variable {A N P T W E : Type} {S : Spec A P T} {m : Type → Type v} [Monad m] [LawfulMonad m]
  {d : Dictionary A N P} {ws : Code A N P} {i o : Shape T} {report : Fault → Store A W → E}
  {test : A → Bool} {h : HandlerM m A P W} {k : Typed.Handler S (StateT W (ExceptT E m))}

private def act (report : Fault → Store A W → E) (x : m (Reply A W)) : ExceptT E m (Store A W) :=
  ExceptT.mk (result report <$> x)

private theorem act_after (x : m (Reply A W)) (g : Store A W → m (Reply A W)) :
    act report (x >>= Denotation.after g) = (act report x >>= fun s => act report (g s)) := by
  apply ExceptT.ext
  simp only [ExceptT.run_bind, act, ExceptT.run_mk, map_bind, bind_map_left]
  apply bind_congr
  intro a
  cases a <;> simp [Denotation.after, result]

private theorem execute_store (agree : Encodes report h k) (f : Finite S d ws i o)
    (x : Stack S i) (w : W) :
    act report (f.execute test h ⟨x.val, w⟩) = store <$> (f.denote test k x).run w := by
  induction f generalizing w with
  | skip | lit =>
    simp [Finite.execute, Finite.denote, Finite.fold, Typed.Open.algebra, kleisli, Stack.push,
      store, act, result]
    rfl
  | prim hp => exact agree _ _ _ hp x w
  | call _ _ ih => exact ih x w
  | seq f g ih ig =>
    change act report (f.execute test h ⟨x.val, w⟩ >>= Denotation.after (g.execute test h)) =
      store <$> (f.denote test k x >>= g.denote test k).run w
    rw [act_after, ih, bind_map_left, StateT.run_bind, map_bind]
    exact bind_congr fun z => ig z.1 z.2
  | branch _ f g ih ig =>
    obtain ⟨_, hx⟩ := x
    cases hx with
    | @cons _ a _ xs _ hs =>
      change act report ((if test a then f.execute test h else g.execute test h) ⟨xs, w⟩) =
        store <$> (if test a then f.denote test k ⟨xs, hs⟩ else g.denote test k ⟨xs, hs⟩).run w
      split
      · exact ih ⟨xs, hs⟩ w
      · exact ig ⟨xs, hs⟩ w

theorem execute_agreement {instr} (bad : StateT W (ExceptT E m) (Value A))
    (f : Finite S d ws i o) (agree : Encodes report h k) (compat : Compatible test k instr)
    (x : Stack S i) (w : W) :
    ((execute bad instr (compile f) (encode x)).run w).run =
      observe report <$> f.execute test h ⟨x.val, w⟩ := by
  rw [execute_eq bad f compat, StateT.run_map]
  change ((packet ∘ store) <$> (f.denote test k x).run w).run = _
  rw [comp_map, ← execute_store agree, ExceptT.run_map, act, ExceptT.run_mk, ← comp_map]
  rfl

theorem observe_full_injective :
    Function.Injective (observe (A := A) (W := W) Prod.mk) := by
  intro r s eq
  cases r <;> cases s <;> try contradiction
  · obtain ⟨u, v⟩ := Prod.mk.inj (Except.ok.inj eq)
    exact congrArg Reply.ok (congrArg₂ Store.mk (pack_injective u) v)
  · cases Except.error.inj eq
    rfl

theorem returns_map {X Y : Type} (O : Support m) (g : X → Y) (u : m X) (v : Y) :
    O.returns (g <$> u) v ↔ ∃ x, O.returns u x ∧ g x = v := by
  simp only [← bind_pure_comp, O.bind_iff, O.pure_iff]

theorem safe_agreement {g : Typed.Handler S (StateT W m)} {instr} (bad : StateT W m (Value A))
    (f : Finite S d ws i o) (agree : Typed.Open.Encodes h g) (compat : Compatible test g instr)
    (x : Stack S i) (w : W) :
    Except.ok <$> (execute bad instr (compile f) (encode x)).run w =
      observe Prod.mk <$> f.execute test h ⟨x.val, w⟩ := by
  rw [execute_eq bad f compat, StateT.run_map, f.execute_lower test agree, Typed.Open.lower,
    ← comp_map, bind_pure_comp, ← comp_map]
  rfl

end Silmaril.Calculi.Forth.ToSSA.Effectful.Proofs
