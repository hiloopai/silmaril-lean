module

public import Silmaril.Calculi.Forth.ToSSA.Effectful.Defs
public import Silmaril.Calculi.Forth.ToSSA.Thms
public import Silmaril.Calculi.Forth.Typed.Interpretation.Elgot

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

theorem no_exec_blocks {rules : Rules A N P} {rel : PrimSpec A P W} (f : Finite S rules.dict ws i o)
    (st : Store A W) (no : ∀ r, ¬ Exec rules rel (.start ws st.stack st.world) r) :
    Denotation.MayBlock rel (Denotation.tree rules (.start ws st.stack st.world)) := by
  rw [Denotation.mayBlock_iff]
  by_contra live
  have more : ∀ n, ∃ d, Runs rules rel n (.start ws st.stack st.world) (.inr d) := by
    intro n
    induction n with
    | zero => exact ⟨_, .zero⟩
    | succ n ih =>
      obtain ⟨d, hd⟩ := ih
      have step : ∃ r, Step rules rel d r := by
        by_contra stuck
        exact live ⟨n, d, hd, stuck⟩
      obtain ⟨r | d', hr⟩ := step
      · exact (no r ⟨_, hd.append hr.single⟩).elim
      · exact ⟨d', hd.append hr.single⟩
  obtain ⟨d, hd⟩ := more (f.cost + 1)
  exact f.no_suspension st (Nat.le_refl _) d hd

theorem optional_blocks {rules : Rules A N P} (f : Finite S rules.dict ws i o)
    (g : HandlerM Option A P W) (st : Store A W) :
    f.execute rules.test g st = none ↔
      Denotation.MayBlock (Support.optional.spec g) (Denotation.tree rules (.start ws st.stack st.world)) := by
  constructor
  · intro hn
    apply no_exec_blocks f st
    intro r hr
    have hh := (f.execute_iff Support.optional g st r).mpr hr
    rw [hn] at hh
    cases hh
  · intro blocked
    obtain ⟨n, d, hd, hs⟩ := Denotation.mayBlock_iff.mp blocked
    have reach : runM rules g n (.start ws st.stack st.world) = some (.inr d) :=
      (runM_iff Support.optional g (r := .inr d)).mp hd
    have stuck : stepM rules g d = none := by
      cases hh : stepM rules g d with
      | none => rfl
      | some r => exact (hs ⟨r, (stepM_iff Support.optional g).mpr hh⟩).elim
    have endRun := f.runM_eq_execute g st (n := n + (f.cost + 1)) (Nat.le_add_left _ _)
    rw [runM_add, reach] at endRun
    change runM rules g (f.cost + 1) d = _ at endRun
    rw [runM, stuck] at endRun
    cases hu : f.execute rules.test g st with
    | none => rfl
    | some r => rw [hu] at endRun; cases endRun

theorem safe_agreement {g : Typed.Handler S (StateT W m)} {instr} (bad : StateT W m (Value A))
    (f : Finite S d ws i o) (agree : Typed.Open.Encodes h g) (compat : Compatible test g instr)
    (x : Stack S i) (w : W) :
    Except.ok <$> (execute bad instr (compile f) (encode x)).run w =
      observe Prod.mk <$> f.execute test h ⟨x.val, w⟩ := by
  rw [execute_eq bad f compat, StateT.run_map, f.execute_lower test agree, Typed.Open.lower,
    ← comp_map, bind_pure_comp, ← comp_map]
  rfl

end Silmaril.Calculi.Forth.ToSSA.Effectful.Proofs
