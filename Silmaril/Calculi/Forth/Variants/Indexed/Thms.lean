module

public import Silmaril.Calculi.Forth.Variants.Indexed.Defs
public import Silmaril.Calculi.Forth.Effects.Thms
import Silmaril.Proofs.Calculi.Forth.Variants.Indexed.Execution

/-! # Exact-cost correspondence with independent Forth transitions -/

public section

namespace Silmaril.Calculi.Forth.Variants.Indexed

variable {A N P W : Type} (p : Program A P) (test : A → Bool)

@[simp] theorem compile_lookup (n : Nat) :
    (compile p).dict n = (p.dict n).map List.toArray :=
  Proofs.indexLookup p.entries n

theorem compile_dict (n : Nat) :
    ((compile p).dict n).map Array.toList = p.dict n := by
  rw [compile_lookup]; cases p.dict n <;> rfl

@[simp] theorem compile_start (st : Effects.Store A W) :
    ((compile p).start st).view = Effects.Config.start p.main st.stack st.world := rfl

@[simp] theorem Config.view_load (c : Effects.Config A N P W) :
    (Config.load c).view = c := by
  simp [Config.load, Config.view, Effects.Config.store, Cursor.view, Function.comp_def]

universe v
variable {m : Type → Type v} [Monad m] [LawfulMonad m]

/-- Resume on the same image without replaying any effect. Equality includes
the raw cursors, beyond equality of their projected suffixes. -/
theorem runM_add (dict : Table A N P) (h : Effects.HandlerM m A P W) (i j : Nat)
    (c : Config A N P W) :
    runM dict test h (i + j) c = (runM dict test h i c >>= fun
      | .inl o => pure (.inl o)
      | .inr d => runM dict test h j d) :=
  Proofs.runAdd dict h test i j c

section Table

variable (dict : Table A N P) (rules : Effects.Rules A N P)
  (h : Effects.HandlerM m A P W) (hd : ∀ n, (dict n).map Array.toList = rules.dict n)

include hd

theorem stepM_view (c : Config A N P W) :
    view <$> stepM dict rules.test h c = Effects.stepM rules h c.view :=
  Proofs.stepView dict rules h hd c

/-- All cursors are allowed, including suspended calls and counters past the end. -/
theorem runM_view (n : Nat) (c : Config A N P W) :
    view <$> runM dict rules.test h n c = Effects.runM rules h n c.view :=
  Proofs.runView dict rules h hd n c

/-- Every possible indexed result projects to a permitted operational result.
Conversely, each permitted result has an indexed preimage. -/
theorem within_iff (O : Effects.Support m) (n : Nat) (c : Config A N P W)
    (r : Effects.Result A N P W) :
    Effects.Within rules (O.spec h) n c.view r ↔
      ∃ t, O.returns (runM dict rules.test h n c) t ∧ view t = r := by
  rw [Effects.runM_iff O h, ← runM_view dict rules h hd, map_eq_pure_bind, O.bind_iff]
  simp only [O.pure_iff]

end Table

theorem compile_runM (h : Effects.HandlerM m A P W) (n : Nat) (st : Effects.Store A W) :
    view <$> (compile p).runM test h n st =
      Effects.runM ⟨p.dict, test⟩ h n (.start p.main st.stack st.world) :=
  runM_view _ ⟨p.dict, test⟩ h (compile_dict p) n _

theorem compile_run (h : Effects.Handler A P W) (n : Nat) (st : Effects.Store A W) :
    view ((compile p).run test h n st) =
      Effects.run ⟨p.dict, test⟩ h n (.start p.main st.stack st.world) :=
  compile_runM (m := Id) p test h n st

@[simp] theorem view_eq_terminal (r : Result A N P W) (o : Effects.Reply A W) :
    view r = .inl o ↔ r = .inl o := by cases r <;> simp [view]

theorem terminal_iff (h : Effects.Handler A P W) (n : Nat) (st : Effects.Store A W)
    (o : Effects.Reply A W) :
    (compile p).run test h n st = .inl o ↔
      ∃ k, k ≤ n ∧ Effects.Runs ⟨p.dict, test⟩ (Effects.graph h) k
        (.start p.main st.stack st.world) (.inl o) := by
  rw [Effects.run_terminal_iff, ← compile_run, view_eq_terminal]

/-- Independent finite execution, including the entire store on a fault. -/
theorem exec_iff (h : Effects.Handler A P W) (st : Effects.Store A W) (o : Effects.Reply A W) :
    Effects.Exec ⟨p.dict, test⟩ (Effects.graph h) (.start p.main st.stack st.world) o ↔
      ∃ n, (compile p).run test h n st = .inl o := by
  simp only [Effects.Exec, terminal_iff]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, k, Nat.le_refl k, hk⟩, fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩⟩

theorem Image.runPure_eq (im : Image A P) (M : Machine A Nat P) (n : Nat) (s : List A) :
    im.runPure M n s = (view (im.run M.test (Effects.pureHandler M) n ⟨s, ()⟩)).observe := by
  unfold Image.runPure
  cases im.run M.test (Effects.pureHandler M) n ⟨s, ()⟩ <;> rfl

theorem compile_pure (M : Machine A Nat P) (hd : p.dict = M.dict) (n : Nat) (s : List A) :
    (compile p).runPure M n s = M.run n (p.start s) := by
  rw [Image.runPure_eq, compile_run, hd]
  exact (Effects.run_ofMachine M (.start p.main s ()) n).1

theorem integer_run (q : Concrete.Program) (n : Nat) (s : List Int) :
    (compile (.ofConcrete q)).runPure q.machine n s = q.run n s :=
  compile_pure (.ofConcrete q) q.machine rfl n s

theorem signed_run (w : Nat) (q : Concrete.Program) (n : Nat) (s : List Int) :
    (compile (Signed.compile w q)).runPure (Signed.machine (Signed.compile w q)) n
      (s.map (BitVec.ofInt w)) = Signed.run w q n s :=
  compile_pure _ _ rfl n _

end Silmaril.Calculi.Forth.Variants.Indexed
