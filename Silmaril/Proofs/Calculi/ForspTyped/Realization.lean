module

public import Silmaril.Calculi.Forsp.Thms
public import Silmaril.Calculi.ForspTyped.Partial.Defs
import Silmaril.Proofs.Calculi.ForspTyped.FixedPoint

/-! # Realizing partial denotations by finite core executions -/

namespace Silmaril.Calculi.ForspTyped.Partial.Proofs

open Forsp

variable {S D P W : Type} [DecidableEq S] (rules : Rules S W) (spec : PrimSpec S D P W)

private def resume (rest : Obj S D P) : Outcome S D P W → ListResult S D P W
  | .ok st => .more ⟨.code rest, st, []⟩
  | .error (e, st) => .error e st

/-- An upper bound on the least solution. A successful application delivers
its store to arbitrary remaining code. -/
private def Applied : Calls S D P W := fun v st r =>
  ∀ rest, ∃ n, Runs rules spec n ⟨.force v rest, st, []⟩ (resume rest r)

private def Executed : Calls S D P W := fun body st r =>
  ∃ n, Runs rules spec n ⟨.code body, st, []⟩ (result r)

variable {rules spec} {body tail cmd : Obj S D P} {st : ListStore S D P W}
variable {r : Outcome S D P W}

omit [DecidableEq S] in
private theorem improper (hn : body ≠ .nil)
    (hp : ∀ a b i, body ≠ .pair a b i) : body.isSpine = false := by
  cases body <;> first | rfl | exact (hn rfl).elim | exact (hp _ _ _ rfl).elim

omit [DecidableEq S] in
private theorem literal (hx : ∀ x, cmd ≠ .sym x) (hs : cmd.isSpine = false) :
    cmd.isLiteral = true := by
  cases cmd <;> first | rfl | exact (hx _ rfl).elim | cases hs

private theorem interpret_applied :
    Below (interpret rules (Applied rules spec)) (Executed rules spec) := by
  intro body
  induction body using interpret.induct rules with
  | case1 =>
    intro st r h
    subst r
    exact ⟨1, .done .done⟩
  | case2 i datum rest j ih =>
    simp only [interpret, ↓reduceIte]
    rintro st r ⟨_, rfl, k⟩
    obtain ⟨n, run⟩ := ih _ _ k
    exact ⟨n + 1, .step .quote run⟩
  | case3 =>
    simp only [interpret, ↓reduceIte]
    rintro st _ rfl
    exact ⟨1, .error .missingQuote⟩
  | case4 tail i hp hn =>
    simp only [interpret, ↓reduceIte]
    rintro st _ rfl
    exact ⟨1, .error (.improperQuote (improper hn hp))⟩
  | case5 tail i x hx ih =>
    rw [interpret.eq_def]
    simp only [hx, ↓reduceIte]
    rintro st r ⟨mid, first, k⟩
    unfold resolve at first
    cases hv : lookup x st.env with
    | none =>
      rw [hv] at first
      subst mid
      subst r
      exact ⟨1, .error (.unbound hx hv)⟩
    | some v =>
      rw [hv] at first
      obtain ⟨n, run⟩ := first tail
      cases mid with
      | ok st' =>
        obtain ⟨m, cont⟩ := ih _ _ k
        exact ⟨_, .step (.resolve hx hv) (run.append cont)⟩
      | error e =>
        subst r
        exact ⟨_, .step (.resolve hx hv) run⟩
  | case6 cmd tail i hx ih =>
    simp only [interpret]
    cases hs : cmd.isSpine <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rintro st r ⟨_, rfl, k⟩
      obtain ⟨n, run⟩ := ih _ _ k
      exact ⟨n + 1, .step (.literal (literal hx hs)) run⟩
    · rintro st r ⟨_, rfl, k⟩
      obtain ⟨n, run⟩ := ih _ _ k
      exact ⟨n + 1, .step (.thunk hs) run⟩
  | case7 body hn hp =>
    simp only [interpret]
    rintro st _ rfl
    exact ⟨1, .error (.improper (improper hn hp))⟩

private theorem run_scope {env : Forsp.Env S D P}
    (h : scope env (interpret rules (Applied rules spec) body) st r) (rest : Obj S D P) :
    ∃ n, Runs rules spec n ⟨.code body, { st with env }, [(rest, st.env)]⟩ (resume rest r) := by
  obtain ⟨mid, hb, k⟩ := h
  obtain ⟨n, run⟩ := interpret_applied _ _ _ hb
  cases mid <;> subst r <;> exact ⟨n, run.save [(rest, st.env)]⟩

private theorem applied_pre :
    Below (unfoldCalls rules spec (Applied rules spec)) (Applied rules spec) := by
  intro v st r h rest
  cases v with
  | closure body env label =>
    obtain ⟨n, run⟩ := run_scope h rest
    exact ⟨n + 1, .step .call run⟩
  | prim p =>
    obtain ⟨act, out, reply, k⟩ := h
    cases act with
    | next => subst r; exact ⟨1, (Step.next reply).single⟩
    | fail e => subst r; exact ⟨1, .error (.fail reply)⟩
    | force v =>
      obtain ⟨n, run⟩ := k rest
      exact ⟨n + 1, .step (.force reply) run⟩
    | compute body =>
      obtain ⟨n, run⟩ := run_scope k rest
      exact ⟨n + 1, .step (.compute reply) run⟩
  | nil | sym | data | pair =>
    subst r
    exact ⟨1, (Step.passive rfl).single⟩

public theorem realizes (h : denote rules spec body st r) :
    ∃ n, Runs rules spec n ⟨.code body, st, []⟩ (result r) := by
  have bound : Below (calls rules spec) (Applied rules spec) :=
    fun _ _ _ hv => hv _ applied_pre
  exact interpret_applied _ _ _ (interpret_mono bound _ _ _ h)

end Silmaril.Calculi.ForspTyped.Partial.Proofs
