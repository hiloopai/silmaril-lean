module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Semantics
import Silmaril.Wasm.Execution.ForthEngine.Machine.Thms
import all Silmaril.Proofs.Wasm.Execution.ForthEngine.Source.Actions
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Source.Layout

/-! # A lockstep comparison of structured and indexed Forth control -/

namespace Silmaril.Wasm.Execution.ForthEngine.Source.Proofs

variable {p : Program} {r : Resident} {s : State} {t : Machine.State}

private theorem successor (l : Layout p r) {k : Cont} {pc : Cell}
    (h : Located r k (pc.toNat+1)) : Located r k (pc+1).toNat := by
  have he : addr (pc.toNat+1) = pc+1 := by simp [addr, BitVec.ofNat_add]
  rw [← he, addr_nat l h]
  exact h

private theorem fetched (h : Related r s t) {op : Op} {imm : Cell}
    (hf : r.code[t.pc.toNat]? = some (op.tag, imm)) (b : Bounds) (env : Machine.Env) :
    Machine.openStep b env t = Machine.dispatch b env t op imm := by
  exact Machine.openStep_fetch (by simpa only [Machine.State.fetch, h.code] using hf)

private theorem action (l : Layout p r) (h : Related r s t) (b : Bounds) (env : Machine.Env)
    {a : Action} {k : Cont} (hv : s.current.view = .act a k)
    (hf : r.code[t.pc.toNat]? = some a.pair) (hk : Located r k (t.pc.toNat+1)) :
    OpenAgree r s t (openStep p b env s) (Machine.openStep b env t) := by
  have next := successor l hk
  rw [fetched h hf b env]
  simp only [openStep, hv, h.data]
  by_cases ha : a.op = .builtin
  · rw [ite_eq_left ha, ha, Machine.dispatch]
    have eq : Machine.preflight b env {data := t.data} a.imm = Machine.preflight b env t a.imm := rfl
    rw [eq]
    cases Machine.preflight b env t a.imm with
    | error e => exact ⟨rfl, h⟩
    | ok req => exact ⟨rfl, fun _ => ⟨h.code, rfl, next, h.saved⟩⟩
  · rw [ite_eq_right ha, dispatch_data b env t a ha]
    cases dataStep b env a t.data with
    | error e => exact ⟨rfl, h⟩
    | ok xs => exact ⟨rfl, h.code, rfl, next, h.saved⟩

public theorem open_agrees (l : Layout p r) (h : Related r s t) (b : Bounds) (env : Machine.Env) :
    OpenAgree r s t (openStep p b env s) (Machine.openStep b env t) := by
  have f := fetch h.current
  generalize hv : s.current.view = v at f
  cases f with
  | act hf hk => exact action l h b env hv hf hk
  | ret hf =>
    rw [fetched h hf b env]
    simp only [openStep, hv, Machine.dispatch]
    have hs := h.saved
    generalize s.saved = ks at hs ⊢
    generalize t.ret = rs at hs ⊢
    cases hs with
    | nil => exact ⟨rfl, h⟩
    | cons hk hr =>
      simp only [h.code, located_lt hk, ↓reduceIte]
      exact ⟨rfl, rfl, h.data, hk, hr⟩
  | jump hf hk =>
    rw [fetched h hf b env]
    simp only [openStep, hv, Machine.dispatch, h.code, addr_nat l hk, located_lt hk, ↓reduceIte]
    exact ⟨rfl, rfl, h.data, by simpa only [addr_nat l hk] using hk, h.saved⟩
  | choose hf hy hn =>
    rw [fetched h hf b env]
    simp only [openStep, hv, Machine.dispatch, h.data, h.code, addr_nat l hn, located_lt hn, ↓reduceIte]
    cases t.data with
    | nil => exact ⟨rfl, h⟩
    | cons x xs =>
      by_cases take : x ≠ 0
      · simp only [ite_eq_left take]
        exact ⟨rfl, h.code, rfl, successor l hy, h.saved⟩
      · simp only [ite_eq_right take]
        exact ⟨rfl, rfl, rfl, by simpa only [addr_nat l hn] using hn, h.saved⟩
  | call hf valid hk =>
    obtain ⟨name, body, hb, hl⟩ := resolved l valid
    rw [fetched h hf b env]
    simp only [openStep, hv, hb, Machine.dispatch, h.code, addr_nat l hl,
      Nat.not_le.mpr (located_lt hl), ↓reduceIte, h.saved.length_eq]
    by_cases full : b.returns.toNat ≤ t.ret.length
    · simp only [ite_eq_left full]; exact ⟨rfl, h⟩
    simp only [ite_eq_right full]
    by_cases space : env.need (t.ret.length+1) = true
    · simp only [ite_eq_left space]
      exact ⟨rfl, rfl, h.data, by simpa only [addr_nat l hl] using hl, .cons (successor l hk) h.saved⟩
    · simp only [ite_eq_right space]; exact ⟨rfl, h⟩

public theorem step_agrees (l : Layout p r) (h : Related r s t) (b : Bounds) (env : Machine.Env) :
    Agree r (step p b env s) (Machine.step b env t) := by
  have ho := open_agrees l h b env
  unfold step Machine.step
  generalize openStep p b env s = a at ho ⊢
  generalize Machine.openStep b env t = z at ho ⊢
  cases a <;> cases z
  · exact ho
  · exact False.elim ho
  · exact False.elim ho
  · obtain ⟨rfl, hc⟩ := ho
    exact ⟨rfl, hc _⟩

public theorem run_agrees (l : Layout p r) (h : Related r s t) (b : Bounds) (env : Machine.Env)
    (fuel : Nat) : Agree r (run p b env fuel s) (Machine.run b env fuel t) := by
  induction fuel generalizing s t with
  | zero => exact ⟨rfl, h⟩
  | succ n ih =>
    have hd := step_agrees l h b env
    simp only [run, Machine.run]
    generalize step p b env s = a at hd ⊢
    generalize Machine.step b env t = z at hd ⊢
    rcases a with ⟨s', st⟩
    rcases z with ⟨t', st'⟩
    rcases hd with ⟨rfl, h'⟩
    split
    · exact ih h'
    · exact ⟨rfl, h'⟩

public theorem enter_named (l : Layout p r) {name : String} {pc : Cell}
    (hn : r.entry? name = some pc) (hc : t.code = r.code) :
    ∃ body, p.body? name = some body ∧ (Machine.enter t pc).2 = .ok ∧
      Related r (body.enter t.data) (Machine.enter t pc).1 := by
  rcases named l name with ⟨_, h⟩ | ⟨body, j, h, he, hj⟩
  · simp [hn] at h
  have : pc = addr j := Option.some.inj (hn.symm.trans he)
  subst pc
  refine ⟨body, h, ?_⟩
  simp only [Machine.enter, hc, addr_nat l hj, located_lt hj, ↓reduceIte]
  exact ⟨True.intro, rfl, rfl, by simpa only [Block.enter, addr_nat l hj] using hj, .nil⟩

end Silmaril.Wasm.Execution.ForthEngine.Source.Proofs
