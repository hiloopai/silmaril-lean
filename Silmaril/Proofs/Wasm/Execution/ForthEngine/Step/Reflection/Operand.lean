module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Operand.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Step.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Thms
import Silmaril.Wasm.Execution.StraightLine.Thms

/-! # Extending successful scalar evaluations by arbitrary stack and code contexts -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Proofs

open Core Numerics
open SingleThreaded.Det (Head famOf)
open Register (Forced)
open Logic.Hoare (ProfileFree)

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {f : Frame}
  {c : Config H} {i : Instr} {vs xs : List Val} {rest : List Admin}

private theorem scalar_cases (hi : Scalar i) :
    (∃ v : Val, Admin.plain i = v.toAdmin) ∨ (famOf (.plain i) ≠ .control ∧ ProfileFree i) := by
  cases hi
  · rename_i t bits
    exact .inl ⟨.num ⟨.int t, bits⟩, rfl⟩
  all_goals exact .inr ⟨by simp [famOf], trivial⟩

private theorem memory_result {l : List Admin} (h : MemoryStep P ⟨s, f, l⟩ c)
    (hl : ∃ i, l.getLast? = some (.plain i) ∧ Scalar i) :
    c.frame = f ∧ ((∃ w, c.code = vals w) ∨ c.code = [.trap]) := by
  obtain ⟨i, hi, hs⟩ := hl
  cases h <;> simp at hi <;> subst i <;> cases hs
  all_goals first
    | exact ⟨rfl, .inr rfl⟩
    | exact ⟨rfl, .inl ⟨[], rfl⟩⟩
    | exact ⟨rfl, .inl ⟨[.num ⟨.int _, _⟩], rfl⟩⟩

private theorem get_result {l : List Admin} (h : VariableStep ⟨s, f, l⟩ c)
    (hl : ∃ i, l.getLast? = some (.plain i) ∧ Scalar i) :
    c.frame = f ∧ ((∃ w, c.code = vals w) ∨ c.code = [.trap]) := by
  obtain ⟨i, hi, hs⟩ := hl
  cases h <;> simp at hi <;> subst i <;> cases hs
  exact ⟨rfl, .inl ⟨[_], rfl⟩⟩

private theorem head_result (h : Head P s f xs (.plain i) c)
    (hi : Scalar i) (fam : famOf (.plain i) ≠ .control) :
    c.frame = f ∧ ((∃ w, c.code = vals w) ∨ c.code = [.trap]) := by
  have hh := h.fam_inv fam
  have hl : ∃ j, (vals xs ++ [Admin.plain i]).getLast? = some (.plain j) ∧ Scalar j :=
    ⟨i, by simp, hi⟩
  cases hi
  case const => exact (fam rfl).elim
  case get => exact get_result hh hl
  case load => exact memory_result hh hl
  case store => exact memory_result hh hl
  all_goals
    obtain ⟨_, hn, rfl⟩ := hh
    rcases StraightLine.numericStep_result hn with ⟨v, he⟩ | he
    · exact ⟨rfl, .inl ⟨[v], he⟩⟩
    · exact ⟨rfl, .inr he⟩

/-- A pending trap can discard code, but it cannot become a value result. -/
private theorem trap_not_values {c d : Config H} (h : Steps P host c d)
    (hc : Logic.Hoare.Exits .trap c.code) (hd : d.code = vals xs) : False := by
  have keep : Logic.Hoare.Exits .trap d.code := by
    clear hd
    induction h with
    | refl => exact hc
    | tail _ st ih => exact (ih.step st).2.2.1
  cases Logic.Hoare.exits_vals_inv (hd ▸ keep)

theorem scalar_steps_forced {e : Expr} {ys : List Val}
    (he : ∀ i ∈ e, Scalar i)
    (h : Steps P host ⟨s, f, vals xs ++ expression e⟩ ⟨t, f, vals ys⟩) :
    Forced P host ⟨s, f, vals (vs ++ xs) ++ expression e ++ rest⟩
      ⟨t, f, vals (vs ++ ys) ++ rest⟩ := by
  induction e generalizing xs s with
  | nil =>
    simp only [expression, List.map_nil, List.append_nil] at h ⊢
    rcases h.cases_head with eq | ⟨_, st, _⟩
    · obtain ⟨rfl, _, hh⟩ := Config.mk.inj eq
      rw [SingleThreaded.Det.vals_inj.mp hh]
      exact .refl
    · exact (Core.Step.not_vals st).elim
  | cons i e ih =>
    have hi := he i (by simp)
    have he' : ∀ j ∈ e, Scalar j := fun j hj => he j (List.mem_cons_of_mem _ hj)
    change Steps P host ⟨s, f, vals xs ++ .plain i :: expression e⟩ _ at h
    change Forced P host ⟨s, f, vals (vs ++ xs) ++ .plain i :: expression e ++ rest⟩ _
    rcases scalar_cases hi with ⟨v, hv⟩ | ⟨fam, pf⟩
    · have h' : Steps P host ⟨s, f, vals (xs ++ [v]) ++ expression e⟩ ⟨t, f, vals ys⟩ := by
        simpa [hv] using h
      simpa [hv] using ih he' h'
    have inert := Logic.Hoare.inert_of_fam (i := i) fam
    rcases h.cases_head with eq | ⟨_, st, more⟩
    · have eq' := congrArg Config.code eq
      simp only at eq'
      have mem : Admin.plain i ∈ vals ys := eq' ▸ List.mem_append_right _ (List.mem_cons_self ..)
      exact (SingleThreaded.Det.mem_vals mem inert.1).elim
    obtain ⟨u, a, ⟨s', f', is⟩, rfl, head, rfl⟩ :=
      SingleThreaded.inert_head_inv inert.1 inert.2.1 inert.2.2 st
    obtain ⟨hf, result⟩ := head_result head hi fam
    simp only at hf result more
    subst f'
    rcases result with ⟨w, rfl⟩ | rfl
    · have pre := Forced.head (host := host) (vs := vs ++ u) (rest := expression e ++ rest)
        fam pf head
      have next := ih (xs := u ++ w) he' (by simpa using more)
      simp only [vals_append, List.append_assoc, List.cons_append] at pre next ⊢
      exact pre.trans next
    · exact (trap_not_values more ⟨u, expression e, by simp⟩ rfl).elim

private theorem scalar_i32 (x : Cell) : Scalar (.intConst .i32 x) := .const

theorem term_scalar (t : Term) : ∀ i ∈ t.emit, Scalar i := by
  induction t <;>
    simp_all [Term.emit, slotAddr, headerAddr, load32, Scalar.binary, Scalar.load, scalar_i32,
      Scalar.get, Scalar.const, or_imp]

theorem compare_scalar (r : Rel) (x y : Term) : ∀ i ∈ compare r x y, Scalar i := by
  simp [compare, Scalar.rel, or_imp, forall_and]
  exact ⟨term_scalar x, term_scalar y⟩

theorem dest_scalar (d : Dest) : ∀ i ∈ d.emit, Scalar i := by
  cases d <;> simp [Dest.emit, headerAddr, slotAddr, scalar_i32, Scalar.binary, Scalar.const, or_imp, forall_and]
  exact term_scalar _

theorem prepare_scalar (ws : List Write) : ∀ i ∈ prepare ws, Scalar i := by
  induction ws <;> simp_all [prepare, or_imp, forall_and]
  exact ⟨dest_scalar _, term_scalar _⟩

theorem write_scalar (ws : List Write) : ∀ i ∈ writeBody ws, Scalar i := by
  simp [writeBody, answer, store32, scalar_i32, Scalar.store, or_imp, forall_and]
  exact prepare_scalar _

end Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Proofs
