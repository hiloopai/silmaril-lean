module

public import Silmaril.Calculi.Forth.ForspBridge.Institution.Kleisli
public import Silmaril.Calculi.Forth.ForspBridge.Views.Thms

public section
namespace Silmaril.Calculi.Forth.ForspBridge.Proofs
open CategoryTheory Elgot

variable {X : Vocabulary} (M : Model X) {x y : X.alphabet.Name}

private theorem missing (hx : M.guest.target.rules.dict (M.guest.names.name x) = none)
    (s : M.guest.target.Store) (o : M.guest.target.Reply) :
    (s, o) ∈ M.guest.behavior Institution.finite [.call x] ↔ o = .error .unknown s := by
  change Effects.Exec M.guest.target.rules M.guest.target.spec
    (.start [.call (M.guest.names.name x)] s.stack s.world) o ↔ _
  rw [← Denotation.mem_code, Denotation.code_call, hx]
  exact Nondet.mem_pure_iff

theorem missingEquation (hx : M.guest.target.rules.dict (M.guest.names.name x) = none)
    (hy : M.guest.target.rules.dict (M.guest.names.name y) = none) :
    M.host.Sat (sentence (.eq [.call x] [.call y])) := by
  apply (M.satisfaction _).mpr
  exact Set.ext fun ⟨s, o⟩ => (missing M hx s o).trans (missing M hy s o).symm

theorem missingNotSkip (hx : M.guest.target.rules.dict (M.guest.names.name x) = none)
    (s : M.guest.target.Store) :
    ¬ M.host.Sat (sentence (.le [.call x] [])) := by
  intro h
  have hle := (M.satisfaction _).mp h
  have ho := hle ((missing M hx s _).mpr rfl)
  change Effects.Exec M.guest.target.rules M.guest.target.spec
    (.start [] s.stack s.world) (.error .unknown s) at ho
  rw [← Denotation.mem_code, Denotation.code_nil, Nondet.mem_pure_iff] at ho
  cases ho

theorem losesStack (a : X.alphabet.Atom)
    (hx : M.guest.target.rules.dict (M.guest.names.name x) = none)
    (w : M.guest.target.World) :
    let φ : Institution.Sentence X.alphabet := .eq [.call x] [.lit a, .call x]
    M.stackHost.Sat (sentence φ) ∧ ¬ M.host.Sat (sentence φ) := by
  let push (s : M.guest.target.Store) := { s with stack := M.guest.names.atom a :: s.stack }
  have pushed (s : M.guest.target.Store) (r : M.guest.target.Reply) :
      (s, r) ∈ M.guest.behavior Institution.finite [.lit a, .call x] ↔ r = .error .unknown (push s) := by
    change Effects.Exec M.guest.target.rules M.guest.target.spec
      (.start [.lit (M.guest.names.atom a), .call (M.guest.names.name x)] s.stack s.world) r ↔ _
    rw [← Denotation.mem_code, Denotation.code_lit, Denotation.code_call, hx]
    exact Nondet.mem_pure_iff
  constructor
  · apply (M.stack_sat_iff _).mpr
    apply Set.ext
    intro o
    constructor
    · rintro ⟨⟨s, r⟩, h, hv⟩
      obtain rfl := (missing M hx s r).mp h
      exact ⟨(s, _), (pushed s _).mpr rfl, hv⟩
    · rintro ⟨⟨s, r⟩, h, hv⟩
      obtain rfl := (pushed s r).mp h
      exact ⟨(s, _), (missing M hx s _).mpr rfl, hv⟩
  · intro h
    have he := (M.satisfaction _).mp h
    let s : M.guest.target.Store := ⟨[], w⟩
    have impossible := (pushed s _).mp (he.subset ((missing M hx s _).mpr rfl))
    simp [s, push] at impossible

end Silmaril.Calculi.Forth.ForspBridge.Proofs
