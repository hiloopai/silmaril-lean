module

public import Silmaril.Calculi.Forth.ForspBridge.Institution.Kleisli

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

end Silmaril.Calculi.Forth.ForspBridge.Proofs
