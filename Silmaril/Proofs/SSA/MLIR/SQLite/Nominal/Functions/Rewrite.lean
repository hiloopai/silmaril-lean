module

public import Silmaril.SSA.MLIR.SQLite.Nominal.Functions.Defs

public section
namespace Silmaril.MLIR.SQLite.Nominal.Functions.Proofs

open Silmaril.SSA.SimpleProfiles.Nominal (Schema Kind)
open Silmaril.SSA.SQLite.CallsABI.Nominal (View)
open Arith (Width Env)

variable {s : Schema} {k : Kind} {L : List Width → Type} {v : View} {predicates : Bool}

theorem specialize_ok (f : Function s k predicates v L) (x : Env (inputs s)) :
    BlockOK predicates v f.params (atoms v s.spec.self.sig.params) f.entryOut
      (specialize f.code x).entry ∧
    (∀ {args} (l : L args), (specialize f.code x).block l = f.code.block l) := by
  rcases f with ⟨_, ⟨⟨body, term⟩, next⟩, params, out, _, entry, _⟩
  unfold specialize
  cases h : body.eval x with
  | ask op args rest => simp only [h]; exact ⟨entry, fun _ => trivial⟩
  | done env =>
    cases term with
    | ret xs | br e => simp only [h]; exact ⟨entry, fun _ => trivial⟩
    | condBr test yes no =>
      simp only [h]
      refine ⟨⟨entry.1, entry.2.1, entry.2.2.1, ?_⟩, fun _ => trivial⟩
      have edges := entry.2.2.2
      simp only [termOK, decide_eq_true_eq] at edges ⊢
      split
      · exact edges.2.1
      · exact edges.2.2

end Silmaril.MLIR.SQLite.Nominal.Functions.Proofs
