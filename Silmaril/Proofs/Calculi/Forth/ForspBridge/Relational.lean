module

public import Silmaril.Calculi.Forth.ForspBridge.Thms
public import Silmaril.Calculi.Forth.ForspBridge.Relational.Defs
public import Silmaril.Calculi.Forth.Denotation.Relational.Thms
public import Silmaril.Calculi.Forth.Embedding.Thms
public import Silmaril.Calculi.ForspElgot.Relational.Thms

/-! # Relate two independent small-step semantics by powerset observation -/

public section
namespace Silmaril.Calculi.Forth.ForspBridge.Proofs
open Elgot
open scoped Elgot.Nondet
open ForspTyped.Partial (result)

variable {A N P W : Type} (T : Embedding.Target A N P) (spec : Effects.PrimSpec A P W)

theorem allowed (p : P) (s : Effects.Store A W) (a : (Host A N P W).Reply) :
    liftSpec T spec (.user p) (store T s) a ↔ ∃ r, spec p s r ∧ inject T.env r = a := by
  simp only [liftSpec, forward, store, Embedding.unpack_cells, map_eq_pure_bind,
    Nondet.mem_bind_iff, Nondet.mem_pure_iff, eq_comm (a := a)]
  rfl

variable [DecidableEq N] (c : Effects.Config A N P W)

private theorem host (o : Exit A N P W) :
    o ∈ₘ ForspElgot.denoteConfig rules (forward T (Denotation.relational spec)) (config T c) ↔
      ∃ n, Forsp.Runs rules (liftSpec T spec) n (config T c) (result o) :=
  ForspElgot.mem_denoteConfig rules (liftSpec T spec) (config T c) o

theorem execIff (r : Effects.Reply A W) :
    Effects.Exec (source T) spec c r ↔
      ∃ o, (∃ n, Forsp.Runs rules (liftSpec T spec) n (config T c) (result o)) ∧ Represents T r o := by
  let k (o : Exit A N P W) : SetM (Effects.Reply A W) := {r | Represents T r o}
  have agree : ∀ r o, Represents T r o → k o = pure r := by
    intro r o hr
    apply Nondet.ext
    intro a
    rw [Nondet.mem_pure_iff]
    exact ⟨fun ha => Represents.unique ha hr, fun e => e ▸ hr⟩
  have eq := denote_bind T (Denotation.relational spec) c k pure agree
  rw [bind_pure] at eq
  rw [← Denotation.mem_denote, ← eq, Nondet.mem_bind_iff]
  exact exists_congr fun o => and_congr (host T spec c o) Iff.rfl

/-- The empty postcondition detects any raw terminal result outside the
representation. Such a result would contradict the Elgot correspondence. -/
theorem validExit {o : Exit A N P W} {n : Nat}
    (hr : Forsp.Runs rules (liftSpec T spec) n (config T c) (result o)) :
    ∃ r, Represents T r o := by
  by_contra! hn
  let k (x : Exit A N P W) : SetM Unit := {_u | x = o}
  let l (_ : Effects.Reply A W) : SetM Unit := {_u | False}
  have agree : ∀ r x, Represents T r x → k x = l r := by
    intro r x hx
    apply Nondet.ext
    intro u
    exact ⟨fun e => hn r (e ▸ hx), False.elim⟩
  have hv : () ∈ₘ (ForspElgot.denoteConfig rules (forward T (Denotation.relational spec))
      (config T c) >>= k) := Nondet.mem_bind_iff.mpr ⟨o, (host T spec c o).mpr ⟨n, hr⟩, rfl⟩
  rw [denote_bind T _ c k l agree, Nondet.mem_bind_iff] at hv
  exact hv.choose_spec.2

end Silmaril.Calculi.Forth.ForspBridge.Proofs
