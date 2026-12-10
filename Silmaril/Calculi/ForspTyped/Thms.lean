module

public import Silmaril.Calculi.ForspTyped.Defs
public import Silmaril.Calculi.ForspTyped.Partial.Thms
import Silmaril.Proofs.Calculi.ForspTyped.Representation
import Silmaril.Proofs.Calculi.ForspTyped.Primitives
import Silmaril.Proofs.Calculi.ForspTyped.Fundamental
import Silmaril.Proofs.Calculi.ForspTyped.Safety

/-! # Adequacy and safety of simply typed Forsp -/

public section
namespace Silmaril.Calculi.ForspTyped

open Forsp.Reference
open Forsp (Runs graph)

variable {Γ Δ Θ : Ctx} {s t u : Shape} {body rest : Value} {st : State}
variable {x : Env Γ × s.Meaning}

theorem Relabel.refl (v : Value) : Relabel v v := Proofs.relabel_refl v

theorem Relabel.label {v : Value} (h : Relabel body v) (n : Nat) :
    Relabel body (Forsp.Reference.label v n).1 := Proofs.label_rel h n

theorem Code.wellTyped (p : Code Γ s Δ t) : WellTyped Γ s p.erase Δ t :=
  ⟨p, .refl _⟩

theorem Code.denote_seq (p : Code Γ s Δ t) (q : Code Δ t Θ u) :
    (p.seq q).denote = q.denote ∘ p.denote := rfl

/-- Primitive lookup and execution together implement the abstract signature. -/
theorem Op.correct {ρ : Env Γ} {xs : s.Meaning}
    (op : Op s t) (he : EnvRel Γ ρ st.env) (hs : s.Rel xs st.stack) :
    op.name ≠ rules.quote ∧ ∃ p out, Forsp.lookup op.name st.env = some (.prim p) ∧
      handler p st = (.next, out) ∧ Silent st.world out.world ∧
      Related Γ t (ρ, op.denote xs) out := Proofs.op_contract op he hs

/-- A typed prefix delivers its denotation to the suffix under arbitrary
saved frames. Neither suffix nor frames need a typing derivation. -/
theorem prefix_run (p : Code Γ s Δ t) (hb : Relabel (p.emit rest) body)
    (h : Related Γ s x st) (frames : List (Value × List (String × Value))) :
    ∃ k out n, Relabel rest k ∧ Silent st.world out.world ∧
      Related Δ t (p.denote x) out ∧
      Runs rules (graph handler) n ⟨.code body, st, frames⟩ (.more ⟨.code k, out, frames⟩) :=
  Proofs.prefix_run p hb h frames

/-- The two independent denotations agree via the logical relation. -/
theorem fundamental (p : Code Γ s Δ t) (hb : Relabel p.erase body)
    (h : Related Γ s x st) :
    ∃ out, Partial.denote rules (graph handler) body st (.ok out) ∧
      Silent st.world out.world ∧ Related Δ t (p.denote x) out :=
  Proofs.fundamental p hb h

/-- Existence and uniqueness of the finite observation, with both final
bindings and stack related to the total denotation, at arbitrary types. -/
theorem adequacy (p : Code Γ s Δ t) (hb : Relabel p.erase body)
    (h : Related Γ s x st) :
    ∃ out, Silent st.world out.world ∧ Related Δ t (p.denote x) out ∧
      ∀ r, (∃ n, Forsp.run rules handler n ⟨.code body, st, []⟩ = Partial.result r) ↔
        r = .ok out := Proofs.adequacy p hb h

/-- Termination with the declared output shape. At every budget the evaluator
either has this result or can resume to it. In particular no prefix faults. -/
theorem type_safety (typed : WellTyped Γ s body Δ t) (hs : HasShape Γ s st) :
    ∃ out N, HasShape Δ t out ∧ Silent st.world out.world ∧
      Forsp.run rules handler N ⟨.code body, st, []⟩ = .done out ∧
      ∀ n, Forsp.run rules handler n ⟨.code body, st, []⟩ = .done out ∨
        ∃ c, Forsp.run rules handler n ⟨.code body, st, []⟩ = .more c ∧
          Forsp.run rules handler N c = .done out :=
  Proofs.type_safety typed hs

theorem ground_unique (h : s.Ground) {a b : s.Meaning} {stack : List Value}
    (ha : s.Rel a stack) (hb : s.Rel b stack) : a = b := Proofs.ground_unique h ha hb

/-- Ground observations determine the exact semantic value, even when the
intermediate values and the final environment contain functions. -/
theorem ground_iff (p : Code Γ s Δ t) (hb : Relabel p.erase body)
    (h : Related Γ s x st) (hg : t.Ground) (y : t.Meaning) :
    (p.denote x).2 = y ↔ ∃ n out, Forsp.run rules handler n ⟨.code body, st, []⟩ = .done out ∧
      t.Rel y out.stack := Proofs.ground_iff p hb h hg y

/-- Closed programs use the reference loader's labelled code, initial
primitive environment, empty stack and arbitrary input. -/
theorem reference_adequacy (p : Code [] .nil Δ t) (input : List Value) :
    ∃ out, Silent (start p.erase input).store.world out.world ∧
      Related Δ t (p.denote ((), ())) out ∧
      ∀ r, (∃ n, run n p.erase input = Partial.result r) ↔ r = .ok out :=
  adequacy p ((Relabel.refl p.erase).label 1) ⟨rfl, rfl⟩

theorem reference_ground_iff (p : Code [] .nil Δ t) (input : List Value)
    (hg : t.Ground) (y : t.Meaning) :
    (p.denote ((), ())).2 = y ↔ ∃ n out, run n p.erase input = .done out ∧ t.Rel y out.stack :=
  ground_iff (Γ := []) (s := .nil) (x := ((), ())) (st := (start p.erase input).store)
    p ((Relabel.refl p.erase).label 1) ⟨rfl, rfl⟩ hg y

/-- Equal denotations, including higher-order ones, give the same ground
observations after every compatible typed continuation. -/
theorem continuation_agreement (p q : Code [] .nil Δ t)
    (eq : p.denote ((), ()) = q.denote ((), ())) (k : Code Δ t Θ u)
    (hg : u.Ground) (input : List Value) (y : u.Meaning) :
    (∃ n out, run n (p.seq k).erase input = .done out ∧ u.Rel y out.stack) ↔
      (∃ n out, run n (q.seq k).erase input = .done out ∧ u.Rel y out.stack) := by
  rw [← reference_ground_iff _ _ hg, ← reference_ground_iff _ _ hg]
  simp only [Code.denote_seq, Function.comp_apply, eq]

end Silmaril.Calculi.ForspTyped
