module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Defs
import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Thms

namespace Silmaril.Proofs.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems

open Silmaril.Logic.Temporal.TLA.ProofFrontEnd
open Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems
open Silmaril.Logic.Temporal.TLA.DataElab
open Silmaril.Logic.Temporal.TLA Resolution

universe u

private theorem sameQuantifier_eq {left right : Surface.Quantifier}
    (same : sameQuantifier left right = true) : left = right := by
  cases left <;> cases right <;> simp_all [sameQuantifier]

/-- A renamed term evaluates like the library term at the renamed valuation. -/
public theorem eval_of_renames {V : Type u} {rename : BindingId → Option BindingId}
    (ops : Operations V .core) (B : Booleans V) (external : ExternalInterpretation V noPrimitives)
    (valuation : Valuation V) :
    ∀ (library host : Term noPrimitives), renames rename library host = true →
      ∀ witnesses target, host.eval ops B external valuation witnesses target =
        library.eval ops B external (renamedValuation rename valuation) witnesses target
  | .rigid x, .rigid y, h, _, _ => by
    simp only [renames, decide_eq_true_eq] at h
    simp [Term.eval, renamedValuation, h]
  | .witness _, .witness _, h, _, _ => by
    simp only [renames, beq_iff_eq] at h
    subst h; rfl
  | .numeral _, .numeral _, h, _, _ => by
    simp only [renames, beq_iff_eq] at h
    subst h; rfl
  | .boolean _, .boolean _, h, _, _ => by
    simp only [renames, beq_iff_eq] at h
    subst h; rfl
  | .booleanSet, .booleanSet, _, _, _ => rfl
  | .eq _ l r, .eq _ l' r', h, w, t => by
    simp only [renames, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hl⟩, hr⟩ := h
    simp only [Term.eval]
    rw [eval_of_renames ops B external valuation l l' hl,
      eval_of_renames ops B external valuation r r' hr]
  | .mem _ l r, .mem _ l' r', h, w, t => by
    simp only [renames, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hl⟩, hr⟩ := h
    simp only [Term.eval]
    rw [eval_of_renames ops B external valuation l l' hl,
      eval_of_renames ops B external valuation r r' hr]
  | .not a, .not b, h, w, t => by
    simp only [renames] at h
    simp only [Term.eval]
    rw [eval_of_renames ops B external valuation a b h]
  | .logic _ l r, .logic _ l' r', h, w, t => by
    simp only [renames, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hl⟩, hr⟩ := h
    simp only [Term.eval]
    rw [eval_of_renames ops B external valuation l l' hl,
      eval_of_renames ops B external valuation r r' hr]
  | .ite c y n, .ite c' y' n', h, w, t => by
    simp only [renames, Bool.and_eq_true] at h
    obtain ⟨⟨hc, hy⟩, hn⟩ := h
    simp only [Term.eval]
    rw [eval_of_renames ops B external valuation c c' hc,
      eval_of_renames ops B external valuation y y' hy,
      eval_of_renames ops B external valuation n n' hn]
  | .quant kind _ none body, .quant _ _ none body', h, w, t => by
    simp only [renames, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hk, rfl⟩, hb⟩ := h
    cases sameQuantifier_eq hk
    have body_eq := fun witnesses => eval_of_renames ops B external valuation body body' hb
      witnesses t
    unfold Term.eval
    cases kind <;> simp only [body_eq]

private theorem holds_of_renames {V : Type u} {rename : BindingId → Option BindingId}
    {library host : Proposition} (renamed : renames rename library.term host.term = true)
    (model : Interpretation V) (valuation : Valuation V) :
    host.holds model valuation ↔ library.holds model (renamedValuation rename valuation) := by
  unfold Proposition.holds CheckedExpr.eval
  rw [eval_of_renames _ _ _ _ _ _ renamed]
  exact Iff.rfl

/-- A renamed claim is valid whenever the library claim is. -/
public theorem Claim.valid_of_renames {V : Type u} {model : Interpretation V} {rename : BindingId → Option BindingId}
    {library host : Claim} (valid : library.Valid model) (renamed : library.renames rename host = true) :
    host.Valid model := by
  intro valuation premises
  simp only [InstanceTheorems.Claim.renames, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at renamed
  obtain ⟨⟨length, pairs⟩, goal⟩ := renamed
  refine (holds_of_renames goal model valuation).mpr (valid _ fun premise member => ?_)
  obtain ⟨index, bound, rfl⟩ := List.getElem_of_mem member
  have hostBound : index < host.premises.length := length ▸ bound
  have pair := pairs (library.premises[index], host.premises[index])
    (List.mem_iff_getElem.mpr ⟨index, by simpa using Nat.lt_min.mpr ⟨bound, hostBound⟩, by simp⟩)
  exact (holds_of_renames pair model valuation).mp
    (premises _ (List.getElem_mem hostBound))

/-- A certified library theorem without local hypotheses establishes its claim. -/
public theorem libraryClaim_valid {V : Type u} {obligation : Obligation}
    (certificate : ExactCertificate obligation) (noHypotheses : obligation.hypotheses = [])
    (model : Interpretation V) : (libraryClaim obligation).Valid model := by
  intro valuation premises
  refine certificate.sound model valuation (fun fact member => ?_) (by simp [noHypotheses])
  exact premises _ (List.mem_map_of_mem member)

/-- Adding premises keeps a claim valid. -/
public theorem Claim.Valid.weaken {V : Type u} {model : Interpretation V} {claim : Claim}
    (valid : claim.Valid model) {premises : List Proposition}
    (subset : claim.premises ⊆ premises) : (Claim.mk premises claim.goal).Valid model :=
  fun valuation holds => valid valuation fun premise member => holds premise (subset member)

end Silmaril.Proofs.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems
