module

public import Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Completeness.Quantifiers

/-! Every description-free formula has a provably equivalent UFOL representative. -/

@[expose] public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Completeness

open Silmaril.Logic.Isabelle.Logics.LK0
open Silmaril.Logic.Institution.Examples
open Derivations

variable {k : ℕ}

open Silmaril.Consequence.FirstOrder

private def Normal : {t : Kind} → Expr t k → Prop
  | .term, x => ∃ a : UFOL.Term signature k, x = Native.term a
  | .form, p => ∃ a : UFOL.Formula signature k, Both p (Native.formula a)

private theorem normal {t} (x : Expr t k) (ho : Native.ordinary x) : Normal x := by
  induction x with
  | var i => exact ⟨.var i, rfl⟩
  | app s xs ih =>
    choose args he using fun i => ih i (ho i)
    exact ⟨.app s args, congrArg (Expr.app s) (funext he)⟩
  | the => exact ho.elim
  | eq _ _ ia ib =>
    obtain ⟨a, rfl⟩ := ia ho.1
    obtain ⟨b, rfl⟩ := ib ho.2
    exact ⟨.eq a b, ident _, ident _⟩
  | rel s xs ih =>
    choose args he using fun i => ih i (ho i)
    rw [funext he]
    exact ⟨.rel s args, ident _, ident _⟩
  | bot => exact ⟨.not .tt, bot_basis⟩
  | neg _ ih =>
    obtain ⟨a, ha⟩ := ih ho
    exact ⟨.not a, neg_congr ha⟩
  | conj _ _ ia ib =>
    obtain ⟨a, ha⟩ := ia ho.1
    obtain ⟨b, hb⟩ := ib ho.2
    exact ⟨.and a b, conj_congr ha hb⟩
  | disj p q ia ib =>
    obtain ⟨a, ha⟩ := ia ho.1
    obtain ⟨b, hb⟩ := ib ho.2
    exact ⟨.not (.and (.not a) (.not b)), trans (disj_basis p q)
      (neg_congr (conj_congr (neg_congr ha) (neg_congr hb)))⟩
  | imp p q ia ib =>
    obtain ⟨a, ha⟩ := ia ho.1
    obtain ⟨b, hb⟩ := ib ho.2
    exact ⟨.not (.and a (.not b)), trans (imp_basis p q) (neg_congr (conj_congr ha (neg_congr hb)))⟩
  | all _ ih =>
    obtain ⟨a, ha⟩ := ih ho
    exact ⟨.all a, all_congr ha⟩
  | ex p ih =>
    obtain ⟨a, ha⟩ := ih ho
    exact ⟨.not (.all (.not a)), trans (ex_basis p) (neg_congr (all_congr (neg_congr ha)))⟩

theorem sound {h e : List (Formula k)} (d : D h e) (M : Model) (ρ : Fin k → M.carrier) :
    Holds (Expr.eval M ρ) (h, e) :=
  Silmaril.Consequence.DerivationSystem.derives_soundFor FirstOrder.locallySound _ _ d M
    (fun _ hp => nomatch hp) ρ (fun _ hp => nomatch hp)

theorem complete_formula (p : Formula k) (ho : Native.ordinary p)
    (h : ∀ M ρ, p.eval M ρ) : D [] [p] := by
  obtain ⟨a, hpa, hap⟩ := normal p ho
  have ha : (ND.system signature).derives [] ⟨k, [], a⟩ := by
    apply ND.complete
    intro M ρ _
    apply (Native.holds_formula M ρ a).mp
    obtain ⟨q, hq, hv⟩ := sound hpa M ρ (List.forall_mem_singleton.mpr (h M ρ))
    rwa [List.mem_singleton.mp hq] at hv
  exact cut (of_nd ha) hap

end Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Completeness
