module

public import Silmaril.Logic.Lem.Indreln.Generation.Schedule.Join
public import Silmaril.Logic.Lem.Indreln.Generation.Search.Thms
public import Silmaril.Logic.Lem.Indreln.Transport.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Generation.Schedule.Ground

/-! # Exact relational search, scope, order and termination -/

public section

namespace Silmaril.Logic.Lem.Indreln.Generation.Schedule

open Core

variable {F G : Fragment} {n m d : Nat} {σ : Signature n m} {Γ : Ctx n d}
  {T : TypeModel} {δ : TyEnv n} {B : Block F σ} {i : Fin m}
  {K : Mask d} (M : Model F) (eqs : EqualArgs T σ δ)

/-- Values in unbound slots, including under a lambda, cannot affect a ready input. -/
theorem eval_known {a : Ty n} (e : Term F Γ a) {ρ η : @Env n d T δ Γ}
    (hk : known K e = true) (h : Agrees K ρ η) : e.eval M δ ρ = e.eval M δ η :=
  Proofs.eval_known M e hk h

theorem query_fits (a : Atom F σ Γ) {ρ η : @Env n d T δ Γ} (h : Agrees K ρ η) :
    Fits (query M a K ρ) (a.fact M δ η).2 :=
  Proofs.query_fits M a h

theorem learn_agrees (a : Atom F σ Γ) (q : Inputs T σ δ a.rel) {ρ η : Env δ Γ}
    (h : Agrees K ρ η) (hq : Fits q (a.fact M δ η).2) :
    Agrees (gain a (present q) K) (learn a q K ρ) η :=
  Proofs.learn_agrees M a q h hq

theorem order_valid {r : Rule F σ} {input js}
    (h : order B r input = some js) : CoversOrder r input js :=
  Proofs.order_valid h

theorem run_iff {fuel : Nat} {q : Inputs T σ δ i} {ws} (h : run M eqs B fuel i q = .ok ws)
    (w : Witness T δ B i) : w ∈ ws ↔ ∃ xs, Valid M w xs ∧ Fits q xs :=
  Proofs.run_iff M eqs h w

theorem conclusions_iff (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    {fuel : Nat} {q : Inputs T σ δ i} {ws} (h : run M eqs B fuel i q = .ok ws) (xs : Args T σ δ i) :
    xs ∈ ws.map (conclusion M) ↔ xs ∈ B.denotes M δ i ∧ Fits q xs :=
  Proofs.conclusions_iff M eqs hc h xs

/-- A scheme-preserving change of earlier symbols preserves all answers
as facts when its interpretation reduces to the original environment. -/
theorem conclusions_map (f : Hom F G) (N : @Model T G) (env : N.reduct f = M)
    (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    {fuel : Nat} {q : Inputs T σ δ i} {ws} (h : run M eqs B fuel i q = .ok ws) (xs : Args T σ δ i) :
    xs ∈ ws.map (conclusion M) ↔ xs ∈ (B.map f).denotes N δ i ∧ Fits q xs := by
  rw [Block.denotes_map, env, conclusions_iff M eqs hc h]

theorem run_derivations {fuel : Nat} {q : Inputs T σ δ i} {ws}
    (h : run M eqs B fuel i q = .ok ws) {d : Nat} (hd : fuel ≤ d) :
    derivations M B d i q = ws :=
  Proofs.run_derivations M eqs h hd

theorem bounded_total (t : Nat) (q : Inputs T σ δ i)
    (h : bounded B t i (present q) = true) {fuel : Nat} (hf : t ≤ fuel) :
    ∃ ws, run M eqs B fuel i q = .ok ws :=
  Proofs.bounded_total M eqs t q h hf

theorem terminates (R : Ranking M eqs B) (fuel : Nat) (q : Inputs T σ δ i)
    (hq : R.domain i q) (hf : R.rank i q < fuel) : ∃ ws, run M eqs B fuel i q = .ok ws :=
  Proofs.terminates M eqs R fuel q hq hf

/-- Reuse an existing descent proof with exactly the same domain and rank. -/
@[expose] def ofRanking (R : Generation.Ranking (δ := δ) M B) : Ranking M eqs B :=
  ⟨R.domain, R.rank, by exact Proofs.decreases M eqs R⟩

end Silmaril.Logic.Lem.Indreln.Generation.Schedule
