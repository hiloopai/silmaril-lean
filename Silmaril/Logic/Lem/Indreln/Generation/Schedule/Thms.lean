module

public import Silmaril.Logic.Lem.Indreln.Generation.Schedule.Join
public import Silmaril.Logic.Lem.Indreln.Generation.Search.Thms
public import Silmaril.Logic.Lem.Indreln.Transport.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Generation.Schedule.Ground
import Silmaril.Proofs.Logic.Lem.Indreln.Generation.Schedule.Single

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

theorem layout_valid {r : Rule F σ} {input js} (h : layout B r input = some js) :
    js.Perm (List.finRange _) ∧ ∀ j, remaining r input js j = false → r.locals.types j = .bool :=
  Proofs.layout_valid h

theorem candidates_iff {ρ η : @Env n d T δ Γ}
    (hb : ∀ j, K j = false → Γ j = .bool) : η ∈ candidates K ρ ↔ Agrees K ρ η :=
  Proofs.candidates_iff hb

theorem infer_complete (B : Block F σ) : Complete M (inferPlan (δ := δ) B) :=
  Proofs.infer_complete M B

variable {plan : Planner T δ B}

/-- Even an incomplete producer cannot return a false witness. -/
theorem runWith_sound {fuel : Nat} {q : Inputs T σ δ i} {ws}
    (h : runWith M eqs plan fuel i q = .ok ws) (w : Witness T δ B i) (hw : w ∈ ws) :
    ∃ xs, Valid M w xs ∧ Fits q xs :=
  Proofs.runWith_sound M eqs h w hw

/-- Exactness requires local coverage and a successful run. Descending
requests alone give no guarantee that the inversion was complete. -/
theorem runWith_iff (complete : Complete M plan) {fuel : Nat} {q : Inputs T σ δ i} {ws}
    (h : runWith M eqs plan fuel i q = .ok ws) (w : Witness T δ B i) :
    w ∈ ws ↔ ∃ xs, Valid M w xs ∧ Fits q xs :=
  Proofs.runWith_iff M eqs complete h w

theorem conclusionsWith_iff (complete : Complete M plan) (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    {fuel : Nat} {q : Inputs T σ δ i} {ws} (h : runWith M eqs plan fuel i q = .ok ws) (xs : Args T σ δ i) :
    xs ∈ ws.map (conclusion M) ↔ xs ∈ B.denotes M δ i ∧ Fits q xs :=
  Proofs.conclusionsWith_iff M eqs complete hc h xs

theorem conclusionsWith_map (f : Hom F G) (N : @Model T G) (env : N.reduct f = M)
    (complete : Complete M plan) (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    {fuel : Nat} {q : Inputs T σ δ i} {ws} (h : runWith M eqs plan fuel i q = .ok ws) (xs : Args T σ δ i) :
    xs ∈ ws.map (conclusion M) ↔ xs ∈ (B.map f).denotes N δ i ∧ Fits q xs := by
  rw [Block.denotes_map, env, conclusionsWith_iff M eqs complete hc h]

/-- If at most one clause can match each query and each completion
produces at most one row, successful search has at most one occurrence. -/
theorem runWith_length_le_one (single : SingleBranch plan) {fuel : Nat} {q : Inputs T σ δ i} {ws}
    (h : runWith M eqs plan fuel i q = .ok ws) : ws.length ≤ 1 :=
  Proofs.runWith_short M eqs single h

theorem runWith_derivations {fuel : Nat} {q : Inputs T σ δ i} {ws}
    (h : runWith M eqs plan fuel i q = .ok ws) {d : Nat} (hd : fuel ≤ d) :
    derivationsWith M plan d i q = ws :=
  Proofs.runWith_derivations M eqs h hd

section
variable (k : Slot B) (q : Inputs T σ δ (clause B k).head.rel)
  {P : ∀ j, Inputs T σ δ j → Prop}

theorem Recipe.requests_nil (p : Recipe T δ (clause B k)) (h : p.order = []) :
    (p.start M eqs k q).requests M P :=
  Proofs.requests_nil M eqs k q p h

theorem Recipe.requests_one (p : Recipe T δ (clause B k)) (j : Child (clause B k)) (h : p.order = [j])
    (ok : ∀ ρ, p.seed = some ρ → P _ (query M (child (clause B k) j) p.mask ρ)) :
    (p.start M eqs k q).requests M P :=
  Proofs.requests_one M eqs k q p j h ok
end

theorem terminatesWith (R : RankingWith M eqs plan)
    (fuel : Nat) (q : Inputs T σ δ i) (hq : R.domain i q) (hf : R.rank i q < fuel) :
    ∃ ws, runWith M eqs plan fuel i q = .ok ws :=
  Proofs.terminatesWith M eqs R fuel q hq hf

/-- Use the certified measure as fuel. The result carries the successful
run, so it can feed another rule without turning exhaustion into failure. -/
@[expose] def RankingWith.solve (R : RankingWith M eqs plan)
    (q : Inputs T σ δ i) (hq : R.domain i q) :
    {ws // runWith M eqs plan (R.rank i q + 1) i q = .ok ws} :=
  match h : runWith M eqs plan (R.rank i q + 1) i q with
  | .ok ws => ⟨ws, rfl⟩
  | .error _ => False.elim (by
      obtain ⟨ws, ok⟩ := terminatesWith M eqs R _ q hq (Nat.lt_succ_self _)
      rw [h] at ok
      cases ok)

theorem run_iff {fuel : Nat} {q : Inputs T σ δ i} {ws} (h : run M eqs B fuel i q = .ok ws)
    (w : Witness T δ B i) : w ∈ ws ↔ ∃ xs, Valid M w xs ∧ Fits q xs :=
  runWith_iff M eqs (infer_complete M B) h w

theorem conclusions_iff (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    {fuel : Nat} {q : Inputs T σ δ i} {ws} (h : run M eqs B fuel i q = .ok ws) (xs : Args T σ δ i) :
    xs ∈ ws.map (conclusion M) ↔ xs ∈ B.denotes M δ i ∧ Fits q xs :=
  conclusionsWith_iff M eqs (infer_complete M B) hc h xs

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
  runWith_derivations M eqs h hd

theorem bounded_total (t : Nat) (q : Inputs T σ δ i)
    (h : bounded B t i (present q) = true) {fuel : Nat} (hf : t ≤ fuel) :
    ∃ ws, run M eqs B fuel i q = .ok ws :=
  Proofs.bounded_total M eqs t q h hf

theorem terminates (R : Ranking M eqs B) (fuel : Nat) (q : Inputs T σ δ i)
    (hq : R.domain i q) (hf : R.rank i q < fuel) : ∃ ws, run M eqs B fuel i q = .ok ws :=
  terminatesWith M eqs R fuel q hq hf

/-- Reuse an existing descent proof with exactly the same domain and rank. -/
@[expose] def ofRanking (R : Generation.Ranking (δ := δ) M B) : Ranking M eqs B :=
  ⟨R.domain, R.rank, by exact Proofs.decreases M eqs R⟩

end Silmaril.Logic.Lem.Indreln.Generation.Schedule
