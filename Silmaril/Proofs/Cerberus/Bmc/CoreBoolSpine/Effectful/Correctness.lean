module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.Defs
public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Thms
public import Silmaril.Cerberus.Bmc.CorePreexec.Thms
public import Silmaril.Cerberus.Bmc.Preexec.Thms
public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Thms
public import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

public section
namespace Silmaril.Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful

open Silmaril.Cerberus Core Core.Dynamics Bmc.Preexec Bmc.CoreAdapter Bmc.CoreBoolSpine
open Bmc.CoreBoolSpine.Effectful

variable {M : MemoryModel} {a : Type} {allowed : List Sym} {n : Nat}
  {leaf : Path → Core.Action M a BaseType Sym → Option Leaf} {e : Expr M a BaseType Sym}
  {deps : DependencyCandidates} {plan : Plan M a} {p : Preexecution (Fin plan.keys.length → Bool)}

theorem prepare_sound (h : prepare allowed n leaf e = some plan) :
    view n [] e = some plan.shape ∧ admit allowed n plan.shape.guard = some ⟨plan.keys, plan.guard⟩ ∧
      ∀ side, arm leaf (plan.shape.armPath side) (plan.shape.arm side) = some (plan.actions side) := by
  cases hv : view n [] e with
  | none => simp [prepare, hv] at h
  | some shape =>
    cases hg : admit allowed n shape.guard with
    | none => simp [prepare, hv, hg] at h
    | some pair =>
      obtain ⟨xs, g⟩ := pair
      cases hy : arm (σ := Fin xs.length → Bool) leaf (shape.armPath true) (shape.arm true) with
      | none => simp [prepare, hv, hg, hy] at h
      | some yes =>
        cases hn : arm (σ := Fin xs.length → Bool) leaf (shape.armPath false) (shape.arm false) with
        | none => simp [prepare, hv, hg, hy, hn] at h
        | some no =>
          have eq : (⟨shape, xs, g, fun b => if b then yes else no⟩ : Plan M a) = plan :=
            by simpa [prepare, hv, hg, hy, hn] using h
          subst plan
          refine ⟨rfl, hg, fun side => ?_⟩
          cases side
          · exact hn
          · exact hy

theorem lower_sound (h : Effectful.lower allowed n leaf e deps = some ⟨plan, p⟩) :
    prepare allowed n leaf e = some plan ∧ Bmc.CorePreexec.generate plan.body deps = some p := by
  cases hp : prepare allowed n leaf e with
  | none => simp [Effectful.lower, hp] at h
  | some q =>
    cases hg : Bmc.CorePreexec.generate q.body deps with
    | none => simp [Effectful.lower, hp, hg] at h
    | some out =>
      have eq : (⟨q, out⟩ : Σ q : Plan M a, Preexecution (Fin q.keys.length → Bool)) = ⟨plan, p⟩ :=
        by simpa [Effectful.lower, hp, hg] using h
      cases eq
      exact ⟨rfl, hg⟩

private theorem leaf_active {σ : Type} (o : Option (Bmc.Preexec.Action σ)) (v : σ) (i : ActionId) :
    (o.elim Bmc.CorePreexec.Body.pure Bmc.CorePreexec.Body.action).ActiveAt v i ↔
      ∃ act, o = some act ∧ act.id = i ∧ act.guard v = true := by
  cases o <;> simp [Bmc.CorePreexec.Body.ActiveAt]

theorem active_iff (h : Effectful.lower allowed n leaf e deps = some ⟨plan, p⟩)
    (v : Fin plan.keys.length → Bool) (i : ActionId) :
    activeB p v i = true ↔ ∃ act, plan.actions (plan.guard v) = some act ∧ act.id = i ∧ act.guard v = true := by
  have hg := (lower_sound h).2
  obtain ⟨eq, _⟩ := (Bmc.CorePreexec.generate_eq_some plan.body deps p).mp hg
  rw [eq, activeB_iff, Bmc.CorePreexec.active_build]
  simp only [Plan.body, Bmc.CorePreexec.Body.ActiveAt, leaf_active]
  cases plan.guard v <;> simp

theorem concrete_active_iff {leaf : Path → Core.Action Codec.wireModel a BaseType Sym → Option Leaf}
    {e : Expr Codec.wireModel a BaseType Sym} {plan : Plan Codec.wireModel a}
    {p : Preexecution (Fin plan.keys.length → Bool)}
    (h : Effectful.lower allowed n leaf e deps = some ⟨plan, p⟩) :
    ∃ (guard : PE) (depth : Nat), Lowers (bindings plan.keys) plan.shape.guard guard plan.guard ∧
      ∀ (file : Program) (env : Env) (v : Fin plan.keys.length → Bool) (fuel : Nat), depth ≤ fuel →
        (∀ j : Fin plan.keys.length, env.lookup (plan.keys.get j) = some (boolean (v j))) →
        ∀ i, activeB p v i = true ↔ ∃ side act,
          evalUpdate ∅ fuel file guard env = .ok (boolean side) ∧
          arm leaf (plan.shape.armPath side) (plan.shape.arm side) = some (some act) ∧
          act.id = i ∧ act.guard v = true := by
  obtain ⟨_, ha, harms⟩ := prepare_sound (lower_sound h).1
  obtain ⟨guard, depth, hl, he⟩ := admit_sound allowed n plan.shape.guard plan.keys plan.guard ha
  refine ⟨guard, depth, hl, fun file env v fuel hf hen i => ?_⟩
  rw [active_iff h, he file env v fuel hf hen]
  constructor
  · rintro ⟨act, hact, hi, hv⟩
    exact ⟨plan.guard v, act, rfl, (harms _).trans (congrArg some hact), hi, hv⟩
  · rintro ⟨side, act, hside, hact, hi, hv⟩
    have eq : plan.guard v = side := by
      have hb := Except.ok.inj hside
      cases hg : plan.guard v <;> cases side <;> simp [boolean, hg] at hb ⊢
    exact ⟨act, by rw [eq]; exact Option.some.inj ((harms _).symm.trans hact), hi, hv⟩

theorem decode_of_holds (metadata : Bmc.PreexecSmt.Metadata p) {ρ : Silmaril.Logic.Smt.Model}
    (h : (script ⟨plan, p⟩ metadata).Holds ρ) :
    ∃ (v : Fin plan.keys.length → Bool) (hr : @Bmc.WitnessSmt.InRange (ids p).length ρ),
      Bmc.WitnessSmt.Represents ρ (Bmc.WitnessSmt.decode ρ hr) ∧
      Bmc.WitnessSmt.Passes (metadata.fixed v) (Bmc.WitnessSmt.decode ρ hr) := by
  obtain ⟨v, _, hv⟩ := (Bmc.PreexecSmt.FiniteValuations.holds_iff metadata _ ρ).mp h
  exact ⟨v, Bmc.WitnessSmt.decode_of_holds hv⟩

theorem decode_concrete {leaf : Path → Core.Action Codec.wireModel a BaseType Sym → Option Leaf}
    {e : Expr Codec.wireModel a BaseType Sym} {plan : Plan Codec.wireModel a}
    {p : Preexecution (Fin plan.keys.length → Bool)}
    (h : Effectful.lower allowed n leaf e deps = some ⟨plan, p⟩) (metadata : Bmc.PreexecSmt.Metadata p) :
    ∃ (guard : PE) (depth : Nat), Lowers (bindings plan.keys) plan.shape.guard guard plan.guard ∧
      ∀ {ρ : Silmaril.Logic.Smt.Model}, (script ⟨plan, p⟩ metadata).Holds ρ →
        ∃ (v : Fin plan.keys.length → Bool) (hr : @Bmc.WitnessSmt.InRange (ids p).length ρ),
          Bmc.WitnessSmt.Represents ρ (Bmc.WitnessSmt.decode ρ hr) ∧
          Bmc.WitnessSmt.Passes (metadata.fixed v) (Bmc.WitnessSmt.decode ρ hr) ∧
          ∀ (file : Program) (env : Env) (fuel : Nat), depth ≤ fuel →
            (∀ j : Fin plan.keys.length, env.lookup (plan.keys.get j) = some (boolean (v j))) →
            ∀ i, activeB p v i = true ↔ ∃ side act,
              evalUpdate ∅ fuel file guard env = .ok (boolean side) ∧
              arm leaf (plan.shape.armPath side) (plan.shape.arm side) = some (some act) ∧
              act.id = i ∧ act.guard v = true := by
  obtain ⟨guard, depth, hl, activation⟩ := concrete_active_iff h
  refine ⟨guard, depth, hl, fun hm => ?_⟩
  obtain ⟨v, hr, rep, passes⟩ := decode_of_holds metadata hm
  exact ⟨v, hr, rep, passes, fun file env fuel hf he => activation file env v fuel hf he⟩

end Silmaril.Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful
