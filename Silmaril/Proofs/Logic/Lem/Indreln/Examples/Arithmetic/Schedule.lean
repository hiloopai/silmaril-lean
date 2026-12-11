module

public import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Schedule.Defs
public import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Thms
public import Silmaril.Logic.Lem.Indreln.Generation.Schedule.Recovery

public section

namespace Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Scheduled.Proofs

open Core Generation Schedule
attribute [local instance] Peano.types

private theorem pred_inv : Function.IsPartialInv Nat.succ pred? := by
  intro a b
  cases b <;> simp [pred?, eq_comm]

private theorem triple_ext {x y : Fin 3 → Nat} (a : x 0 = y 0) (b : x 1 = y 1) (c : x 2 = y 2) :
    x = y := funext (Fin.cases a (Fin.cases b (Fin.cases c (fun i => i.elim0))))

private theorem four_ext {x y : Fin 4 → Nat} (a : x 0 = y 0) (b : x 1 = y 1)
    (c : x 2 = y 2) (d : x 3 = y 3) : x = y :=
  funext (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun i => i.elim0)))))

private theorem add_covers (k : Fin 2) (q : Query) (a b : Nat)
    (ha : q 0 = some a) (hb : q 1 = some b) :
    (addCases a b k).Covers Peano.model q := by
  rcases k with ⟨_ | _ | k, hk⟩
  · refine ⟨.refl _, fun η _ h => ?_⟩
    change Fin 1 → Nat at η
    have ea := given_value h ha
    change a = η 0 at ea
    have eb : b = 0 := given_value h hb
    subst b
    refine ⟨⟨_, rfl, Fin.cases (fun _ => ea) (fun i => i.elim0)⟩, fun ρ hh => ?_⟩
    exact List.mem_singleton.mpr (funext fun j => (hh j rfl).symm)
  · refine ⟨.refl _, fun η _ h => ?_⟩
    change Fin 3 → Nat at η
    have ea := given_value h ha
    change a = η 0 at ea
    have eb : pred? b = some (η 1) := invert_input pred_inv h hb rfl
    refine ⟨⟨triple a (η 1) 0, ?_, ?_⟩, fun ρ hh => ?_⟩
    · change (pred? b).map _ = _
      rw [eb]; rfl
    · exact Fin.cases (fun _ => ea) (Fin.cases (fun _ => rfl) (fun _ h => Bool.noConfusion h))
    · exact List.mem_singleton.mpr (triple_ext
        (hh (0 : Fin 3) rfl).symm (hh (1 : Fin 3) rfl).symm (hh (2 : Fin 3) rfl).symm)
  · omega

theorem add_complete : Complete Peano.model addPlan := by
  intro k q p hp
  obtain ⟨a, ha, hex⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hex
  exact add_covers k q a b ha hb

variable {earlier : Nat → Nat → List Nat}

private theorem mul_covers (he : Produces earlier) (k : Fin 2) (q : Query) (a b : Nat)
    (ha : q 0 = some a) (hb : q 1 = some b) :
    (mulCases earlier a b k).Covers runtime q := by
  rcases k with ⟨_ | _ | k, hk⟩
  · refine ⟨.refl _, fun η _ h => ?_⟩
    change Fin 1 → Nat at η
    have ea := given_value h ha
    change a = η 0 at ea
    have eb : b = 0 := given_value h hb
    subst b
    refine ⟨⟨_, rfl, Fin.cases (fun _ => ea) (fun i => i.elim0)⟩, fun ρ hh => ?_⟩
    exact List.mem_singleton.mpr (funext fun j => (hh j rfl).symm)
  · refine ⟨.refl _, fun η hg h => ?_⟩
    change Fin 4 → Nat at η
    have ea := given_value h ha
    change a = η 0 at ea
    have eb : pred? b = some (η 1) := invert_input pred_inv h hb rfl
    refine ⟨⟨four a (η 1) 0 0, ?_, ?_⟩, fun ρ hh => ?_⟩
    · change (pred? b).map _ = _
      rw [eb]; rfl
    · exact Fin.cases (fun _ => ea) (Fin.cases (fun _ => rfl)
        (Fin.cases (fun h => Bool.noConfusion h) (fun _ h => Bool.noConfusion h)))
    · change Fin 4 → Nat at ρ
      have h0 : ρ 0 = η 0 := hh (0 : Fin 4) rfl
      have h1 : ρ 1 = η 1 := hh (1 : Fin 4) rfl
      have h2 : ρ 2 = η 2 := hh (2 : Fin 4) rfl
      change η ∈ (earlier (ρ 2) (ρ 0)).map (four (ρ 0) (ρ 1) (ρ 2))
      rw [h0, h1, h2]
      refine List.mem_map.mpr ⟨η 3, he _ _ _ ?_, four_ext rfl rfl rfl rfl⟩
      change (Compile.invoke addPremise).eval runtime Fin.elim0 η = true at hg
      rw [runtime_eq] at hg
      have hx := (Compile.eval_invoke Peano.model Fin.elim0 add addPremise η).mp hg
      have eq : (addPremise.fact Peano.model Fin.elim0 η).2 = triple (η 2) (η 0) (η 3) :=
        triple_ext rfl rfl rfl
      exact eq ▸ hx
  · omega

theorem mul_complete (he : Produces earlier) : Complete runtime (mulPlan earlier) := by
  intro k q p hp
  obtain ⟨a, ha, hex⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hex
  exact mul_covers he k q a b ha hb

private theorem decreases {F : Fragment} {B : Block F ternary} {M : @Model Peano.types F}
    (cs : (a b : Nat) → (k : Slot B) → Recipe Peano.types Fin.elim0 (clause B k))
    {i : Fin 1} {q : Inputs Peano.types ternary Fin.elim0 i} (hg : given i q)
    (ok : ∀ k z a b, conjunctive (clause B k).premise = true ∧
      ((cs a b k).start M eqs k z).requests M (fun j p => given j p ∧ rank j p < b)) :
    AdmitsWith M eqs (twoInputs cs) (fun j p => given j p ∧ rank j p < rank i q) q := by
  intro k h
  subst i
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hg.1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hg.2
  change Nat at a b
  have chosen : twoInputs cs k q = some (cs a b k) := by
    unfold twoInputs
    rw [ha]; dsimp only [Option.bind]; rw [hb]; rfl
  have e : rank (clause B k).head.rel q = b := by unfold rank; rw [hb]; rfl
  rw [e]
  exact ⟨(ok k q a b).1, _, chosen, (ok k q a b).2⟩

theorem add_decreases (i : Fin 1) (q : Inputs Peano.types ternary Fin.elim0 i) (hg : given i q) :
    AdmitsWith Peano.model eqs addPlan (fun j p => given j p ∧ rank j p < rank i q) q := by
  apply decreases _ hg
  intro k z a b
  change Fin 2 at k
  rcases k with ⟨_ | _ | k, hk⟩
  · exact ⟨rfl, Recipe.requests_nil _ _ _ z _ rfl⟩
  · refine ⟨rfl, Recipe.requests_one _ _ _ z _ ⟨0, Nat.zero_lt_succ 0⟩ rfl ?_⟩
    intro ρ hp
    cases b with
    | zero => cases hp
    | succ b =>
      cases Option.some.inj hp
      exact ⟨⟨rfl, rfl⟩, Nat.lt_succ_self b⟩
  · omega

theorem mul_decreases (earlier : Nat → Nat → List Nat) (i : Fin 1)
    (q : Inputs Peano.types ternary Fin.elim0 i) (hg : given i q) :
    AdmitsWith runtime eqs (mulPlan earlier) (fun j p => given j p ∧ rank j p < rank i q) q := by
  apply decreases _ hg
  intro k z a b
  change Fin 2 at k
  rcases k with ⟨_ | _ | k, hk⟩
  · exact ⟨rfl, Recipe.requests_nil _ _ _ z _ rfl⟩
  · refine ⟨rfl, Recipe.requests_one _ _ _ z _ ⟨0, Nat.zero_lt_succ 0⟩ rfl ?_⟩
    intro ρ hp
    cases b with
    | zero => cases hp
    | succ b =>
      cases Option.some.inj hp
      exact ⟨⟨rfl, rfl⟩, Nat.lt_succ_self b⟩
  · omega

variable {F : Fragment} {B : Block F ternary} {M : @Model Peano.types F}
  {plan : Planner Peano.types Fin.elim0 B} {a b fuel : Nat} {ws : List (Witness Peano.types Fin.elim0 B 0)}

private theorem pack (xs : Fin 3 → Nat) (h : Fits (inputs a b) xs) :
    triple a b (xs 2) = xs :=
  triple_ext (congrFun h 0) (congrFun h 1) rfl

private theorem fits (a b c : Nat) : Fits (inputs a b) (triple a b c) := triple_ext rfl rfl rfl

theorem values_iff (complete : Complete M plan) (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    (h : runWith M eqs plan fuel 0 (inputs a b) = .ok ws) (c : Nat) :
    c ∈ values M ws ↔ triple a b c ∈ B.denotes M Fin.elim0 0 := by
  unfold values
  refine List.mem_map.trans ?_
  constructor
  · rintro ⟨xs, hx, rfl⟩
    obtain ⟨hm, hf⟩ := (conclusionsWith_iff M eqs complete hc h xs).mp hx
    exact (pack xs hf).symm ▸ hm
  · intro hx
    exact ⟨triple a b c, (conclusionsWith_iff M eqs complete hc h _).mpr ⟨hx, fits a b c⟩, rfl⟩

theorem witnesses_iff (complete : Complete M plan) (h : runWith M eqs plan fuel 0 (inputs a b) = .ok ws)
    (w : Witness Peano.types Fin.elim0 B 0) :
    w ∈ ws ↔ ∃ c, check M eqs w = some (triple a b c) := by
  rw [runWith_iff M eqs complete h]
  constructor
  · rintro ⟨xs, hv, hf⟩
    refine ⟨xs 2, ?_⟩
    rw [pack xs hf]
    exact (check_valid M eqs w xs).mpr hv
  · rintro ⟨c, hc⟩
    exact ⟨_, (check_valid M eqs w _).mp hc, fits a b c⟩

private def choose (q : Query) : Option (Fin 2) :=
  (q 1).map fun (b : Nat) => if b = 0 then 0 else 1

private theorem choose_spec {q : Query} {b : Nat} (h : q 1 = some b) :
    choose q = some (if b = 0 then 0 else 1) := by unfold choose; rw [h]; rfl

theorem add_single : SingleBranch addPlan := by
  refine ⟨fun _ q => choose q, fun k q p h hs => ?_⟩
  obtain ⟨a, _, he⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp he
  change Nat at a b
  change Fin 2 at k
  rcases k with ⟨_ | _ | k, hk⟩
  · cases b with
    | zero => exact ⟨choose_spec hb, fun _ => le_rfl⟩
    | succ _ => cases hs
  · cases b with
    | zero => cases hs
    | succ _ => exact ⟨choose_spec hb, fun _ => le_rfl⟩
  · omega

theorem mul_single (one : ∀ x y, (earlier x y).length ≤ 1) : SingleBranch (mulPlan earlier) := by
  refine ⟨fun _ q => choose q, fun k q p h hs => ?_⟩
  obtain ⟨a, _, he⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp he
  change Nat at a b
  change Fin 2 at k
  rcases k with ⟨_ | _ | k, hk⟩
  · cases b with
    | zero => exact ⟨choose_spec hb, fun _ => le_rfl⟩
    | succ _ => cases hs
  · cases b with
    | zero => cases hs
    | succ _ =>
      refine ⟨choose_spec hb, fun ρ => ?_⟩
      change Fin 4 → Nat at ρ
      change ((earlier (ρ 2) (ρ 0)).map (four (ρ 0) (ρ 1) (ρ 2))).length ≤ 1
      rw [List.length_map]
      exact one _ _
  · omega

theorem singleton {α : Type} {xs : List α} {x : α} (h : xs.length ≤ 1) (hit : x ∈ xs) : xs = [x] := by
  cases xs with
  | nil => cases hit
  | cons y ys =>
    cases ys with
    | nil => rw [List.mem_singleton.mp hit]
    | cons _ _ => simp at h

theorem values_short (h : ws.length ≤ 1) : (values M ws).length ≤ 1 := by
  exact (List.length_map ..).le.trans ((List.length_map ..).le.trans h)

end Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Scheduled.Proofs
