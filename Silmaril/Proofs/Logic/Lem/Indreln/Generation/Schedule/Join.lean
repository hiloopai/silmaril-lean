module

public import Silmaril.Logic.Lem.Indreln.Generation.Schedule.Join
public import Silmaril.Proofs.Logic.Lem.Indreln.Generation.Schedule.Bindings

public section

namespace Silmaril.Logic.Lem.Indreln.Generation.Schedule.Proofs

open Core

theorem bind_ok {α β : Type} {x : Except Failure α} {f : α → Except Failure β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

variable {α β : Type} {f : α → Except Failure (List β)} {xs : List α} {ys : List β}

theorem collect_ok (h : collect f xs = .ok ys) :
    ∃ g : α → List β, (∀ x ∈ xs, f x = .ok (g x)) ∧ ys = xs.flatMap g := by
  let g x := (f x).toOption.getD []
  refine ⟨g, ?_⟩
  induction xs generalizing ys with
  | nil => cases h; simp
  | cons x xs ih =>
    obtain ⟨as, ha, hh⟩ := bind_ok h
    obtain ⟨bs, hb, he⟩ := bind_ok hh
    obtain ⟨hs, rfl⟩ := ih hb
    have e : g x = as := by simp [g, ha, Except.toOption]
    cases Except.ok.inj he
    simp only [List.forall_mem_cons, List.flatMap_cons, e, ha, true_and, and_true]
    exact hs

theorem collect_total (h : ∀ x ∈ xs, ∃ a, f x = .ok a) : ∃ ys, collect f xs = .ok ys := by
  induction xs with
  | nil => exact ⟨_, rfl⟩
  | cons x xs ih =>
    obtain ⟨as, ha⟩ := h x (by simp)
    obtain ⟨bs, hb⟩ := ih (fun y hy => h y (by simp [hy]))
    rw [collect, ha, hb]
    exact ⟨_, rfl⟩

variable {F : Fragment} {n m d : Nat} {σ : Signature n m} {Γ : Ctx n d}
  {T : TypeModel} {δ : TyEnv n} {B : Block F σ} {i : Fin m}
  (M : Model F) (eqs : EqualArgs T σ δ)

theorem accepts_iff (q : Inputs T σ δ i) (w : Witness T δ B i) :
    accepts M eqs q w = true ↔ Accepts M q w := by
  simp only [accepts, Option.any_eq_true, Accepts, ← check_valid M eqs, agrees,
    decide_eq_true_iff, Option.some.injEq, Fits]

theorem tests_of_agrees {K : Mask d} {ρ η : @Env n d T δ Γ} (h : Agrees K ρ η)
    (p : Premise F σ Γ) (hp : guards M δ η p = true) : tests M K ρ p = true := by
  induction p with
  | test e =>
    unfold tests
    cases hk : known K e with
    | false => rfl
    | true => exact (eval_known M e hk h).trans hp
  | call _ => rfl
  | either _ _ => cases hp
  | both _ _ hi hj =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hp
    exact Bool.and_eq_true_iff.mpr ⟨hi h₁, hj h₂⟩

theorem compatible_of_fits {p q : Inputs T σ δ i} {xs : Args T σ δ i}
    (hp : Fits p xs) (hq : Fits q xs) : compatible eqs p q = true := by
  unfold compatible agrees
  dsimp only
  apply decide_eq_true
  congr 1
  funext j
  have a := congrFun hp j
  have b := congrFun hq j
  cases he : p j with
  | none => rfl
  | some x =>
    rw [he] at a
    change x = xs j at a
    subst x
    exact b

theorem join_sound (rec : Search T δ B) (q : Inputs T σ δ i) (t : Join T δ B i)
    {ws} (h : t.eval M eqs rec q = .ok ws) : ∀ w ∈ ws, Accepts M q w := by
  induction t generalizing ws with
  | finish _ =>
    cases Except.ok.inj h
    exact fun w hw => (accepts_iff M eqs q w).mp (List.mem_filter.mp hw).2
  | ask _ _ _ ih =>
    obtain ⟨as, _, ha⟩ := bind_ok h
    obtain ⟨g, hg, rfl⟩ := collect_ok ha
    intro w hw
    obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp hw
    exact ih v (hg v hv) w he

theorem join_paths {rec : Search T δ B} {prev : Forest T δ B}
    (ok : ∀ i q ws, rec i q = .ok ws → prev i q = ws)
    (q : Inputs T σ δ i) (t : Join T δ B i) {ws} (h : t.eval M eqs rec q = .ok ws) :
    t.paths M prev q = ws := by
  induction t generalizing ws with
  | finish _ =>
    cases Except.ok.inj h
    unfold Join.paths
    congr 1
    funext w
    classical
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (accepts_iff M eqs q w).symm)
  | ask j p more ih =>
    obtain ⟨as, ha, hb⟩ := bind_ok h
    obtain ⟨g, hg, rfl⟩ := collect_ok hb
    rw [Join.paths, ok j p as ha]
    exact List.flatMap_congr fun w hw => ih w (hg w hw)

end Silmaril.Logic.Lem.Indreln.Generation.Schedule.Proofs
