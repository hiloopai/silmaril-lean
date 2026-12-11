module

public import Silmaril.Logic.Lem.Indreln.Positive.Seen.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Positive.Seen.Operands
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Derive the consequence operator on arbitrary candidates -/

public section
namespace Silmaril.Logic.Lem.Indreln.Positive.Seen.Proofs
open Core Reconstruction.Expression
open scoped Shallow

set_option maxRecDepth 48000

variable (isa : Bool) (δ : TyEnv 0) (Y : Relations (world isa).types sig δ)

private noncomputable abbrev clause (k : Fin 3) := (rule isa k).emit (emit isa)
private abbrev vars (k : Fin 3) := @Env _ _ (world isa).types δ (locals k)

private noncomputable abbrev pred : Bool → Nat → Bool := characteristic Y (0 : Fin 1)

private theorem pred_iff (b : Bool) (n : Nat) :
    pred isa δ Y b n = true ↔ row b n ∈ Y 0 :=
  Set.ext_iff.mp (congrFun (relations_characteristic Y) 0) (row b n)

private abbrev relTy : Ty 0 := .arr .bool (.arr .nat .bool)

-- The unrestricted name binder has no domain guard. Matching it pushes
-- the selected natural. Transport this clause from the sugar context
-- to the predicate telescope before reducing the two projections.
open Classical in
private noncomputable def allN {T : TypeModel} (Γ : Ctx 0 1) (h : Γ 0 = relTy)
    (ρ : @Env _ _ T δ Γ) : Bool :=
  decide (∀ (x : Nat) (σ : Env δ (Γ.push .nat)), True →
    ρ.push (a := .nat) x = σ →
    (show Bool → Nat → Bool from cast (congrArg (Val δ) h) (σ 1)) false (show Nat from σ 0) = true)

private theorem allN_cast {T : TypeModel} {Γ Δ : Ctx 0 1} (e : Γ = Δ) (g : Γ 0 = relTy) (d : Δ 0 = relTy) :
    cast (congrArg (fun c => @Env _ _ T δ c → Bool) e) (allN δ Γ g) = allN δ Δ d := by
  cases e; rfl

private abbrev lexCtx : Ctx 0 1 := (Sugar.Adapter.locals (ls 2) (ctx 2)).ctx

private theorem limit (ρ : vars isa δ 2) :
    letI := (world isa).types
    (clause isa 2).enabled (runtime isa) δ Y ρ ↔ ∀ n, row false n ∈ Y 0 := by
  let _ := (world isa).types
  apply ((agrees isa δ).enabled (2 : Fin 3) Y ρ).trans
  classical
  have e : lexCtx = predicateTypes sig := by funext i; rw [Fin.eq_zero i]; rfl
  have he : (rule isa 2).enabled (runtime isa) δ (meaning isa δ) Y ρ =
      (cast (congrArg (fun c => Env δ c → Bool) e) (allN δ lexCtx rfl) (characteristic Y) = true) := by
    cases isa <;> lem_rfl
  change (rule isa 2).enabled _ _ _ _ _ ↔ _
  rw [he, allN_cast δ e rfl rfl]
  simp only [allN, decide_eq_true_eq]
  constructor
  · exact fun h n => (pred_iff isa δ Y false n).1 (h n _ trivial rfl)
  · rintro h n σ _ rfl
    exact (pred_iff isa δ Y false n).2 (h n)

private theorem prev (ρ : vars isa δ 1) :
    letI := (world isa).types
    (clause isa 1).enabled (runtime isa) δ Y ρ ↔ row false (ρ (0 : Fin 1)) ∈ Y 0 :=
  pred_iff isa δ Y false (ρ (0 : Fin 1))

private noncomputable abbrev env (k : Fin 3) (ρ : vars isa δ k) :=
  letI := (world isa).types
  (rule isa k).env δ Y ρ

private theorem heads_eq (k : Fin 3) (ρ : vars isa δ k) (b : Bool) (n : Nat)
    (hb : letI := (world isa).types; ((heads isa k 0).emit (emit isa)).eval (runtime isa) δ (env isa δ Y k ρ) = b)
    (hn : letI := (world isa).types; ((heads isa k 1).emit (emit isa)).eval (runtime isa) δ (env isa δ Y k ρ) = n) :
    letI := (world isa).types
    (clause isa k).result (runtime isa) δ Y ρ = ⟨(0 : Fin 1), row b n⟩ := by
  let _ := (world isa).types
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  all_goals
    apply congrArg (Sigma.mk (β := Args (world isa).types sig δ) (0 : Fin 1))
    funext j
    change Fin 2 at j
    rcases (show j = (0 : Fin 2) ∨ j = (1 : Fin 2) by omega) with rfl | rfl
    · exact hb
    · exact hn

private theorem start_head (ρ : vars isa δ 0) :
    letI := (world isa).types
    (clause isa 0).result (runtime isa) δ Y ρ = ⟨(0 : Fin 1), row false 0⟩ :=
  heads_eq isa δ Y 0 ρ _ _ rfl (numeral isa δ 0 "0" 0 _)

private theorem limit_head (ρ : vars isa δ 2) :
    letI := (world isa).types
    (clause isa 2).result (runtime isa) δ Y ρ = ⟨(0 : Fin 1), row true 0⟩ :=
  heads_eq isa δ Y 2 ρ _ _ rfl (numeral isa δ 2 "0" 0 _)

private theorem next_head (ρ : vars isa δ 1) :
    letI := (world isa).types
    (clause isa 1).result (runtime isa) δ Y ρ = ⟨(0 : Fin 1), row false (Nat.succ (ρ (0 : Fin 1)))⟩ := by
  let _ := (world isa).types
  refine heads_eq isa δ Y 1 ρ _ _ rfl ?_
  let v : Env δ (ctx 1) := env isa δ Y 1 ρ
  change (((add isa).val.emit (emit isa)).eval (runtime isa) δ v) (ρ (0 : Fin 1))
    (((number isa 1 "1" 1).emit (emit isa)).eval (runtime isa) δ v) = _
  rw [addition isa δ v, numeral isa δ 1 "1" 1 v]

theorem steps (xs : Args (world isa).types sig δ 0) :
    xs ∈ step isa δ Y 0 ↔
      xs = row false 0 ∨ (∃ n, row false n ∈ Y 0 ∧ xs = row false (n + 1)) ∨
      ((∀ n, row false n ∈ Y 0) ∧ xs = row true 0) := by
  let _ := (world isa).types
  have written (k : Fin 3) : clause isa k ∈ (group isa).clauses :=
    List.mem_ofFn.mpr ⟨k, rfl⟩
  constructor
  · rintro ⟨c, hc, ρ, h, eq⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hc
    change Fin 3 at k
    change (clause isa k).result (runtime isa) δ Y ρ = _ at eq
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact .inl (eq_of_heq (Sigma.mk.inj (eq.symm.trans (start_head isa δ Y ρ))).2)
    · exact .inr (.inl ⟨_, (prev isa δ Y ρ).1 h,
        eq_of_heq (Sigma.mk.inj (eq.symm.trans (next_head isa δ Y ρ))).2⟩)
    · exact .inr (.inr ⟨(limit isa δ Y ρ).1 h,
        eq_of_heq (Sigma.mk.inj (eq.symm.trans (limit_head isa δ Y ρ))).2⟩)
  · rintro (rfl | ⟨n, hn, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨_, written 0, fun i => Fin.elim0 i, rfl, start_head isa δ Y _⟩
    · exact ⟨_, written 1, fun _ => n, (prev isa δ Y _).2 hn, next_head isa δ Y _⟩
    · exact ⟨_, written 2, fun i => Fin.elim0 i, (limit isa δ Y _).2 h, limit_head isa δ Y _⟩

theorem monotone : Monotone (step isa δ) := by
  intro U V h i xs hx
  have eq := Fin.eq_zero i
  subst i
  apply (steps isa δ V xs).2
  rcases (steps isa δ U xs).1 hx with H | ⟨n, hn, H⟩ | ⟨allN, H⟩
  · exact .inl H
  · exact .inr (.inl ⟨n, h 0 hn, H⟩)
  · exact .inr (.inr ⟨fun n => h 0 (allN n), H⟩)

private theorem row_eq {T : TypeModel} {b c : Bool} {n m : Nat} :
    row (T := T) (δ := δ) b n = row c m ↔ b = c ∧ n = m :=
  ⟨fun h => ⟨congrFun h (0 : Fin 2), congrFun h (1 : Fin 2)⟩, fun ⟨h, k⟩ => by rw [h, k]⟩

theorem start : row false 0 ∈ step isa δ Y 0 :=
  (steps isa δ Y _).2 (.inl rfl)

theorem next_iff (n : Nat) : row false (n + 1) ∈ step isa δ Y 0 ↔ row false n ∈ Y 0 := by
  rw [steps]
  simp [row_eq]

theorem limit_iff (n : Nat) : row true n ∈ step isa δ Y 0 ↔ n = 0 ∧ ∀ m, row false m ∈ Y 0 := by
  rw [steps]
  simp [row_eq, and_comm]

end Silmaril.Logic.Lem.Indreln.Positive.Seen.Proofs
