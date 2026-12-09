module

public import Silmaril.Formats.JsonSchema.Defs

/-! Evaluation commutes with an embedding of atoms (`Dialect.Embeds`). -/

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonSchema

open Silmaril.Formats.JsonSchema

variable {A B : Type}

theorem mapItems_eq (f : A → B) : ∀ xs : List (Inst A), Inst.mapItems f xs = xs.map (Inst.map f)
  | [] => by simp [Inst.mapItems]
  | x :: xs => by simp [Inst.mapItems, mapItems_eq f xs]

theorem mapMembers_eq (f : A → B) :
    ∀ ms : List (String × Inst A), Inst.mapMembers f ms = ms.map (Prod.map id (Inst.map f))
  | [] => by simp [Inst.mapMembers]
  | (k, x) :: ms => by simp [Inst.mapMembers, mapMembers_eq f ms]

@[simp] theorem map_array (f : A → B) (xs : List (Inst A)) :
    (Inst.array xs).map f = .array (xs.map (Inst.map f)) := by
  simp [Inst.map, mapItems_eq]

@[simp] theorem map_object (f : A → B) (ms : List (String × Inst A)) :
    (Inst.object ms).map f = .object (ms.map (Prod.map id (Inst.map f))) := by
  simp [Inst.map, mapMembers_eq]

mutual
theorem map_map {C : Type} (f : A → B) (g : B → C) : ∀ v : Inst A, (v.map f).map g = v.map (g ∘ f)
  | .null | .bool _ | .number _ | .string _ | .leaf _ => by simp [Inst.map]
  | .array xs => by simp only [Inst.map, mapItems_map f g xs]
  | .object ms => by simp only [Inst.map, mapMembers_map f g ms]

theorem mapItems_map {C : Type} (f : A → B) (g : B → C) :
    ∀ xs : List (Inst A), Inst.mapItems g (Inst.mapItems f xs) = Inst.mapItems (g ∘ f) xs
  | [] => by simp [Inst.mapItems]
  | x :: xs => by simp only [Inst.mapItems, map_map f g x, mapItems_map f g xs]

theorem mapMembers_map {C : Type} (f : A → B) (g : B → C) :
    ∀ ms : List (String × Inst A), Inst.mapMembers g (Inst.mapMembers f ms) =
      Inst.mapMembers (g ∘ f) ms
  | [] => by simp [Inst.mapMembers]
  | (k, x) :: ms => by simp only [Inst.mapMembers, map_map f g x, mapMembers_map f g ms]
end

theorem ofJson_map (f : A → B) (c : Json) : (Inst.ofJson c : Inst A).map f = Inst.ofJson c := by
  simp only [Inst.ofJson, map_map]
  congr 1
  funext x
  exact x.elim

theorem hasKey_map (f : A → B) (ms : List (String × Inst A)) (k : String) :
    Inst.hasKey (ms.map (Prod.map id (Inst.map f))) k = Inst.hasKey ms k := by
  simp [Inst.hasKey, Function.comp_def]

theorem hasKey_map' (f : A → B) (ms : List (String × Inst A)) :
    Inst.hasKey (ms.map (Prod.map id (Inst.map f))) = Inst.hasKey ms := by
  funext k; exact hasKey_map f ms k

theorem lookup_map (f : A → B) (ms : List (String × Inst A)) (k : String) :
    Inst.lookup (ms.map (Prod.map id (Inst.map f))) k = (Inst.lookup ms k).map (Inst.map f) := by
  induction ms with
  | nil => simp [Inst.lookup]
  | cons m ms ih =>
    by_cases hk : m.1 = k
    · simp [Inst.lookup, hk]
    · simpa [Inst.lookup, hk] using ih

theorem hasKeys_map (f : A → B) (ms ns : List (String × Inst A)) :
    (Inst.mapMembers f ns).all (fun n => Inst.hasKey (Inst.mapMembers f ms) n.1) =
      ns.all (fun n => Inst.hasKey ms n.1) := by
  simp [mapMembers_eq, hasKey_map, Function.comp_def]

theorem mapMembers_length (f : A → B) (ms : List (String × Inst A)) :
    (Inst.mapMembers f ms).length = ms.length := by
  simp [mapMembers_eq]

section Equality
variable [DecidableEq A] [DecidableEq B] {f : A → B}

mutual
theorem beqv_map (inj : ∀ x y, f x = f y → x = y) :
    ∀ a b : Inst A, (a.map f).beqv (b.map f) = a.beqv b
  | .null, b | .bool _, b | .number _, b | .string _, b | .leaf _, b => by
    cases b <;> simp [Inst.map, Inst.beqv] <;>
      first | rfl | exact ⟨inj _ _, fun h => h ▸ rfl⟩
  | .array xs, b => by
    cases b with
    | array ys => simp only [Inst.map, Inst.beqv, beqvItems_map inj xs ys]
    | _ => simp [Inst.map, Inst.beqv]
  | .object ms, b => by
    cases b with
    | object ns => simp only [Inst.map, Inst.beqv, membersIn_map inj ms, hasKeys_map,
        mapMembers_length]
    | _ => simp [Inst.map, Inst.beqv]

theorem beqvItems_map (inj : ∀ x y, f x = f y → x = y) : ∀ xs ys : List (Inst A),
    Inst.beqvItems (Inst.mapItems f xs) (Inst.mapItems f ys) = Inst.beqvItems xs ys
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [Inst.mapItems, Inst.beqvItems]
  | x :: xs, y :: ys => by
    simp only [Inst.mapItems, Inst.beqvItems, beqv_map inj x y, beqvItems_map inj xs ys]

theorem membersIn_map (inj : ∀ x y, f x = f y → x = y) : ∀ ms ns : List (String × Inst A),
    Inst.membersIn (Inst.mapMembers f ms) (Inst.mapMembers f ns) = Inst.membersIn ms ns
  | [], _ => by simp [Inst.mapMembers, Inst.membersIn]
  | (k, x) :: ms, ns => by
    simp only [Inst.mapMembers, Inst.membersIn]
    rw [membersIn_map inj ms ns]
    simp only [mapMembers_eq, List.any_map]
    congr 2
    funext n
    simp [beqv_map inj x n.2]
end

theorem distinct_map (inj : ∀ x y, f x = f y → x = y) :
    ∀ xs : List (Inst A), Inst.distinct (xs.map (Inst.map f)) = Inst.distinct xs
  | [] => rfl
  | x :: xs => by
    simp [Inst.distinct, distinct_map inj xs, List.all_map, Function.comp_def, beqv_map inj]

end Equality

@[simp] theorem map_null (f : A → B) : (Inst.null : Inst A).map f = .null := rfl
@[simp] theorem map_bool (f : A → B) (b : Bool) : (Inst.bool b : Inst A).map f = .bool b := rfl
@[simp] theorem map_number (f : A → B) (q : Rat) : (Inst.number q : Inst A).map f = .number q :=
  rfl
@[simp] theorem map_string (f : A → B) (t : String) :
    (Inst.string t : Inst A).map f = .string t := rfl
@[simp] theorem map_leaf (f : A → B) (x : A) : (Inst.leaf x).map f = .leaf (f x) := rfl

theorem mapM_comm {α β γ δ : Type} {g₁ : α → Option γ} {g₂ : β → Option δ} {h : α → β}
    {k : γ → δ} (hg : ∀ x, g₂ (h x) = (g₁ x).map k) :
    ∀ xs : List α, (xs.map h).mapM g₂ = (xs.mapM g₁).map (List.map k)
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.mapM_cons, hg, mapM_comm hg xs]
    cases g₁ x <;> cases xs.mapM g₁ <;> rfl

section Plans
variable [DecidableEq A] [DecidableEq B] {D₁ : Dialect A} {D₂ : Dialect B} {f : A → B}

omit [DecidableEq A] [DecidableEq B] in
theorem hasType_map (h : D₁.Embeds D₂ f) (v : Inst A) :
    (v.map f).hasType D₂ = v.hasType D₁ := by
  funext t
  cases v <;> simp [Inst.map, Inst.hasType, h.leafTypes]

omit [DecidableEq A] [DecidableEq B] in
theorem patternHit_map (h : D₁.Embeds D₂ f) (ps : List (String × Schema)) (k : String) :
    patternHit D₂ ps k = patternHit D₁ ps k := by
  simp [patternHit, h.regex]

omit [DecidableEq A] [DecidableEq B] in
theorem memberPatternQueries_map (h : D₁.Embeds D₂ f) (ps : List (String × Schema))
    (m : String × Inst A) :
    memberPatternQueries D₂ ps (Prod.map id (Inst.map f) m) =
      (memberPatternQueries D₁ ps m).map (List.map (Prod.map id (Inst.map f))) := by
  unfold memberPatternQueries
  have := mapM_comm (h := id) (k := List.map (Prod.map id (Inst.map f)))
    (g₁ := fun p : String × Schema =>
      (D₁.regex p.1 m.1).map fun hit => if hit then [(p.2, m.2)] else [])
    (g₂ := fun p : String × Schema => (D₂.regex p.1 m.1).map fun hit =>
      if hit then [(p.2, m.2.map f)] else [])
    (fun p => by cases hp : D₁.regex p.1 m.1 <;> simp [h.regex, hp] <;> split <;> simp) ps
  simp only [List.map_id] at this
  simp only [Prod.map_fst, id_eq, Prod.map_snd, this]
  simp [Option.map_map, Function.comp_def, List.map_flatten]

omit [DecidableEq A] [DecidableEq B] in
theorem patternQueries_map (h : D₁.Embeds D₂ f) (ps : List (String × Schema))
    (ms : List (String × Inst A)) :
    patternQueries D₂ ps (ms.map (Prod.map id (Inst.map f))) =
      (patternQueries D₁ ps ms).map (List.map (Prod.map id (Inst.map f))) := by
  unfold patternQueries
  rw [mapM_comm (memberPatternQueries_map h ps)]
  simp [Option.map_map, Function.comp_def, List.map_flatten]

omit [DecidableEq A] [DecidableEq B] in
theorem additionalQueries_map (h : D₁.Embeds D₂ f) (props ps : List (String × Schema))
    (s : Schema) (ms : List (String × Inst A)) :
    additionalQueries D₂ props ps s (ms.map (Prod.map id (Inst.map f))) =
      (additionalQueries D₁ props ps s ms).map (List.map (Prod.map id (Inst.map f))) := by
  unfold additionalQueries
  rw [mapM_comm (g₁ := memberAdditional D₁ props ps s)
    (k := List.map (Prod.map id (Inst.map f))) (fun m => by
      cases hp : patternHit D₁ ps m.1 <;>
        simp [memberAdditional, patternHit_map h, hp] <;> split <;> simp)]
  simp [Option.map_map, Function.comp_def, List.map_flatten]

theorem plan_map (h : D₁.Embeds D₂ f) (defs : List (String × Schema)) (ks : List Keyword)
    (k : Keyword) (v : Inst A) :
    plan D₂ defs ks k (v.map f) = (plan D₁ defs ks k v).map (Plan.mapInst f) := by
  have hb : ∀ a b : Inst A, (a.map f).beqv (b.map f) = a.beqv b := beqv_map h.injective
  have hj : ∀ c : Json, (Inst.ofJson c : Inst B) = (Inst.ofJson c : Inst A).map f :=
    fun c => (ofJson_map f c).symm
  cases k
  case ifSchema => simp only [plan]; split <;> simp [Plan.mapInst, Plan.const]
  case type | enum | const | allOf | anyOf | oneOf | not | ref =>
    simp [plan, Plan.mapInst, Plan.const, Plan.all, hasType_map h, hj, hb, Function.comp_def]
  all_goals cases v <;>
    simp [plan, Plan.mapInst, Plan.const, Plan.all, distinct_map h.injective, hasKey_map,
      lookup_map, List.zip_map_right, patternQueries_map h, additionalQueries_map h,
      List.map_filterMap, Function.comp_def, h.regex] <;> rfl

omit [DecidableEq A] [DecidableEq B] in
theorem run_mapInst (c : Combine) {r₁ : Schema → Inst A → Option Bool}
    {r₂ : Schema → Inst B → Option Bool} (hr : ∀ s v, r₂ s (v.map f) = r₁ s v) (p : Plan A) :
    (p.mapInst f).runWith c r₂ = p.runWith c r₁ := by
  simp [Plan.runWith, Plan.mapInst, Function.comp_def, hr]

theorem step_map (c : Combine) (h : D₁.Embeds D₂ f) (doc : Document)
    {r₁ : Schema → Inst A → Option Bool} {r₂ : Schema → Inst B → Option Bool}
    (hr : ∀ s v, r₂ s (v.map f) = r₁ s v) (s : Schema) (v : Inst A) :
    stepWith c D₂ doc r₂ s (v.map f) = stepWith c D₁ doc r₁ s v := by
  cases s with
  | bool => rfl
  | obj ks =>
    simp only [stepWith]
    congr 1
    apply List.map_congr_left
    intro k _
    rw [plan_map h]
    cases plan D₁ doc.defs ks k v <;> simp [run_mapInst c hr]

theorem evalWith_map (c : Combine) (h : D₁.Embeds D₂ f) (doc : Document) :
    ∀ n s v, evalWith c D₂ doc n s (v.map f) = evalWith c D₁ doc n s v
  | 0, _, _ => rfl
  | n + 1, s, v => step_map c h doc (evalWith_map c h doc n) s v

theorem eval_map (h : D₁.Embeds D₂ f) (doc : Document) (n : Nat) (s : Schema) (v : Inst A) :
    eval D₂ doc n s (v.map f) = eval D₁ doc n s v :=
  evalWith_map Verdict.early h doc n s v

end Plans

end Silmaril.Proofs.Formats.JsonSchema
