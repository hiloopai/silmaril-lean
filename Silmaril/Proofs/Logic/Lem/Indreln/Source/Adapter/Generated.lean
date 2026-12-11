module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Generated.Meaning
public import Silmaril.Logic.Lem.Indreln.Source.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Result.Thms

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.Proofs

open Core Generation
open Elaboration (Scope World Key)

private theorem combinations_zero {a : Nat} {α : Fin a → Type} (h : a = 0)
    (choices : ∀ j, List (α j)) (sub : ∀ j, α j) : combinations choices = [sub] := by
  subst a
  exact congrArg (fun f => [f]) (funext fun j => j.elim0)

section
variable {n m : Nat} {σ : Signature n m} {F : Fragment} {B : Block F σ}
  {T : TypeModel} {δ : TyEnv n}

private theorem sole (M : Model F) (k : Slot B) (one : List.finRange B.rules.length = [k])
    (leaf : (calls (clause B k).premise).length = 0)
    (q : Inputs T σ δ (clause B k).head.rel) (ρ : Env δ (clause B k).locals.types)
    (ok : Applicable M (clause B k) q ρ)
    (only : ∀ η, Applicable M (clause B k) q η → η = ρ) (d : Nat) :
    derivations M B (d + 1) _ q = [.node k ρ (fun j => (j.cast leaf).elim0)] := by
  classical
  have h : ∃! η, Applicable M (clause B k) q η := ⟨ρ, ok, only⟩
  simp only [derivations, one, List.flatMap_singleton, ↓reduceDIte, instances, h]
  rw [only _ h.choose_spec.1, combinations_zero leaf _ (fun j => (j.cast leaf).elim0)]
  rfl

private theorem select_list {α : Type} {c : Choice} (h : c = .list) (rows : List α) (single : Bool)
    {v : Mode.Result α c} (ok : Mode.select single rows c = .ok v) : v = h.symm ▸ rows := by
  cases h; exact (Except.ok.inj ok).symm

end

variable {E : Environment} {w : World} {s : Scope} {rs : List Surface.Relation}
  {rules : List Surface.Rule} (b : Linked E w s rs rules)
variable {T : TypeModel} (C : Carriers b T) (M : Model w.frag)
  (δ : TyEnv b.ps.length) (eqs : EqualArgs T b.sig δ)
  (level : Fin rs.length → Nat) (hm : ModesReady b) (hp : Totality.Checked b M level δ eqs)

theorem evaluate_correct (x : Item b) :
    Meaning b C M δ x (evaluate b C M δ eqs level hm hp x) := by
  cases x with
  | ctor k h =>
    intro ρ sub
    simp only [evaluate, Curried.uncurry_curry, subValues]
    congr 2
    funext j
    exact Equiv.symm_apply_apply _ _
  | checker i h =>
    intro v out
    simp only [evaluate, Equiv.symm_apply_apply, Option.map_eq_some_iff, check_valid]
  | fn i j =>
    refine ⟨(hm i j).1, fun inputs => ?_⟩
    let m := b.mode i j
    let ys := Positions.expand m true inputs
    let v := success _ (Totality.mode_total b M δ eqs level hm hp i j ys)
    have he : m.execute M eqs b.block (level i + 1) ys = .ok v := success_ok _ _
    obtain ⟨rows, hr, _⟩ := m.selected_rows M eqs he
    refine ⟨rows, v, ?_, ⟨_, fun _ hd => m.answers_rowsAt M eqs hr hd⟩,
      (m.execute_of_answers M eqs hr).symm.trans he, ?_⟩
    · intro a
      simpa only [check_valid] using m.answers_iff M eqs hr a
    · simp only [evaluate, Curried.uncurry_curry]
      rfl

private theorem uncurry_ext {n k : Nat} (ν : TyEnv n) (ts : Ctx n k) (a : Ty n)
    {f g : @Val n T ν (Ty.arrows ts a)}
    (h : ∀ xs, Curried.uncurry ν ts a f xs = Curried.uncurry ν ts a g xs) : f = g := by
  induction k with
  | zero => exact h (fun i => i.elim0)
  | succ k ih =>
    funext x
    apply ih
    intro xs
    have hx := h (Fin.cases x xs)
    simpa only [Curried.uncurry, Fin.cases_zero, Fin.cases_succ] using hx

theorem meaning_unique (x : Item b) {f g : Val δ x.type}
    (hf : Meaning b C M δ x f) (hg : Meaning b C M δ x g) : f = g := by
  cases x with
  | ctor k hw =>
    apply uncurry_ext δ (clause b.block k).locals.types
    intro ρ
    apply uncurry_ext δ (childTypes b k)
    intro vs
    let sub := fun j => (C.wit δ _ ((b.deps.2 k j).1 hw)).symm (vs j)
    have eq : subValues b C k hw sub = vs := funext fun _ => Equiv.apply_symm_apply _ _
    rw [← eq]
    exact (hf ρ sub).trans (hg ρ sub).symm
  | checker i h =>
    funext v
    obtain ⟨u, rfl⟩ := (C.wit δ i (b.deps.1 i h)).surjective v
    apply (C.results.maybeAt δ _).symm.injective
    exact Option.ext fun out => (hf u out).trans (hg u out).symm
  | fn i j =>
    obtain ⟨_, hf⟩ := hf
    obtain ⟨_, hg⟩ := hg
    apply uncurry_ext δ (Positions.types (b.mode i j) true)
    intro xs
    obtain ⟨rs₁, v₁, _, ⟨d, hd⟩, hs, hv⟩ := hf xs
    obtain ⟨rs₂, v₂, _, ⟨e, he⟩, ht, hu⟩ := hg xs
    have eq := (hd _ (le_max_left d e)).symm.trans (he _ (le_max_right d e))
    subst rs₂
    cases Except.ok.inj (hs.symm.trans ht)
    exact hv.trans hu.symm

theorem checker_exact (i : Fin rs.length) (h : (rs.get i).check.isSome)
    {f : Val δ (Item.checker (b := b) i h).type}
    (ok : Meaning b C M δ (.checker i h) f) (xs : Args T b.sig δ i) :
    (∃ v, (C.results.maybeAt δ _).symm (f v) = some (bundle C.results δ (b.sig i).types xs)) ↔
      xs ∈ b.block.denotes M δ i := by
  let enc := C.wit δ i (b.deps.1 i h)
  rw [← valid_iff M b.all_conjunctive xs]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := enc.surjective v
    obtain ⟨ys, hy, eq⟩ := (ok u _).mp hv
    exact ⟨u, bundle_injective _ _ _ eq ▸ hy⟩
  · rintro ⟨u, hu⟩
    exact ⟨enc u, (ok u _).mpr ⟨xs, hu, rfl⟩⟩

theorem checker_node (k : Slot b.block) (h : (rs.get (clause b.block k).head.rel).check.isSome)
    {make : Val δ (Item.ctor (b := b) k (b.deps.1 _ h)).type}
    {test : Val δ (Item.checker (b := b) _ h).type}
    (hm : Meaning b C M δ (.ctor k (b.deps.1 _ h)) make) (ht : Meaning b C M δ (.checker _ h) test)
    (ρ : Env δ (clause b.block k).locals.types)
    (sub : ∀ j, Witness T δ b.block (child (clause b.block k) j).rel)
    (out : Val δ (bundleTy (b.sig (clause b.block k).head.rel).types)) :
    let r := clause b.block k
    let v := Curried.uncurry δ (childTypes b k) (witnessTy b r.head.rel)
      (Curried.uncurry δ r.locals.types _ make ρ) (subValues b C k (b.deps.1 _ h) sub)
    (C.results.maybeAt δ _).symm (test v) = some out ↔
      guards M δ ρ r.premise = true ∧ (∀ j, Valid M (sub j) ((child r j).fact M δ ρ).2) ∧
        bundle C.results δ (b.sig r.head.rel).types (r.head.fact M δ ρ).2 = out := by
  dsimp only
  rw [hm ρ sub, ht (.node k ρ sub) out]
  simp only [Valid, ← rule_iff M δ (clause b.block k) ρ (fun _ => Set.univ),
    Fact.holds, Set.mem_univ, implies_true, and_true]
  constructor
  · rintro ⟨xs, ⟨hg, hc, rfl⟩, he⟩; exact ⟨hg, hc, he⟩
  · rintro ⟨hg, hc, he⟩; exact ⟨_, ⟨hg, hc, rfl⟩, he⟩

/-- Compare the *returned tuples* of the actual child checkers, in
premise order. The fields need not already be known to be valid. -/
theorem checker_equation (values : (x : Item b) → Val δ x.type)
    (ok : ∀ x, Meaning b C M δ x (values x)) (k : Slot b.block)
    (h : (rs.get (clause b.block k).head.rel).check.isSome)
    (ρ : Env δ (clause b.block k).locals.types) (vs : Env δ (childTypes b k))
    (out : Val δ (bundleTy (b.sig (clause b.block k).head.rel).types)) :
    let r := clause b.block k
    let v := Curried.uncurry δ (childTypes b k) (witnessTy b r.head.rel)
      (Curried.uncurry δ r.locals.types _ (values (.ctor k (b.deps.1 _ h))) ρ) vs
    (C.results.maybeAt δ _).symm (values (.checker _ h) v) = some out ↔
      guards M δ ρ r.premise = true ∧
      (∀ j, (C.results.maybeAt δ _).symm (values (.checker _ ((b.deps.2 k j).2 h)) (vs j)) =
        some (bundle C.results δ (b.sig (child r j).rel).types ((child r j).fact M δ ρ).2)) ∧
      bundle C.results δ (b.sig r.head.rel).types (r.head.fact M δ ρ).2 = out :=
  by
    let hw := b.deps.1 _ h
    let enc j := C.wit δ _ ((b.deps.2 k j).1 hw)
    let sub j := (enc j).symm (vs j)
    have fields : subValues b C k hw sub = vs := funext fun j => (enc j).apply_symm_apply _
    have eq := checker_node b C M δ k h (ok (.ctor k hw)) (ok (.checker _ h)) ρ sub out
    rw [fields] at eq
    refine eq.trans (and_congr Iff.rfl (and_congr (forall_congr' fun j => ?_) Iff.rfl))
    let hit := (b.deps.2 k j).2 h
    let xs := ((child (clause b.block k) j).fact M δ ρ).2
    have test := ok (.checker _ hit) (sub j) (bundle C.results δ _ xs)
    rw [show C.wit δ _ _ (sub j) = vs j from (enc j).apply_symm_apply _] at test
    refine ⟨fun hv => test.mpr ⟨xs, hv, rfl⟩, fun yes => ?_⟩
    obtain ⟨ys, hy, he⟩ := test.mp yes
    change Valid M (sub j) xs
    exact bundle_injective _ _ _ he ▸ hy

theorem encodeRow_injective (i : Fin rs.length) (j : Functions rs i)
    (hw : AllowedMode b i j) (xs ys : Args T b.sig δ i) (u v : Witness T δ b.block i)
    (h : encodeRow b C i j hw ((b.mode i j).pack xs u) =
      encodeRow b C i j hw ((b.mode i j).pack ys v)) :
    (b.mode i j).pack xs u = (b.mode i j).pack ys v := by
  have inj : Function.Injective (Positions.pack (T := T) (δ := δ) (b.mode i j) false) :=
    Function.LeftInverse.injective (fun xs => expand_pack _ _ xs)
  by_cases hv : (b.mode i j).witness = true
  · simp only [encodeRow, Mode.pack, hv, ↓reduceDIte, ↓reduceIte, Option.map_some,
      Option.getD_some] at h
    have he := eq_of_heq ((eqRec_heq _ _).symm.trans ((heq_of_eq h).trans (eqRec_heq _ _)))
    obtain ⟨ht, he⟩ := append_injective _ _ _ _ _ _ he
    have eq := (C.wit δ i (hw hv)).injective he
    simp only [Mode.pack, inj ht, eq]
  · simp only [encodeRow, Mode.pack, hv, Bool.false_eq_true, ↓reduceDIte] at h
    have he := eq_of_heq ((eqRec_heq _ _).symm.trans ((heq_of_eq h).trans (eqRec_heq _ _)))
    have ht := bundle_injective _ _ _ he
    simp only [Mode.pack, inj ht, hv, Bool.false_eq_true, ↓reduceIte]

theorem list_leaf (k : Slot b.block) (j : Functions rs (clause b.block k).head.rel)
    (one : List.finRange b.block.rules.length = [k])
    (leaf : (calls (clause b.block k).premise).length = 0)
    (hl : (b.mode _ j).choice = .list) (hc : (b.mode _ j).Covered b.block)
    (hw : AllowedMode b _ j) {f : Val δ (Item.fn (b := b) _ j).type}
    (hf : Meaning b C M δ (.fn _ j) f)
    (xs : Env δ (Positions.types (b.mode _ j) true)) (ρ : Env δ (clause b.block k).locals.types)
    (ok : Applicable M (clause b.block k) ((b.mode _ j).inputs (Positions.expand (b.mode _ j) true xs)) ρ) :
    let r := clause b.block k
    let mode := b.mode _ j
    let u := Witness.node k ρ (fun a => (a.cast leaf).elim0)
    Curried.uncurry δ (Positions.types mode true) (wrapTy (payloadTy b _ j) mode.choice) f xs =
      encodeResult C.results (payloadTy b _ j) (encodeRow b C _ j hw) mode.choice
        (hl.symm ▸ [mode.pack (r.head.fact M δ ρ).2 u]) := by
  let mode := b.mode _ j
  let q := mode.inputs (Positions.expand mode true xs)
  have hq : HasInputs mode.directions q := by
    intro l h
    simp only [Mode.directions, ↓reduceDIte] at h
    simp only [q, Mode.inputs, h, ↓reduceDIte, Option.isSome_some]
  obtain ⟨a, ha⟩ := bindings_exist (hc k) hq
  have uniq := fun η (he : Applicable M (clause b.block k) q η) =>
    (bindings_unique M _ ha he.2).trans (bindings_unique M _ ha ok.2).symm
  obtain ⟨_, hf⟩ := hf
  obtain ⟨rows, v, _, ⟨d, hd⟩, hv, eq⟩ := hf xs
  have key := hd (d+1) (Nat.le_succ d)
  rw [Mode.rowsAt, Mode.forest_covered _ _ hc, sole M k one leaf q ρ ok uniq] at key
  rw [select_list hl rows _ hv, ← key] at eq
  exact eq

theorem function_spec (i : Fin rs.length) (j : Functions rs i)
    {f : Val δ (Item.fn (b := b) i j).type} (h : Meaning b C M δ (.fn i j) f)
    (ys : (b.mode i j).Tuple T δ true) :
    let m := b.mode i j
    ∃ (hw : AllowedMode b i j) (v : Mode.Result (m.Payload T δ b.block) m.choice),
      Curried.uncurry δ (Positions.types m true) (wrapTy (payloadTy b i j) m.choice) f
        (Positions.pack m true ys) = encodeResult C.results (payloadTy b i j) (encodeRow b C i j hw) m.choice v ∧
      (∀ a ∈ Mode.observe m.choice v, ∃ xs ∈ b.block.denotes M δ i, ∃ u,
        m.project true xs = ys ∧ Valid M u xs ∧ m.pack xs u = a) ∧
      (Mode.observe m.choice v ≠ [] ↔ ∃ xs ∈ b.block.denotes M δ i, m.project true xs = ys) ∧
      (m.choice = .list → ∀ zs, zs ∈ (Mode.observe m.choice v).map Prod.fst ↔
        ∃ xs ∈ b.block.denotes M δ i, m.project true xs = ys ∧ m.project false xs = zs) := by
  let m := b.mode i j
  obtain ⟨hw, hh⟩ := h
  obtain ⟨rows, v, hr, _, hs, hv⟩ := hh (Positions.pack m true ys)
  rw [expand_pack] at hr
  obtain ⟨sub, empty, all⟩ := Mode.selection _ _ _ hs
  have sound (a) (ha : a ∈ rows) : ∃ xs ∈ b.block.denotes M δ i, ∃ u,
      m.project true xs = ys ∧ Valid M u xs ∧ m.pack xs u = a := by
    obtain ⟨xs, u, hi, hu, he⟩ := (hr _).mp ha
    exact ⟨xs, (valid_iff M b.all_conjunctive xs).mp ⟨u, hu⟩, u, hi, hu, he⟩
  have complete (xs) (hx : xs ∈ b.block.denotes M δ i) (hi : m.project true xs = ys) :
      ∃ u, m.pack xs u ∈ rows := by
    obtain ⟨u, hu⟩ := (valid_iff M b.all_conjunctive xs).mpr hx
    exact ⟨u, (hr _).mpr ⟨xs, u, hi, hu, rfl⟩⟩
  refine ⟨hw, v, hv, fun _ ha => sound _ (sub ha), ?_, ?_⟩
  · rw [ne_eq, empty]
    constructor
    · intro hn
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hn
      obtain ⟨xs, hx, _, hi, _⟩ := sound a ha
      exact ⟨xs, hx, hi⟩
    · rintro ⟨xs, hx, hi⟩ rfl
      obtain ⟨_, hu⟩ := complete xs hx hi
      exact List.not_mem_nil hu
  · intro hl zs
    rw [all hl, List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨xs, hx, _, hi, _, rfl⟩ := sound a ha
      exact ⟨xs, hx, hi, rfl⟩
    · rintro ⟨xs, hx, hi, rfl⟩
      obtain ⟨u, hu⟩ := complete xs hx hi
      exact ⟨_, hu, rfl⟩

end Silmaril.Logic.Lem.Indreln.Source.Adapter.Proofs
