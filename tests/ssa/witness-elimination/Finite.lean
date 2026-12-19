module

public import Silmaril.SSA.WitnessElimination.Table.Thms
public import Silmaril.SSA.WitnessElimination.Combined.Thms
public import Silmaril.SSA.WitnessElimination.Reduction.Thms
public import Silmaril.SSA.WitnessViews.Examples.Thms
public import Silmaril.SSA.RuleCorrespondence.HeapRules
public import Silmaril.SSA.Krishnaswami.Std.Fml.Defs

/-! Independent controls for Neel Krishnaswami's base hiding question.
See `NOTICES/KrishnaswamiSSA`. -/

public noncomputable section
namespace SSA.WitnessElimination.Client
open SSA.Std Ref Nom RecordBasis RecordSaturation SepAlg BaseRuleRepair
abbrev I := model ℕ
abbrev Loc : sig.Ty := .base .loc
abbrev Word : sig.Ty := .base .val
variable {Γ : Ctx sig} {Y : sig.Ty} {l : sig.LTy} {n : ℕ}

/-- A heap-dependent witness. There is one finite expression per code.
The address argument may be unknown in the environment. -/
def inputs (vs : Fin n → Tm sig .pure Γ Y) : Assn I (Loc :: Y :: Γ) where
  sat δ := {w | ∃ i, w = Heap.single δ.2 (.num i.val) ∧ δ.1.2 = I.val (vs i) δ.1.1}
  smul_mem π δ w h := by
    obtain ⟨i, rfl, e⟩ := h
    refine ⟨i, Heap.smul_single .., ?_⟩
    change π • δ.1.2 = I.val (vs i) (π • δ.1.1)
    rw [e, I.val_smul]

theorem sample (vs : Fin n → Tm sig .pure Γ Y) (γ : I.env Γ) (x : ℕ) (i : Fin n) :
    Heap.single x (.num i.val) ∈ (inputs vs).sat ((γ, I.val (vs i) γ), x) := ⟨i, rfl, rfl⟩

private theorem same {x i j : ℕ} (h : Compatible (Heap.single x (.num i)) (Heap.single x (.num j))) :
    i = j := by
  obtain ⟨w, f, g, p, q⟩ := h
  have a := Heap.join_val (join_comm p) (single_val_self x (.num i))
  have b := Heap.join_val (join_comm q) (single_val_self x (.num j))
  exact Val.num.inj (Option.some.inj (a.symm.trans b))

theorem cover (vs : Fin n → Tm sig .pure Γ Y) : (remaining (inputs vs) (List.ofFn vs)).Entails .bot := by
  rintro ⟨γ, x⟩ w ⟨⟨y, i, rfl, _⟩, k⟩
  obtain ⟨_, q, ⟨_, bad⟩, p⟩ := k (vs i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have eqEdge {a b} (h : RecordObstruction.Edge ((hidden (inputs vs)).sat (γ, x)) a b) : a = b := by
    obtain ⟨⟨_, j, rfl, _⟩, ⟨_, k, rfl, _⟩, c⟩ := h
    rw [same c]
  have path {a b} (t : Relation.ReflTransGen (RecordObstruction.Edge ((hidden (inputs vs)).sat (γ, x))) a b) :
      a = b := by
    induction t with
    | refl => rfl
    | tail _ h ih => exact ih.trans (eqEdge h)
  rw [path p] at bad
  apply bad
  refine ⟨_, emp, ?_, trivial, join_emp _⟩
  rw [fiber_at]
  exact sample vs γ x i

/-- Original typed heap table, every witness sort, unrestricted proofs and exits. -/
theorem printed (vs : Fin n → Tm sig .pure Γ Y) (φ : Fx) {L : LTyR I Γ l}
    {s t : RTm I Γ l (.lab (.arr Loc))}
    (d : TypedEquation (RuleCorrespondence.baseSpecs ℕ) (HeapTypicality.effects ℕ)
      L.wk s.wk t.wk (.arr Loc (inputs vs) φ)) :
    TypedEquation (RuleCorrespondence.baseSpecs ℕ) (HeapTypicality.effects ℕ)
      L s t (.arr Loc (hidden (inputs vs)) φ) :=
  ex (BaseStructure.heapSubst ℕ) d ⟨_, cover vs⟩

def three : Fin 3 → Tm sig .pure [] Word := fun i => numT i.val

theorem codeAt (i : Fin 3) : Heap.single (7 : ℕ) (.num i.val) ∈ (inputs three).sat (((), Val.num i.val), 7) := by
  have h := sample three () 7 i
  change Heap.single (7 : ℕ) (.num i.val) ∈ (inputs three).sat (((), (model ℕ).val (Γ := []) (numT i.val) ()), 7) at h
  rwa [val_numT] at h

private theorem witnessAt (i : Fin 3) (v : Val ℕ)
    (p : Heap.single (7 : ℕ) (.num i.val) ∈ (inputs three).sat (((), v), 7)) : v = .num i.val := by
  obtain ⟨j, eq, h⟩ := p
  have g : i.val = j.val := same ⟨_, emp, emp, join_comm (join_emp _), by rw [← eq]; exact join_comm (join_emp _)⟩
  change v = (model ℕ).val (Γ := []) (numT j.val) () at h
  rwa [val_numT, ← g] at h

/-- The earlier two-expression test cannot cover this very same predicate. -/
theorem needsThree : ¬ ∃ y z : Val ℕ,
    ∀ i : Fin 3, Heap.single (7 : ℕ) (.num i.val) ∈ (inputs three).sat (((), y), 7) ∨
      Heap.single (7 : ℕ) (.num i.val) ∈ (inputs three).sat (((), z), 7) := by
  rintro ⟨y, z, h⟩
  have each (i : Fin 3) := (h i).imp (witnessAt i y) (witnessAt i z)
  have a := each 0
  have b := each 1
  have c := each 2
  grind

theorem noView : ¬ WitnessViews.HasView (inputs three) := by
  have minimal : Antichain (hidden (inputs three)) := by
    rintro ⟨γ, x⟩ p f w ⟨_, i, rfl, _⟩ ⟨_, j, rfl, _⟩ h
    have e := same ⟨_, f, emp, join_comm h, join_comm (join_emp _)⟩
    rw [e] at h
    exact join_cancel (join_comm h) (join_comm (join_emp _))
  have one : OneOrbit (inputs three) := by
    rintro γ x w y z ⟨i, rfl, h⟩ ⟨j, eq, k⟩
    have e : i.val = j.val := same ⟨_, emp, emp, join_comm (join_emp _), by rw [← eq]; exact join_comm (join_emp _)⟩
    have e' := Fin.ext e
    subst j
    exact ⟨1, one_smul _ _, one_smul _ _, one_smul _ _, (one_smul _ _).trans (h.trans k.symm)⟩
  intro h
  have impossible := WitnessViews.symmetry_bound h one minimal (codeAt 0) (codeAt 0)
    (by
      change supp (𝔸 := ℕ) (Val.num 0 : Val ℕ) ∩ supp (Val.num 0 : Val ℕ) ⊆ supp ()
      rw [Val.supp_num]
      simp) (by simp [supp_punit])
  change supp (𝔸 := ℕ) (7 : ℕ) ⊆ supp () at impossible
  simp [supp_name, supp_punit] at impossible

/-- Pullback on the whole product would add names during replacement.
Two extra aliases already violate the support side condition. -/
theorem offDiagonal :
    let z : I.ty Aliases := (0, 1, 2)
    ¬ supp (𝔸 := ℕ) ((), z) ⊆ supp ((), I.val (project [] .loc) ((), z)) := by
  have p : (model ℕ).val (project [] .loc) ((), (0, 1, 2)) = (0 : ℕ) := by
    simp only [project, Model.val]
    rfl
  change ¬ supp (𝔸 := ℕ) ((), ((0 : ℕ), (1 : ℕ), (2 : ℕ))) ⊆
    supp ((), (model ℕ).val (project [] .loc) ((), (0, 1, 2)))
  rw [p]
  change ¬ supp (𝔸 := ℕ) ((), ((0 : ℕ), (1 : ℕ), (2 : ℕ))) ⊆ supp ((), (0 : ℕ))
  intro sub
  have h := sub (x := 1) (by simp [supp_prod, supp_name, supp_punit])
  simp [supp_prod, supp_name, supp_punit] at h

/-- Increasing the size of the finite list cannot cover this family.
The obstruction concerns specialization only. -/
def infiniteCodes : Assn I [Loc, Word] where
  sat δ := {w | ∃ n, w = Heap.single δ.2 (.num n) ∧ δ.1.2 = Val.num n}
  smul_mem π δ w h := by
    obtain ⟨i, rfl, e⟩ := h
    exact ⟨i, Heap.smul_single .., congrArg (π • ·) e⟩

private def value (v : Val ℕ) : ℕ :=
  match v with
  | .name _ => 0
  | .num n => n

theorem infiniteMissed (es : List (Tm sig .pure [] Word)) :
    ∃ n, Heap.single (0 : ℕ) (.num n) ∈ (uncovered infiniteCodes es).sat ((), 0) := by
  let f (e : Tm sig .pure [] Word) := value (I.val e ())
  obtain ⟨n, h⟩ := Infinite.exists_notMem_finset (es.map f).toFinset
  refine ⟨n, ⟨.num n, n, rfl, rfl⟩, ?_⟩
  rintro e he ⟨p, q, g, _, j⟩
  rw [fiber_at] at g
  obtain ⟨i, rfl, t⟩ := g
  have a : i = n := same ⟨_, q, emp, join_comm j, join_comm (join_emp _)⟩
  change I.val e () = Val.num i at t
  have fe : f e = n := (congrArg value t).trans a
  exact h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, fe⟩))

/-- The clashing alternative can use the same number on a separate
cell. Every finite list therefore leaves a live component. -/
theorem numberCore (es : List (Tm sig .pure [] Word)) :
    ∃ n, Heap.single (0 : ℕ) (.num n) ∈ (Table.core infiniteCodes es).sat ((), 0) := by
  obtain ⟨n, p, miss⟩ := infiniteMissed es
  let w := Heap.single (0 : ℕ) (.num n)
  let q := Heap.single (1 : ℕ) (.num n)
  have j : Join w q (Heap.union w q) := ⟨by simp [w, q, Heap.single_dom], rfl⟩
  have a : w ∈ infiniteCodes.sat (((), .num n), 0) := ⟨n, rfl, rfl⟩
  have b : q ∈ infiniteCodes.sat (((), .num n), 1) := ⟨n, rfl, rfl⟩
  refine ⟨n, ⟨p, fun e he => ⟨p, w, ⟨p, miss e he⟩, .refl⟩⟩, ?_, ?_⟩
  · exact ⟨p, w, .inl ⟨_, a, 1, Nat.one_ne_zero, q, b, _, q, w, join_comm j, j⟩, .refl⟩
  · exact ⟨p, w, ⟨p, 1, Nat.one_ne_zero, q, ⟨_, b⟩, _, q, w, join_comm j, j⟩, .refl⟩

end SSA.WitnessElimination.Client
