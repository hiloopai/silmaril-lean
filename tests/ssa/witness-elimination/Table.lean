module

public import Silmaril.SSA.WitnessElimination.Table.Thms
public import Silmaril.SSA.WitnessElimination.Combined.Thms
public import Silmaril.SSA.WitnessViews.Examples.Thms
public import Silmaril.SSA.RuleCorrespondence.HeapRules

/-! Independent tests of the component reduction in Neel Krishnaswami's
base calculus. See `NOTICES/KrishnaswamiSSA`. -/

public noncomputable section
namespace SSA.WitnessElimination.Table.Client
open Ref SSA.Std RecordSaturation SepAlg Nom WitnessPackets.Fresh
open RuleCorrespondence BaseRuleRepair HeapTypicality

abbrev I := model ℕ
abbrev Word : sig.Ty := .base .val

/-- Every number is its own key. At a pointer input any other
pointer is admitted. These cases share the empty heap. -/
def both : Assn I [Word, Word] where
  sat δ := {w | w = emp ∧ ((∃ n, δ.2 = Val.num n ∧ δ.1.2 = Val.num n) ∨
    ∃ a b : ℕ, δ.2 = Val.name a ∧ δ.1.2 = Val.name b ∧ a ≠ b)}
  smul_mem π _ _ h := by
    refine ⟨(congrArg (π • ·) h.1).trans (NomSepAlg.smul_emp π), ?_⟩
    rcases h.2 with ⟨n, x, y⟩ | ⟨a, b, x, y, ne⟩
    · exact .inl ⟨n, congrArg (π • ·) x, congrArg (π • ·) y⟩
    · exact .inr ⟨_, _, congrArg (π • ·) x, congrArg (π • ·) y, fun e => ne (π.injective e)⟩

private theorem key {x y : Val ℕ} {w : Heap ℕ} (h : w ∈ both.sat (((), y), x)) (n : ℕ) :
    x = .num n ↔ y = .num n := by
  rcases h.2 with ⟨i, e, f⟩ | ⟨a, b, e, f, _⟩
  · rw [show x = _ from e, show y = _ from f]
  · simp [show x = _ from e, show y = _ from f]

theorem noNumber (es : List (Tm sig .pure [] Word)) (n : ℕ) (w : Heap ℕ) :
    w ∉ (core both es).sat ((), .num n) := by
  rintro ⟨_, ⟨_, p, clash, _⟩, _⟩
  rcases clash with ⟨y, h, z, ne, q, g, _⟩ | ⟨y, h, z, ne, q, g, _⟩
  · exact ne ((key g n).mpr ((key h n).mp rfl))
  · exact ne (((key g n).mp rfl).trans ((key h n).mp rfl).symm)

private theorem exampleAt {a b : ℕ} (h : a ≠ b) : emp ∈ both.sat (((), .name b), .name a) :=
  ⟨rfl, .inr ⟨a, b, rfl, rfl, h⟩⟩

/-- The key is not reversible on the whole domain. -/
theorem live : emp ∈ (core both []).sat ((), .name 0) := by
  have p := exampleAt (a := 0) (b := 2) (by decide)
  have q := exampleAt (a := 1) (b := 2) (by decide)
  have a : emp ∈ (hidden both).sat ((), .name 0) := ⟨_, p⟩
  have z : (Val.name 1 : Val ℕ) ≠ .name 0 := by simp
  exact ⟨⟨a, by simp⟩,
    ⟨a, emp, .inl ⟨_, p, _, z, emp, q, emp, emp, emp, join_emp _, join_emp _⟩, .refl⟩,
    ⟨a, emp, ⟨a, _, z, emp, ⟨_, q⟩, emp, emp, emp, join_emp _, join_emp _⟩, .refl⟩⟩

/-- Specialization followed by a fresh cell, without component
reduction, fails at some numeral for every list. -/
theorem notPending (es : List (Tm sig .pure [] Word)) : ¬ Outside (pending both es) := by
  let value (v : Val ℕ) := match v with
    | .num n => n
    | .name _ => 0
  let f (e : Tm sig .pure [] Word) := value (I.val e ())
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (es.map f).toFinset
  have p : emp ∈ (hidden both).sat ((), .num n) := ⟨.num n, rfl, .inl ⟨n, rfl, rfl⟩⟩
  have q : emp ∈ (hidden (pending both es)).sat ((), .num n) := by
    rw [pending_ex]
    refine ⟨p, fun e he => ⟨p, emp, ⟨p, ?_⟩, .refl⟩⟩
    rintro ⟨w, _, z, _⟩
    rw [fiber_at] at z
    have h := (key z n).mp rfl
    exact hn (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, congrArg value h⟩))
  intro out
  obtain ⟨y, h, no⟩ := out () (.num n) emp q
  have eq := (key h.1 n).mp rfl
  apply no
  change supp (𝔸 := ℕ) (y : Val ℕ) ⊆ _
  rw [eq, Val.supp_num]
  exact Finset.empty_subset _

theorem printed {l : sig.LTy} {L : LTyR I [] l} {t u : RTm I [] l (.lab (.arr Word))} {φ : Fx}
    (d : TypedEquation (baseSpecs ℕ) (effects ℕ) L.wk t.wk u.wk (.arr Word both φ)) :
    TypedEquation (baseSpecs ℕ) (effects ℕ) L t u (.arr Word (hidden both) φ) := by
  apply fresh_on_core (T := baseSpecs ℕ) d (baseCode .val) [] 0
  rintro ⟨⟩ x w h
  obtain ⟨y, rfl, _⟩ := h.1.1
  cases x with
  | num n => exact (noNumber [] n emp h).elim
  | name a =>
    have b : a ≠ a + 1 := by omega
    refine ⟨⟨.name (a + 1), exampleAt b, ?_⟩, ?_⟩
    · change ¬ supp (𝔸 := ℕ) (Val.name (a + 1)) ⊆ supp (((), Val.name a), (emp : Heap ℕ))
      simp [supp_prod, supp_punit, NomSepAlg.supp_emp, Val.supp_name]
    · have e : WitnessPackets.externalNames (N := ℕ) (Γ := []) (A := Word) () (.name a) emp = ∅ := by
        change supp (𝔸 := ℕ) (emp : Heap ℕ) \ _ = ∅
        simp [NomSepAlg.supp_emp]
      classical
      have sub : exceptions both () (.name a) emp ⊆ WitnessPackets.externalNames
          (N := ℕ) (Γ := []) (A := Word) () (.name a) emp := Finset.filter_subset _ _
      simpa [e] using Finset.card_le_card sub

/-- Instantiate at distinct handlers and an unrestricted exit. -/
theorem projection :
    let L := LTyR.arr (I := I) (Γ := []) Word .top .one
    TypedEquation (baseSpecs ℕ) (effects ℕ) L (.fst (.pair .stoup .top)) .stoup
      (.arr Word (hidden both) .none) := by
  have a : Der (baseSpecs ℕ) (effects ℕ)
      (.lab .part (.arr Word .top .one) .stoup (.arr Word both .none)) :=
    Der.stoup.subLab (.arr (fun _ _ _ => trivial) (Fx.one_le _))
  exact printed ⟨(a.pair .top).fst, a, .andBeta1 ((a.pair .top).fst) a⟩

-- A released example in which the witness is an owned address.
open WitnessViews.Unlinked
open WitnessViews.Cycle (Loc)

theorem ownedRemains (es : List (Tm sig .pure [] Loc)) : core loose es = hidden loose := by
  apply Assn.ext
  rintro ⟨γ, x⟩
  ext w
  refine ⟨fun p => p.1.1, fun p => ⟨⟨p, ?_⟩, unchanged.symm ▸ p, p, w, same_heap _ p, .refl⟩⟩
  intro e _
  have h := supp_cons_val (I := model ℕ) e γ
  change supp (𝔸 := ℕ) (γ, ((model ℕ).val e γ : ℕ)) = supp γ at h
  rw [supp_prod, supp_punit, supp_name, Finset.empty_union] at h
  exact (Finset.singleton_ne_empty _ h).elim

theorem ownedCannotSupply : ¬ ∃ Z, Enough loose Z := by
  intro ok
  have h := (enough_iff.mp ok).1
  obtain ⟨y, ⟨_, eq⟩, no⟩ := h () 0 (Heap.single 1 (.num 0)) ⟨1, admitted (by decide)⟩
  apply no
  change Heap.single 1 (.num 0) = Heap.single (y : ℕ) (.num 0) at eq
  change supp (𝔸 := ℕ) (y : ℕ) ⊆ supp (((), (0 : ℕ)), Heap.single 1 (.num 0))
  rw [eq, supp_prod, supp_name, Finset.singleton_subset_iff]
  apply Finset.mem_union_right
  apply Heap.dom_subset_supp
  simp [Heap.single_dom]

end SSA.WitnessElimination.Table.Client
