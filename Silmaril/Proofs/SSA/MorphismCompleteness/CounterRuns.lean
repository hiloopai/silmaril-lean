module

public import Silmaril.SSA.MorphismCompleteness.Counter
import Silmaril.SSA.Conservativity.Thms

/-! One-state observations of Neel Krishnaswami's nominal machine. -/

public section

namespace Silmaril.SSA.MorphismCompleteness.Counter.Proofs

open _root_.SSA Ref Nom
open scoped Conservativity.Uniformity

theorem machine : model.mach.Equivariant ∧ model.mach.NoInvent ∧
    NomSepAlg.W1 ℕ PUnit ∧ NomSepAlg.W2 ℕ PUnit :=
  ⟨Conservativity.Uniformity.machine.1, Conservativity.Uniformity.machine.2.1,
   Conservativity.Uniformity.machine.2.2.2⟩

theorem valid (f : sig.EOp) : (specs.sp f).Valid (specs.fresh f) :=
  Conservativity.Uniformity.valid f

theorem sound {e : EffAlg model} {j : Judg model e} (d : Der specs e j) : j.Valid :=
  d.sound machine.1 machine.2.1 machine.2.2.1 machine.2.2.2 valid (fun _ _ _ _ h => h.elim)

theorem equiv : model.M.Equivariant := Machine.withGhost_equivariant machine.1
theorem noInvent : model.M.NoInvent := Machine.withGhost_noInvent machine.2.1 machine.2.2.1

theorem discrete (π : FinPerm ℕ) (A : sig.Ty) (x : model.ty A) : π • x = x := by
  induction A with
  | base | unit => rfl
  | zero => exact x.elim
  | prod _ _ a b => exact Prod.ext (a x.1) (b x.2)
  | sum _ _ a b =>
    cases x with
    | inl x => exact congrArg Sum.inl (a x)
    | inr x => exact congrArg Sum.inr (b x)

theorem empty_env (Γ : Ctx sig) (γ : model.env Γ) : supp (𝔸 := ℕ) γ = ∅ := by
  apply Finset.subset_empty.mp
  apply supp_subset
  intro π _
  induction Γ with
  | nil => rfl
  | cons A _ ih => exact Prod.ext (ih γ.1) (discrete π A γ.2)

variable {Γ : Ctx sig} {l k : sig.LTy} {γ : model.env Γ}
    {A D : sig.Ty} {x y : model.ty A} {a b : model.T (model.ty A)}

theorem empty_val (x : model.ty A) : supp (𝔸 := ℕ) x = ∅ :=
  Finset.subset_empty.mp (supp_subset (fun π _ => discrete π A x))

theorem label_sup (t : RTm model Γ l (.lab k)) (γ : model.env Γ) :
    FunSupports (↑(∅ : Finset ℕ) : Set ℕ) (t.den γ) := by
  simpa only [empty_env Γ γ] using t.funSupports_den γ

theorem reg_sup (r : RTm model Γ l .reg) (γ : model.env Γ) :
    Supports (↑(∅ : Finset ℕ) : Set ℕ) (r.den γ) := by
  simpa only [empty_env Γ γ] using r.supports_den γ

theorem same_value {B C : Finset ℕ} {u v : PUnit.{1}}
    (eq : Res.mk B (x,u) = Res.mk C (y,v)) : x = y := by
  obtain ⟨π, he, _⟩ := Res.mk_eq_mk.mp eq
  exact (discrete π A x).symm.trans (congrArg Prod.fst he)

theorem ret (x y : model.ty A) : Returns (.ret x) y ↔ x = y := by
  constructor
  · rintro ⟨B, h⟩
    obtain ⟨_, rfl, _⟩ := model.M.exits_ret_iff.mp h
    rfl
  · rintro rfl
    exact ⟨∅, .ret ..⟩

theorem bind {X : Type} [Nominal ℕ X] {c : model.T X} {f : X → model.T (model.ty A)}
    {s : Finset ℕ} (hc : Supports (↑s : Set ℕ) c)
    (hf : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) f) (y : model.ty A) :
    Returns (c.bind f) y ↔ ∃ x, Returns c x ∧ Returns (f x) y := by
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨_, x, _, _, _, _, p, q, _, he⟩ := h.of_bind equiv hc ∅
    obtain rfl := same_value he
    exact ⟨x, ⟨_, p⟩, ⟨_, q⟩⟩
  · rintro ⟨x, ⟨_, p⟩, _, q⟩
    exact ⟨_, p.bind hf (Finset.disjoint_empty_right _) q⟩

theorem post {P : Set PUnit} {Q : Set (model.ty A × PUnit)} (d : model.M.Triple a P Q)
    (hp : PUnit.unit ∈ P) (h : Returns a x) : (x, PUnit.unit) ∈ Q := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, _, _, _, he, _, _, _, hy⟩ := (d _ hp .unit .unit trivial).2 _ _ _ h
  obtain rfl := same_value he
  exact hy

theorem transfer {P : Set PUnit} {Q : Set (model.ty A × PUnit)} (d : model.M.Triple a P Q)
    (eq : model.M.Agree a b P) (hp : PUnit.unit ∈ P) (h : Returns a x) : Returns b x := by
  obtain ⟨B, h⟩ := h
  have hr := (Machine.out_eq_iff.mp (eq _ hp .unit .unit trivial)).2 (d _ hp .unit .unit trivial).1
  obtain ⟨_, _, _, hy, he⟩ := (hr.1 _).mp ⟨B, _, _, h, rfl⟩
  obtain rfl := same_value he
  exact ⟨_, hy⟩

/-- Reachability between recursive calls, including zero rounds. -/
abbrev Star {X : Type} (R : X → X → Prop) := Relation.ReflTransGen R

variable {f : model.ty A → model.T (model.ty D ⊕ model.ty A)}
    {x : model.ty A} {z : model.ty D}

theorem rounds (hf : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) f) :
    Returns (Tree.dagger f x) z ↔
      ∃ a, Star (fun p q => Returns (f p) (.inr q)) x a ∧ Returns (f a) (.inl z) := by
  constructor
  · rintro ⟨_, h⟩
    have small : ∅ ∪ supp (𝔸 := ℕ) x ⊆ ∅ := by rw [empty_val x, Finset.empty_union]
    obtain ⟨_, _, _, p, e⟩ := h.rounds equiv hf small
    obtain rfl := same_value e
    clear h small e
    generalize eq : f x = c at p
    generalize hw : PUnit.unit = w at p
    induction p generalizing x with
    | done q _ => exact ⟨x, .refl, _, eq ▸ q⟩
    | next q _ _ ih =>
      obtain ⟨u, r, t⟩ := ih rfl rfl
      exact ⟨u, r.head ⟨_, eq ▸ q⟩, t⟩
  · rintro ⟨a, h, p⟩
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rw [Tree.dagger_fix]
      exact ⟨_, p.choose_spec.bind hf.resume (Finset.disjoint_empty_right _) (.ret ..)⟩
    | head q _ ih =>
      rw [Tree.dagger_fix]
      exact ⟨_, q.choose_spec.bind hf.resume (Finset.disjoint_empty_right _) ih.choose_spec⟩

end Silmaril.SSA.MorphismCompleteness.Counter.Proofs
