module

public import Silmaril.Proofs.SSA.ReplaceFailure.Probe

/-! The weak allocation contract still gives a pointer in the empty
context. Adapted from BaseStructure.Weakening's store/load argument. -/

@[expose] public noncomputable section
namespace SSA.ReplaceFailure.Proofs
open Ref Nom SepAlg BaseStructure
variable {Γ : Ctx S}

abbrev result := Weakening.result ℕ
abbrev post := ReplaceEndpoints.hidden result

def pointers (Γ : Ctx S) : Assn I (V :: Γ) where
  sat δ := {w | (∃ a, δ.2 = Val.name a) ∧ w = emp}
  smul_mem := by
    rintro π ⟨γ, v⟩ _ ⟨⟨a, rfl⟩, rfl⟩
    exact ⟨⟨π a, rfl⟩, NomSepAlg.smul_emp _⟩

abbrev ptrExit (Γ : Ctx S) : LTyR I Γ (.arr V) := .arr V (pointers Γ) .one

private theorem load (x : Var Γ N) :
    Der sg E (.reg .tot (ptrExit Γ) (Weakening.load x)
      ((Std.pt (.var (.s x)) (.var .z)).star (pointers Γ)).ex
      (Fx.one.both (Fx.detNb.both Fx.one))) := by
  refine .exReg (A := V) ?_
  refine .op (Sg := sg) (𝓔 := E) (f := .read) (ε := Fx.detNb.both Fx.one) (.var (.s x)) (.var .z) ?_
  refine .conseq (.op (𝓔 := E) (f := .free) (ε := Fx.one) (F := pointers (V :: Γ))
    (.var (.s (.s x))) .unit (.conseq (.app .stoup (.var (.s .z)) (Fx.one_le _)) ?_)) ?_
  · rintro γ w ⟨p, q, rfl, hq, j⟩
    rw [join_func j (join_comm (join_emp q))]
    change (∃ a, I.val (.var (.s .z)) γ = Val.name a) ∧ q = emp
    simp only [Model.val, Model.var]
    exact hq
  · rintro γ w ⟨p, q, ⟨hr, hp⟩, hq, j⟩
    change γ.2 = I.val (.var .z) γ.1 at hr
    simp only [Model.val, Model.var] at hr
    refine ⟨p, q, ⟨γ.1.2, ?_⟩, ?_, j⟩
    · change p = Heap.single (I.val (.var (.s x)) γ.1) (I.val (.var .z) γ.1) at hp
      change p = Heap.single (I.val (.var (.s (.s x))) γ) γ.1.2
      simp only [Model.val, Model.var] at hp ⊢
      exact hp
    · change (∃ a, γ.2 = Val.name a) ∧ q = emp
      rw [hr]
      exact hq

theorem issued : Der sg E (.reg .tot (ptrExit Γ) issue .emp Fx.detNb) := by
  let g := Fx.one.both (Fx.detNb.both Fx.one)
  refine .subEffectReg (𝓔 := E) (ε := Fx.detNb.both (Fx.detNb.both g)) ?_
    ⟨False.elim, fun _ => ⟨trivial, trivial, trivial, trivial, trivial⟩, fun _ => ⟨trivial, trivial, trivial, trivial, trivial⟩⟩
  refine .new (𝓔 := E) (ε := Fx.detNb.both g)
    (.conseq (.op (Sg := sg) (𝓔 := E) (f := .alloc) (ε := g) (F := .emp) (Weakening.ptr .z) .unit
      (.conseq (load .z) ?_)) (fun _ w hw => ⟨emp, w, rfl, hw.1, join_comm (join_emp _)⟩))
  rintro ⟨γ, a⟩ w ⟨p, q, hp, rfl, j⟩
  obtain ⟨y, hy⟩ : ∃ y, p = Heap.single a (Val.name y) := by
    rcases hp with h|h
    · change p = Heap.single a (I.val (Weakening.ptr .z) γ) at h
      exact ⟨_, by rwa [Weakening.val_ptr] at h⟩
    · exact h
  refine ⟨.name y, p, emp, ?_, ⟨⟨y, rfl⟩, rfl⟩, j⟩
  change p = Heap.single (I.val (Γ := V :: N :: N :: Γ) (.var (.s .z)) ((γ, a), Val.name y))
    (I.val (Γ := V :: N :: N :: Γ) (.var .z) ((γ, a), Val.name y))
  simpa only [Model.val, Model.var] using hy

theorem issue_type : Der sg E (.reg .tot (.arr V post .one) issue .emp Fx.detNb) := by
  refine issued.narrowReg (.arr ?_ (Fx.le_refl _))
  rintro ⟨⟨⟩, v⟩ _ ⟨⟨a, rfl⟩, rfl⟩
  exact (Standard.freshExit_iff ..).mpr ⟨a, by rw [Weakening.empty_support]; simp,
    (Weakening.result_iff ..).mpr ⟨rfl, rfl⟩⟩

end SSA.ReplaceFailure.Proofs
