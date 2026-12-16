module

public import Silmaril.SSA.QuotientIteration.Thms

/-! Match representatives on the image of a supported state map. -/

public section

namespace Silmaril.SSA.QuotientIteration.Proofs

open _root_.SSA Nom SepAlg PoolBisim
open scoped ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
    {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)}
    {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

open Function

-- Use the original representative off the image. On the image the
-- chosen preimage is immaterial, so the extension has finite support.
omit [Infinite 𝔸] in
private theorem adm_extend {f : X → FsTree 𝔸 (thrSigF 𝔸 F S) Y}
    {g : Z → FsTree 𝔸 (thrSigF 𝔸 F S) Y} {t : Z → X}
    (hf : FsTree.Adm f) (hg : FsTree.Adm g) (ht : FsFun 𝔸 t) (same : FactorsThrough g t) :
    FsTree.Adm (extend t g f) := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨s, hs⟩ := hg
  obtain ⟨v, hv⟩ := ht
  refine ⟨d ∪ s ∪ v, ?_⟩
  intro π fix x
  have fv : ∀ a ∈ v, π a = a := fun a ha => fix a (by simp [ha])
  change π • (extend t g f x).val = (extend t g f (π • x)).val
  by_cases hx : ∃ z, t z = x
  · obtain ⟨z, rfl⟩ := hx
    rw [hv π fv, same.extend_apply, same.extend_apply]
    exact hs π (fun a ha => fix a (by simp [ha])) z
  · have outside : ¬ ∃ z, t z = π • x := by
      rintro ⟨z, eq⟩
      refine hx ⟨π⁻¹ • z, ?_⟩
      rw [← hv π⁻¹ (fun a ha => FinPerm.inv_apply_of_fixes (fv a ha)), eq, inv_smul_smul]
    rw [extend_apply' _ _ _ hx, extend_apply' _ _ _ outside]
    exact hd π (fun a ha => fix a (by simp [ha])) x

variable (H : Hypotheses M sem) (f : Arrow M sem X (Y ⊕ X)) (g : Arrow M sem Z (Y ⊕ Z))
    (t : Z → X) (ht : FsFun 𝔸 t)

theorem dagger_factors {b : Z → FsTree 𝔸 (thrSigF 𝔸 F S) (Y ⊕ Z)} (hb : Lift g.run b)
    (same : Function.FactorsThrough (fun z => FsTree.bind (b z)
      (Sum.elim (fun y => FsTree.ret (Sum.inl y)) fun i => FsTree.ret (Sum.inr (t i)))) t)
    (sq : ∀ z, f.run (t z) = (Arrow.seq H g (Arrow.rename t ht)).run z) (z : Z) :
    (Arrow.dagger H f).run (t z) = (Arrow.dagger H g).run z := by
  let k : Z → FsTree 𝔸 (thrSigF 𝔸 F S) (Y ⊕ X) := fun z => FsTree.bind (b z)
    (Sum.elim (fun y => FsTree.ret (Sum.inl y)) fun i => FsTree.ret (Sum.inr (t i)))
  have liftK : Lift (Arrow.seq H g (Arrow.rename t ht)).run k :=
    Lift.seq H hb (Lift.elim (Lift.pure ..) (Lift.pure ..))
  change FactorsThrough k t at same
  have liftF : Lift f.run (extend t k f.rep) := by
    refine ⟨adm_extend f.rep_spec.1 liftK.1 ht same, fun x => ?_⟩
    by_cases hx : ∃ a, t a = x
    · obtain ⟨a, rfl⟩ := hx
      rw [same.extend_apply, sq]
      exact liftK.2 a
    · rw [extend_apply' _ _ _ hx]
      exact f.rep_spec.2 x
  rw [← ((Lift.dagger H liftF).2 (t z)).2, ← ((Lift.dagger H hb).2 z).2]
  exact congrArg (toPool M sem)
    (FsTree.dagger_unif liftF.1 hb.1 ht (same.extend_apply _) z)

/-- Arbitrary supported state maps are allowed if the square of safe lifts
commutes already in G4. Output equality uses the open-pool quotient. -/
theorem dagger_of_resumption_square
    {f : Arrow M sem X (Y ⊕ X)} {g : Arrow M sem Z (Y ⊕ Z)}
    {a b} (ha : Lift f.run a) (hb : Lift g.run b)
    (t : Z → X) (ht : FsFun 𝔸 t)
    (sq : ∀ z, (M.toRes F H.equivariant H.noInvent H.w1).app (a (t z)) =
      (M.toRes F H.equivariant H.noInvent H.w1).app
        (FsTree.bind (b z)
          (Sum.elim (fun y => FsTree.ret (Sum.inl y)) fun i => FsTree.ret (Sum.inr (t i)))))
    (z : Z) : (Arrow.dagger H f).run (t z) = (Arrow.dagger H g).run z := by
  have la := (Lift.dagger H ha).2 (t z)
  have lb := (Lift.dagger H hb).2 z
  rw [← la.2, ← lb.2]
  exact eq_of_bisim H la.1 lb.1 ((M.resCongr F H.equivariant H.noInvent H.w1).unif
    ha.1 hb.1 ht (fun i => Machine.toRes_eq_iff.mp (sq i)) z)

theorem dagger_pure_right (t : X → X) (ht : FsFun 𝔸 t) (x : X) :
    (Arrow.dagger (Y := Y) H (Arrow.pure (fun z => Sum.inr (t z)) (FsFun.inr.comp ht))).run x =
      toPool M sem (Tree.fs 𝔸 ⊥) := by
  have l := Lift.pure (M := M) (sem := sem) (fun z => (Sum.inr (t z) : Y ⊕ X)) (FsFun.inr.comp ht)
  rw [← ((Lift.dagger H l).2 x).2]
  refine congrArg (toPool M sem) (Subtype.ext ?_)
  rw [FsTree.dagger_val l.1, Tree.fs_val (s := ∅) (fun π _ => Tree.smul_bot π)]
  exact Tree.dagger_silent (next := t) (fun _ => rfl) x

theorem dagger_pure_left (t : X → Y) (ht : FsFun 𝔸 t) (x : X) :
    (Arrow.dagger H (Arrow.pure (fun z => Sum.inl (t z)) (FsFun.inl.comp ht))).run x =
      toPool M sem (FsTree.ret (t x)) := by
  have l := Lift.pure (M := M) (sem := sem) (fun z => (Sum.inl (t z) : Y ⊕ X)) (FsFun.inl.comp ht)
  rw [← ((Lift.dagger H l).2 x).2, FsTree.dagger_fix _ l.1,
    FsTree.ret_bind _ (FsTree.adm_elim FsTree.adm_ret (FsTree.adm_dagger l.1))]
  rfl

end Silmaril.SSA.QuotientIteration.Proofs
