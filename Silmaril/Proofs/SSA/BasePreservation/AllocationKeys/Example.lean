module

public import Silmaril.Proofs.SSA.BasePreservation.AllocationKeys.Comparison

/-! Concrete total program. The temporary pointer and observed footprint
can name the added parameter, though no owned key may do so. -/

public section
namespace SSA.BasePreservation.AllocationKeys.Proofs.Overwrite
open Ref SSA.Std Nom SepAlg BaseStructure Standard Escape AllocationKeys.Overwrite

variable (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) {Γ : Ctx sig}

theorem mem (γ : (model N).env Γ) (x y : N) (w : Heap N) :
    w ∈ (footprint N Γ).sat ((γ, x), y) ↔ y = x ∧ ∃ v, w = Heap.single y v := by
  change y = (model N).val (Γ := Addr :: Γ) (.var .z) (γ, x) ∧ w ∈ (ptAny (Γ := Addr :: Addr :: Γ) (.var .z)).sat ((γ, x), y) ↔ _
  rw [mem_ptAny, Std.val_var_z, Std.val_var_z]

theorem fixed : FixedKeys (footprint N Γ) := by
  rintro ⟨⟨γ, x⟩, y⟩ p q hp hq
  obtain ⟨_, _, rfl⟩ := (mem N γ x y p).mp hp
  obtain ⟨_, _, rfl⟩ := (mem N γ x y q).mp hq
  simp only [Heap.single_dom]

private theorem functional (δ : (model N).env (Addr :: Γ)) : ((footprint N Γ).fam δ).Functional :=
  fun _ _ _ _ _ _ _ _ _ h u => h.1.trans u.1.symm

theorem check : Check false (code N k).c :=
  ⟨rfl, rfl, rfl, Bool.noConfusion, .inr ⟨fixed N, Bool.noConfusion, trivial⟩⟩

theorem hidden (γ : (model N).env []) : IsolatedCell.Hidden (code N k).Q γ := by
  let σ := Subst.ofRen (Ren.wk (Γ := []) (A := Addr))
  let y := Classical.choice (inferInstance : Nonempty N)
  have h := IsolatedCell.allocation_blind N k y
  rw [IsolatedCell.detects_iff σ ((), y) (IsolatedCell.allocateOnly N k).uniquePost] at h
  exact Classical.byContradiction fun e => h (.inr e)

private theorem adapt : (program N [] k).wk (A := Addr) = program N [Addr] k := by
  simp only [program, RTm.wk, RTm.ren, Tm.ren, Weakening.ptr, numT]
  congr 4

  refine Assn.ext fun ⟨⟨⟨δ, a⟩, x⟩, y⟩ => Set.ext fun w => ?_
  change w ∈ (footprint N [Addr]).sat
    ((model N).renEnv Ren.wk.lift.lift.lift (((δ, a), x), y)) ↔ _
  rw [Model.renEnv_lift, Model.renEnv_lift, mem, mem]

local notation "E" => HeapTypicality.effects N
variable {U : Assn (model N) (.unit :: Γ)}

private theorem overwrite (all : ∀ γ y, Heap.single y (.num k) ∈ U.sat (γ, ())) :
    let v : Tm sig .pure (Addr :: Γ) (.prod Addr (.base .val)) := .pair (.var .z) (numT k)
    Proven (.reg .tot (LTyR.arr .unit U .one).wk (.op .write v (.app .stoup .unit))
      (ptAny (.var .z)) (grade false)) := by
  intro v
  let L := (LTyR.arr .unit U .one).wk (A := Addr)
  have d : Proven (.reg .tot L (.op .write v (.app .stoup .unit))
      ((((specs N).sp .write).preAt v .unit).star .emp) (Fx.detNb.both .one)) := by
    refine .op (f := SEOp.write) (L := L) (𝓔 := E) (ε := Fx.one) v .unit
      (.conseq (.app (𝓔 := E) (ε := Fx.one) .stoup .unit (Fx.le_refl _)) ?_)
    rw [write_postAt]
    rintro ⟨⟨γ, y⟩, _⟩ w ⟨p, _, hp, rfl, j⟩
    rw [join_func j (join_emp p)]
    change p ∈ (pt (Γ := Addr :: Γ) (.var .z) (numT k)).sat (γ, y) at hp
    rw [mem_pt, val_numT, Std.val_var_z] at hp
    subst p
    exact all γ y
  rw [write_preAt, star_emp] at d
  exact .subEffectReg d ⟨Bool.noConfusion, Bool.noConfusion, fun _ => ⟨trivial, trivial⟩⟩

private theorem total (all : ∀ γ y, Heap.single y (.num k) ∈ U.sat (γ, ())) :
    Proven (.reg .tot (.arr .unit U .one) (program N Γ k) .emp (grade false)) := by
  let L := LTyR.arr .unit U .one
  let v := Weakening.ptr (Γ := Addr :: Γ) .z
  let P := footprint N (Addr :: Γ)
  apply Keys.pick
  refine Der.conseq (P := (((specs N).sp .alloc).preAt v .unit).star .emp) ?_
    (fun _ w h => ⟨w, emp, h, rfl, join_emp w⟩)
  refine .subEffectReg (.op (f := SEOp.alloc) (Sg := specs N) (L := L.wk) (𝓔 := E) (ε := grade false) v .unit ?_)
    ⟨Bool.noConfusion, Bool.noConfusion, fun _ => ⟨trivial, trivial⟩⟩
  refine Der.conseq (P := (P.subst (.var .z)).star .emp) ?_ ?_
  · refine .subEffectReg (.observe (𝓔 := E) (ε := grade false) (.var .z) (functional N) ?_)
      ⟨Bool.noConfusion, Bool.noConfusion, fun _ => ⟨trivial, trivial⟩⟩
    let X : Assn (model N) (.unit :: Addr :: Addr :: Γ) :=
      U.map (fun δ => (δ.1.1.1, δ.2)) (fun _ _ => rfl)
    refine .conseq (overwrite N k (U := X) ?_) ?_
    · intro γ y
      exact all _ y
    · rintro ⟨⟨γ, x⟩, y⟩ w ⟨⟨p, _, hp, rfl, j⟩, he⟩
      rw [join_func j (join_emp p)]
      change y = (model N).val (.var .z) (γ, x) at he
      subst y
      exact hp.2
  · rintro ⟨γ, x⟩ w ⟨p, u, hp, hu, j⟩
    refine ⟨p, u, ?_, hu, j⟩
    change p ∈ P.sat ((γ, x), (model N).val (.var .z) (γ, x))
    rw [Std.val_var_z]
    exact (mem N γ x x _).mpr ⟨rfl, _, hp⟩

theorem trial : Proven (ProtectedNames.trial (code N k)) := by
  let X : Assn (model N) [.unit, Addr] :=
    (freshExit (code N k).Q).map (fun δ => (δ.1.1, δ.2)) (fun _ _ => rfl)
  have h : ∀ γ a, Heap.single a (.num k) ∈ X.sat (γ, ()) := by
    intro γ a
    change Heap.single a (.num k) ∈ (freshExit (code N k).Q).sat (γ.1, ())
    refine (freshExit_iff _ _ _).mpr ⟨a, ?_, ?_⟩
    · rw [Weakening.empty_support]; exact Finset.notMem_empty _
    · change Heap.single a (.num k) = Heap.single a ((model N).val (numT k) γ.1)
      rw [val_numT]
  have t := total N k h
  rw [← adapt] at t
  exact .conseq (.subEffectReg t ⟨False.elim, False.elim, fun _ => trivial⟩) (fun _ _ a => a.1)

end SSA.BasePreservation.AllocationKeys.Proofs.Overwrite
