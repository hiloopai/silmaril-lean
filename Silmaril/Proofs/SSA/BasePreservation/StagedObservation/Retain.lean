module

public import Silmaril.Proofs.SSA.BasePreservation.StagedObservation.Comparison

/-! Ordinary allocations already suffice in the trial. The required
inequality between the two addresses follows from separation. -/

@[expose] public section
namespace SSA.BasePreservation.StagedObservation.Proofs.Retain
open Nom Ref SSA.Std BaseStructure Standard Escape SepAlg StagedObservation.Retain

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k : ℕ}

abbrev Cell (k : ℕ) (x : N) := Heap.single x (.num k)

omit [Infinite N] in
theorem distinct {x y : N} {w : Heap N} (j : Join (Cell k x) (Cell k y) w) : y ≠ x := by
  have h := (Heap.join_iff.mp j).1
  rw [Heap.single_dom, Heap.single_dom, Finset.disjoint_singleton_right, Finset.mem_singleton] at h
  exact h

abbrev Plain (j : Site.J N) := On (specs N) (HeapTypicality.effects N) (fun a => a ≠ .opFresh) j

def dispose (Γ : Ctx sig) : RTm (model N) (Addr :: Γ) (.arr .unit) .reg :=
  .op .free (.var .z) (.app .stoup .unit)

def release (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) (Γ : Ctx sig) :
    RTm (model N) (Addr :: Addr :: Γ) (.arr .unit) .reg :=
  .observe Addr (footprint N k Γ) (dispose _)

noncomputable def second (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) (Γ : Ctx sig) :
    RTm (model N) (Addr :: Γ) (.arr .unit) .reg :=
  .op .alloc (numT k) (release N k Γ)

local notation "E" => HeapTypicality.effects N

theorem freeCell : Plain (N := N) (.reg .tot (.arr .unit .emp .one) (dispose Γ)
    (ptAny (.var .z)) Fx.detNb) := by
  let v : Tm sig .pure (Addr :: Γ) Addr := .var .z
  have a : Plain (.reg .tot (.arr .unit .emp .one) (dispose Γ)
      ((((specs N).sp .free).preAt v .unit).star .emp) (Fx.detNb.both .one)) := by
    refine .op (𝓔 := E) (ε := Fx.one) (f := SEOp.free) (by decide) v .unit ?_
    rw [free_postAt]
    refine .conseq (by decide) (.app (by decide) (.stoup (by decide)) .unit (Fx.le_refl _)) ?_
    exact fun _ _ ⟨_, _, rfl, rfl, j⟩ => join_func j (join_emp emp)
  rw [free_preAt, star_emp] at a
  exact .subEffectReg (by decide) a ⟨False.elim, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩

variable {U : Assn (model N) (.unit :: Addr :: Γ)}

def Allows (k : ℕ) (U : Assn (model N) (.unit :: Addr :: Γ)) : Prop :=
  ∀ (γ : (model N).env Γ) (x y : N), y ≠ x → Cell k y ∈ U.sat ((γ, x), ())

theorem release_type (h : Allows k U) :
    Plain (.reg .tot (LTyR.arr .unit U .one).wk (release N k Γ)
      ((footprint N k Γ).subst (.var (.s .z))) Fx.detNb) := by
  let v : Tm sig .pure (Addr :: Addr :: Γ) Addr := .var (.s .z)
  let P := footprint N k Γ
  have hf : ∀ γ, (P.fam γ).Functional := fun _ _ _ _ _ _ _ _ _ _ a b => a.1.trans b.1.symm
  have d : Plain (.reg .tot (LTyR.arr .unit U .one).wk.wk (dispose (Addr :: Addr :: Γ))
      ((((P.subst v).star .emp).wk).and (Assn.eqTop v)) Fx.detNb) := by
    rw [star_emp]
    let F := ((U.subst .unit).wk (A := Addr)).wk (A := Addr)
    have f := On.frameReg (by decide) (freeCell (N := N) (Γ := Addr :: Addr :: Γ)) F
    refine .conseq (by decide) (.narrowReg (by decide) f (.arr ?_ (Fx.le_refl _))) ?_
    · rintro ⟨_, a⟩ _ ⟨_, q, rfl, hq, j⟩
      rw [join_func (join_comm j) (join_emp q)]
      exact hq
    · rintro ⟨⟨⟨γ, x⟩, z⟩, a⟩ w ⟨⟨hx, y, j⟩, ha⟩
      change a = (model N).val v ((γ, x), z) at ha
      have eq : a = x := ha.trans hx
      change Join (Cell (N := N) k ((model N).val v ((γ, x), z))) (Cell k y) w at j
      change (model N).val v ((γ, x), z) = x at hx
      rw [hx] at j
      rw [eq]
      refine ⟨_, _, ?_, h γ x y (distinct j), j⟩
      rw [mem_ptAny, Std.val_var_z]
      exact ⟨_, rfl⟩
  have a := On.observe (𝓔 := E) (ε := Fx.detNb) (by decide) v hf d
  rw [star_emp] at a
  exact .subEffectReg (by decide) a ⟨False.elim, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩

private theorem allocate (F : Assn (model N) Γ) {r : RTm (model N) (Addr :: Γ) (.arr .unit) .reg}
    {K : LTyR (model N) Γ (.arr .unit)}
    (h : Plain (.reg .tot K.wk r ((pt (.var .z) (numT k)).star F.wk) Fx.detNb)) :
    Plain (.reg .tot K (.op .alloc (numT k) r) F Fx.detNb) := by
  have d : Plain (.reg .tot K (.op .alloc (numT k) r)
      ((((specs N).sp .alloc).preAt (numT k) .unit).star F) (Fx.detNb.both .detNb)) := by
    refine .op (𝓔 := E) (ε := Fx.detNb) (f := SEOp.alloc) (by decide) _ .unit (.conseq (by decide) h ?_)
    rintro ⟨γ, a⟩ w ⟨p, q, hp, hq, j⟩
    change p = Heap.single a ((model N).val (numT k) γ) at hp
    rw [val_numT] at hp
    refine ⟨_, _, ?_, hq, j⟩
    rw [mem_pt, Std.val_var_z, val_numT]
    exact hp
  exact .subEffectReg (by decide) (.conseq (by decide) d (fun _ w t => ⟨emp, w, rfl, t, join_comm (join_emp w)⟩))
    ⟨False.elim, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩

theorem second_type (h : Allows k U) :
    Plain (.reg .tot (.arr .unit U .one) (second N k Γ) (pt (.var .z) (numT k)) Fx.detNb) := by
  apply allocate
  refine .conseq (by decide) (release_type h) ?_
  rintro ⟨⟨γ, x⟩, y⟩ w ⟨p, q, hp, hq, j⟩
  change q ∈ (pt (Γ := Addr :: Γ) (.var .z) (numT k)).sat (γ, x) at hq
  rw [mem_pt, Std.val_var_z, val_numT] at hp hq
  subst p
  subst q
  change w ∈ (footprint N k Γ).sat (((γ, x), y), (model N).val (.var (.s .z)) ((γ, x), y))
  rw [Std.val_var_s, Std.val_var_z]
  exact ⟨rfl, y, join_comm j⟩

theorem program_type {X : Assn (model N) (.unit :: Γ)} (h : ∀ γ y, Cell k y ∈ X.sat (γ, ())) :
    Plain (.reg .tot (.arr .unit X .one) (program N k Γ) .emp Fx.detNb) := by
  apply allocate
  let Z : Assn (model N) (.unit :: Addr :: Γ) := X.map (fun δ => (δ.1.1, δ.2)) (fun _ _ => rfl)
  have a := second_type (U := Z) (fun γ _ y _ => h γ y)
  exact .conseq (by decide) a (fun _ _ ⟨p, _, hp, rfl, j⟩ => by rw [join_func j (join_emp p)]; exact hp)

theorem adapt : (program N k []).wk (A := Addr) = program N k [Addr] := by
  simp only [program, RTm.wk, RTm.ren, Tm.ren, numT]
  congr 3

private theorem admits (γ : (model N).env []) (a : N) :
    Cell k a ∈ (freshExit (code N k).Q).sat (γ, ()) := by
  refine (freshExit_iff _ _ _).mpr ⟨a, ?_, ?_⟩
  · rw [Weakening.empty_support]; exact Finset.notMem_empty _
  · change Cell k a = Heap.single a ((model N).val (numT k) γ)
    rw [val_numT]

theorem trial (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    Plain (ProtectedNames.trial (code N k)) := by
  let X : Assn (model N) [.unit, Addr] :=
    (freshExit (code N k).Q).map (fun δ => (δ.1.1, δ.2)) (fun _ _ => rfl)
  have t := program_type (k := k) (X := X) (fun γ a => admits γ.1 a)
  rw [← adapt] at t
  exact .conseq (by decide) (.subEffectReg (by decide) t ⟨False.elim, False.elim, fun _ => trivial⟩)
    (fun _ _ a => a.1)

private theorem checked (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    AllocationKeys.Check false (stage true (code N k).c) :=
  ⟨Bool.noConfusion, Bool.noConfusion, ⟨Bool.noConfusion, trivial⟩, .inl trivial⟩

private theorem allocated (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    AllocationKeys.Allocated (code N k).P (code N k).Q :=
  AllocationKeys.allocated (p := code N k) (fun γ _ => AllocationKeys.Overwrite.hidden N k γ)

theorem comparison (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    Proven (ProducerTest.fresh (code N k)) :=
  Proofs.comparison (fun h => (h rfl).elim) (allocated N k) (checked N k) (trial N k)

private theorem instanceAt (σ : Subst [] Γ) : (program N k []).subst σ = program N k Γ := by
  simp only [program, RTm.subst, Tm.subst, Subst.lift, Tm.up_pure, numT]
  congr 3
  refine Assn.ext fun ⟨⟨⟨γ, x⟩, y⟩, z⟩ => ?_
  change (footprint N k []).sat ((model N).substEnv σ.lift.lift.lift (((γ, x), y), z)) = _
  rw [Model.substEnv_lift, Model.substEnv_lift, Model.substEnv_lift]
  rfl

theorem specialized (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) (σ : Subst [] Γ) :
    Proven (subst (heapSubst N) (ProducerTest.equation (code N k)) σ) := by
  let X : Assn (model N) (.unit :: []) := freshExit (code N k).Q
  have h : ∀ γ a, Cell k a ∈ (X.substS σ.lift).sat (γ, ()) := by
    intro γ a
    change Cell k a ∈ X.sat ((model N).substEnv (σ.lift (A := .unit)) (γ, ()))
    rw [Model.substEnv_lift]
    exact admits _ _
  have d := program_type h
  rw [← instanceAt σ] at d
  exact Proofs.equation (p := code N k) σ (fun a => (a rfl).elim) (allocated N k) (checked N k) d

end SSA.BasePreservation.StagedObservation.Proofs.Retain
