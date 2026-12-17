module

public import Silmaril.SSA.BasePreservation.ObservationRelay.Example.Defs

/-! Use a two-element variant. The second entry accepts either rank,
and the first uses only the higher one. -/

public section
noncomputable section
namespace SSA.BasePreservation.ObservationRelay.Example.Proofs
open Ref Nom SSA.Std BaseStructure Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

private abbrev Bit : sig.Ty := .sum .unit .unit

private def below (x y : (model N).ty Bit) : Prop := x = .inl () ∧ y = .inr ()

private theorem equivariant (π : FinPerm N) (x y : (model N).ty Bit) (h : below x y) :
    below (π • x) (π • y) := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

private theorem wf : WellFounded (below (N := N)) := by
  refine ⟨fun x => .intro x ?_⟩
  rintro y ⟨rfl, _⟩
  refine .intro _ ?_
  rintro z ⟨_, e⟩
  cases e

private def cell (Γ : Ctx sig) : Assn (model N) (Addr :: Γ) := Coarse.points N .z

private def first (Γ : Ctx sig) : Assn (model N) (Addr :: Bit :: Γ) :=
  (cell (Bit :: Γ)).and ((Assn.eqTop (.inr .unit)).wk)

private def entries (Γ : Ctx sig) : LTyR (model N) (Bit :: Γ) (.prod Key Key) :=
  .prod (.arr Addr (first Γ) .detNb) (.arr Addr (cell (Bit :: Γ)) .detNb)

private theorem body_wk (Γ : Ctx sig) (A : sig.Ty) : (body N Γ).wk (A := A) = body N (A :: Γ) := by
  have e : ((cell (N := N) Γ).wk (A := .unit)).ren (Ren.wk (A := A)).lift.lift = (cell (A :: Γ)).wk := by
    refine Assn.ext fun ⟨⟨⟨γ, y⟩, x⟩, a⟩ => Set.ext fun w => ?_
    change w ∈ (cell Γ).sat ((model N).renEnv (Ren.wk (A := A)).lift.lift (((γ, y), x), a)).1 ↔ _
    rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk]
    change w ∈ (Coarse.points N .z).sat (γ, x) ↔ w ∈ (Coarse.points (Γ := Addr :: A :: Γ) N .z).sat ((γ, y), x)
    rw [Coarse.points_at, Coarse.points_at]
    simp only [Model.var]
  unfold cell at e
  simp only [body, RTm.wk, RTm.ren, Coarse.inspect, e]
  rfl

private theorem program_wk (Γ : Ctx sig) (A : sig.Ty) : (program N Γ).wk (A := A) = program N (A :: Γ) := by
  simp only [program, RTm.wk, RTm.ren, show (body N Γ).ren (Ren.wk (A := A)) = _ from body_wk Γ A]
  rfl

local notation "E" => HeapTypicality.effects N

private theorem loop {Q : Assn (model N) (Coarse.Data :: Γ)}
    (accepts : ∀ γ y, emp ∈ Q.sat (γ, Val.name y)) :
    Proven (.lab .tot (.arr Coarse.Data Q .one) (.fst (.fix .stoup (body N Γ))) (.arr Addr (cell Γ) .detNb)) := by
  let L := LTyR.arr Coarse.Data Q Fx.one
  let M := entries (N := N) Γ
  have d : Proven (.lab .tot (.prod L.wk (M.lower below equivariant)) (body N Γ).wk M) := by
    rw [body_wk]
    apply Der.pair
    · refine .subLab (.snd (.snd .stoup)) (.arr ?_ (Fx.le_refl _))
      rintro ⟨⟨γ, k⟩, x⟩ w ⟨hw, hk⟩
      change k = (model N).val (.inr .unit) γ at hk
      simp only [Model.val] at hk
      refine ⟨.inl (), ⟨rfl, hk⟩, ?_⟩
      change w ∈ (Coarse.points (Γ := Addr :: Bit :: Γ) N .z).sat ((γ, Sum.inl ()), x)
      simpa only [cell, Coarse.points_at, Model.var] using hw
    · refine .sletLab (.fst .stoup) (.lam (𝓔 := E) (ε := Fx.detNb) ?_)
      exact (Coarse.inspect_iff .z (fun _ _ a => a)).mpr (fun γ _ y => accepts γ.1.1 y)
  have t := Der.fixTotal (L := L) below equivariant wf .stoup d
  refine .subLab (.fst t) (.arr ?_ (Fx.le_refl _))
  rintro ⟨γ, x⟩ w hw
  refine ⟨.inr (), ?_, ?_⟩
  · simpa only [cell, Coarse.points_at, Model.var] using hw
  · change Sum.inr () = (model N).val (.inr .unit) γ
    simp only [Model.val]

private theorem program_type {Q : Assn (model N) (Coarse.Data :: Γ)}
    (accepts : ∀ γ y, emp ∈ Q.sat (γ, Val.name y)) :
    Proven (.reg .tot (.arr Coarse.Data Q .one) (program N Γ) .emp Fx.detNb) := by
  let L := LTyR.arr Addr (cell (N := N) Γ) Fx.detNb
  let v : Tm sig .pure (Addr :: Γ) Coarse.Data := Weakening.ptr .z
  have a : Proven (.reg .tot L.wk (.op .alloc v (.app .stoup (.var .z)))
      (((specs N).sp .alloc).preAt v .unit |>.star .emp) (Fx.detNb.both .detNb)) := by
    refine .opFresh (Sg := specs N) (𝓔 := E) (L := L.wk) (f := .alloc) (ε := Fx.detNb) v .unit rfl (.conseq (.app .stoup (.var .z) (Fx.le_refl _)) ?_)
    rintro ⟨⟨γ, y⟩, x⟩ w ⟨⟨p, _, hp, rfl, j⟩, _⟩
    rw [join_func j (join_emp p)]
    change p = Heap.single x ((model N).val (Weakening.ptr .z) (γ, y)) at hp
    rw [Weakening.val_ptr] at hp
    refine (Coarse.points_at _ _ _).mpr ⟨y, ?_⟩
    simpa only [Model.val, Model.var] using hp
  rw [star_emp] at a
  refine .sletReg (loop accepts) (.subEffectReg (.new (𝓔 := E) (ε := Fx.detNb.both .detNb)
    (.conseq a (fun _ _ h => h.1))) ?_)
  exact ⟨False.elim, fun _ => ⟨trivial, trivial, trivial⟩, fun _ => ⟨trivial, trivial, trivial⟩⟩

theorem trial : Proven (ProtectedNames.trial (code N)) := by
  change Proven (.reg .tot (LTyR.arr Coarse.Data (freshExit (Weakening.result N)) .one).wk
    (program N []).wk (Assn.emp.and .fresh) Fx.nbOnly)
  rw [program_wk]
  refine .subEffectReg (.conseq (program_type ?_) (fun _ _ h => h.1)) ⟨False.elim, False.elim, fun _ => trivial⟩
  rintro ⟨γ, _⟩ y
  refine (freshExit_iff (A := Coarse.Data) γ (.name y) emp).mpr ⟨y, ?_, ?_⟩
  · rw [Weakening.empty_support]; exact Finset.notMem_empty _
  · exact (Weakening.result_iff y _ _).mpr ⟨rfl, rfl⟩

end SSA.BasePreservation.ObservationRelay.Example.Proofs
