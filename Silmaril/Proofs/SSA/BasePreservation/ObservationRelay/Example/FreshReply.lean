module

public import Silmaril.SSA.BasePreservation.ObservationRelay.Example.Defs

/-! Ordinary allocation admits an alias of an old name on the empty heap.
The observation then has no footprint, even with unrestricted exits. -/

public section
namespace SSA.BasePreservation.ObservationRelay.FreshReply.Proofs
open Ref Nom SSA.Std BaseStructure Standard Escape SepAlg

variable (N : Type) [DecidableEq N] [Infinite N]

local notation "E" => HeapTypicality.effects N
private noncomputable abbrev target : LTyR (model N) [Addr] (.arr .unit) := .arr .unit (freshExit (raw N).wk) Fx.one

private theorem typed :
    Proven (.reg .tot (target N).wk (guard N) ((raw N).and .fresh) (Fx.one.both .one)) := by
  let R := (raw N).and Assn.fresh
  let Q := R.wk (A := .unit)
  have h : Proven (.reg .tot (target N).wk (.observe .unit Q (.app .stoup .unit))
      ((Q.subst .unit).star .emp) (Fx.one.both .one)) := by
    refine .observe (𝓔 := E) (ε := Fx.one) .unit (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
      (.conseq (.app .stoup .unit (Fx.le_refl _)) ?_)
    rintro ⟨⟨γ, x⟩, _⟩ w ⟨⟨p, _, ⟨hp, hf⟩, rfl, j⟩, _⟩
    rw [join_func j (join_emp p)]
    apply (freshExit_iff (A := .unit) (Γ := [Addr]) (Q := (raw N).wk) γ () p).mpr
    change Disjoint (supp (𝔸 := N) x) (supp γ) at hf
    rw [supp_name, Finset.disjoint_singleton_left] at hf
    exact ⟨x, hf, hp⟩
  rw [star_emp] at h
  exact h

theorem fresh_reply :
    Proven (.eqReg (.arr .unit .top .one) (guard N) (relay true (guard N)) ((raw N).and .fresh)) :=
  .narrowEq (ObservationRelay.region (typed N)).2 (.arr (fun _ _ _ => trivial) (Fx.le_refl _))

theorem no_raw {K : LTyR (model N) [Addr, Addr] (.arr .unit)}
    {s : RTm (model N) [Addr, Addr] (.arr .unit) .reg} :
    ¬ Proven (.eqReg K (guard N) s (raw N)) := by
  intro h
  let x := Classical.choice (inferInstance : Nonempty N)
  let γ : (model N).env [Addr] := ((), x)
  have hw : Heap.single x ((model N).val (numT 0) γ) ∈ (raw N).sat (γ, x) := rfl
  have d := (Endpoints.region (S := specs N) (fun _ _ _ _ a => a.elim) h).1
  obtain ⟨_, _, _, ⟨_, f⟩, _⟩ := Coarse.has_part d hw
  change Disjoint (supp (𝔸 := N) x) (supp γ) at f
  rw [show supp (𝔸 := N) γ = _ from supp_cons (I := model N) (Γ := []) (A := Addr) () x,
    supp_name, Finset.disjoint_singleton_left] at f
  exact f (Finset.mem_union_right _ (Finset.mem_singleton_self _))

private theorem normalize {s : RTm (model N) [Addr, Addr] (.arr .unit) .reg}
    (a : Proven (.reg .tot (target N).wk s ((raw N).and .fresh) (Fx.one.both .one))) :
    Proven (.eqReg (.arr .unit .top .one) (.op .alloc (numT 0) s) (RTm.specTm .emp (raw N).wk) .emp) := by
  let v := numT (Γ := [Addr]) 0
  have h : Proven (.reg .tot (target N) (.op .alloc v s)
      ((((specs N).sp .alloc).preAt v .unit).star .emp) (Fx.detNb.both (Fx.one.both .one))) := by
    refine .opFresh (𝓔 := E) (ε := Fx.one.both .one) (f := .alloc) v .unit rfl (.conseq a ?_)
    rintro _ _ ⟨⟨p, _, hp, rfl, j⟩, hf⟩
    rw [join_func j (join_emp p)]
    exact ⟨hp, hf⟩
  rw [star_emp] at h
  exact ProducerTest.normalize (ε := Fx.detNb.both (Fx.one.both .one)) (fun _ _ a _ b => a.trans b.symm)
    ⟨fun _ _ _ _ _ a b => a.trans b.symm, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
    ⟨trivial, trivial, trivial⟩ h

theorem whole :
    Proven (.eqReg (.arr .unit .top .one) (program N) (relay true (program N)) .emp) :=
  (normalize N (typed N)).transReg (normalize N (ObservationRelay.region (typed N)).1).symmReg

end SSA.BasePreservation.ObservationRelay.FreshReply.Proofs
