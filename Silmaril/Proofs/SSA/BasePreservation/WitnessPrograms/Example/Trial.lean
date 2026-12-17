module

public import Silmaril.Proofs.SSA.BasePreservation.WitnessPrograms.Example.Route

/-! Convert empty location inhales to generation in the broad comparison.
On the fresh branch the observation law forwards the generated name. -/

public section
namespace SSA.BasePreservation.WitnessPrograms.Example.Proofs
open Nom Ref SSA.Std BaseStructure Standard Escape SepAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
local notation "E" => HeapTypicality.effects N

private theorem avail : (Assn.emp (I := model N) (Γ := Addr :: Γ)).Avail := by
  obtain ⟨a⟩ := Infinite.nonempty N
  exact fun _ w => ⟨a, emp, rfl, w, join_emp w⟩

private theorem plain : Proven (.reg .tot (.arr Addr .emp .one)
    (.inhale Addr .emp (.app .stoup (.var .z)) : RTm (model N) Γ (.arr Addr) .reg) .emp Fx.nbOnly) := by
  let L := LTyR.arr Addr (Assn.emp (I := model N) (Γ := Addr :: Γ)) Fx.one
  let r : RTm (model N) (Addr :: Γ) (.arr Addr) .reg := .app .stoup (.var .z)
  have jump : Proven (.reg .tot L.wk r .emp Fx.one) := .app .stoup (.var .z) (Fx.le_refl _)
  have a := Der.inhaleTotal (𝓔 := E) (L := L) (F := .emp) (ε := Fx.one) avail
    (jump.conseq (fun _ _ ⟨_, _, rfl, rfl, j⟩ => join_func j (join_emp _)))
  have b := Der.new (𝓔 := E) (L := L) (P := .emp) (ε := Fx.one) (jump.conseq (fun _ _ k => k.1))
  exact .subEffectReg (.eqEffectReg a (Generation.head a).2 b.forgetReg)
    ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial⟩⟩

theorem trial : Proven (ProtectedNames.trial (code N)) := by
  refine .conseq (.narrowReg (plain (N := N) (Γ := [Addr])) (.arr ?_ (Fx.le_refl _))) (fun _ _ k => k.1)
  rintro ⟨⟨γ, _⟩, a⟩ w hw
  refine (freshExit_iff (Q := returnedName N []) γ a w).mpr ⟨a, ?_, ?_, hw⟩
  · rw [Weakening.empty_support]
    exact Finset.notMem_empty _
  · change a = (model N).val (Γ := [Addr]) (.var .z) (γ, a)
    rw [Model.val_var]
    rfl

theorem covered : ((code N).P.wk.and .fresh).Entails (input N).ex := by
  rintro ⟨_, x⟩ w ⟨hw, _⟩
  obtain ⟨b, hb⟩ := exists_ne x
  exact ⟨b, (inputs x b w).mpr ⟨hw, hb⟩⟩

theorem restricted : Proven (.reg .tot (Visibility.Example.restricted N).wk (alternate N) (input N) Fx.none) := by
  refine .subEffectReg (.inhaleTotal (𝓔 := E) (ε := Fx.none) avail (.conseq routed ?_)) (Fx.le_none _)
  rintro γ w ⟨_, u, rfl, hu, j⟩
  rwa [join_func j (join_comm (join_emp u))]

theorem equivalent : Proven (.eqReg (.arr Addr .top .one) (code N).c.wk.wk (alternate N) (input N)) := by
  let L := LTyR.arr Addr (Assn.top (I := model N) (Γ := [Addr, Addr, Addr])) Fx.one
  let P := (input N).wk.and (Assn.fresh (A := Addr))
  let r : RTm (model N) [Addr, Addr, Addr] (.arr Addr) .reg := .app .stoup (.var .z)
  have a : Proven (.reg .tot L (.inhale Addr .emp r) (input N) Fx.nbOnly) :=
    .narrowReg (.conseq plain (fun _ _ h => h.1)) (.arr (fun _ _ _ => trivial) (Fx.le_refl _))
  have b : Proven (.reg .tot L (alternate N) (input N) Fx.none) :=
    .narrowReg restricted (.arr (fun _ _ _ => trivial) (Fx.le_refl _))
  have u : Proven (.reg .part L.wk (route N) P Fx.none) :=
    .narrowReg (.conseq routed.forgetReg (fun _ _ h => h.1)) (.arr (fun _ _ _ => trivial) (Fx.le_refl _))
  have k : P.Entails (((test N).subst (.var .z)).star .top) := by
    rintro ⟨⟨⟨_, x⟩, z⟩, y⟩ w ⟨_, hf⟩
    change Disjoint (supp (𝔸 := N) y) (supp (𝔸 := N) ((((), x), z) : (model N).env [Addr, Addr])) at hf
    erw [supp_cons (I := model N) (Γ := [Addr]) (A := Addr) ((), x) z,
      supp_cons (I := model N) (Γ := []) (A := Addr) () x, supp_name x, supp_name y,
      Finset.disjoint_singleton_left] at hf
    have ne : y ≠ x := fun e => hf (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr e)))
    refine ⟨emp, w, ?_, trivial, join_comm (join_emp w)⟩
    change emp ∈ (test N).sat (((((), x), z), y), (model N).val (Γ := [Addr, Addr, Addr]) (.var .z) ((((), x), z), y))
    rw [Model.val_var]
    exact (test_iff x z y y _).mpr ⟨(ite_eq_right ne).symm, rfl⟩
  obtain ⟨_, eq⟩ := Coarse.contract functional k u
  have e : Proven (.eqReg L.wk (route N) r P) := by
    simpa only [route, r, RTm.subst₁, RTm.subst, Tm.subst, Tm.up_pure, Subst.cons] using eq
  exact (Generation.head a).2.transReg ((Der.congNew e.symmReg).transReg (Generation.head b).2.symmReg)

end SSA.BasePreservation.WitnessPrograms.Example.Proofs
