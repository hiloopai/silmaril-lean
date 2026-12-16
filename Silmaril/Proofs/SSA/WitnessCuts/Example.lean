module

public import Silmaril.SSA.WitnessCuts.Example.Defs
import Silmaril.Proofs.SSA.WitnessCuts.Scope

public noncomputable section
namespace SSA.WitnessCuts.Example.Proofs
open SSA.Std Ref BasePreservation.Escape BaseStructure RecordDerivations Conservativity.Sequential
open Silmaril.SSA.RestrictiveExits.Sequential (Admits lift_unit heap_grades)

variable (P Q : Assn I [Addr])

private abbrev send (v : Tm sig .pure [Addr, Addr] Addr) : RTm I [Addr] Ret (.lab Ret) :=
  .lam (.app .stoup v)

private theorem forward : Outer RecordRule (.eqLab exit.wk (send (.var .z)) (send (.var (.s .z))) (handler P)) := by
  let H := (Assn.eqTop (I := I) (Γ := [Addr]) (.var .z)).and P.wk
  have call (v : Tm sig .pure [Addr, Addr] Addr) : Proven (.reg .part exit.wk.wk (.app .stoup v) H Fx.none) :=
    (Der.app (𝓔 := HeapTypicality.effects ℕ) (P := .top) (ε := Fx.none) (Der.stoup (L := exit.wk.wk)) v (Fx.one_le _)).conseq
      (fun _ _ _ => trivial)
  have eq : Proven (.eqReg exit.wk.wk (.app .stoup (.var .z)) (.app .stoup (.var (.s .z))) H) := by
    simpa [RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Proven] using
      (Der.rewrite (P := H) (v := .var .z) (w := .var (.s .z)) (.app .stoup (.var .z))
        (fun γ ⟨_, h⟩ => by simpa [Assn.eqTop, Assn.pure, Model.val, Model.var] using h.1) (call _) (call _))
  exact Outer.step (.congLam (.eqReg eq)) trivial

private theorem backward : Outer RecordRule (.eqLab exit.wk (send (.var (.s .z))) .stoup (handler P)) := by
  have k : Proven (.lab .part exit.wk .stoup (handler P)) :=
    .subLab .stoup (.arr (fun _ _ _ => trivial) (Fx.one_le _))
  have a := (BasePreservation.Endpoints.label (fun _ _ _ _ b => b) (forward P).derive).1
  have eq : Outer RecordRule (.eqLab exit.wk (send (.var .z)) .stoup (handler P)) :=
    Outer.step (Step.arrEta (t := .stoup) (Outer.lab a) (Outer.lab k)) trivial
  exact Outer.step (.transLab (Outer.step (.symmLab (forward P)) trivial) eq) trivial

private theorem check : Admits (specs ℕ) .unit ((handler P).prod (entry P)) (embed I (round [Addr])) (entry P) := by
  intro γ x w h
  refine ⟨(), (), SepAlg.emp, w, rfl, ?_, SepAlg.join_comm (SepAlg.join_emp w)⟩
  rintro y _ _ rfl _ j
  rw [SepAlg.join_func j (SepAlg.join_comm (SepAlg.join_emp w))]
  cases y <;> simp only [Silmaril.SSA.RestrictiveExits.Sequential.wp, embed, Model.val, Model.var, first]
  · exact ⟨by simpa [entry, Assn.eq, Assn.eqTop, Assn.pure, first, Model.val, Model.var] using h.1, h.2⟩
  · exact h

private theorem typed : Proven (.lab .part ((handler P).prod (entry P)) (embed I (round [Addr])) (entry P)) :=
  (BasePreservation.Endpoints.label (fun _ _ _ _ a => a)
    (lift_unit (heapSubst ℕ) (heap_order ℕ) heap_grades (.refl _) (check P))).1

private theorem wire : Path .independent (handler P) .stoup .stoup (handler P) :=
  .independent ⟨.stoup, rfl⟩ ⟨.stoup, rfl⟩ (.record (Outer.step (.reflLab (.lab .stoup)) trivial))

private theorem start : Path structureOfCut exit.wk left.wk middle (entry P) :=
  .fix (.slet (.record (forward P)) (wire P)) (.refl (typed P))

private theorem finish : Path structureOfCut exit.wk middle right.wk (entry P) := by
  have h := LEqv.slet_beta .stoup (round [Addr])
  rw [LTm.ssubst_stoup] at h
  exact .fix (.slet (.record (backward P)) (wire P))
    (.record (record_of_leqv (M := entry P) h.symm (typed P)))

theorem cut : Path structureOfCut exit.wk left.wk right.wk (entry (P.and Q)) :=
  .trans ((start P).sub (.arr (fun _ _ h => ⟨h.1,h.2.1⟩) (Fx.le_refl _)))
    ((finish Q).sub (.arr (fun _ _ h => ⟨h.1,h.2.2⟩) (Fx.le_refl _)))

theorem hidden : Proven (.eqLab exit left right (entry (P.and Q)).ex) := by
  have a : Nonallocating left :=
    ⟨.fix (.slet (.lam (.app .stoup (.var .z))) .stoup) (round []),
      by simp [round, ConcurrentSyntax.Within], rfl⟩
  have b : Nonallocating right :=
    ⟨.fix (.slet .stoup .stoup) (.slet .stoup (round [])),
      by simp [round, ConcurrentSyntax.Within], rfl⟩
  exact (cut P Q).ex (a.clients _) (b.clients _)

theorem uses_witness : ¬ Omits middle := by
  intro h
  obtain ⟨v, e⟩ := (WitnessCuts.Proofs.of_slet (WitnessCuts.Proofs.of_fix h).1).1
  have ret (n : ℕ) : v.den () (0 : ℕ) = Tree.ret n := by
    have d := congrArg (fun r : RTm I [Addr] Ret (.lab Ret) => r.den ((),n) (0 : ℕ)) e
    rw [RTm.den_wk] at d
    simpa only [RTm.den, Model.val, Model.var] using d
  exact Nat.zero_ne_one (Tree.ret_inj ((ret 0).symm.trans (ret 1)))

theorem domain (x : ℕ × ℕ) (w : Heap ℕ) :
    w ∈ (entry P).ex.at () x ↔ w ∈ P.sat ((),x.1) := by
  rw [LTyR.at_ex]
  change (∃ y : ℕ, I.val (Γ := [Arg, Addr]) (first (.var .z)) (((), y), x) =
    I.val (Γ := [Arg, Addr]) (.var (.s .z)) (((), y), x) ∧ w ∈ P.sat ((), y)) ↔ _
  simp [first, Model.val, Model.var]

end SSA.WitnessCuts.Example.Proofs
