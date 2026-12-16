module

public import Silmaril.SSA.WitnessCuts.Binary.Example.Defs
import Silmaril.SSA.BasePreservation.Tightening.Thms

public noncomputable section
namespace SSA.WitnessCuts.Binary.Example.Proofs
open SSA.Std Ref BaseStructure BasePreservation.Escape Conservativity.Sequential RecordDerivations
open Silmaril.SSA.RestrictiveExits.Sequential (Admits lift_unit heap_grades)

private abbrev box (P : Assn I [Addr]) := LTyR.arr Addr P Fx.none

private theorem checked (P : Assn I [Addr]) :
    Admits (specs ℕ) .unit (exit.prod (box P)).wk (embed I run) P := by
  rintro ⟨γ,x⟩ _ w h
  refine ⟨(), (), SepAlg.emp, w, rfl, ?_, SepAlg.join_comm (SepAlg.join_emp w)⟩
  rintro y _ _ rfl _ j
  rw [SepAlg.join_func j (SepAlg.join_comm (SepAlg.join_emp w))]
  cases y <;> simp only [Silmaril.SSA.RestrictiveExits.Sequential.wp, embed, Model.val, Model.var]
  · exact trivial
  · exact h

private theorem call (P : Assn I [Addr]) :
    Proven (.reg .part (exit.prod (box P)).wk (embed I run) P Fx.none) :=
  (BasePreservation.Endpoints.region (fun _ _ _ _ x => x)
    (lift_unit (heapSubst ℕ) (heap_order ℕ) heap_grades (.refl run) (checked P))).1

private theorem fresh (P : Assn I [Addr]) :
    Proven (.reg .part (exit.prod (box P)).wk (.new (embed I run).wk) P Fx.none) := by
  have h := BasePreservation.Tightening.regular_reg (call P)
  have k := (covered_of_noReplace (mono (R' := NoReplace) h (fun _ b => b.2))).weaken Addr
  exact .subEffectReg (.new (𝓔 := HeapTypicality.effects ℕ) (ε := Fx.none) (.conseq (P := P.wk) k (fun _ _ a => a.1))) (Fx.le_none _)

private theorem bodies (P : Assn I [Addr]) :
    Outer RecordRule (.eqLab (.prod exit (box P)) (embed I round) ghost (box P)) :=
  Outer.step (.congLam (.eqReg (Der.newDiscard _ (fresh P) (call P)).symmReg)) trivial

private theorem seeds : Outer RecordRule (.eqLab exit seed .stoup exit) :=
  Outer.step (.andBeta1 (.lab (.fst (.pair .stoup .top))) (.lab .stoup)) trivial

private theorem real (P : Assn I [Addr]) :
    Proven (.lab .part (.prod exit (box P)) (embed I round) (box P)) :=
  .lam (𝓔 := HeapTypicality.effects ℕ) (ε := Fx.none) (call P)

private theorem typed (P : Assn I [Addr]) :
    Proven (.lab .part (.prod exit (box P)) ghost (box P)) :=
  .lam (𝓔 := HeapTypicality.effects ℕ) (ε := Fx.none) (fresh P)

theorem first (n : ℕ) : Path focus exit left right (entry n) :=
  .trans (.fix (.record seeds) (.refl (real _))) (.fix (.refl .stoup) (.record (bodies _)))

private theorem square (P : Assn I [Addr]) : Outer RecordRule (.eqLab (.prod exit exit)
    ((embed I round).ssubst (.pair (.fst .stoup) (.snd .stoup))) ghost (box P)) := by
  have eq := (LEqv.refl round).ssubst (LEqv.pair_eta .stoup)
  rw [LTm.ssubst_stoup] at eq
  have b := record_of_leqv (M := exit) eq.symm (real .top)
  rw [embed_ssubst] at b
  have d := Outer.step (.transLab (Outer.step (.symmLab b) trivial) (bodies .top)) trivial
  exact Outer.step (.subEq d (.arr (fun _ _ _ => trivial) (Fx.le_refl _))) trivial

theorem second (n : ℕ) : Chain focus exit left right (entry n) := by
  have seedOK : Proven (.lab .part exit seed exit) := .fst (.pair .stoup .top)
  have grades (P : Assn I [Addr]) : SubD ((exit.prod (box P)).set .one) (.prod exit (box P)) :=
    .prod (.arr (fun _ _ a => a) (Fx.one_le _)) (.arr (fun _ _ a => a) (Fx.one_le _))
  let P := RecordBasis.Example.cell n
  have sim : Chain focus exit left (.fix seed ghost) (entry n) :=
    .sim (K := exit) (V := exit) (φ := .none) (ψ := .none)
      ((real P).narrowLab (grades P)) ((typed .top).narrowLab (grades .top))
      (.subLab .stoup (.arr (fun _ _ _ => trivial) (Fx.le_refl _)))
      (.fix seedOK (real P)) (.fix seedOK (typed P)) (square P)
  exact .trans sim (.path (.fix (.record seeds) (.refl (typed P))))

theorem merged : Proven (.eqLab exit left right ((entry 0).meet (entry 1))) := by
  have h : Nonallocating (embed I round) := ⟨round, by simp [round, run, ConcurrentSyntax.Within], rfl⟩
  exact (Chain.path (first 0)).meet (second 1) (.fix .record .record (.inl h))

theorem ghost_outside : ¬ Nonallocating ghost := by
  rintro ⟨s, _, e⟩
  cases s <;> simp only [embed, ghost] at e <;> injection e
  rename_i r _ _ _ _ h
  cases r <;> simp only [embed] at h <;> injection h

end SSA.WitnessCuts.Binary.Example.Proofs
