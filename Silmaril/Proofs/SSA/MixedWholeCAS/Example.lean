module

public import Silmaril.SSA.MixedWholeCAS.Example.Defs
import Silmaril.SSA.KrishnaswamiStageSound.RA.Atomic.StageInst.Thms

public section

namespace SSA.MixedWholeCAS.Example.Proofs

open Nom SepAlg RAV RAV.Atomic Designated.RAV.Atomic
open Designated.Ref (CAx CAssn Interpretation subst_sat)
open RunOrder.Ref (CDerOn)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
noncomputable section

local macro "ok" : term => `((⟨by decide, by decide, by decide⟩ : Ref.CRuleD16.NoRoInv _))

theorem eval_zero (γ : (interp A (Counting.IFam A)).env []) :
    (interp A (Counting.IFam A)).val (zero.lg (c := Comp.nil)) γ = Val.num 0 := by
  refine (Interpretation.val_lg _ _ _).trans ?_
  simp only [zero, Interpretation.val]
  rfl

theorem eval_publish (γ : (interp A (Counting.IFam A)).env [loc]) :
    (interp A (Counting.IFam A)).val (publish.lg (c := Comp.nil.c)) γ = (γ.2, Val.num 1) := by
  refine (Interpretation.val_lg _ _ _).trans ?_
  simp only [publish, Interpretation.val]
  rfl

theorem eval_compare (γ : (interp A (Counting.IFam A)).env [tid, loc]) :
    (interp A (Counting.IFam A)).val (compare.lg (c := Comp.nil.c.c)) γ = (γ.1.2, Val.num 1, Val.num 2) := by
  refine (Interpretation.val_lg _ _ _).trans ?_
  simp only [compare, Interpretation.val]
  rfl

theorem eval_answer (γ : (interp A (Counting.IFam A)).env [reply, tid, loc]) :
    (interp A (Counting.IFam A)).val (answer.lg (c := Comp.nil.c.c.c)) γ = (γ.1.1.2, γ.2) := by
  refine (Interpretation.val_lg _ _ _).trans ?_
  simp only [answer, Interpretation.val]
  rfl

private theorem shares (l : A) :
    (half A).assn.sat ((), l) = atE (iThr A) (1/2) l .counter := by
  ext p
  constructor
  · rintro ⟨⟨c, q, f, e⟩, o⟩
    exact ⟨c, q, f, Prod.ext e o⟩
  · rintro ⟨c, q, f, rfl⟩
    exact ⟨⟨c, q, f, rfl⟩, rfl⟩

theorem typed (Ax : CAx (iThr A)) (B : CAssn (iThr A) []) :
    CDerOn (family A) (aEff (iThr A)) Ax (fun _ => Ref.CRuleD16.NoRoInv)
      (.reg .part (.arr result ((whole A).star B.wk) Fx.one) (program A) B Fx.none) := by
  let E := aEff (iThr A)
  let G := family A
  let Q := half A
  let W := B.wk (A := .base Std.SBase.loc)
  let O := Designated.Ref.obsA (iThr A) [.base .loc] Q.lv ∅
  let ε := Fx.both Fx.nbOnly Fx.one
  let δ := Fx.both Fx.none ε
  unfold program
  -- Allocate and put the empty deposit for zero.
  refine CDerOn.subEffectReg ok .part (CDerOn.conseq ok .part
    (CDerOn.op (Sg := G) (𝓔 := E) (f := .inr .allocAt) (F := B) (F' := W)
      (ε := Fx.both Fx.nbOnly (Fx.both ε δ)) ok .part ⟨fun _ => .counter, fun _ _ => rfl⟩ _ .unit
      (fun _ u => iapp_precise _ u) ?_ ?_)
    (fun _ q h => ⟨emp, q, rfl, h, join_comm (join_emp q)⟩)) (Fx.le_none _)
  · rintro γ q ⟨s, t, hs, rfl, hj⟩
    refine ⟨emp, s, ?_, hs, join_comm hj⟩
    change emp ∈ famE (iThr A) Counting.iapp .counter _
    erw [eval_zero (A := A)]
    exact ⟨rfl, rfl⟩
  -- Keep one half beside B; lend the other to the child.
  refine CDerOn.conseq ok .part (CDerOn.fork (𝓔 := E) (ξ := Comp.nil.c)
    (F := Q.assn.star W) (Φ := .top) (φ := Fx.one) (εc := ε) (ε := δ) ok
    (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun γ _ => CASChoiceTyping.tok_precise _ _ _) ?_ ?_) ?_
  case refine_3 =>
    rintro ⟨_, l⟩ q ⟨s, t, hs, ht, hj⟩
    change s ∈ atE (iThr A) 1 l .counter at hs
    erw [CASChoiceTyping.token_split (A := A), ← shares (A := A)] at hs
    obtain ⟨a, b, ha, hb, hab⟩ := hs
    obtain ⟨bt, hbt, h⟩ := join_assoc hab hj
    exact ⟨a, bt, ha, ⟨b, t, hb, ht, hbt⟩, h⟩
  · -- The exchange only needs the child's half.
    refine CDerOn.conseq ok .part (CDerOn.op (Sg := G) (𝓔 := E) (f := .inr .xchg)
      (F := O) (F' := O.wk) (ε := Fx.one) ok .part ⟨fun _ => ⟨1/2, .counter⟩, fun _ _ => rfl⟩
      _ .unit (fun _ => trivial) ?_ ?_) ?_
    · rintro ⟨γ, x⟩ q ⟨s, t, hs, ht, hj⟩
      refine ⟨t, s, ?_, hs, join_comm hj⟩
      change t ∈ famE (iThr A) Counting.iapp .counter x at ht
      change t ∈ famE (iThr A) Counting.iapp .counter _
      erw [eval_publish (A := A)]
      cases x with
      | num n => exact ht
      | name a => exact ht.1.elim
    · refine CDerOn.conseq ok .part (CDerOn.app ok .part
        (CDerOn.stoup ok .part) .unit (Fx.le_refl _)) ?_
      rintro γ q ⟨s, t, hs, ht, hj⟩
      refine (congrArg (q ∈ ·) (subst_sat (T := iThr A) _ _ γ)).mpr ?_
      refine ⟨t, s, ⟨ht.1, ?_⟩, ?_, join_comm hj⟩
      · rw [ht.2]; exact Obs.noConfusion
      · change s ∈ atE (iThr A) (1/2) _ .counter at hs
        erw [eval_publish (A := A)] at hs
        exact (shares (A := A) γ.1.2).symm.subset hs
    · rintro γ q ⟨⟨s, t, hs, ht, hj⟩, -⟩
      refine ⟨t, s, ?_, hs, join_comm hj⟩
      change t ∈ atE (iThr A) (1/2) _ .counter
      erw [eval_publish (A := A)]
      exact (shares (A := A) γ.2).subset ht
  -- Joining returns exactly the half promised by the handle.
  refine CDerOn.join (𝓔 := E) (ξ := Comp.nil.c.c) (Q := Q.wk)
    (F := (Q.assn.star W).wk) (ε := ε) ok ?_
  refine CDerOn.conseq ok .part (CDerOn.op (Sg := G) (𝓔 := E) (f := .inr .cas)
    (F := W.wk) (F' := W.wk.wk) (ε := Fx.one) ok .part
    ⟨fun _ => ⟨1, .counter⟩, fun _ _ => rfl⟩ _ .unit (fun _ => rfl) ?_ ?_) ?_
  · rintro ⟨γ, x⟩ q ⟨s, t, hs, ht, hj⟩
    refine ⟨t, s, ?_, hs, join_comm hj⟩
    cases x with
    | inl _ => exact ht
    | inr _ =>
      change t ∈ famE (iThr A) Counting.iapp .counter _ at ht ⊢
      erw [eval_compare (A := A)] at ht ⊢
      exact ht
  · refine CDerOn.conseq ok .part (CDerOn.app ok .part (CDerOn.stoup ok .part) _ (Fx.le_refl _)) ?_
    rintro γ q ⟨s, t, ⟨hs, _⟩, ht, hj⟩
    refine (congrArg (q ∈ ·) (subst_sat (T := iThr A) _ _ γ)).mpr ⟨s, t, ?_, ht, hj⟩
    change s ∈ atE (iThr A) 1 _ .counter at hs ⊢
    erw [eval_compare (A := A)] at hs
    erw [eval_answer (A := A)]
    exact hs
  · rintro γ q ⟨a, _, ha, ⟨b, t, hb, ht, hbt⟩, h⟩
    obtain ⟨s, hab, hj⟩ := join_assoc' h hbt
    refine ⟨s, t, ?_, ht, hj⟩
    change s ∈ atE (iThr A) 1 _ .counter
    erw [eval_compare (A := A)]
    erw [CASChoiceTyping.token_split (A := A), ← shares (A := A)]
    exact ⟨a, b, ha, hb, hab⟩

theorem compares (V : RA.View A) (m : Mem A) : Exact (start A, Views.init V) m := by
  have h := typed (A := A) (fun _ _ _ _ => False) .emp
  refine region (o := .none) (fun h => h.1 rfl) (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    h () ?_ (cur_emp V) (join_comm (join_emp m))
  rw [erase_emp]
  rfl

end
end SSA.MixedWholeCAS.Example.Proofs
