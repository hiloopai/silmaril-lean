module

public import Silmaril.Proofs.SSA.ReturningRecords.Cuts
import Silmaril.SSA.BasePreservation.Tightening.Thms
public import Silmaril.SSA.BaseRuleRepair.Records.Defs
import Silmaril.SSA.BaseRecordEquality.Meet.Thms
import Silmaril.SSA.RuleCorrespondence.Labels

/-! As in RecordSaturation.Heap, weaken only the endpoint typings.
Reconstruct the equation at each entry from the returning-path theorem. -/

public section
namespace SSA.ReturningRecords.Proofs

open Ref SSA.Std Nom HeapTypicality BaseStructure BaseRuleRepair
open Silmaril.SSA.AssertionCompleteness (realize fragment)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}
  {A : sig.Ty} {L : LTyR (model N) Γ l} {M Y : LTyR (model N) Γ k}
  {t u : Lbl sig Γ l k}

theorem total (d : D N (.lab .tot L (realize (model N) t) M)) : ReturnsOn t M := by
  rintro γ x ⟨w, hw⟩
  have h := (sound d γ x).1
  obtain ⟨hd, hb⟩ := h.2 w hw _ w (SepAlg.join_emp w)
  exact ⟨w, hw, Machine.exists_exit (Machine.withGhost_noInvent noInvent Heap.w1)
    (((realize (model N) t).funSupports_den γ).apply x)
    (h.1 w hw _ w (SepAlg.join_emp w)).1 hb hd⟩

private theorem program_ren {p : sig.CTy} (r : LTm sig Γ l p) (ρ : Ren Γ Δ) :
    HeapProgram (r.ren ρ) ↔ HeapProgram r := by
  induction r generalizing Δ <;> simp_all only [HeapProgram, fragment, LTm.ren]

private abbrev jump (v : Lbl sig Γ l (.arr A)) : Reg sig (A :: Γ) l := .app v.wk (.var .z)

private theorem jump_real (v : Lbl sig Γ l (.arr A)) :
    realize (model N) (jump v) = .app (realize (model N) v).wk (.var .z) :=
  congrArg (fun t => RTm.app t (.var .z)) (ren_real v Ren.wk)

private theorem jump_den (v : Lbl sig Γ l (.arr A)) (γ : (model N).env Γ) (x : (model N).ty A) :
    (realize (model N) (jump v)).den (γ,x) = (realize (model N) v).den γ x := by
  rw [jump_real, RTm.den, RTm.den_wk, Model.val_var]
  rfl

private theorem enter {P : Assn (model N) (A :: Γ)} {v : Lbl sig Γ l (.arr A)}
    (d : D N (.lab .part L (realize (model N) v) (.arr A P .none))) :
    D N (.reg .part L.wk (realize (model N) (jump v)) P Fx.none) := by
  rw [← embedded] at d
  have h := mono (R' := NoReplace) (BasePreservation.Tightening.regular_lab d) (fun _ a => a.2)
  have hw := toDer (weaken (heapSubst N) (by simp [NoReplace]) (by simp [NoReplace]) (fun h => h rfl) h A)
  rw [jump_real, ← embedded]
  refine .conseq (.app hw (.var .z) (Fx.le_refl _)) ?_
  rintro ⟨γ, x⟩ w hx
  change w ∈ P.sat (γ, (model N).val (.var .z) (γ, x))
  rwa [Model.val_var]

theorem of_bare (ht : HeapProgram t) (hu : HeapProgram u)
    (a : D N (.lab .part L (realize (model N) t) (M.set .none)))
    (b : D N (.lab .part L (realize (model N) u) (M.set .none)))
    (ret : ReturnsOn t M)
    (eq : ∀ γ x w, w ∈ M.at γ x →
      (model N).M.out ((realize (model N) t).den γ x) w =
        (model N).M.out ((realize (model N) u).den γ x) w) :
    D N (.eqLab L (realize (model N) t) (realize (model N) u) M) := by
  induction M with
  | top => exact (Der.topEta a .top).transLab (Der.topEta b .top).symmLab
  | prod K J f g =>
    apply BaseRecordEquality.record_ext a b
    · exact f (t := .fst t) (u := .fst u) ht hu a.fst b.fst
        (fun γ x => ret γ (.inl x)) (fun γ x => eq γ (.inl x))
    · exact g (t := .snd t) (u := .snd u) ht hu a.snd b.snd
        (fun γ x => ret γ (.inr x)) (fun γ x => eq γ (.inr x))
  | arr A P φ =>
    have d := enter a
    have e := enter b
    have hr : ReturnsFrom (jump t) P := by
      rintro ⟨γ,x⟩ h
      rw [jump_den]
      exact ret γ x h
    have he : Agrees (jump t) (jump u) P := by
      rintro ⟨γ,x⟩ w h
      rw [jump_den, jump_den]
      exact eq γ x w h
    have j := decides (r := jump t) (s := jump u)
      ((program_ren t Ren.wk).mpr ht) ((program_ren u Ren.wk).mpr hu) d e hr he
    rw [jump_real] at d e
    rw [jump_real, jump_real] at j
    exact (arrow_ext a b d e j).effEqLab rfl rfl

theorem meet (ht : HeapProgram t) (hu : HeapProgram u) (ret : ReturnsOn t (M.meet Y))
    (d : TypedEquation (specs N) (effects N) L (realize (model N) t) (realize (model N) u) M)
    (e : TypedEquation (specs N) (effects N) L (realize (model N) t) (realize (model N) u) Y) :
    TypedEquation (specs N) (effects N) L (realize (model N) t) (realize (model N) u) (M.meet Y) := by
  have a := BaseRecordEquality.set_none_meet M Y ▸ d.left.meet e.left
  have b := BaseRecordEquality.set_none_meet M Y ▸ d.right.meet e.right
  have eq := RuleCorrespondence.label_meet_iff.mpr ⟨sound d.equation, sound e.equation⟩
  exact ⟨a, b, of_bare ht hu a b ret (fun γ x w hw => eq.2.2 γ x w hw _ w (SepAlg.join_emp w))⟩

private theorem set_hidden (B : LTyR (model N) (A :: Γ) k) : (B.set .none).ex = B.ex.set .none := by
  induction B <;> simp only [LTyR.ex, LTyR.set, *]

theorem ex {B : LTyR (model N) (A :: Γ) k} (ht : HeapProgram t) (hu : HeapProgram u)
    (ret : ReturnsOn t B.ex)
    (d : TypedEquation (specs N) (effects N) L.wk (realize (model N) t).wk (realize (model N) u).wk B) :
    TypedEquation (specs N) (effects N) L (realize (model N) t) (realize (model N) u) B.ex := by
  have h := set_hidden B
  have a := h ▸ d.left.exLab
  have b := h ▸ d.right.exLab
  have eq := RuleCorrespondence.label_ex_iff.mpr (sound d.equation)
  exact ⟨a, b, of_bare ht hu a b ret (fun γ x w hw => eq.2.2 γ x w hw _ w (SepAlg.join_emp w))⟩

end SSA.ReturningRecords.Proofs
