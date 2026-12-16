module

public import Silmaril.SSA.RecordSaturation.Heap.Defs
public import Silmaril.Proofs.SSA.RecordSaturation.Records
import Silmaril.SSA.BasePreservation.Tightening.Thms
import Silmaril.SSA.TypedCompleteness.Complete.Thms

public section

namespace SSA.RecordSaturation.Proofs

open Ref SSA.Std BaseStructure HeapTypicality BaseRuleRepair
open Conservativity.Sequential (embed)
open Silmaril.SSA.AssertionCompleteness (realize fragment)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
    {l k : sig.LTy} {p : sig.CTy} {A : sig.Ty}
    {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
    {t u : Lbl sig Γ l k}

theorem sound {j : Judg (model N) (effects N)} (d : Der (specs N) (effects N) j) : j.Valid :=
  Der.sound equivariant noInvent Heap.w1 SSA.Std.w2 specs_valid (fun _ _ _ _ h => h.elim) d

private theorem embedded (v : LTm sig Γ l p) : embed (model N) v = realize (model N) v := by
  induction v <;> simp only [embed, realize, *]

private theorem rename (v : LTm sig Γ l p) (ρ : Ren Γ Δ) :
    realize (model N) (v.ren ρ) = (realize (model N) v).ren ρ := by
  induction v generalizing Δ <;> simp only [realize, RTm.ren, LTm.ren, *]

private theorem straight_ren (v : LTm sig Γ l p) (ρ : Ren Γ Δ) : Straight (v.ren ρ) ↔ Straight v := by
  induction v generalizing Δ <;> simp_all only [Straight, LTm.ren, fragment]

private abbrev jump (v : Lbl sig Γ l (.arr A)) : Reg sig (A :: Γ) l := .app v.wk (.var .z)

private theorem realized (v : Lbl sig Γ l (.arr A)) :
    realize (model N) (jump v) = .app (realize (model N) v).wk (.var .z) :=
  congrArg (fun t => RTm.app t (.var .z)) (rename v Ren.wk)

/-- Regularize and weaken the typing only. In particular this
does not attempt to weaken an equality derivation using replacement. -/
private theorem enter {P : Assn (model N) (A :: Γ)} {v : Lbl sig Γ l (.arr A)}
    (d : Der (specs N) (effects N) (.lab .part L (realize (model N) v) (.arr A P .none))) :
    Der (specs N) (effects N) (.reg .part L.wk (realize (model N) (jump v)) P Fx.none) := by
  rw [← embedded] at d
  have h := BasePreservation.Tightening.regular_lab d
  have h' := mono (R' := NoReplace) h (fun _ a => a.2)
  have hw := toDer (weaken (heapSubst N) (by decide) (fun _ => by decide) (fun h => h rfl) h' A)
  rw [realized, ← embedded]
  apply Der.conseq (Der.app hw (.var .z) (Fx.le_refl .none))
  rintro ⟨γ, x⟩ w hx
  change w ∈ P.sat (γ, (model N).val (.var .z) (γ, x))
  rwa [Model.val_var]

/-- Typed C2 compares the two jumps on the owned heap, with no
additional support restriction on the bound argument. -/
theorem of_bare (ht : Straight t) (hu : Straight u)
    (dt : Der (specs N) (effects N) (.lab .part L (realize (model N) t) (M.set .none)))
    (du : Der (specs N) (effects N) (.lab .part L (realize (model N) u) (M.set .none)))
    (eq : ∀ γ x w, w ∈ M.at γ x →
      (model N).M.out ((realize (model N) t).den γ x) w =
        (model N).M.out ((realize (model N) u).den γ x) w) :
    Der (specs N) (effects N) (.eqLab L (realize (model N) t) (realize (model N) u) M) := by
  induction M with
  | top => exact (Der.topEta dt .top).transLab (Der.topEta du .top).symmLab
  | prod K J a b =>
    apply BaseRecordEquality.record_ext dt du
    · exact a (t := .fst t) (u := .fst u) ht hu dt.fst du.fst (fun γ x => eq γ (.inl x))
    · exact b (t := .snd t) (u := .snd u) ht hu dt.snd du.snd (fun γ x => eq γ (.inr x))
  | arr A P φ =>
    have a := enter dt
    have b := enter du
    have e := (TypedCompleteness.Complete.bare_iff (r := jump t) (s := jump u)
      ((straight_ren t Ren.wk).mpr ht) ((straight_ren u Ren.wk).mpr hu) a b).mpr (by
        rintro ⟨γ, x⟩ w hw
        simpa only [realized, RTm.den, Model.val_var, RTm.den_wk] using eq γ x w hw)
    rw [realized] at a b
    rw [realized, realized] at e
    exact (arrow_ext dt du a b e).effEqLab rfl rfl

end SSA.RecordSaturation.Proofs
