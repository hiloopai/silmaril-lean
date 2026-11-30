module

public import Silmaril.Computability.BusyBeaver.Uniform.Bootstrap.Defs
public import Mathlib.Computability.Reduce
import Silmaril.Proofs.Computability.BusyBeaver.Uniform.Bootstrap
import Silmaril.Proofs.Computability.BusyBeaver.Uniform.Evaluation
import Silmaril.Proofs.Computability.BusyBeaver.Uniform.PartrecInput
import Silmaril.Proofs.Computability.BusyBeaver.Uniform.PostTuring

public section

namespace Silmaril.Computability.BusyBeaver.TableCode.Proofs

open Turing Turing.PartrecToTM2

private def mainTrack (mark : Bool) (a : Γ') : TM2to1.Γ' K' (fun _ => Γ') :=
  (mark, Function.update (fun _ => none) K'.main (some a))

private theorem trInit_markedNat (n : Nat) :
    TM2to1.trInit (Γ := fun _ => Γ') K'.main (trList [markedNat n]) =
      mainTrack true .cons :: List.replicate (n + 1) (mainTrack false .bit1) := by
  rw [trList_markedNat]
  have h : (List.replicate (n + 1) Γ'.bit1 ++ [Γ'.cons]).reverse =
      Γ'.cons :: List.replicate (n + 1) Γ'.bit1 := by simp [List.reverse_append]
  unfold TM2to1.trInit
  rw [h]
  change mainTrack true .cons :: (List.replicate (n + 1) Γ'.bit1).map (mainTrack false) = _
  rw [List.map_replicate]

private theorem fixed_tm0_body (c : ToPartrec.Code) :
    ∃ (b : TableCode) (start marker digit : Nat),
      start < b.1 + 1 ∧ marker < b.2.1 + 1 ∧ digit < b.2.1 + 1 ∧
      ∀ n, (∃ k, b.runFrom (init start ((marker :: List.replicate (n + 1) digit) ++ [0])) k = none) ↔
        (c.eval [markedNat n]).Dom := by
  let _ : Inhabited Λ' := ⟨trNormal c Cont'.halt⟩
  let _ : Fintype K' := Fintype.ofList [.main, .rev, .aux, .stack] (fun k => by cases k <;> simp)
  let m := TM2to1.tr tr
  let s1 := TM2to1.trSupp tr (codeSupp c Cont'.halt)
  let s0 := TM1to0.trStmts m s1
  have hs1 : TM1.Supports m s1 := TM2to1.tr_supports tr (tr_supports c Cont'.halt)
  have hs0 : TM0.Supports (TM1to0.tr m) ↑s0 := TM1to0.tr_supports m hs1
  obtain ⟨b, start, sym, hstart, hsym, hrun⟩ := tm0_body (TM1to0.tr m) s0 hs0
  refine ⟨b, start, sym (mainTrack true .cons), sym (mainTrack false .bit1), hstart,
    hsym _, hsym _, ?_⟩
  intro n
  let l := trList [markedNat n]
  have htape : (TM2to1.trInit (Γ := fun _ => Γ') K'.main l).map sym =
      sym (mainTrack true .cons) :: List.replicate (n + 1) (sym (mainTrack false .bit1)) := by
    rw [show l = trList [markedNat n] from rfl, trInit_markedNat]
    simp
  rw [← htape, hrun, TM1to0.tr_eval]
  have hmid : (TM1.eval m (TM2to1.trInit K'.main l)).Dom ↔ (TM2.eval tr K'.main l).Dom :=
    TM2to1.tr_eval_dom tr K'.main l
  refine hmid.trans ?_
  have hinit : TM2.init K'.main l = PartrecToTM2.init c [markedNat n] := by
    change TM2.Cfg.mk (some (trNormal c Cont'.halt)) none
      (Function.update (fun _ => []) K'.main l) =
      TM2.Cfg.mk (some (trNormal c Cont'.halt)) none (K'.elim l [] [] [])
    congr 1
    funext k
    cases k <;> rfl
  change (StateTransition.eval (TM2.step tr) (TM2.init K'.main l)).Dom ↔ _
  rw [hinit, PartrecToTM2.tr_eval]
  rfl

private theorem word_prim (marker digit : Nat) :
    Primrec fun n => marker :: List.replicate (n + 1) digit := by
  have h : Primrec fun n => List.replicate (n + 1) digit :=
    (Primrec.list_map (Primrec.list_range.comp Primrec.succ) (Primrec₂.const digit)).of_eq
      fun n => by simp
  exact Primrec.list_cons.comp (Primrec.const marker) h

theorem uniform_halting_reduction :
    ManyOneReducible (fun p : Nat.Partrec.Code × Nat => (p.1.eval p.2).Dom) TableCode.Halts := by
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code
    (Nat.Partrec'.part_iff₁.mpr interpret_partrec)
  obtain ⟨b, start, marker, digit, hstart, hmark, hdigit, hbody⟩ := fixed_tm0_body c
  let word := fun n => marker :: List.replicate (n + 1) digit
  let index := fun p : Nat.Partrec.Code × Nat => Nat.pair (Encodable.encode p.1) p.2
  have hindex : Primrec index := Primrec₂.natPair.comp
    (Primrec.encode.comp Primrec.fst) Primrec.snd
  refine ⟨fun p => b.load start (word (index p)),
    ((load_prim b start).comp ((word_prim marker digit).comp hindex)).to_comp, ?_⟩
  intro p
  let n := index p
  have hvalid : ∀ a ∈ word n, a < b.2.1 + 1 := by
    intro a h
    rcases List.mem_cons.mp h with rfl | h
    · exact hmark
    · rw [List.eq_of_mem_replicate h]
      exact hdigit
  have hc' : (c.eval [markedNat n]).Dom ↔ (p.1.eval p.2).Dom := by
    have h := hc (List.Vector.cons (markedNat n) List.Vector.nil)
    change c.eval [markedNat n] = (interpret (markedNat (Nat.pair (Encodable.encode p.1) p.2))).map _ at h
    rw [h, interpret_code]
    rfl
  exact (halts_iff_blocked _).trans
    ((load_halt_iff b start (word n) (by simp [word]) hstart hvalid).trans
      ((hbody n).trans hc')) |>.symm

theorem halting_reduction (arg : Nat) :
    ManyOneReducible (fun c : Nat.Partrec.Code => (c.eval arg).Dom) TableCode.Halts := by
  obtain ⟨f, hf, he⟩ := uniform_halting_reduction
  exact ⟨fun c => f (c, arg), hf.comp (Computable.id.pair (Computable.const arg)),
    fun c => he (c, arg)⟩

end Silmaril.Computability.BusyBeaver.TableCode.Proofs
