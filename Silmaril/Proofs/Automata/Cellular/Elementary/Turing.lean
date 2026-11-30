module

public import Silmaril.Automata.Cellular.Elementary.Thms
public import Mathlib.Computability.TuringMachine.ToPartrec

public section

namespace Silmaril.Automata.Cellular.Elementary.Proofs

open Encodable

private def rule110Formula (x : Bool × Bool × Bool) : Bool :=
  (x.2.1 || x.2.2) && !(x.1 && x.2.1 && x.2.2)

private theorem primrec_rule110Formula : Primrec rule110Formula := by
  unfold rule110Formula
  have hleft : Primrec (fun x : Bool × Bool × Bool => x.1) := Primrec.fst
  have hcenter : Primrec (fun x : Bool × Bool × Bool => x.2.1) := Primrec.fst.comp Primrec.snd
  have hright : Primrec (fun x : Bool × Bool × Bool => x.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.and.comp (Primrec.or.comp hcenter hright)
    (Primrec.not.comp (Primrec.and.comp (Primrec.and.comp hleft hcenter) hright))

/-- Extend the output for the tail with the cell from the first complete triple. -/
private def stepWindowCons (x : Bool × List Bool × List Bool) : List Bool :=
  bif (x.2.1[1]?).isSome then
    rule110Formula (x.1, x.2.1.getI 0, x.2.1.getI 1) :: x.2.2
  else []

private theorem primrec_stepWindowCons : Primrec stepWindowCons := by
  have htail : Primrec (fun x : Bool × List Bool × List Bool => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hvalue : Primrec (fun x : Bool × List Bool × List Bool =>
      rule110Formula (x.1, x.2.1.getI 0, x.2.1.getI 1)) :=
    primrec_rule110Formula.comp (Primrec.fst.pair
      ((Primrec.list_getI.comp htail (Primrec.const 0)).pair
        (Primrec.list_getI.comp htail (Primrec.const 1))))
  have hfull : Primrec (fun x : Bool × List Bool × List Bool => (x.2.1[1]?).isSome) :=
    Primrec.option_isSome.comp (Primrec.list_getElem?.comp htail (Primrec.const 1))
  unfold stepWindowCons
  exact Primrec.cond hfull
    (Primrec.list_cons.comp hvalue (Primrec.snd.comp Primrec.snd)) (Primrec.const [])

private theorem stepWindow_eq_rec (cells : List Bool) :
    (cells.rec (motive := fun _ => List Bool) [] fun a tail ih => stepWindowCons (a, tail, ih)) =
      stepWindow (localRule rule110) cells := by
  induction cells with
  | nil => rfl
  | cons a cells ih =>
    change stepWindowCons (a, cells, _) = _
    rw [ih]
    cases cells with
    | nil => simp [stepWindowCons, stepWindow]
    | cons b cells =>
      cases cells with
      | nil => simp [stepWindowCons, stepWindow]
      | cons c rest =>
        change rule110Formula (a, b, c) :: _ = _
        simp [stepWindow, rule110Formula, rule110_local]

private theorem primrec_stepWindow_rule110 : Primrec (stepWindow (localRule rule110)) :=
  (Primrec.list_rec (f := id) (g := fun _ => []) (h := fun _ x => stepWindowCons x)
    Primrec.id (Primrec.const []) (primrec_stepWindowCons.comp Primrec.snd).to₂).of_eq stepWindow_eq_rec

private theorem evolveWindow_succ_last (n : Nat) (cells : List Bool) :
    evolveWindow (localRule rule110) (n + 1) cells =
      stepWindow (localRule rule110) (evolveWindow (localRule rule110) n cells) := by
  induction n generalizing cells with
  | zero => rfl
  | succ n ih => exact ih (stepWindow (localRule rule110) cells)

theorem primrec_evolveWindow_rule110 : Primrec₂ (evolveWindow (localRule rule110)) := by
  refine (Primrec.nat_rec' Primrec.fst Primrec.snd
    (primrec_stepWindow_rule110.comp (Primrec.snd.comp Primrec.snd)).to₂).of_eq ?_
  intro ⟨time, cells⟩
  induction time with
  | zero => rfl
  | succ time ih =>
    change stepWindow (localRule rule110) _ = _
    rw [ih, evolveWindow_succ_last]

open Turing.PartrecToTM2

theorem tm2_evolveWindow_rule110 :
    ∃ code : Turing.ToPartrec.Code,
      (∀ (time : Nat) (cells : List Bool),
        StateTransition.eval (Turing.TM2.step tr) (init code [encode (time, cells)]) =
          Part.some (halt [encode (evolveWindow (localRule rule110) time cells)])) ∧
      @Turing.TM2.Supports _ _ _ _ ⟨trNormal code Cont'.halt⟩ tr (codeSupp code Cont'.halt) := by
  let input (n : Nat) := (decode (α := Nat × List Bool) n).getD (0, [])
  have hinput : Primrec input :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const (0, []))
  let evalEncoded (n : Nat) :=
    encode (evolveWindow (localRule rule110) (input n).1 (input n).2)
  have heval : Primrec evalEncoded :=
    Primrec.encode.comp (primrec_evolveWindow_rule110.comp
      (Primrec.fst.comp hinput) (Primrec.snd.comp hinput))
  obtain ⟨code, hcode⟩ := Turing.ToPartrec.Code.exists_code
    (Nat.Partrec'.of_prim (heval.comp (Primrec.vector_head (n := 0))))
  refine ⟨code, ?_, tr_supports code Cont'.halt⟩
  intro time cells
  let v : List.Vector Nat 1 := ⟨[encode (time, cells)], rfl⟩
  rw [tr_eval]
  change halt <$> code.eval v.val = _
  rw [hcode v]
  have hdecode : input (encode (time, cells)) = (time, cells) := by
    simp only [input, encodek, Option.getD_some]
  change Part.some (halt [evalEncoded (encode (time, cells))]) = _
  simp only [evalEncoded, hdecode]

end Silmaril.Automata.Cellular.Elementary.Proofs
