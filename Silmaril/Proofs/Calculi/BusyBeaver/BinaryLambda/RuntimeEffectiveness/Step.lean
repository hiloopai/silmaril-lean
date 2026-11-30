module

import all Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Effectiveness.TermCode
import all Silmaril.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Defs
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Thms

/-! Primitive recursion for the exact leftmost reducer on the certificate encoding. -/

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs

open Cslib.LambdaCalculus.LocallyNameless
open Primrec
open leftmostStep (height search)

attribute [local instance] certificatePrimcodable

private theorem primrec_height : Primrec height :=
  (primrec_termFold (fun (_ : Unit) => height)
    (Primrec₂.const 1) (Primrec₂.const 1)
    (succ.comp (snd.comp snd)).to₂
    (succ.comp (nat_max.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))).to₂
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)).comp
    (const ()) Primrec.id

private theorem primrec_close : Primrec₂ (fun p : Nat × Nat => Untyped.Term.closeRec p.1 p.2 (Var := Nat)) :=
  primrec_contextFold _ (next := fun p => (p.1 + 1, p.2)) ((succ.comp fst).pair snd)
    (primrec_bvar.comp snd).to₂
    (fvar := fun p x => if p.2 = x then .bvar p.1 else .fvar x)
    (ite (Primrec.eq.comp (snd.comp fst) snd) (primrec_bvar.comp (fst.comp fst))
      (primrec_fvar.comp snd)).to₂
    primrec_abs primrec_app (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl)

private theorem mem_fv_iff {x : Nat} {term : LTerm} : x ∈ term.fv ↔ x ∈ freeNames term := by
  induction term <;> simp_all [freeNames]

private theorem fold_max_succ_le (xs : List Nat) (bound : Nat) :
    xs.foldr (fun x n => max (x + 1) n) 0 ≤ bound ↔ ∀ x ∈ xs, x + 1 ≤ bound := by
  induction xs <;> simp_all [max_le_iff]

private theorem primrec_fresh : Primrec (fun t : LTerm => Cslib.fresh t.fv) := by
  refine (list_foldr primrec_freeNames (const 0)
    (nat_max.comp (succ.comp (fst.comp snd)) (snd.comp snd)).to₂).of_eq ?_
  intro term
  change (freeNames term).foldr (fun x n => max (x + 1) n) 0 =
    if hs : term.fv.Nonempty then term.fv.sup' hs id + 1 else 0
  split
  · rename_i hs
    apply Nat.le_antisymm
    · rw [fold_max_succ_le]
      exact fun x hx => Nat.succ_le_succ (Finset.le_sup' id (mem_fv_iff.mpr hx))
    · obtain ⟨x, hx, hmax⟩ := Finset.exists_mem_eq_sup' hs id
      rw [hmax]
      exact (fold_max_succ_le _ _).mp (Nat.le_refl _) x (mem_fv_iff.mp hx)
  · rename_i hs
    apply Nat.le_zero.mp
    rw [fold_max_succ_le]
    exact fun x hx => (hs ⟨x, mem_fv_iff.mpr hx⟩).elim

-- Each recursive call consumes one unit of depth fuel.
private def children (p : Nat × LTerm) : List (Nat × LTerm) :=
  match p.1, p.2 with
  | fuel + 1, .abs body => [(fuel, body.open' (.fvar (Cslib.fresh body.fv)))]
  | fuel + 1, .app fn arg => [(fuel, fn), (fuel, arg)]
  | _, _ => []

private theorem primrec_children : Primrec children := by
  have absChildren : Primrec (fun q : (Nat × LTerm) × LTerm =>
      [(q.1.1 - 1, q.2.open' (.fvar (Cslib.fresh q.2.fv)))]) :=
    list_cons.comp
      ((pred.comp (fst.comp fst)).pair
        (primrec_open.comp ((const 0).pair (primrec_fvar.comp (primrec_fresh.comp snd))) snd))
      (const [])
  have appChildren : Primrec (fun q : (Nat × LTerm) × (LTerm × LTerm) =>
      [(q.1.1 - 1, q.2.1), (q.1.1 - 1, q.2.2)]) :=
    list_cons.comp ((pred.comp (fst.comp fst)).pair (fst.comp snd))
      (list_cons.comp ((pred.comp (fst.comp fst)).pair (snd.comp snd)) (const []))
  refine (ite (Primrec.eq.comp fst (const 0)) (const [])
    (primrec_termCases snd (Primrec₂.const []) (Primrec₂.const [])
      absChildren.to₂ appChildren.to₂)).of_eq ?_
  rintro ⟨fuel, term⟩
  cases fuel <;> cases term <;> rfl

private def collect (p : Nat × LTerm) (answers : List (Option LTerm)) : Option LTerm :=
  if p.1 = 0 then none else
    match p.2 with
    | .abs body =>
      (answers[0]?.join).map fun result => .abs (result.closeRec 0 (Cslib.fresh body.fv))
    | .app fn arg =>
      match fn with
      | .abs body => some (body.open' arg)
      | _ => (answers[0]?.join).elim ((answers[1]?.join).map (.app fn)) (some ∘ (.app · arg))
    | _ => none

private theorem primrec_collect : Primrec₂ collect := by
  let Q := (Nat × LTerm) × List (Option LTerm)
  have answer (i : Nat) : Primrec (fun q : Q => q.2[i]?.join) :=
    option_bind (list_getElem?.comp snd (const i)) Primrec₂.right
  have chooseAbs : Primrec₂ (fun (q : Q) (body : LTerm) =>
      (q.2[0]?.join).map fun result => Untyped.Term.abs (result.closeRec 0 (Cslib.fresh body.fv))) :=
    (option_map ((answer 0).comp fst)
      (primrec_abs.comp (primrec_close.comp
        ((const 0).pair (primrec_fresh.comp (snd.comp fst))) snd)).to₂).to₂
  let A := Q × (LTerm × LTerm)
  let fallback (q : A) : Option LTerm :=
    (q.1.2[0]?.join).casesOn ((q.1.2[1]?.join).map (.app q.2.1))
      (fun fn => some (.app fn q.2.2))
  have fallbackPrim : Primrec fallback :=
    option_casesOn ((answer 0).comp fst)
      (option_map ((answer 1).comp fst) (primrec_app.comp (fst.comp (snd.comp fst)) snd).to₂)
      (option_some.comp (primrec_app.comp snd (snd.comp (snd.comp fst)))).to₂
  have chooseApp : Primrec₂ (fun (q : Q) (p : LTerm × LTerm) =>
      match p.1 with
      | .abs body => some (body.open' p.2)
      | _ => fallback (q, p)) :=
    (primrec_termCases (fst.comp snd) (fallbackPrim.comp fst).to₂
      (fallbackPrim.comp fst).to₂
      (option_some.comp (primrec_open.comp ((const 0).pair (snd.comp (snd.comp fst))) snd)).to₂
      (fallbackPrim.comp fst).to₂).to₂.of_eq (fun _ p => by cases p.1 <;> rfl)
  refine (ite (Primrec.eq.comp (fst.comp fst) (const 0)) (const none)
    (primrec_termCases (snd.comp fst) (Primrec₂.const none) (Primrec₂.const none)
      chooseAbs chooseApp)).to₂.of_eq ?_
  intro p answers
  unfold collect
  split
  · rfl
  · cases p.2 with
    | bvar | fvar | abs => rfl
    | app fn arg =>
      cases fn <;> simp [fallback, Option.elim, Function.comp_def]
      all_goals split <;> simp_all

private theorem primrec_leftmostSearch : Primrec₂ search := by
  change Primrec (Function.uncurry search)
  refine nat_omega_rec' _ fst primrec_children (option_some.comp (primrec_collect.comp fst snd)).to₂
    ?_ ?_
  · rintro ⟨fuel, term⟩ ⟨next, child⟩ h
    cases fuel <;> cases term <;> simp_all [children]
    omega
  · rintro ⟨fuel, term⟩
    cases fuel with
    | zero => cases term <;> rfl
    | succ fuel =>
      cases term with
      | bvar | fvar | abs => rfl
      | app fn arg =>
        cases fn <;> simp [collect, children, search, Function.uncurry, Option.elim]
        split <;> simp_all

private theorem primrec_contract : Primrec (fun t : LTerm => search (height t) t) :=
  primrec_leftmostSearch.comp primrec_height Primrec.id

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs
