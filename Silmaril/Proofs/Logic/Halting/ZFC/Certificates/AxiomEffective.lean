module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Substitution.Thms
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Defs
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.NamedAnalysis
import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Thms

public section

namespace Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel

open Silmaril.Logic.Halting.ZFC.Certificates.Godel
open Silmaril.Logic.SetTheory.Inductive
open Primrec

theorem choiceGoalCode_prim : Primrec₂ choiceGoalCode :=
  (ite (nat_lt.comp snd fst)
    (substCode_prim.comp (list_cons.comp snd (const [])) (const (encodeFormula ZFC.choiceBody)))
    (const none)).to₂

theorem decodeRawAssignment_prim :
    Primrec (fun q : Nat × Nat × Nat => decodeRawAssignment q.1 q.2.1 q.2.2) := by
  have bound : Primrec (fun q : Option Nat × Nat =>
      q.1.all (fun i => decide (i < q.2))) :=
    (option_casesOn fst (const true)
      ((nat_lt.comp snd (snd.comp fst)).decide.to₂)).of_eq fun ⟨v, _⟩ => by
        cases v <;> rfl
  have valid : PrimrecRel (fun (v : Option Nat) (n : Nat) =>
      v.all (fun i => decide (i < n)) = true) :=
    (Primrec.eq.comp bound (const true)).primrecRel
  have accepts : PrimrecPred (fun q : (Nat × Nat × Nat) × List (Option Nat) =>
      q.2.length = q.1.2.1 ∧ ∀ v ∈ q.2, v.all (fun i => decide (i < q.1.1)) = true) :=
    .and (Primrec.eq.comp (list_length.comp snd) (fst.comp (snd.comp fst)))
      ((PrimrecRel.forall_mem_list valid).comp snd (fst.comp fst))
  have checked := ite accepts (option_some.comp snd) (const none)
  refine (option_bind (Primrec.decode.comp (snd.comp snd)) checked.to₂).of_eq fun q => ?_
  unfold decodeRawAssignment
  cases Encodable.decode (α := List (Option Nat)) q.2.2 with
  | none => rfl
  | some xs => simp [Option.filter, List.all_eq_true]

section Schemas

variable {α : Type} [Primcodable α]

private theorem tagged_prim (t : Nat) {f : α → Nat} (hf : Primrec f) :
    Primrec (fun a => tagged t (f a)) :=
  nat_add.comp (nat_mul.comp (const 32) hf) (const t)

private theorem namedPair_prim (t : Nat) {f g : α → Nat} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => namedPair t (f a) (g a)) :=
  tagged_prim t (Primrec₂.natPair.comp hf hg)

local notation "P" => namedPair_prim

private theorem extCode_prim {x y z : α → Nat} (hx : Primrec x) (hy : Primrec y)
    (hz : Primrec z) : Primrec (fun a => extCode (x a) (y a) (z a)) :=
  P 4 (P 8 hz (P 5 (P 2 hz hx) (P 2 hz hy))) (P 1 hx hy)

private theorem repCode_prim {x y z w p : α → Nat} (hx : Primrec x) (hy : Primrec y)
    (hz : Primrec z) (hw : Primrec w) (hp : Primrec p) :
    Primrec (fun a => repCode (x a) (y a) (z a) (w a) (p a)) :=
  P 4 (P 8 hw (P 9 hy (P 8 hz (P 4 (P 8 hy hp) (P 1 hz hy)))))
    (P 9 hy (P 8 hz (P 5 (P 2 hz hy) (P 9 hw (P 6 (P 2 hw hx) (P 8 hy hp))))))

private theorem sepCode_prim {x y z p : α → Nat} (hx : Primrec x) (hy : Primrec y)
    (hz : Primrec z) (hp : Primrec p) : Primrec (fun a => sepCode (x a) (y a) (z a) (p a)) :=
  P 9 hy (P 8 hx (P 5 (P 2 hx hy) (P 6 (P 2 hx hz) hp)))

private theorem nulCode_prim {x y : α → Nat} (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun a => nulCode (x a) (y a)) :=
  P 9 hx (P 8 hy (tagged_prim 3 (P 2 hy hx)))

private theorem powCode_prim {x y z w : α → Nat} (hx : Primrec x) (hy : Primrec y)
    (hz : Primrec z) (hw : Primrec w) : Primrec (fun a => powCode (x a) (y a) (z a) (w a)) :=
  P 9 hy (P 8 hz (P 4 (P 8 hw (P 4 (P 2 hw hz) (P 2 hw hx))) (P 2 hz hy)))

private theorem pairCode_prim {x y z w : α → Nat} (hx : Primrec x) (hy : Primrec y)
    (hz : Primrec z) (hw : Primrec w) : Primrec (fun a => pairCode (x a) (y a) (z a) (w a)) :=
  P 9 hz (P 8 hw (P 4 (P 7 (P 1 hw hx) (P 1 hw hy)) (P 2 hw hz)))

private theorem unionCode_prim {x y z w : α → Nat} (hx : Primrec x) (hy : Primrec y)
    (hz : Primrec z) (hw : Primrec w) : Primrec (fun a => unionCode (x a) (y a) (z a) (w a)) :=
  P 9 hy (P 8 hz (P 4 (P 9 hw (P 6 (P 2 hz hw) (P 2 hw hx))) (P 2 hz hy)))

private theorem regCode_prim {x y z : α → Nat} (hx : Primrec x) (hy : Primrec y)
    (hz : Primrec z) : Primrec (fun a => regCode (x a) (y a) (z a)) :=
  P 4 (P 9 hy (P 2 hy hx))
    (P 9 hy (P 6 (P 2 hy hx) (P 8 hz (P 4 (P 2 hz hy) (tagged_prim 3 (P 2 hz hx))))))

private theorem infCode_prim {x y z w : α → Nat} (hx : Primrec x) (hy : Primrec y)
    (hz : Primrec z) (hw : Primrec w) : Primrec (fun a => infCode (x a) (y a) (z a) (w a)) :=
  P 9 hy (P 6 (P 2 hx hy) (P 8 hz (P 4 (P 2 hz hy) (P 9 hw (P 6 (P 2 hz hw) (P 2 hw hy))))))

end Schemas

private def nodupFold (names : List Nat) : Bool :=
  List.recOn names true fun x rest acc => !decide (x ∈ rest) && acc

private theorem nodupFold_eq (names : List Nat) : nodupFold names = decide names.Nodup := by
  induction names with
  | nil => rfl
  | cons x rest ih =>
    change (!decide (x ∈ rest) && nodupFold rest) = _
    rw [ih]
    simp [List.nodup_cons]

private theorem nodup_prim : Primrec (fun names : List Nat => decide names.Nodup) := by
  have member : PrimrecRel (fun (rest : List Nat) (x : Nat) => ∃ a ∈ rest, a = x) :=
    PrimrecRel.exists_mem_list Primrec.eq
  have step : Primrec₂ (fun (_ : List Nat) (e : Nat × List Nat × Bool) =>
      !decide (e.1 ∈ e.2.1) && e.2.2) :=
    (Primrec.and.comp (Primrec.not.comp (member.decide.comp (fst.comp (snd.comp snd))
      (fst.comp snd))) (snd.comp (snd.comp snd))).to₂.of_eq fun _ e => by simp
  exact (list_rec Primrec.id (const true) step).of_eq fun names => nodupFold_eq names

private theorem distinctNames_prim : Primrec₂ distinctNames := by
  have bounded : PrimrecRel (fun (names : List Nat) (k : Nat) => ∀ x ∈ names, x < k) :=
    PrimrecRel.forall_mem_list nat_lt
  refine (Primrec.and.comp (bounded.decide.comp snd fst) (nodup_prim.comp snd)).to₂.of_eq ?_
  intro k names
  simp only [distinctNames]
  congr 1
  rw [Bool.eq_iff_iff]
  simp [List.all_eq_true]

private def namedSchemaBranch (k code : Nat) : Option Nat :=
  let fields := (code / 32).unpair
  let x := fields.1
  let yz := fields.2.unpair
  let zw := yz.2.unpair
  let wp := zw.2.unpair
  let tag := code % 32
  if tag = 1 then
    if distinctNames k [x, yz.1, yz.2] then some (extCode x yz.1 yz.2) else none
  else if tag = 2 then
    if distinctNames k [x, yz.1, zw.1, wp.1] then
      (analyzePredicate k wp.2).map fun _ => repCode x yz.1 zw.1 wp.1 wp.2
    else none
  else if tag = 3 then
    if distinctNames k [x, yz.1, zw.1] then
      (analyzePredicate k zw.2).bind fun names =>
        if yz.1 ∉ names ∧ zw.1 ∉ names then some (sepCode x yz.1 zw.1 zw.2) else none
    else none
  else if tag = 4 then
    if distinctNames k [x, fields.2] then some (nulCode x fields.2) else none
  else if tag = 5 then
    if distinctNames k [x, yz.1, zw.1, zw.2] then some (powCode x yz.1 zw.1 zw.2) else none
  else if tag = 6 then
    if distinctNames k [x, zw.1, zw.2] && distinctNames k [yz.1, zw.1, zw.2] then
      some (pairCode x yz.1 zw.1 zw.2)
    else none
  else if tag = 7 then
    if distinctNames k [x, yz.1, zw.1, zw.2] then some (unionCode x yz.1 zw.1 zw.2) else none
  else if tag = 8 then
    if distinctNames k [x, yz.1, yz.2] then some (regCode x yz.1 yz.2) else none
  else if tag = 9 then
    if distinctNames k [x, yz.1, zw.1, zw.2] then some (infCode x yz.1 zw.1 zw.2) else none
  else none

private theorem namedSchemaBranch_eq (k code : Nat) :
    namedSchemaBranch k code = namedSchemaCode k code := by
  unfold namedSchemaBranch namedSchemaCode
  generalize code % 32 = t
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t
  all_goals rfl

theorem namedSchemaCode_prim : Primrec₂ namedSchemaCode := by
  let I := Nat × Nat
  have k : Primrec (fun q : I => q.1) := fst
  have tag : Primrec (fun q : I => q.2 % 32) := fst.comp (tagAndPayload_prim.comp snd)
  have fields := unpair.comp (snd.comp (tagAndPayload_prim.comp (snd : Primrec (fun q : I => q.2))))
  have x := fst.comp fields
  have yz := unpair.comp (snd.comp fields)
  have zw := unpair.comp (snd.comp yz)
  have wp := unpair.comp (snd.comp zw)
  have y := fst.comp yz
  have z := fst.comp zw
  have w := fst.comp wp
  have list3 {f g h : I → Nat} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
      Primrec (fun q => [f q, g q, h q]) :=
    list_cons.comp hf (list_cons.comp hg (list_cons.comp hh (const [])))
  have list4 {f g h e : I → Nat} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h)
      (he : Primrec e) : Primrec (fun q => [f q, g q, h q, e q]) :=
    list_cons.comp hf (list3 hg hh he)
  have distinct {l : I → List Nat} (hl : Primrec l) :
      PrimrecPred (fun q => distinctNames q.1 (l q) = true) :=
    Primrec.eq.comp (distinctNames_prim.comp k hl) (const true)
  have replicateNone : Primrec (fun q : Nat × Nat => List.replicate q.1 (none : Option Nat)) :=
    (list_map (list_range.comp fst) (const none).to₂).of_eq fun q => by simp
  have analyze : Primrec₂ analyzePredicate :=
    (option_map (summarizeNamed_prim.comp replicateNone snd) (fst.comp snd).to₂).to₂
  have rep := option_map (analyze.comp k (snd.comp wp))
    (repCode_prim (x.comp fst) (y.comp fst) (z.comp fst) (w.comp fst) (snd.comp (wp.comp fst))).to₂
  have sepBody : Primrec₂ (fun (q : I) (names : List Nat) =>
      if (q.2 / 32).unpair.2.unpair.1 ∉ names ∧
          (q.2 / 32).unpair.2.unpair.2.unpair.1 ∉ names then
        some (sepCode (q.2 / 32).unpair.1 (q.2 / 32).unpair.2.unpair.1
          (q.2 / 32).unpair.2.unpair.2.unpair.1 (q.2 / 32).unpair.2.unpair.2.unpair.2)
      else none) := by
    have member : PrimrecRel (fun (names : List Nat) (x : Nat) => ∃ a ∈ names, a = x) :=
      PrimrecRel.exists_mem_list Primrec.eq
    have notIn {f : I × List Nat → Nat} (hf : Primrec f) :
        PrimrecPred (fun c : I × List Nat => f c ∉ c.2) :=
      (PrimrecPred.not (member.comp snd hf)).of_eq fun c => by simp
    exact (ite (PrimrecPred.and (notIn (y.comp fst)) (notIn (z.comp fst)))
      (option_some.comp (sepCode_prim (x.comp fst) (y.comp fst) (z.comp fst)
        (snd.comp (zw.comp fst))))
      (const none)).to₂
  have sep := option_bind (analyze.comp k (snd.comp zw)) sepBody
  have branch : Primrec (fun q : I => namedSchemaBranch q.1 q.2) :=
    ite (Primrec.eq.comp tag (const 1))
      (ite (distinct (list3 x y (snd.comp yz))) (option_some.comp (extCode_prim x y (snd.comp yz)))
        (const none))
    (ite (Primrec.eq.comp tag (const 2))
      (ite (distinct (list4 x y z w)) rep (const none))
    (ite (Primrec.eq.comp tag (const 3))
      (ite (distinct (list3 x y z)) sep (const none))
    (ite (Primrec.eq.comp tag (const 4))
      (ite (distinct (list_cons.comp x (list_cons.comp (snd.comp fields) (const []))))
        (option_some.comp (nulCode_prim x (snd.comp fields))) (const none))
    (ite (Primrec.eq.comp tag (const 5))
      (ite (distinct (list4 x y z (snd.comp zw)))
        (option_some.comp (powCode_prim x y z (snd.comp zw))) (const none))
    (ite (Primrec.eq.comp tag (const 6))
      (ite (Primrec.eq.comp (Primrec.and.comp (distinctNames_prim.comp k (list3 x z (snd.comp zw)))
          (distinctNames_prim.comp k (list3 y z (snd.comp zw)))) (const true))
        (option_some.comp (pairCode_prim x y z (snd.comp zw))) (const none))
    (ite (Primrec.eq.comp tag (const 7))
      (ite (distinct (list4 x y z (snd.comp zw)))
        (option_some.comp (unionCode_prim x y z (snd.comp zw))) (const none))
    (ite (Primrec.eq.comp tag (const 8))
      (ite (distinct (list3 x y (snd.comp yz)))
        (option_some.comp (regCode_prim x y (snd.comp yz))) (const none))
    (ite (Primrec.eq.comp tag (const 9))
      (ite (distinct (list4 x y z (snd.comp zw)))
        (option_some.comp (infCode_prim x y z (snd.comp zw))) (const none))
      (const none)))))))))
  exact branch.to₂.of_eq namedSchemaBranch_eq

private def axiomGoalBranch (scope code : Nat) : Option Nat :=
  let payload := code / 32
  if code % 32 = 1 then
    let fields := payload.unpair
    let certificates := fields.2.unpair
    (namedSchemaCode fields.1 certificates.1).bind fun named =>
      (decodeRawAssignment scope fields.1 certificates.2).bind fun images =>
        (summarizeNamed images named).bind Prod.snd
  else if code % 32 = 2 then choiceGoalCode scope payload
  else none

private theorem axiomGoalBranch_eq (scope code : Nat) :
    axiomGoalBranch scope code = axiomGoalCode scope code := by
  unfold axiomGoalBranch axiomGoalCode
  generalize code % 32 = t
  rcases t with _ | _ | _ | t
  all_goals rfl

theorem axiomGoalCode_prim : Primrec₂ axiomGoalCode := by
  let I := Nat × Nat
  have tag : Primrec (fun q : I => q.2 % 32) := fst.comp (tagAndPayload_prim.comp snd)
  have payload : Primrec (fun q : I => q.2 / 32) := snd.comp (tagAndPayload_prim.comp snd)
  have fields := unpair.comp payload
  have certificates := unpair.comp (snd.comp fields)
  have images : Primrec₂ (fun (q : I) (named : Nat) =>
      (decodeRawAssignment q.1 (q.2 / 32).unpair.1 (q.2 / 32).unpair.2.unpair.2).bind fun images =>
        (summarizeNamed images named).bind Prod.snd) :=
    (option_bind (decodeRawAssignment_prim.comp ((fst.comp fst).pair
        ((fst.comp (fields.comp fst)).pair (snd.comp (certificates.comp fst)))))
      (option_bind (summarizeNamed_prim.comp snd (snd.comp fst)) (snd.comp snd).to₂).to₂).to₂
  have zf := option_bind (namedSchemaCode_prim.comp (fst.comp fields) (fst.comp certificates)) images
  have branch : Primrec (fun q : I => axiomGoalBranch q.1 q.2) :=
    ite (Primrec.eq.comp tag (const 1)) zf
      (ite (Primrec.eq.comp tag (const 2)) (choiceGoalCode_prim.comp fst payload) (const none))
  exact branch.to₂.of_eq axiomGoalBranch_eq

theorem checkAxiomCode_prim :
    Primrec (fun q : Nat × Nat × Nat => checkAxiomCode q.1 q.2.1 q.2.2) :=
  (Primrec.eq.comp (axiomGoalCode_prim.comp fst (fst.comp snd))
    (option_some.comp (snd.comp snd))).decide.of_eq fun q => by
      rw [checkAxiomCode, Bool.eq_iff_iff]; simp

end Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel
