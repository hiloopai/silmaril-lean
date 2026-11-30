module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Substitution.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Thms
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Substitution.Defs
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Thms
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Formula.Thms
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.FormulaCanonical
import Mathlib.Data.List.FinRange
import Init.Omega

public section

namespace Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel

open Silmaril.Logic.Halting.ZFC.Certificates.Godel
open Primrec
open Silmaril.Logic.SetTheory.Inductive

private theorem lifted_prim : Primrec liftImages :=
  list_cons.comp (const 0) (list_map Primrec.id (succ.comp snd).to₂)

private theorem node_prim : Primrec₂ substNode :=
  nat_add.comp (nat_mul.comp (const 32) snd) fst |>.to₂

private theorem children_prim : Primrec substChildren := by
  have tag : Primrec (fun q : SubstitutionQuery => q.1 % 32) :=
    fst.comp (tagAndPayload_prim.comp fst)
  have payload : Primrec (fun q : SubstitutionQuery => q.1 / 32) :=
    snd.comp (tagAndPayload_prim.comp fst)
  have fields := unpair.comp payload
  have one := list_cons.comp (payload.pair snd) (const [])
  have two := list_cons.comp ((fst.comp fields).pair snd)
    (list_cons.comp ((snd.comp fields).pair snd) (const []))
  have bound := list_cons.comp (payload.pair (lifted_prim.comp snd)) (const [])
  exact ite (Primrec.eq.comp tag (const 4)) one
    (ite (PrimrecPred.and (nat_le.comp (const 5) tag) (nat_le.comp tag (const 8))) two
      (ite (PrimrecPred.or (Primrec.eq.comp tag (const 9)) (Primrec.eq.comp tag (const 10)))
        bound (const [])))

private theorem result_prim : Primrec₂ substResult := by
  change Primrec (fun q : SubstitutionQuery × List (Option Nat) => substResult q.1 q.2)
  have code : Primrec (fun q : SubstitutionQuery × List (Option Nat) => q.1.1) :=
    fst.comp fst
  have tag := fst.comp (tagAndPayload_prim.comp code)
  have payload := snd.comp (tagAndPayload_prim.comp code)
  have fields := unpair.comp payload
  have images : Primrec (fun q : SubstitutionQuery × List (Option Nat) => q.1.2) :=
    snd.comp fst
  have readFirst := list_getElem?.comp images (fst.comp fields)
  have readSecond := list_getElem?.comp images (snd.comp fields)
  have childFirst : Primrec (fun q : SubstitutionQuery × List (Option Nat) => q.2.getD 0 none) :=
    (list_getD none).comp snd (const 0)
  have childSecond : Primrec (fun q : SubstitutionQuery × List (Option Nat) => q.2.getD 1 none) :=
    (list_getD none).comp snd (const 1)
  have combine {f g : SubstitutionQuery × List (Option Nat) → Option Nat}
      (first : Primrec f) (second : Primrec g) :
      Primrec (fun q => (f q).bind fun x => (g q).map fun y =>
        substNode (q.1.1 % 32) (Nat.pair x y)) := by
    apply option_bind first
    exact (option_map (second.comp fst) (node_prim.comp (tag.comp (fst.comp fst))
      (Primrec₂.natPair.comp (snd.comp fst) snd)).to₂).to₂
  have unary := option_map childFirst (node_prim.comp (tag.comp fst) snd).to₂
  exact ite (Primrec.eq.comp tag (const 1))
    (ite (Primrec.eq.comp payload (const 0)) (option_some.comp code) (const none))
    (ite (PrimrecPred.or (Primrec.eq.comp tag (const 2)) (Primrec.eq.comp tag (const 3)))
      (combine readFirst readSecond)
      (ite (PrimrecPred.and (nat_le.comp (const 5) tag) (nat_le.comp tag (const 8)))
        (combine childFirst childSecond)
        (ite (PrimrecPred.or (Primrec.eq.comp tag (const 4))
          (PrimrecPred.or (Primrec.eq.comp tag (const 9)) (Primrec.eq.comp tag (const 10))))
          unary (const none))))

private theorem children_lt (query child : SubstitutionQuery)
    (member : child ∈ substChildren query) : child.1 < query.1 := by
  obtain ⟨code, images⟩ := query
  by_cases zero : code = 0
  · subst code
    simp [substChildren] at member
  have payload := Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide : 1 < 32)
  have left := (Nat.unpair_left_le (code / 32)).trans_lt payload
  have right := (Nat.unpair_right_le (code / 32)).trans_lt payload
  simp only [substChildren] at member
  split at member
  · simpa [List.mem_singleton.mp member] using payload
  · split at member
    · rcases List.mem_cons.mp member with same | last
      · simpa [same] using left
      · have same := List.mem_singleton.mp last
        simpa [same] using right
    · split at member
      · simpa [List.mem_singleton.mp member] using payload
      · simp at member

private theorem substQuery_step (query : SubstitutionQuery) :
    substQuery query = substResult query ((substChildren query).map substQuery) := by
  rw [substQuery]
  congr 1
  apply List.map_congr_left
  intro child member
  simp [children_lt query child member]

private theorem substQuery_prim : Primrec substQuery :=
  nat_omega_rec' substQuery fst children_prim (option_some.comp₂ result_prim)
    children_lt (fun query => congrArg some (substQuery_step query).symm)

theorem substCode_prim : Primrec₂ substCode :=
  (substQuery_prim.comp (snd.pair fst)).to₂

theorem weakenCode_prim : Primrec₂ weakenCode :=
  (substCode_prim.comp (list_map (list_range.comp fst) (succ.comp snd).to₂) snd).to₂

theorem weakenContext_prim : Primrec₂ weakenContext := by
  have step : Primrec₂ (fun (input : Nat × List Nat) (entry : Nat × Option (List Nat)) =>
      (weakenCode input.1 entry.1).bind fun result => entry.2.map (List.cons result)) :=
    (option_bind (weakenCode_prim.comp (fst.comp fst) (fst.comp snd))
      ((option_map (snd.comp (snd.comp fst)) (list_cons.comp (snd.comp fst) snd).to₂).to₂)).to₂
  exact (list_foldr snd (const (some [])) step).to₂

theorem instantiateCode_prim :
    Primrec (fun q : Nat × Nat × Nat => instantiateCode q.1 q.2.1 q.2.2) :=
  ite (nat_lt.comp (fst.comp snd) fst)
    (substCode_prim.comp (list_cons.comp (fst.comp snd) (list_range.comp fst)) (snd.comp snd))
    (const none)


@[local simp] private theorem node_tag {tag : Nat} (payload : Nat) (h : tag < 32) :
    node tag payload % 32 = tag := by
  unfold node
  omega

@[local simp] private theorem node_payload {tag : Nat} (payload : Nat) (h : tag < 32) :
    node tag payload / 32 = payload := by
  unfold node
  omega

@[local simp] private theorem substNode_eq_node (tag payload : Nat) :
    substNode tag payload = node tag payload := rfl

@[local simp] private theorem liftImages_eq {n m : Nat} (σ : Fin n → Fin m) :
    liftImages (substitutionImages σ) = substitutionImages (Formula.lift σ) := by
  simp [liftImages, substitutionImages, List.ofFn_succ, List.map_ofFn, Function.comp_def]

@[local simp] private theorem imageAt {n m : Nat} (σ : Fin n → Fin m) (i : Fin n) :
    (substitutionImages σ)[encodeName i]? = some (encodeName (σ i)) := by
  simp [substitutionImages, encodeName, i.isLt]

private theorem substQuery_encode {n m : Nat} (p : Formula n) (σ : Fin n → Fin m) :
    substQuery (encodeFormula p, substitutionImages σ) = some (encodeFormula (p.subst σ)) := by
  induction p generalizing m <;> rw [substQuery_step] <;>
    simp (disch := decide) [substChildren, substResult, Formula.subst, encodeFormula,
      List.getElem?_cons_zero, *]

theorem substCode_decode {n m code : Nat} {p : Formula n}
    (decoded : decodeFormula n code = some p) (σ : Fin n → Fin m) :
    substCode (substitutionImages σ) code = some (encodeFormula (p.subst σ)) := by
  rw [← encodeFormula_of_decode decoded]
  exact substQuery_encode p σ

private theorem valImages (n : Nat) : (List.ofFn (fun i : Fin n => i.val)) = List.range n := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < n <;> simp [h]

theorem weakenCode_decode {n code : Nat} {p : Formula n}
    (decoded : decodeFormula n code = some p) :
    weakenCode n code = some (encodeFormula p.weaken) := by
  have images : substitutionImages (Fin.succ : Fin n → Fin (n + 1)) =
      (List.range n).map Nat.succ := by
    rw [← valImages n, List.map_ofFn]
    rfl
  rw [weakenCode, ← images]
  exact substCode_decode decoded Fin.succ

theorem weakenContext_encode {n : Nat} (context : List (Formula n)) :
    weakenContext n (context.map encodeFormula) = some (context.map (encodeFormula ∘ Formula.weaken)) := by
  induction context with
  | nil => rfl
  | cons p context ih =>
    have weakened := weakenCode_decode (decodeFormula_encode p)
    simpa [weakenContext, weakened] using congrArg (Option.map (List.cons (encodeFormula p.weaken))) ih

theorem instantiateCode_decode {n code : Nat} {p : Formula (n + 1)}
    (decoded : decodeFormula (n + 1) code = some p) (t : Fin n) :
    instantiateCode n t.val code = some (encodeFormula (p.instantiate t)) := by
  have images : substitutionImages (Fin.cases t id : Fin (n + 1) → Fin n) =
      t.val :: List.range n := by
    rw [substitutionImages, List.ofFn_succ, ← valImages n]
    rfl
  rw [instantiateCode, ite_eq_left t.isLt, ← images]
  exact substCode_decode decoded (Fin.cases t id)

theorem substCode_scoped {target code : Nat} {images : List Nat}
    (well : formulaWellScoped images.length code = true)
    (bounded : ∀ i ∈ images, i < target) :
    ∃ result, substCode images code = some result ∧ formulaWellScoped target result = true := by
  let σ : Fin images.length → Fin target :=
    fun i => ⟨images[i.val], bounded _ (List.getElem_mem i.isLt)⟩
  have tabulates : substitutionImages σ = images := by
    change (List.ofFn fun i : Fin images.length => images[i.val]) = images
    exact List.ofFn_getElem
  cases decoded : decodeFormula images.length code with
  | none => simp [formulaWellScoped_eq, decoded] at well
  | some p =>
    refine ⟨encodeFormula (p.subst σ), ?_, by simp [formulaWellScoped_eq]⟩
    calc
      substCode images code = substCode (substitutionImages σ) code :=
        congrArg (fun list => substCode list code) tabulates.symm
      _ = some (encodeFormula (p.subst σ)) := substCode_decode decoded σ

end Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel
