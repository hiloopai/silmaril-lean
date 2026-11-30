module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.BindingRules.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Substitution.Thms
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Thms
import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Thms
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.BindingRules.Defs
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel

open Silmaril.Logic.Halting.ZFC.Certificates.Godel
open Silmaril.Logic.Halting.ZFC.Certificates
open Silmaril.Logic.SetTheory.Inductive
open Primrec

private theorem fixedTag_prim (tag : Nat) : Primrec (fun payload : Nat => 32 * payload + tag) :=
  nat_add.comp (nat_mul.comp (const 32) Primrec.id) (const tag)

theorem allIntroPremise_prim :
    Primrec (fun q : Nat × List Nat × Nat => allIntroPremise q.1 q.2.1 q.2.2) := by
  have goal : Primrec (fun q : Nat × List Nat × Nat => q.2.2) := snd.comp snd
  have fields := tagAndPayload_prim.comp goal
  have validScope := formulaWellScoped_prim.comp fst goal
  exact ite (PrimrecPred.and (Primrec.eq.comp (fst.comp fields) (const 9))
      (Primrec.eq.comp validScope (const true)))
    (option_map (weakenContext_prim.comp fst (fst.comp snd)) (snd.pair (snd.comp (fields.comp fst))).to₂)
    (const none)

theorem allElimPremise_prim :
    Primrec (fun q : Nat × Nat × Nat × Nat => allElimPremise q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have body : Primrec (fun q : Nat × Nat × Nat × Nat => q.2.1) := fst.comp snd
  have index := fst.comp (snd.comp snd : Primrec (fun q : Nat × Nat × Nat × Nat => q.2.2))
  have goal := snd.comp (snd.comp snd : Primrec (fun q : Nat × Nat × Nat × Nat => q.2.2))
  have result := instantiateCode_prim.comp (fst.pair (index.pair body))
  exact ite (Primrec.eq.comp result (option_some.comp goal))
    (option_some.comp ((fixedTag_prim 9).comp body)) (const none)

theorem exIntroPremise_prim :
    Primrec (fun q : Nat × Nat × Nat => exIntroPremise q.1 q.2.1 q.2.2) := by
  have goal : Primrec (fun q : Nat × Nat × Nat => q.2.2) := snd.comp snd
  have fields := tagAndPayload_prim.comp goal
  exact ite (Primrec.eq.comp (fst.comp fields) (const 10))
    (instantiateCode_prim.comp (fst.pair ((fst.comp snd).pair (snd.comp fields)))) (const none)

theorem exElimPremises_prim :
    Primrec (fun q : Nat × List Nat × Nat × Nat => exElimPremises q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have body : Primrec (fun q : Nat × List Nat × Nat × Nat => q.2.2.1) :=
    fst.comp (snd.comp snd)
  have goal : Primrec (fun q : Nat × List Nat × Nat × Nat => q.2.2.2) :=
    snd.comp (snd.comp snd)
  have validScope := formulaWellScoped_prim.comp (succ.comp fst) body
  have weakened := weakenCode_prim.comp fst goal
  have fromContext : Primrec₂ (fun (q : Nat × List Nat × Nat × Nat) widened =>
      (weakenCode q.1 q.2.2.2).map fun conclusion => (32 * q.2.2.1 + 10, q.2.2.1 :: widened, conclusion)) := by
    have original : Primrec (fun input : ((Nat × List Nat × Nat × Nat) × List Nat) × Nat =>
        input.1.1.2.2.1) := body.comp (fst.comp fst)
    exact (option_map (weakened.comp fst) (((fixedTag_prim 10).comp original).pair
      ((list_cons.comp original (snd.comp fst)).pair snd)).to₂).to₂
  exact ite (Primrec.eq.comp validScope (const true))
    (option_bind (weakenContext_prim.comp fst (fst.comp snd)) fromContext) (const none)

theorem eqSubPremises_prim :
    Primrec (fun q : Nat × Nat × Nat × Nat × Nat =>
      eqSubPremises q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  have body : Primrec (fun q : Nat × Nat × Nat × Nat × Nat => q.2.1) := fst.comp snd
  have sourceIndex : Primrec (fun q : Nat × Nat × Nat × Nat × Nat => q.2.2.1) :=
    fst.comp (snd.comp snd)
  have targetIndex : Primrec (fun q : Nat × Nat × Nat × Nat × Nat => q.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp snd))
  have goal : Primrec (fun q : Nat × Nat × Nat × Nat × Nat => q.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp snd))
  have source := instantiateCode_prim.comp (fst.pair (sourceIndex.pair body))
  have target := instantiateCode_prim.comp (fst.pair (targetIndex.pair body))
  have equation := (fixedTag_prim 2).comp (Primrec₂.natPair.comp sourceIndex targetIndex)
  exact ite (Primrec.eq.comp target (option_some.comp goal))
    (option_map source ((equation.comp fst).pair snd).to₂) (const none)

@[local simp] private theorem tag_of_node {tag : Nat} (payload : Nat) (h : tag < 32) :
    node tag payload % 32 = tag := by
  unfold node
  omega

@[local simp] private theorem payload_of_node {tag : Nat} (payload : Nat) (h : tag < 32) :
    node tag payload / 32 = payload := by
  unfold node
  omega

private theorem scope_on_encode {n : Nat} (p : Formula n) :
    formulaWellScoped n (encodeFormula p) = true := by
  simp [formulaWellScoped_eq]

private theorem codeEq_iff {n : Nat} {p q : Formula n} :
    encodeFormula p = encodeFormula q ↔ p = q := by
  constructor
  · intro same
    have parsed := congrArg (decodeFormula n) same
    simpa only [decodeFormula_encode, Option.some.injEq] using parsed
  · rintro rfl
    rfl

theorem allIntroPremise_encode {n : Nat} (context : List (Formula n)) (goal : Formula n) :
    allIntroPremise n (context.map encodeFormula) (encodeFormula goal) =
      match goal with
      | .all body => some (context.map (encodeFormula ∘ Formula.weaken), encodeFormula body)
      | _ => none := by
  rw [allIntroPremise, scope_on_encode]
  cases goal <;> simp (disch := decide) [encodeFormula, weakenContext_encode]

theorem allElimPremise_encode {n : Nat} (body : Formula (n + 1)) (t : Fin n) (goal : Formula n) :
    allElimPremise n (encodeFormula body) t.val (encodeFormula goal) =
      if body.instantiate t = goal then some (encodeFormula (.all body)) else none := by
  rw [allElimPremise, instantiateCode_decode (decodeFormula_encode body) t]
  simp only [Option.some.injEq, codeEq_iff]
  rfl

theorem exIntroPremise_encode {n : Nat} (t : Fin n) (goal : Formula n) :
    exIntroPremise n t.val (encodeFormula goal) =
      match goal with
      | .ex body => some (encodeFormula (body.instantiate t))
      | _ => none := by
  cases goal <;> simp (disch := decide) [exIntroPremise, encodeFormula,
    instantiateCode_decode (decodeFormula_encode _) t]

theorem exElimPremises_encode {n : Nat} (context : List (Formula n)) (body : Formula (n + 1))
    (goal : Formula n) :
    exElimPremises n (context.map encodeFormula) (encodeFormula body) (encodeFormula goal) =
      some (encodeFormula (.ex body), (body :: context.map Formula.weaken).map encodeFormula,
        encodeFormula goal.weaken) := by
  rw [exElimPremises, scope_on_encode, weakenContext_encode,
    weakenCode_decode (decodeFormula_encode goal)]
  simp [List.map_map]
  rfl

theorem eqSubPremises_encode {n : Nat} (body : Formula (n + 1)) (x y : Fin n) (goal : Formula n) :
    eqSubPremises n (encodeFormula body) x.val y.val (encodeFormula goal) =
      if body.instantiate y = goal then
        some (encodeFormula (.eq x y), encodeFormula (body.instantiate x))
      else none := by
  rw [eqSubPremises, instantiateCode_decode (decodeFormula_encode body) y]
  simp only [Option.some.injEq, codeEq_iff, instantiateCode_decode (decodeFormula_encode body) x,
    Option.map_some]
  rfl

theorem allElim_check_eq {n : Nat} (context : List (Formula n)) (body : Formula (n + 1))
    (t : Fin n) (goal : Formula n) (child : Certificate n) :
    (check (.allE body t child) context goal).isSome =
      ((allElimPremise n (encodeFormula body) t.val (encodeFormula goal)).isSome &&
        (check child context (.all body)).isSome) := by
  rw [allElimPremise_encode]
  by_cases sameGoal : body.instantiate t = goal
  · subst goal
    simp [check, checkConclusion]
  · simp [check, checkConclusion, sameGoal]

theorem eqSub_check_eq {n : Nat} (context : List (Formula n)) (body : Formula (n + 1))
    (x y : Fin n) (goal : Formula n) (equation source : Certificate n) :
    (check (.eqSub body x y equation source) context goal).isSome =
      ((eqSubPremises n (encodeFormula body) x.val y.val (encodeFormula goal)).isSome &&
        ((check equation context (.eq x y)).isSome &&
          (check source context (body.instantiate x)).isSome)) := by
  rw [eqSubPremises_encode]
  by_cases sameGoal : body.instantiate y = goal
  · subst goal
    simp only [check, checkConclusion]
    cases check equation context (.eq x y) <;> cases check source context (body.instantiate x) <;> rfl
  · simp [check, checkConclusion, sameGoal]

end Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel
