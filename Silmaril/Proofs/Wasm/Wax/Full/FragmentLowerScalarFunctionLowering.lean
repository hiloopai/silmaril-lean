module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.FunctionLowering.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Function.Thms
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarEntry
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarChecked
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarFunction

/-! # Proofs: lowering commutation for scalar functions

See `Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.FunctionLowering.Thms` for the statements.

* `checkUniqueParams_nodup`: the `forIn` of `Lower.Check.checkUniqueParams` keeps the names seen
  so far disjoint from the ones to come (`forIn_seen`).
* `frag_stmt_scalar`, `frag_stmts_scalar`: the fragment's `Wax.Elab.stmt` sends a scalar
  expression to its last arm (`value`), and `stmts` concatenates them.
* `lower_body_scalar`: `mapM` of `Lower.lowerWith` over typing-agreeing trees, by
  `full_lowerAt_scalar` on each.
* `scalar_function_commutes`: `elabFunc_scalar_typedAs`, `localsAgree_entry` and
  `lower_body_scalar`.
-/

set_option linter.unusedSimpArgs false

public section

namespace Silmaril.Wasm.Wax.Full.Fragment.Proofs.FunctionLowering

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Fragment
open Silmaril.Wasm.Wax.Full.Elab

theorem forIn_seen (F : Located (Option Ident × Wax.Full.ValType) → List String →
      Except String (ForInStep (List String)))
    (hF : ∀ p seen r, F p seen = .ok r →
      ∃ seen', r = .yield seen' ∧ match p.desc.1 with
        | some n => n.desc ∉ seen ∧ seen' = n.desc :: seen
        | none => seen' = seen) :
    ∀ (ps : List (Located (Option Ident × Wax.Full.ValType))) seen r, forIn ps seen F = .ok r →
      (ps.filterMap (·.desc.1.map (·.desc))).Nodup ∧
        ∀ x ∈ ps.filterMap (·.desc.1.map (·.desc)), x ∉ seen
  | [], _, _, _ => by simp
  | p :: ps, seen, r, h => by
    simp only [List.forIn_cons, bind, Except.bind] at h
    split at h
    · cases h
    next st hst =>
    obtain ⟨seen', rfl, hp⟩ := hF p seen st hst
    simp only at h
    have ih := forIn_seen F hF ps seen' r h
    rcases hd : p.desc.1 with _ | n <;> rw [hd] at hp
    · subst hp
      simpa [List.filterMap_cons, hd] using ih
    · obtain ⟨hn, rfl⟩ := hp
      simp only [List.filterMap_cons, hd, Option.map_some, List.nodup_cons, List.mem_cons,
        not_or]
      refine ⟨⟨fun hm => (ih.2 _ hm) (List.mem_cons_self), ih.1⟩, ?_⟩
      intro x hx
      rcases hx with rfl | hx
      · exact hn
      · exact fun hs => ih.2 x hx (List.mem_cons_of_mem _ hs)

/-- **#8031's check gives distinct parameter names.** -/
theorem checkUniqueParams_nodup (sign : Wax.Full.FuncType)
    (h : Lower.Check.checkUniqueParams sign = .ok ()) : (sigNames sign).Nodup := by
  unfold Lower.Check.checkUniqueParams at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  next st hst =>
  refine (forIn_seen _ ?_ sign.params [] st hst).1
  intro p seen r hr
  rcases p with ⟨⟨_ | n, t⟩, l⟩
  · simp only [pure, Except.pure] at hr
    cases hr; exact ⟨_, rfl, rfl⟩
  · simp only at hr
    split at hr
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr
    · next hc =>
      simp only [pure, Except.pure, bind, Except.bind] at hr
      cases hr
      exact ⟨_, rfl, by simpa using hc, rfl⟩
theorem frag_stmt_scalar {Γ : ScalarLocals} {ctx : Wax.Elab.FCtx} (env : Wax.Elab.Env)
    (hv : VarsAgree Γ ctx) {e : Wax.Instr} {c : List Silmaril.Wasm.Instr} {k : Scalar}
    (he : scalarCode Γ e = some (c, k)) {fuel : Nat} (hf : scalarDepth e < fuel)
    (exp : Option (List Silmaril.Wasm.ValType)) (st : Wax.Elab.St) :
    ((Wax.Elab.stmt (fuel + 1) ctx e exp).run env).run st = .ok ((c, [k.core], false), st) := by
  rcases Proofs.Checked.scalar_shape he with ⟨x, rfl⟩ | ⟨o, a, b, rfl⟩ | ⟨o, a, rfl⟩ <;>
  · rw [Wax.Elab.stmt]
    all_goals try (intros; simp_all; done)
    have hval := fragment_value_scalar env hv he hf
      ((exp.bind fun ts => if ts.length == 1 then ts.head? else none)) st
    simp only [ReaderT.run, StateT.run] at hval ⊢
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hval]
    rfl
theorem frag_stmts_scalar {Γ : ScalarLocals} {ctx : Wax.Elab.FCtx} (env : Wax.Elab.Env)
    (hv : VarsAgree Γ ctx) :
    ∀ {es : List Wax.Instr} {cks : List (List Silmaril.Wasm.Instr × Scalar)},
      List.Forall₂ (fun e ck => scalarCode Γ e = some ck) es cks →
      ∀ (fuel : Nat), es.length < fuel → (∀ e ∈ es, scalarDepth e + es.length + 1 < fuel) →
      ∀ (exp : Option (List Silmaril.Wasm.ValType)) (st : Wax.Elab.St),
        ((Wax.Elab.stmts fuel ctx es exp).run env).run st =
          .ok (((cks.map (·.1)).flatten, cks.map (·.2.core), false), st) := by
  intro es cks h
  induction h with
  | nil =>
    intro fuel hl hf exp st
    cases fuel with
    | zero => simp at hl
    | succ fuel => rw [Wax.Elab.stmts]; rfl
  | @cons e ck es cks he hrest ih =>
    intro fuel hl hf exp st
    obtain ⟨c, k⟩ := ck
    have h1 := hf e List.mem_cons_self
    simp only [List.length_cons] at h1 hl
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 + 1 := ⟨fuel - 2, by omega⟩
    have hstmt := fun exp => frag_stmt_scalar env hv he (fuel := f') (by omega) exp st
    have hnl : ∀ pats init, e ≠ .let_ pats init := by
      rintro pats init rfl; simp [scalarCode] at he
    unfold Wax.Elab.stmts
    split
    · simp at *
    · next pats init rest heq => cases heq; exact absurd rfl (hnl pats init)
    · next e0 heq =>
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      cases hrest
      split <;> (try split) <;> simp only [hstmt] <;> simp
    · next e0 rest hne1 hne2 heq =>
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have ihr := ih (f' + 1) (by omega) (fun e' he' => by
        have := hf e' (List.mem_cons_of_mem _ he'); simp at this; omega)
      simp only [ReaderT.run, StateT.run] at hstmt ihr ⊢
      simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hstmt, ihr]
      simp
      rfl
theorem codeCore_append (renv : Resolve.Env) (ls : Resolve.Labels) (a b : List Target.TInstr) :
    codeCore renv ls (a ++ b) =
      (do let x ← codeCore renv ls a; let y ← codeCore renv ls b; pure (x ++ y)) := by
  simp [codeCore, List.mapM_append]

theorem lower_body_scalar (lanes : List Lower.LowerLane) (T : Typing) {Γ : ScalarLocals}
    (renv : Resolve.Env) (ls : Resolve.Labels) {s : Lower.LState} (hl : LocalsAgree Γ s renv) :
    ∀ {es : List Wax.Instr} {typed : List TypedInstr},
      List.Forall₂ (TypedAs T Γ) es typed →
      ∀ {cks : List (List Silmaril.Wasm.Instr × Scalar)},
      List.Forall₂ (fun e ck => scalarCode Γ e = some ck) es cks →
      (∀ e ∈ es, scalarDepth e < Lower.dispatchFuel) →
      ∃ codes, ((typed.mapM (Lower.lowerWith lanes)).run T).run s = .ok (codes, s) ∧
        codeCore renv ls codes.flatten = some (cks.map (·.1)).flatten := by
  intro es typed ht
  induction ht with
  | nil => intro cks hc _; cases hc; exact ⟨[], rfl, rfl⟩
  | @cons e τ es typed hτ hrest ih =>
    intro cks hc hd
    cases hc with
    | @cons _ ck _ cks he hcs =>
    obtain ⟨c, k⟩ := ck
    obtain ⟨code, hrun, hcore⟩ := full_lowerAt_scalar lanes T renv ls hl he hτ (hd e (by simp))
    obtain ⟨codes, hruns, hcores⟩ := ih hcs (fun e' h => hd e' (by simp [h]))
    refine ⟨code :: codes, ?_, ?_⟩
    · rw [List.mapM_cons]
      simp only [ReaderT.run, StateT.run] at hrun hruns ⊢
      simp only [bind, ReaderT.bind, StateT.bind, Except.bind, Lower.lowerWith, hrun, hruns]
      rfl
    · simp only [List.flatten_cons, List.map_cons, codeCore_append, hcore, hcores]
      rfl
/-- With #8031's check, the parameter names are distinct (`localsAgree_entry`'s premise). -/
theorem paramNames_nodup_of_check (ps : List (Option Ident × Scalar))
    (sign : Wax.Full.FuncType)
    (hs : sign.params.map (·.desc.1) = ps.map (·.1))
    (h : Lower.Check.checkUniqueParams sign = .ok ()) : (paramNames ps).Nodup := by
  have := checkUniqueParams_nodup sign h
  have e : sigNames sign = paramNames ps := by
    have h1 : sigNames sign = (sign.params.map (·.desc.1)).filterMap (Option.map (·.desc)) := by
      simp [sigNames, List.filterMap_map]
    rw [h1, hs]; simp [paramNames, List.filterMap_map]
  rwa [e] at this

/-- **Lowering commutation for scalar functions.** -/
theorem scalar_function_commutes (fr : List (String × String × Bool)) (cd : Bool)
    (lanes : List Lower.LowerLane) (ps : List (Option Ident × Scalar))
    (results : List Wax.Full.ValType) {body : List (Instr Loc)} {es : List Wax.Instr}
    {cks : List (List Silmaril.Wasm.Instr × Scalar)}
    (hR : List.Forall₂ (StmtOf (paramsΓ ps)) body es)
    (hc : List.Forall₂ (fun e ck => scalarCode (paramsΓ ps) e = some ck) es cks)
    (loc : Loc) (label : Option Label) (menv : ModuleEnv) {typed : List TypedInstr} {S : Store}
    (h : Elab.run menv (elabFuncWith (configWith fr cd) (toParams ps) results body loc label) =
      .ok (typed, S))
    (sps : List (Located (Option Ident × Wax.Full.ValType)))
    (hs : sps.map (·.desc.1) = ps.map (·.1)) (hnd : (paramNames ps).Nodup)
    (hres : ∀ x ∈ paramNames ps, x ∉ Lower.reservedWords) (renv : Resolve.Env)
    (extra : List (Option String))
    (hloc : renv.locals = ((sps.map fun p => p.desc.1.map (·.desc)) ++ extra).toArray)
    (hex : ∀ x ∈ paramNames ps, some x ∉ extra) (ls : Resolve.Labels) (info : TypeInfo) :
    ∃ codes, ((typed.mapM (Lower.lowerWith lanes)).run ⟨S, info⟩).run (lowerEntry label sps) =
        .ok (codes, lowerEntry label sps) ∧
      codeCore renv ls codes.flatten = some (cks.map (·.1)).flatten := by
  have hta := elabFunc_scalar_typedAs fr cd ps results hR loc label menv h info
  have hl := localsAgree_entry ps sps hs hnd hres label renv extra hloc hex
  refine lower_body_scalar lanes ⟨S, info⟩ renv ls hl hta hc ?_
  intro e he
  obtain ⟨j, -, l, c, k, -, -, hd⟩ := Proofs.Function.forall₂_mem_right hR he
  have : Lower.dispatchFuel = dispatchFuel := rfl
  omega

end Silmaril.Wasm.Wax.Full.Fragment.Proofs.FunctionLowering
