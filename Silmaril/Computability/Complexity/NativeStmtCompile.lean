module

public import Silmaril.Computability.Complexity.NativeProductEval

@[expose] public section

namespace Silmaril.Computability.Complexity

open Silmaril.Computability.UniformHaltingClock

def encodeProductCfg {p : Program} (c : ProductCodecs p)
    (config : Turing.TM2.Cfg p.tm.Γ p.tm.Λ p.tm.σ) : ProductConfig c :=
  (config.l.map c.labelCode, (c.stateCode config.var,
    List.Vector.ofFn (fun j =>
      (config.stk (c.stackKey.symm j)).map
        (fun symbol => (c.alphabetCode (c.stackKey.symm j) symbol).val))))

def compileStmt {p : Program} {c : ProductCodecs p} :
    Turing.TM2.Stmt p.tm.Γ p.tm.Λ p.tm.σ → Option (EncodedStmt c)
  | .push k f q =>
      (compileStmt (p := p) (c := c) q).map (fun next =>
        .push (c.stackKey k)
          (fun state => (c.alphabetCode k (f (c.stateCode.symm state))).val) next)
  | .peek _ _ _ => none
  | .pop _ _ _ => none
  | .load f q =>
      (compileStmt (p := p) (c := c) q).map (fun next =>
        .load (fun state => c.stateCode (f (c.stateCode.symm state))) next)
  | .branch f q r =>
      (compileStmt (p := p) (c := c) q).bind (fun yes =>
        (compileStmt (p := p) (c := c) r).map (fun no =>
          .branch (fun state => f (c.stateCode.symm state)) yes no))
  | .goto f =>
      some (.goto (fun state => c.labelCode (f (c.stateCode.symm state))))
  | .halt => some .halt

theorem encodeProductCfg_stack_lookup {p : Program} (c : ProductCodecs p)
    (config : p.tm.Cfg) (k : p.tm.K) :
    stackLookup
        (List.Vector.ofFn (fun j =>
          (config.stk (c.stackKey.symm j)).map
            (fun value => (c.alphabetCode (c.stackKey.symm j) value).val)))
        (c.stackKey k) =
      (config.stk k).map (fun value => (c.alphabetCode k value).val) := by
  simp only [stackLookup, List.Vector.get_ofFn]
  rw [c.stackKey.symm_apply_apply]

theorem encodeProductCfg_stack_update {p : Program} (c : ProductCodecs p)
    (config : p.tm.Cfg) (k : p.tm.K) (symbol : p.tm.Γ k) :
    (List.Vector.ofFn (fun j =>
      ((Function.update config.stk k (symbol :: config.stk k)) (c.stackKey.symm j)).map
        (fun value => (c.alphabetCode (c.stackKey.symm j) value).val))) =
      stackUpdate
        (List.Vector.ofFn (fun j =>
          (config.stk (c.stackKey.symm j)).map
            (fun value => (c.alphabetCode (c.stackKey.symm j) value).val)))
        (c.stackKey k)
        ((c.alphabetCode k symbol).val ::
          (config.stk k).map (fun value => (c.alphabetCode k value).val)) := by
  apply List.Vector.ext
  intro j
  by_cases h : j = c.stackKey k
  · subst j
    simp only [List.Vector.get_ofFn, stackUpdate]
    rw [c.stackKey.symm_apply_apply]
    simp [Function.update]
  · have hk : c.stackKey.symm j ≠ k := by
      intro equal
      apply h
      apply_fun c.stackKey at equal
      simpa using equal
    simp [List.Vector.get_ofFn, stackUpdate, Function.update, h, hk]

theorem compileStmt_agrees {p : Program} {c : ProductCodecs p}
    {q : Turing.TM2.Stmt p.tm.Γ p.tm.Λ p.tm.σ}
    {encoded : EncodedStmt c}
    (compiled : compileStmt (p := p) (c := c) q = some encoded)
    (config : Turing.TM2.Cfg p.tm.Γ p.tm.Λ p.tm.σ) :
    productStep encoded (encodeProductCfg c config) =
      encodeProductCfg c (Turing.TM2.stepAux q config.var config.stk) := by
  induction q generalizing encoded config with
  | push k f q ih =>
      simp only [compileStmt] at compiled
      cases hq : compileStmt (p := p) (c := c) q with
      | none => simp [hq] at compiled
      | some next =>
        have hnext : compileStmt (p := p) (c := c) q = some next := hq
        simp [hq] at compiled
        cases compiled
        let updated : Turing.TM2.Cfg p.tm.Γ p.tm.Λ p.tm.σ :=
          { l := config.l
            var := config.var
            stk := Function.update config.stk k (f config.var :: config.stk k) }
        simp only [productStep, encodeProductCfg,
          Turing.TM2.stepAux, Equiv.symm_apply_apply]
        rw [encodeProductCfg_stack_lookup c config k]
        rw [← encodeProductCfg_stack_update c config k (f config.var)]
        convert ih hnext updated using 1 <;> simp [updated, encodeProductCfg]
  | peek k f q ih => simp [compileStmt] at compiled
  | pop k f q ih => simp [compileStmt] at compiled
  | load f q ih =>
      simp only [compileStmt] at compiled
      cases hq : compileStmt (p := p) (c := c) q with
      | none => simp [hq] at compiled
      | some next =>
        have hnext : compileStmt (p := p) (c := c) q = some next := hq
        simp [hq] at compiled
        cases compiled
        simpa [productStep, productSetState, encodeProductCfg,
          Turing.TM2.stepAux, Equiv.symm_apply_apply] using
          ih hnext
            ({ l := config.l
               var := f config.var
               stk := config.stk } : Turing.TM2.Cfg p.tm.Γ p.tm.Λ p.tm.σ)
  | branch f q r ihq ihr =>
      simp only [compileStmt] at compiled
      cases hq : compileStmt (p := p) (c := c) q with
      | none => simp [hq] at compiled
      | some yes =>
        cases hr : compileStmt (p := p) (c := c) r with
        | none => simp [hq, hr] at compiled
        | some no =>
          have hyes : compileStmt (p := p) (c := c) q = some yes := hq
          have hno : compileStmt (p := p) (c := c) r = some no := hr
          simp [hq, hr] at compiled
          cases compiled
          by_cases branch : f config.var
          · simpa [productStep, encodeProductCfg, Turing.TM2.stepAux,
              branch, Equiv.symm_apply_apply] using ihq hyes config
          · simpa [productStep, encodeProductCfg, Turing.TM2.stepAux,
              branch, Equiv.symm_apply_apply] using ihr hno config
  | goto f =>
      simp only [compileStmt, Option.some.injEq] at compiled
      subst encoded
      simp [productStep, productSetLabel, encodeProductCfg, Turing.TM2.stepAux,
        Equiv.symm_apply_apply]
  | halt =>
      simp only [compileStmt, Option.some.injEq] at compiled
      subst encoded
      simp [productStep, productSetLabel, encodeProductCfg, Turing.TM2.stepAux]

end Silmaril.Computability.Complexity
