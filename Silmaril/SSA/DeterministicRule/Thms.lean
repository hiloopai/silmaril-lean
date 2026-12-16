module

public import Silmaril.SSA.DeterministicRule.Defs
public import Silmaril.SSA.Krishnaswami.Std.EqTEq.Thms
import Silmaril.Proofs.SSA.DeterministicRule.Blocked
import Silmaril.Proofs.SSA.DeterministicRule.Derivation
import Silmaril.Proofs.SSA.DeterministicRule.Example
import Silmaril.Proofs.SSA.DeterministicRule.Pools

/-!
# Neel Krishnaswami's *ssa-v2* — concurrent determinism (L3d)

New proofs on the unchanged pinned model. See
`docs/projects/compilers/ssa-deterministic-rule.md` for the source statements,
the correction to §4.10, and the scope of the two pool results.
-/

public section

universe u

namespace SSA.DeterministicRule

open Nom SepAlg
open scoped ProdAlg

section Counterexample

open Machine Machine.DetCounter

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Trying to take a token already held blocks without faulting in every fitting frame. -/
theorem take_blocked {g w : DetCounter.Tok.{u}} (hj : Join Tok.held g w) :
    (mach 𝔸).Blocked takeT w ∧ ¬ (mach 𝔸).Faults takeT w :=
  Proofs.blocked hj

/-- The missing negative case of L3d. Take `D = s` (even both empty) to satisfy
the name inclusion in `RefNom.agreeNom_of_det_total`. Only left nonblocking fails. -/
theorem det_without_left_nb_false (s D : Finset 𝔸) :
    (mach 𝔸).Equivariant ∧ (mach 𝔸).NoInvent ∧ NomSepAlg.W1 𝔸 DetCounter.Tok.{u} ∧
      (∀ a, (mach 𝔸).PersAct a) ∧ Supports (↑s : Set 𝔸) takeT.{u} ∧
      Supports (↑s : Set 𝔸) (Tree.ret PUnit.unit : Tree sig.{u}.R PUnit.{u + 1}) ∧
      supp (𝔸 := 𝔸) Tok.held.{u} ⊆ s ∧ (mach 𝔸).RefNom s takeT (Tree.ret PUnit.unit) Tok.held ∧
      (mach 𝔸).psiDet PUnit D (Tree.ret PUnit.unit) Tok.held ∧
      (mach 𝔸).psiNb PUnit D (Tree.ret PUnit.unit) Tok.held ∧
      ¬ (mach 𝔸).Diverges (Tree.ret PUnit.unit : Tree sig.{u}.R PUnit.{u + 1}) Tok.held ∧
      ¬ (mach 𝔸).psiNb PUnit D takeT Tok.held ∧
      ¬ (mach 𝔸).AgreeNom s takeT (Tree.ret PUnit.unit) Tok.held :=
  ⟨mach_equivariant, mach_noInvent, tok_w1, mach_persAct, fun π _ => smul_takeT π,
    supports_ret_of_supp (supp_subset fun _ _ => rfl), (supp_tok _).subset.trans (Finset.empty_subset _),
    Proofs.refines s, psiDet_ret D _ _, psiNb_ret D _ _, (mach 𝔸).not_diverges_ret, Proofs.notNb D,
    Proofs.disagrees s⟩

/-- Both embedded trees are safe and strictly ordered at the part with no thread tokens. -/
theorem take_pool_strict {Fml : Type u} [Nominal 𝔸 Fml]
    {sem : Fml → Set (Part 𝔸 DetCounter.Tok.{u} Fml)}
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ)) (s : Finset 𝔸) :
    Pool.Le (mach 𝔸) sem s (Tree.thrF takeT) (Tree.ret PUnit.unit) (Tok.held, emp) ∧
      ¬ Pool.Le (mach 𝔸) sem s (Tree.ret PUnit.unit) (Tree.thrF takeT) (Tok.held, emp) :=
  Proofs.strictPool hsem s

/-- In Krishnaswami's earlier counterexample without *right* nonblocking, the
right tree does satisfy the remaining no-divergence hypothesis of L3d. -/
theorem freeTake_not_diverges : ¬ (mach 𝔸).Diverges freeTake Tok.held :=
  ((oneOut_freeTake (𝔸 := 𝔸)).of_exit (.step freeTake_step (.step takeT_step (.ret _ _)))).1

end Counterexample

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {r r' : CTm T Γ l .reg} {ε ε' : 𝓔.E Γ} {j : CJudg T 𝓔}

/-- Use an original rule with extended derivations as premises. -/
theorem Der.step {c : CRule} (h : CStep Sg 𝓔 Ax (Der Sg 𝓔 Ax) c j) : Der Sg 𝓔 Ax j :=
  .rule h (fun _ d => d)

/-- Embed a derivation using any subset of the original rules. -/
theorem Der.ofOn {R : CRule → Prop} (h : CDerOn Sg 𝓔 Ax R j) : Der Sg 𝓔 Ax j :=
  Proofs.ofOn h

/-- Embed a pinned derivation with all its judgement indices unchanged. -/
theorem Der.ofCDer (h : CDer Sg 𝓔 Ax j) : Der Sg 𝓔 Ax j := Der.ofOn h.toOn

/-- Transfer the right effect to the left via the inner determinism rule. -/
theorem Der.det_effect (hr : Der Sg 𝓔 Ax (.reg .part L r P ε)) (hn : 𝓔.pred .nb ε)
    (hr' : Der Sg 𝓔 Ax (.reg .tot L r' P ε')) (hd : 𝓔.pred .det ε') (hn' : 𝓔.pred .nb ε')
    (hle : Der Sg 𝓔 Ax (.eqReg false L (CTm.choice r r') r' P)) :
    Der Sg 𝓔 Ax (.reg .part L r P ε') :=
  .step (.eqEffectReg .part hr (.det hr hn hr' hd hn' hle) (.step (.forgetReg hr')))

section Model

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)

/-- The two programs in the example can also be used with a pool-only premise. -/
theorem Sequential.retUnit : Sequential (CTm.retUnit T Γ) :=
  fun _ => ⟨Tree.ret PUnit.unit, (Tree.thrF_ret _).symm⟩

theorem Sequential.exhaleEmp : Sequential (exhaleEmp T Γ) := by
  intro γ
  refine ⟨I.exhale .unit ((Assn.emp : Assn I (.unit :: Γ)).fam γ), ?_⟩
  exact Tree.bind_ret _

/-- Ghost choice preserves the property of being an embedded model tree. -/
theorem Sequential.choice (hr : Sequential r) (hr' : Sequential r') :
    Sequential (CTm.choice r r') :=
  Proofs.sequentialChoice hr hr'

include hE hI hW1

/-- P9b needs a token-free test part for each heap. Other parts in the
precondition may contain tokens. No determinism premise is needed for this step. -/
theorem ref_of_pool_choice (hr : Sequential r) (hr' : Sequential r')
    (hp : ∀ γ q, q ∈ P.sat γ → ∃ o, ((q.1.1, emp), o) ∈ P.sat γ)
    (hle : PoolEqAt (CTm.choice r r') r' P) : CRefReg r r' P :=
  Proofs.ofPoolChoice hE hI hW1 hr hr' hp hle

include hL

/-- All four pool observations agree. The denotations may have unbounded depth. -/
theorem pool_of_typed (he : TEqAt L r r' P) : PoolEqAt r r' P :=
  Proofs.ofTyped hE hI hW1 hL he

include hLP

/-- A pool-only refinement premise suffices for embedded programs when each
input heap can also be tested with empty tokens. -/
theorem sequential_det (hr : Sequential r) (hr' : Sequential r')
    (hp : ∀ γ q, q ∈ P.sat γ → ∃ o, ((q.1.1, emp), o) ∈ P.sat γ)
    (hle : PoolEqAt (CTm.choice r r') r' P)
    (vl : (CJudg.reg .part L r P ε).Valid (EffSem.std hE hI hW1 hL)) (hn : 𝓔.pred .nb ε)
    (vr : (CJudg.reg .tot L r' P ε').Valid (EffSem.std hE hI hW1 hL))
    (hd : 𝓔.pred .det ε') (hn' : 𝓔.pred .nb ε') : TEqAt L r r' P ∧ PoolEqAt r r' P :=
  let he := teqAt_det_total hE hI hW1 hLP hL (ref_of_pool_choice hE hI hW1 hr hr' hp hle)
    vl.2 (𝓔.has_fx.2 hn) vr.2 (𝓔.has_fx.2 hd) (𝓔.has_fx.2 hn') vr.1 vl.1 (CValidRegT.forget vr.1)
  ⟨he, pool_of_typed hE hI hW1 hL he⟩

variable (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
    {P : CAssn T Γ}, Ax L r r' P → CValidReg L r P → CValidReg L r' P → TEqAt L r r' P)

include hW2 hSg hAx

/-- All typings and inner equations have their meaning in the typed tree model. -/
theorem Der.sound_inner (h : Der Sg 𝓔 Ax j) (hi : Inner j) :
    j.Sem (fun _ => EqSem.ofTEq T hE hI hW1 hLP) (EffSem.std hE hI hW1 hL) :=
  Proofs.soundInner hE hI hW1 hW2 hL hLP hSg hAx h hi

/-- Both forms of inner equation hold of pools, even when the derivation uses
`eq-effect`. There is no thread-former, depth or token restriction. -/
theorem Der.sound_pool (h : Der Sg 𝓔 Ax j) (hi : Inner j) :
    j.Sem (fun _ => EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) :=
  Proofs.semPool hE hI hW1 hL hLP (Der.sound_inner hE hI hW1 hW2 hL hLP hSg hAx h hi)

end Model

section Standard

open SSA.Std

variable {Δ : Ctx Std.sig} {k : Std.sig.LTy} {K : LTyR (thr 𝔸).parts Δ k}
  {s t : CTm (thr 𝔸) Δ k .reg} {F : CAssn (thr 𝔸) Δ} {i : CJudg (thr 𝔸) (eff 𝔸)}

/-- The standard model discharges the machine, specification and signature assumptions. -/
theorem Der.std_inner (h : Der (specs 𝔸) (eff 𝔸) (ax 𝔸) i) (hi : Inner i) :
    i.Sem (fun _ => teqEq 𝔸) (effSem 𝔸) :=
  Der.sound_inner equivariant noInvent Heap.w1 w2 localAct (locksPrecise_of_precise thr_precise)
    specs_valid teqAt_ax h hi

/-- Standard-model soundness at pool equality for typings and inner equations. -/
theorem Der.std_pool (h : Der (specs 𝔸) (eff 𝔸) (ax 𝔸) i) (hi : Inner i) :
    i.Sem (fun _ => poolEq 𝔸) (effSem 𝔸) :=
  Der.sound_pool equivariant noInvent Heap.w1 w2 localAct (locksPrecise_of_precise thr_precise)
    specs_valid teqAt_ax h hi

/-- The two relations on a derived region equation, at every part of its precondition. -/
theorem Der.std_eq (h : Der (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg false K s t F)) :
    TEqAt K s t F ∧ PoolEqAt s t F :=
  ⟨(ceqReg_ofTEq_iff_teqAt equivariant noInvent Heap.w1
      (locksPrecise_of_precise thr_precise)).1 (h.std_inner rfl),
    ((ceqReg_pool_iff equivariant noInvent Heap.w1 localAct).1 (h.std_pool rfl)).2.2⟩

variable (P : CAssn (thr 𝔸) Δ)

/-- A total typing may have a deterministic effect that omits `nb`, by weakening.
This concerns the annotation. The program here always returns. -/
theorem det_effect_without_nb :
    ∃ ε : (eff 𝔸).E Δ, (eff 𝔸).pred .det ε ∧ ¬ (eff 𝔸).pred .nb ε ∧
      CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
        (.reg .tot (unitExit (thr 𝔸) Δ) (CTm.retUnit (thr 𝔸) Δ) P ε) :=
  Proofs.detWithoutNb P

/-- The choice premise of the example follows from the original rules alone. -/
theorem exhale_choice :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg false (unitExit (thr 𝔸) Δ)
      (CTm.choice (exhaleEmp (thr 𝔸) Δ) (CTm.retUnit (thr 𝔸) Δ)) (CTm.retUnit (thr 𝔸) Δ) P) :=
  Proofs.choiceEq P

/-- A `det` derivation for syntactically distinct regions. Use `Der.std_eq`
to read it at typed and pool equality. -/
theorem exhale_eq :
    Der (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg false (unitExit (thr 𝔸) Δ)
      (exhaleEmp (thr 𝔸) Δ) (CTm.retUnit (thr 𝔸) Δ) P) :=
  Proofs.exhaleEq P

/-- Reuse the derived equation to obtain the read-only predicate as well. -/
theorem exhale_effect :
    Der (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part (unitExit (thr 𝔸) Δ) (exhaleEmp (thr 𝔸) Δ) P Fx.one) :=
  Proofs.exhaleEffect P

end Standard
end SSA.DeterministicRule
