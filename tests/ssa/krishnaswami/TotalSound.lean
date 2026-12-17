module

import Silmaril.SSA.KrishnaswamiTotalSound.Thms
import Silmaril.SSA.KrishnaswamiHereditaryEnd.Std.TotClEnd.Thms

/-!
Public clients of [Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)'s
*SSA-v2* at `aa55df56b101537cecd84b3411535fad12ca07fb`. These combinations and
rule restrictions are Silmaril examples. See the
[guide](../../../docs/ssa/ssa-v2/krishnaswami-total-sound.md).
-/

universe u

namespace SSA.TotalSoundClient

open Nom SepAlg
open scoped Pointwise ProdAlg

section Pools

open Pool

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

/-- The new premise also suffices for the historical converse. -/
theorem historical (hw : NomSepAlg.W1 A W) (he : M.Equivariant) (hi : M.NoInvent)
    (hl : ∀ a, M.LocalAct a) (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ)) :
    V4b3f8f5b.SC.Pool.DetConv M sem :=
  Vaa55df56.SC.Pool.DetConvStart.detConv (Vaa55df56.SC.Pool.detConvStart hw he hi hl h0 hs)

/-- Use the new premise without requiring any behavior from an ill-fitting start. -/
theorem reverseAtStart (h : Vaa55df56.SC.Pool.DetConvStart M sem)
    {D : Finset A} {p : Part A W F} {c d : Tree (thrSigF A F S).R X}
    (hp : supp p ⊆ D) (hle : LeRet M sem D c d p) (hd : V4b3f8f5b.SC.Pool.DetR M sem D d p)
    (hnd : ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] (K : Finset A)
      (T : Tbl A W F) (t : A) (o : Option F) (q : E.Q), D ⊆ K → Start E K T t p o q →
      Fits sem (Cfg.one T t d p o) (E.part q) → ¬ (sys M sem E).Div (K, Cfg.one T t d p o, q)) :
    LeRet M sem D d c p :=
  h hp hle hd hnd

end Pools

open Designated Designated.Ref Designated.SC
open Designated.SC.Std hiding eff
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open SSA.Vff77e904.SC.Std (eff eff_actValid)
open SSA.Ref (CRuleD16 scRunsTotClSafety scTotCl)
open SSA.Vaa55df56.Ref (TotClLocalEnds)
open SSA.Vaa55df56.SC.Std (detSoundOrderIn_totCl_std satOrderIn_totCl_std)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {R : Bool → CRuleD16 → Prop}

/-- The generic induction needs the local-triple premise here only if the law rule is enabled.
This specialization allows both determinism and nominal uniformity. -/
theorem soundWithSelectedLaws (hLoc : ∀ b, R b .law → TotClLocalEnds (thr 𝔸))
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {j : Vff77e904.Ref.CJudg (thr 𝔸) (eff 𝔸)}
    (h : Va743ddf4.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    j.SemIn (scRunsTotClSafety equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid)
      fun _ => poolEqRuns 𝔸 :=
  Vaa55df56.Ref.CDerOn.soundIn_totCl _ equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid
    (eff_actValid 𝔸) not_blocked (fun b hb => satOrderIn_totCl_std (hLoc b hb) b)
    (fun _ _ => EqSemRuns.pool_inOrder equivariantD16 noInventD16 Heap.w1 localActD16)
    (fun _ _ => detSoundOrderIn_totCl_std) hU
    (fun _ _ => EqSemRuns.pool_unifN _ equivariantD16 noInventD16 Heap.w1 localActD16) h

/-- Keep every rule except the law schema and arbitrary-map uniformity at both flags. -/
theorem soundRestricted {j : Vff77e904.Ref.CJudg (thr 𝔸) (eff 𝔸)}
    (h : Va743ddf4.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸)
      (fun _ k => k ≠ .law ∧ k ≠ .fixUnif) j) :
    j.SemIn (scRunsTotClSafety equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid)
      fun _ => poolEqRuns 𝔸 :=
  soundWithSelectedLaws (fun _ hb => (hb.1 rfl).elim) (fun _ hb => (hb.2 rfl).elim) h

/-- The same conclusion for a derivable total region follows via the original induction.
This route only uses enabled uniformity. It gives no triple for an arbitrary local
region assumed valid in the hereditary relation. -/
theorem regionByInclusion (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {r : CTm (thr 𝔸) Γ ξ l .reg}
    {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : Va743ddf4.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .tot L r P ε)) :
    (scTotCl (thr 𝔸)).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P ((eff 𝔸).fx ε) :=
  ⟨Va743ddf4.SC.Std.CDerOn.totCl_std hU h, (Va743ddf4.SC.Std.CDerOn.sound_std hU h).2⟩

/-- Compose conditional region soundness with the closed-program end theorem. -/
theorem closedTriple (hLoc : TotClLocalEnds (thr 𝔸))
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {A : sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : (eff 𝔸).E []}
    (h : Va743ddf4.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ w ∈ Pre, (((w, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (model 𝔸).Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  SSA.SC.Std.scTotCl_run_tripleTotal_std
    (Vaa55df56.SC.Std.CDerOn.regT_std_totCl hLoc hU h).1 hPre

noncomputable section

private abbrev reply : CTm (thr ℕ) [] .nil (.arr .unit) .reg := .app .stoup .unit

private abbrev post : CAssn (thr ℕ) [.unit] :=
  (Designated.Ref.obsA (thr ℕ) [.unit] ⊤ ∅).star .top

private abbrev entry : CAssn (thr ℕ) [] := post.subst .unit

private theorem typed :
    Va743ddf4.Ref.CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ)
      (fun _ k => k ≠ .law ∧ k ≠ .fixUnif)
      (.reg .tot (.arr .unit post Fx.one) reply entry Fx.one) :=
  .app (by decide) .tot (.stoup (by decide) .tot) .unit (Fx.le_refl _)

/-- A closed unit return has the scheduler's total triple from every heap. -/
theorem unitReturn :
    (model ℕ).Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (reply.den (PUnit.unit : (model ℕ).env [])))))
      Set.univ (Machine.plus (exitPostT (Assn.top : CAssn (thr ℕ) [.unit]))) := by
  refine SSA.SC.Std.scTotCl_run_tripleTotal_std (soundRestricted typed).1 ?_
  intro w _
  unfold entry
  rw [subst_sat]
  let : SepAlg (Tok ℕ (thr ℕ).Fml) := NomSepAlg.toSepAlg ℕ
  let : SepAlg (Part ℕ (Heap ℕ) (thr ℕ).Fml) := NomSepAlg.toSepAlg ℕ
  exact ⟨(emp, Obs.obs ⊤ ∅), ((w, emp), Obs.none), ⟨rfl, rfl⟩, trivial,
    join_comm (join_emp _), Obs.join_none_right _⟩

end

end SSA.TotalSoundClient
