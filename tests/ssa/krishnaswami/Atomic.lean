module

import Silmaril.SSA.KrishnaswamiAtomic.Thms
meta import Lean.Elab.Command

/-! Clients of Neel Krishnaswami's SSA calculus at d0f1526. -/

open SSA Nom RAV RAV.Atomic
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml}
  {D : Finset 𝔸} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml}

-- Keep the original allocation interface available alongside the stronger one.
example {v : Val 𝔸} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml 𝔸}
    (h : Marked.RAV.Atomic.allocAtHolds semR app v D V p K) :
    RAV.Atomic.allocAtHolds semR app v D V p K := by
  obtain ⟨Q, _, hv, hk⟩ := h
  exact ⟨Q, hv, hk⟩

-- The exit post may grow with the set of known names. Use an empty stop post.
example [Nonempty Fml] {X : Type} [Nominal 𝔸 X] {g z : APart 𝔸 Fam Fml}
    {c : Tree (thrSigF 𝔸 Fml (Atomic.asig 𝔸)).R X}
    {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} (hg : ∀ A B, A ⊆ B → Q A ⊆ Q B)
    (hs : Marked.RAV.Atomic.ASafe semR app Q (fun _ => ∅) D V c p)
    (hj : SepAlg.Join p g z) (hc : z.1.2 = FMap.empty) (hh : z.2.1 = FMap.empty)
    (hl : z.2.2.1 = FMap.empty) (hz : supp (𝔸 := 𝔸) z ⊆ D) :
    ¬ RPoolFaults (Atomic.mach 𝔸) (St.init (Tree.forget c), Views.init V) z.1.1 :=
  aSafe_not_faults hg (fun _ _ _ => Set.Subset.rfl) hs hj hc hh hl hz

-- This syntactic erasure law needs no validity or pool-law hypotheses.
example {S : Sig} {W : Type} [NomSepAlg 𝔸 W] {I : Marked.Ref.Model 𝔸 S W}
    {T : Marked.Ref.ThrModel I} {Γ Γ' : Ctx S} {ξ : Comp Γ} {ξ' : Comp Γ'}
    {l l' : S.LTy} {K : S.CTy} (C : Marked.Ref.CCtx T Γ' ξ' l' Γ ξ l K)
    {r r' : Marked.Ref.CTm T Γ' ξ' l' .reg} (h : r.er = r'.er) :
    (C.plug r).er = (C.plug r').er :=
  Marked.Ref.CCtx.er_plug_congr C h

#check Marked.Ref.CDerOn.ctxEqAt_thr
#check Marked.RAV.Atomic.ASafe.old
#check Marked.RAV.RSafeDF.above_map

open Lean in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Silmaril.SSA.KrishnaswamiAtomic.Thms
    | throwError "Missing atomic calculus"
  unless env.header.moduleData[idx.toNat]!.constNames.isEmpty do
    throwError "The export module should not introduce new constants"
  for (name, target) in #[(`SSA.Marked.RAV.Atomic.ASafe, ``SSA.RAV.Atomic.ASafe599),
      (`SSA.Marked.Ref.CDerOn.ctxEqAt_thr, ``SSA.Ref.CDerOn9BA.ctxEqAt_thr),
      (`SSA.Marked.Ref.CTm, ``SSA.Ref.CTm9BA)] do
    unless getAliases env name false == [target] do
      throwError "Expected {name} to resolve to {target}"
