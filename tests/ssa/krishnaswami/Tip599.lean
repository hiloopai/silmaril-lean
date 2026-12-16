module

import Silmaril.SSA.Krishnaswami599.Thms

/-!
# Clients of Neel Krishnaswami’s SSA calculus at 59941fd

These Silmaril examples combine the new results with the previous APIs.
-/

open SSA
open scoped ProdAlg

-- Reflect an equation of embeddings, then change signatures.
example {S S' : Sig} (f : Sig.Hom S S') {tid lck : S.Base}
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u v : LTm S Γ L P}
    (h : EEqv (fun {_ _} (_ _ : ETm S tid lck _ _ .reg) => False)
      (u.toE tid lck) (v.toE tid lck)) :
    LEqv (u.map f) (v.map f) :=
  LEqv.map f (LEqv.toE_iff.mp h)

example {S : Sig} {F : S.Flip} {tid lck : S.Base} {Γ : Ctx S} {K L : S.LTy}
    {u v : ETm S tid lck Γ L .reg} {t t' : ETm S tid lck Γ K (.lab L)}
    (h : EEqv (FlipAx F tid lck) u v) (ht : EEqv (FlipAx F tid lck) t t') :
    EEqv (FlipAx F tid lck) (u.ssubst t) (v.ssubst t') :=
  FlipAx.eqv_ssubst h ht

open Nom RAV RAV.Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml}
  {D : Finset 𝔸} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml}

-- Forget just the support condition on the family.
example {v : Val 𝔸} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml 𝔸}
    (h : allocAtHolds599 semR app v D V p K) :
    allocAtHolds semR app v D V p K := by
  obtain ⟨Q, _, hQ, hrest⟩ := h
  exact ⟨Q, hQ, hrest⟩

-- No final-state restriction is needed for fault freedom.
example [Nonempty Fml] {X : Type} [Nominal 𝔸 X] {g z : APart 𝔸 Fam Fml}
    {c : Tree (thrSigF 𝔸 Fml (Atomic.asig 𝔸)).R X}
    (hs : ASafe599 semR app (fun _ => Set.univ) (fun _ => Set.univ) D V c p)
    (hj : SepAlg.Join p g z) (hc : z.1.2 = FMap.empty) (hh : z.2.1 = FMap.empty)
    (hl : z.2.2.1 = FMap.empty) (hz : supp (𝔸 := 𝔸) z ⊆ D) :
    ¬ RPoolFaults (Atomic.mach 𝔸) (St.init (Tree.forget c), Views.init V) z.1.1 :=
  aSafe_not_faults (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl) hs hj hc hh hl hz

#check Ref.CtxEqAt.of_er_eq
#check Ref.CDerOn9BA.ctxEqAt_thr
#check Ref.CtxEqAt.out_er
#check Pool.RoU.bind
