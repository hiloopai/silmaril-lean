module

public import Silmaril.SSA.RunCong.StandardLaws.Defs

/-!
Fitting observers for Neel Krishnaswami's SC semantics in *ssa-v2*.
Independent Silmaril proofs, 17 December 2026.
-/

public section

namespace SSA.Pool

open Nom SepAlg
open scoped ProdAlg

universe u

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
  {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Tree S.R X}

theorem StandardLaws.first_step (hs : HasStart S X sem D p)
    (hv : ValidRuns M sem Q (fun _ => ∅) D (Tree.thrF (Tree.bind (Tree.op ⟨k, v⟩) κ)) p) :
    M.step ⟨k, v⟩ p.1 ≠ none := by
  obtain ⟨D', g, t, T, o, hd, hst, fit⟩ := hs.quiet
  rw [Tree.op, Tree.bind_node, Tree.thrF_node_mk] at hv
  have ok := hv.runs (Env.quiet 𝔸 W Fml X) D' g t T o hd hst (stopOk_empty o) (fit _) _ _ _ (.refl _)
  intro h
  exact ok.nofault ⟨t, _, p, FMap.val_single_self _ _, ThrFault.of_step_none h⟩

end SSA.Pool

namespace SSA.Designated.SC

open SSA.Ref SSA.Designated.Ref Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {I : Model 𝔸 𝒟 W}
  {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

theorem StandardLaws.reg_fitting :
    PoolRelRuns.Reg L s s' (fitting P) ↔ PoolRelRuns.Reg L s s' P := by
  refine ⟨?_, fun h γ q hq => h γ q hq.1⟩
  intro h γ q hq D hγ hp
  by_cases hs : Pool.HasStart I.sig (I.lab l) T.sem D q.1
  · exact h γ q ⟨hq, hs.cast.any⟩ D hγ hp
  · have hc := supports_denD s γ hγ
    have hc' := supports_denD s' γ hγ
    exact ⟨Pool.ValidRuns.of_not_hasStart hs hc, Pool.ValidRuns.of_not_hasStart hs hc',
      Pool.LeR.of_not_hasStart hs hc hc', Pool.LeR.of_not_hasStart hs hc' hc⟩

variable {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}

theorem StandardLaws.act_inv {f : S.EOp} {a : I.ty (S.esrc f)} {κ : I.ty (S.etrg f) → I.T X}
    (hs : Pool.HasStart I.sig X T.sem D p)
    (hv : Pool.ValidRuns I.Mt T.sem Q (fun _ => ∅) D (Tree.thrF (Tree.bind (I.act f a) κ)) p) :
    I.mach.step ⟨f, a⟩ p.1 ≠ none := by
  have hn := Pool.StandardLaws.first_step (M := I.Mt) (k := .inl f) (v := a) hs hv
  exact fun e => hn ((Machine.only_step_of (Machine.only_mem hn) p.1).trans e)

theorem StandardLaws.observe_inv {A : S.Ty} {F : Fam 𝔸 (I.ty A) W} {κ : I.ty A → I.T X}
    (hs : Pool.HasStart I.sig X T.sem D p)
    (hv : Pool.ValidRuns I.Mt T.sem Q (fun _ => ∅) D (Tree.thrF (Tree.bind (I.observe A F) κ)) p) :
    F.Functional ∧ ∃ e : I.ty A, p.1 ∈ SepAlg.star (F.sat e) Set.univ := by
  have hn := Pool.StandardLaws.first_step (M := I.Mt) (k := .inr (.observe A)) (v := F) hs hv
  have hf : F.Functional := Machine.only_mem hn
  have hO := Machine.withGhostT_step_observeD16 (M₀ := I.mach) hf p.1
  obtain ⟨_, e, g, w, hj, hw, _⟩ := orFault_ne_none (fun h => hn (hO.trans h))
  exact ⟨hf, e, w, g, hw, trivial, join_comm hj⟩

end SSA.Designated.SC
