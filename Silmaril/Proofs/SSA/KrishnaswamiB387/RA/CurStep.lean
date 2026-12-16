module

public import Silmaril.SSA.KrishnaswamiDec16.RA.CurStep.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.Inv.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.Can.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/CurStep.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open Pool

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}
  {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X] {R : Over M Mem} {t₀ : 𝔸}
  {𝒱 : Views 𝔸} {σ : Cfg 𝔸 S W Fml X} {m : Mem}

namespace CurAll

variable {g : Part 𝔸 W Fml} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml}

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem proof_base_sub (hC : CurAll R t₀ 𝒱 σ m) {e : Part 𝔸 W Fml} {k : S.Kind} {v : S.Arg k}
    {B : Finset 𝔸} {b : S.Ret k} {V' : RA.View 𝔸} {m' : Mem}
    (hp : σ.pool.val t = some (c, p)) (hpe : Join p.1 e.1 (R.erase m))
    (hne : M.step ⟨k, v⟩ p.1 ≠ none)
    (hact : R.MR.ActStep (⟨k, (v, 𝒱.view (untid t₀ t))⟩ : (S.withView 𝔸).Act) m B (b, V') m')
    {q : Mem} (hq : Sub q m) (hs : Sub (R.erase q) e.1) : Sub q m' := by
  obtain ⟨pR, ⟨f, hf⟩, epR, hcur⟩ := hC.thr t c p hp
  have hjR := join_comm hf
  obtain ⟨pR', hjR', -⟩ := R.act_cur k v hcur hjR (by rw [epR]; exact hne) B b V' m' hact
  have heq : R.erase f = e.1 := R.erase_frame hjR (by rw [epR]; exact hpe)
  exact R.sub_frame hq hjR (by rw [heq]; exact hs) hjR'

end CurAll

end RAV

end SSA
