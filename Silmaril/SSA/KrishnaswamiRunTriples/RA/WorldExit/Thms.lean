module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.WorldStep.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.RA.Sched.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunTriples.RA.WorldExit

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/WorldExit.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem₀ Mem : Type} [NomSepAlg 𝔸 Mem₀] [NomSepAlg 𝔸 Mem] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {MR₀ : Machine 𝔸 (S.withView 𝔸) Mem₀} {MR : Machine 𝔸 (S.withView 𝔸) Mem}
  {MB : Beside MR₀ MR} {semR : RSem 𝔸 Mem Fml} {E : XFam 𝔸 S Mem Fml} {W : WExt MB E}
  {Qm : RPostQ 𝔸 Mem Fml X} {Spm : RPostS 𝔸 Mem Fml} {g : Part 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {m m' : Mem₀} {d : WData 𝔸 S Mem Fml X} {z : Part 𝔸 Mem Fml}

/-- A good configuration is good with more names known. -/
theorem Good.mono (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) (h : Good MB semR W Qm Spm g D σ 𝒱 m d z)
    (hD : D ⊆ D') : Good MB semR W Qm Spm g D' σ 𝒱 m d z :=
  Good.proof_mono hQm hSpm h hD

/-- **At the end, the whole.**  The main thread has its postcondition, and the whole is its part,
a rest `r`, and the part `g` of the environment. -/
theorem Good.done_frame (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {x : X} (hx : σ.Done x) :
    ∃ r pr : Part 𝔸 Mem Fml, (x, 𝒱.view Thr.main, d.pt Thr.main) ∈ Qm D ∧
      Join (d.pt Thr.main) r pr ∧ Join pr g z :=
  Good.proof_done_frame h hx

/-- **The exit of a run, with the frame.**  A run of the RA pool that exits from a good
configuration has the outcome of a run whose new names avoid the names known; at its end more
names are known, the view of the main thread is above its first view, the main thread has its
postcondition with the part `p₁`, and the whole is `(p₁ · r) · g`, where `g` is the part of the
environment at the start; the memory of the pool is that of the whole.  The steps of the machine
of the pool do not lower the view. -/
theorem Good.exits_frame (hE : MR₀.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
    (hvg : ViewGrows MR₀) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) {B : Finset 𝔸} {x : X} {V : RA.View 𝔸}
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) (hx : RPoolExitsV MR₀ (σ, 𝒱) m B x V m') :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (m₁ : Mem₀) (D₁ : Finset 𝔸)
      (p₁ r pr z₁ : Part 𝔸 Mem Fml),
      Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) ∧ Disjoint B₁ D ∧ D ⊆ D₁ ∧
        𝒱.view Thr.main ≤ V₁ ∧ (x₁, V₁, p₁) ∈ Qm D₁ ∧ Join p₁ r pr ∧ Join pr g z₁ ∧
        MB.mem z₁.1 = m₁ :=
  Good.proof_exits_frame hE hW1 hvg hQm hSpm h hx

/-! ## A closed program -/

/-- **A closed program that is RA-safe with the clauses of a family, at its exit, with the
frame.**  The whole `z` at the start is the part `p` of the program, the part `x` of the
extension and the part `g` of the environment; it has no handle and no lock.  A run of the pool
that exits has the outcome of a run whose new names avoid the names known; the last view of the
main thread is above `V`; the last whole is `(p₁ · r) · g` with `(x₁, V₁, p₁)` in the
postcondition. -/
theorem rSafeX_exits_frame (hE : MR₀.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
    (hvg : ViewGrows MR₀) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) [Nonempty Fml]
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p x Gx : Part 𝔸 Mem Fml} {V : RA.View 𝔸}
    (hs : RSafeX MR semR E Qm Spm D V c p) (hx : W.Inv x z.1) (hxg : Join x g Gx)
    (hj : Join p Gx z) (hh : z.2.1 = FMap.empty) (hc : z.2.2.1 = FMap.empty)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) {B : Finset 𝔸} {y : X} {V' : RA.View 𝔸}
    (hex : RPoolExitsV MR₀ (St.init (Tree.forget c), Views.init V) (MB.mem z.1) B y V' m') :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (m₁ : Mem₀) (D₁ : Finset 𝔸)
      (p₁ r pr z₁ : Part 𝔸 Mem Fml),
      Res.mk B (y, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ Disjoint B₁ D ∧ D ⊆ D₁ ∧ V ≤ V₁ ∧
        (x₁, V₁, p₁) ∈ Qm D₁ ∧ Join p₁ r pr ∧ Join pr g z₁ ∧ MB.mem z₁.1 = m₁ :=
  proof_rSafeX_exits_frame hE hW1 hvg hQm hSpm hs hx hxg hj hh hc hz hex

/-- **Step 1 is the case with no clause.**  A closed program that is RA-safe in the sense of step 1
(`RSafeD`), from the memory of a whole `p · g`: a run of the RA pool that exits has the outcome of
a run whose new names avoid the names known, whose last view of the main thread is above `V`, and
whose last memory is that of `(p₁ · r) · g`, with `(x₁, V₁, p₁)` in the postcondition.  Nothing here
is about SC: the machine is any machine at views that is equivariant and does not lower the
view. -/
theorem rSafeD_exits_frame [Nonempty Fml] (hE : MR.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
    (hvg : ViewGrows MR) {Q₁ : RPostQ 𝔸 Mem Fml X} {Sp₁ : RPostS 𝔸 Mem Fml}
    (hQ : ∀ D D', D ⊆ D' → Q₁ D ⊆ Q₁ D') (hSp : ∀ D D', D ⊆ D' → Sp₁ D ⊆ Sp₁ D')
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} {V : RA.View 𝔸}
    (hs : RSafeD MR semR Q₁ Sp₁ D V c p) (hj : Join p g z) (hh : z.2.1 = FMap.empty)
    (hl : z.2.2.1 = FMap.empty) (hz : supp (𝔸 := 𝔸) z ⊆ D) {B : Finset 𝔸} {y : X}
    {V' : RA.View 𝔸} {n' : Mem}
    (hex : RPoolExitsV MR (St.init (Tree.forget c), Views.init V) z.1 B y V' n') :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (D₁ : Finset 𝔸) (p₁ r pr z₁ : Part 𝔸 Mem Fml),
      Res.mk B (y, V', n') = Res.mk B₁ (x₁, V₁, z₁.1) ∧ Disjoint B₁ D ∧ D ⊆ D₁ ∧ V ≤ V₁ ∧
        (x₁, V₁, p₁) ∈ Q₁ D₁ ∧ Join p₁ r pr ∧ Join pr g z₁ :=
  proof_rSafeD_exits_frame hE hW1 hvg hQ hSp hs hj hh hl hz hex

end RAV

end SSA
