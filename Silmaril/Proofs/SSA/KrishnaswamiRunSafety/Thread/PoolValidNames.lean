module

public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidNames.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem ValidRuns.proof_names (hW : NomSepAlg.W1 𝔸 W) (h : ValidRuns M sem Post Sp D c p) :
    ValidRuns M sem (fun D' => {y | y ∈ Post D' ∧ supp y.2 ⊆ D'}) Sp D c p :=
  ⟨h.sup, fun E _ D₁ q t T o hD hS hSo hF D' σ' q' hr => by
    have hok := h.runs E D₁ q t T o hD hS hSo hF D' σ' q' hr
    have hK : Known E D' σ' q' :=
      Known.reach hW hr (hS.known (h.sup.mono (Finset.coe_subset.2 hD)))
    exact ⟨hok.nofault, fun s x r ho =>
      ⟨(hok.out s x r ho).1, (hok.out s x r ho).2, (Cfg.supports_out hK.pool ho).2.2⟩,
      hok.stop⟩⟩

end Pool

end SSA
