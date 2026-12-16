module

public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValid.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml X}
  {Post Post' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem ValidRuns.proof_conseq (h : ValidRuns M sem Post Sp D c p) (hQ : ∀ D, Post D ⊆ Post' D)
    (hSp : ∀ D, Sp D ⊆ Sp' D) : ValidRuns M sem Post' Sp' D c p :=
  ⟨h.sup, fun E _ D₁ q t T o hD hS hSo hF D' σ' q' hr => by
    have hok := h.runs E D₁ q t T o hD hS (hSo.anti hSp) hF D' σ' q' hr
    exact ⟨hok.nofault, fun s x r ho => ⟨(hok.out s x r ho).1, hQ _ (hok.out s x r ho).2⟩,
      fun κ r ht => hSp _ (hok.stop κ r ht)⟩⟩

end Pool

end SSA
