module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PiSafe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafe.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

variable (M : Machine 𝔸 S W)

variable {Fml : Type u} [Nominal 𝔸 Fml]
  (sem : Fml → Set (Part 𝔸 W Fml)) (Ψ : SegPred M)
  (gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop) {X : Type u} [Nominal 𝔸 X]

variable {M sem Ψ gen}

variable {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem PiSafeFRev.mono {R R' : SafeRelD 𝔸 S W Fml X}
    (hR : ∀ Q Sp D c p, R Q Sp D c p → R' Q Sp D c p) (hF : M.PiSafeFRev sem Ψ gen R Q Sp D c p) :
    M.PiSafeFRev sem Ψ gen R' Q Sp D c p :=
  PiSafeFRev.proof_mono hR hF

theorem PiSafeRev.unfold (hs : M.PiSafeRev sem Ψ gen Q Sp D c p) :
    M.PiSafeFRev sem Ψ gen (M.PiSafeRev sem Ψ gen) Q Sp D c p :=
  PiSafeRev.proof_unfold hs

theorem PiSafeRev.fold (h : M.PiSafeFRev sem Ψ gen (M.PiSafeRev sem Ψ gen) Q Sp D c p) :
    M.PiSafeRev sem Ψ gen Q Sp D c p :=
  PiSafeRev.proof_fold h

/-- Coinduction. -/
theorem PiSafeRev.coind (R : SafeRelD 𝔸 S W Fml X)
    (hstep : ∀ Q Sp D c p, R Q Sp D c p →
      M.PiSafeFRev sem Ψ gen (fun Q Sp D c p => R Q Sp D c p ∨ M.PiSafeRev sem Ψ gen Q Sp D c p)
        Q Sp D c p)
    (h : R Q Sp D c p) : M.PiSafeRev sem Ψ gen Q Sp D c p :=
  PiSafeRev.proof_coind R hstep h

theorem PiSafeRev.supports (hs : M.PiSafeRev sem Ψ gen Q Sp D c p) : Supports (↑D : Set 𝔸) c :=
  hs.unfold.sup

/-- At an exit: `ret x` is `π`-safe if the predicate holds of a `ret`, and the exit is in the
postcondition. -/
theorem piSafe_retRev {x : X} (hs : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hΨ : Ψ (Tree.End 𝔸 Fml S X) D (Tree.ret (Sum.inl x)) p.1) (hQ : (x, p) ∈ Q D) :
    M.PiSafeRev sem Ψ gen Q Sp D (Tree.ret x) p :=
  proof_piSafe_retRev hs hΨ hQ

/-- At a thread node: the node is `π`-safe if the predicate holds of a `ret`, the generator has `π`,
and the clause of the node holds. -/
theorem piSafe_thrRev {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hΨ : Ψ (Tree.End 𝔸 Fml S X) D
      (Tree.ret (Sum.inr (Tree.fs 𝔸 (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ)))) p.1)
    (hg : gen ⟨.inr k, v⟩ p)
    (hF : M.SafeDFRev sem (M.PiSafeRev sem Ψ gen) Q Sp D
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p) :
    M.PiSafeRev sem Ψ gen Q Sp D (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p :=
  proof_piSafe_thrRev hΨ hg hF

/-- A tree with no thread node is `π`-safe if it has the predicate and its ends are in the
postcondition. -/
theorem piSafe_thrFRev {c : Tree S.R X} (hs : Supports (↑D : Set 𝔸) c)
    (hΨ : Ψ (Tree.End 𝔸 Fml S X) D (Tree.bind c fun x => Tree.ret (Sum.inl x)) p.1)
    (hQ : ∀ D' x h', M.SegEnd D c p.1 D' x h' → (x, ((h', p.2) : Part 𝔸 W Fml)) ∈ Q D') :
    M.PiSafeRev sem Ψ gen Q Sp D (Tree.thrF c) p :=
  proof_piSafe_thrFRev hs hΨ hQ

/-- `π`-safety is monotone in the postconditions. -/
theorem PiSafeRev.conseq (hs : M.PiSafeRev sem Ψ gen Q Sp D c p) (hQ : ∀ D, Q D ⊆ Q' D)
    (hS : ∀ D, Sp D ⊆ Sp' D) : M.PiSafeRev sem Ψ gen Q' Sp' D c p :=
  PiSafeRev.proof_conseq hs hQ hS

end Machine

end SSA
