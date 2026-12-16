module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEq.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.TEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEq.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace Machine

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

variable {M sem}

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- `≈_T` is symmetric. -/
theorem TEqRev.symm (h : M.TEqRev sem Q Sp D c c' p) : M.TEqRev sem Q Sp D c' c p :=
  TEqRev.proof_symm h

/-! ## `ret`, and a thread node -/

/-- `ret x` is equal to itself, at a part of the postcondition. -/
theorem TEqRev.ret {x : X} (hp : supp p ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ Q D) :
    M.TEqRev sem Q Sp D (Tree.ret x) (Tree.ret x) p :=
  TEqRev.fold ⟨hp, safeD_retRev hx hm, safeD_retRev hx hm, by
    rw [Tree.cut_ret]
    exact RelNom.ret fun G _ => Or.inl ⟨x, rfl, rfl⟩⟩

/-- (G5) (d), a thread node: two nodes with the same action, both safe, are equal if their
continuations are, at each result and each part that the clause of the node gives, whatever more
names are known. -/
theorem TEqRev.thr {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} (hp : supp p ⊆ D)
    (hs : M.SafeDRev sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hs' : M.SafeDRev sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p)
    (hκ : ∀ G, D ⊆ G → NodeRel sem (M.TEqRev sem) Q Sp G k v κ κ' p) :
    M.TEqRev sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p :=
  TEqRev.proof_thr hp hs hs' hκ

/-- The thread that stops at once is equal to itself, at a part of the postcondition at `stop`. -/
theorem teq_stopRev (hp : supp p ⊆ D) (hm : p ∈ Sp D) :
    M.TEqRev sem Q Sp D (stopTree 𝔸 Fml S X) (stopTree 𝔸 Fml S X) p :=
  proof_teq_stopRev hp hm

/-- `≈_T` holds of something.  A `fork[P, P]` whose child and whose parent stop at once is equal to
itself, at a part that has a sub-part in the meaning of `P`, for a precise `P`: the child stops with
that sub-part, and the parent with the rest and the handle. -/
theorem teq_fork_stopRev (hW1 : NomSepAlg.W1 𝔸 W) {P : Fml} (hP : Precise sem P) (hsP : supp P ⊆ D)
    {pc pp : Part 𝔸 W Fml} (hpc : pc ∈ sem P) (hj : Join pc pp p) (hp : supp p ⊆ D) :
    M.TEqRev sem Q (fun _ => Set.univ) D
      (Tree.node (⟨.inr .fork, (P, P)⟩ : (thrSigF 𝔸 Fml S).Act) fun _ => stopTree 𝔸 Fml S X)
      (Tree.node (⟨.inr .fork, (P, P)⟩ : (thrSigF 𝔸 Fml S).Act) fun _ => stopTree 𝔸 Fml S X)
      p :=
  proof_teq_fork_stopRev hW1 hP hsP hpc hj hp

end Machine

end SSA
