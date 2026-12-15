module

public import Silmaril.SSA.Krishnaswami.Thread.TEq.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.TEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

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
theorem TEq.symm (h : M.TEq sem Q Sp D c c' p) : M.TEq sem Q Sp D c' c p :=
  TEq.proof_symm h

/-! ## `ret`, and a thread node -/

/-- `ret x` is equal to itself, at a part of the postcondition. -/
theorem TEq.ret {x : X} (hp : supp p ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ Q D) :
    M.TEq sem Q Sp D (Tree.ret x) (Tree.ret x) p :=
  TEq.fold ⟨hp, safeD_ret hx hm, safeD_ret hx hm, by
    rw [Tree.cut_ret]
    exact RelNom.ret fun G _ => Or.inl ⟨x, rfl, rfl⟩⟩

/-- (G5) (d), a thread node: two nodes with the same action, both safe, are equal if their
continuations are, at each result and each part that the clause of the node gives, whatever more
names are known. -/
theorem TEq.thr {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} (hp : supp p ⊆ D)
    (hs : M.SafeD sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hs' : M.SafeD sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p)
    (hκ : ∀ G, D ⊆ G → NodeRel sem (M.TEq sem) Q Sp G k v κ κ' p) :
    M.TEq sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p :=
  TEq.proof_thr hp hs hs' hκ

omit [Infinite 𝔸] in
theorem stopTree_supports (s : Set 𝔸) : Supports s (stopTree 𝔸 Fml S X) :=
  proof_stopTree_supports s

/-- The thread that stops at once is equal to itself, at a part of the postcondition at `stop`. -/
theorem teq_stop (hp : supp p ⊆ D) (hm : p ∈ Sp D) :
    M.TEq sem Q Sp D (stopTree 𝔸 Fml S X) (stopTree 𝔸 Fml S X) p :=
  proof_teq_stop hp hm

/-- `≈_T` holds of something.  A `fork[P, P]` whose child and whose parent stop at once is equal to
itself, at a part that has a sub-part in the meaning of `P`, for a precise `P`: the child stops with
that sub-part, and the parent with the rest and the handle. -/
theorem teq_fork_stop (hW1 : NomSepAlg.W1 𝔸 W) {P : Fml} (hP : Precise sem P) (hsP : supp P ⊆ D)
    {pc pp : Part 𝔸 W Fml} (hpc : pc ∈ sem P) (hj : Join pc pp p) (hp : supp p ⊆ D) :
    M.TEq sem Q (fun _ => Set.univ) D
      (Tree.node (⟨.inr .fork, (P, P)⟩ : (thrSigF 𝔸 Fml S).Act) fun _ => stopTree 𝔸 Fml S X)
      (Tree.node (⟨.inr .fork, (P, P)⟩ : (thrSigF 𝔸 Fml S).Act) fun _ => stopTree 𝔸 Fml S X)
      p :=
  proof_teq_fork_stop hW1 hP hsP hpc hj hp

end Machine

end SSA
