module

public import Silmaril.SSA.Krishnaswami.Thread.TEqLaws.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEq.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.TEqLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqLaws.lean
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

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-! ## Safety: the names of the part, and a run beside an environment -/

/-- A safe thread that knows the names of its part ends with a part whose names are known. -/
theorem SafeDRev.namesAt (hW1 : NomSepAlg.W1 𝔸 W) (hp : supp p ⊆ D)
    (hs : M.SafeDRev sem Q Sp D c p) :
    M.SafeDRev sem (fun D => {y | y ∈ Q D ∧ supp y.2 ⊆ D}) (fun D => {y | y ∈ Sp D ∧ supp y ⊆ D})
      D c p :=
  SafeDRev.proof_namesAt hW1 hp hs

/-- Safety follows a run of the first segment beside an environment to its end: an exit is in the
postcondition, and the other ends are thread nodes (`AExits.cut_end`), safe with the part there.
The names known at the end are among those known after the run. -/
theorem SafeDRev.aexits (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W}
    [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸} {T : Tree S.R (Tree.End 𝔸 Fml S X)}
    {h h₁ : W} {q q₁ : E.Q} {B N : Finset 𝔸} {z : Tree.End 𝔸 Fml S X} {τ : Tok 𝔸 Fml}
    (e : M.AExits E D₁ T h q B N z h₁ q₁) :
    ∀ {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}, Tree.cut c = T → AKnown E D₁ T h q →
      D ⊆ D₁ → M.SafeDRev sem Q Sp D c (h, τ) →
      ∃ D', D' ⊆ D₁ ∪ B ∪ N ∧
        (∀ x, z = Sum.inl x → (x, ((h₁, τ) : Part 𝔸 W Fml)) ∈ Q D') ∧
        ∀ t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, z = Sum.inr t → M.SafeDRev sem Q Sp D' t.1 (h₁, τ) ∧
          ∃ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
            (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X),
            t.1 = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ :=
  @SafeDRev.proof_aexits 𝔸 _ _ S W _ _ _ Fml _ X _ M sem Q Sp hI hW E _ D₁ T h h₁ q q₁ B N z τ e

/-! ## More names known -/

/-- A thread that knows more names is equal at the type, for weaker postconditions. -/
theorem TEqRev.weaken {Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D' : Finset 𝔸} (h : M.TEqRev sem Q Sp D c c' p)
    (hD : D ⊆ D') (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q' D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp' D₂) : M.TEqRev sem Q' Sp' D' c c' p :=
  TEqRev.proof_weaken h hD hQ hSp

/-- Related continuations of a node, with more names known. -/
theorem TEqRev.nodeRel_weaken (hQ : Monotone Q) (hSp : Monotone Sp) {G G₂ : Finset 𝔸}
    {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} (hG : G ⊆ G₂)
    (h : NodeRel sem (M.TEqRev sem) Q Sp G k v κ κ' p) :
    NodeRel sem (M.TEqRev sem) Q Sp G₂ k v κ κ' p :=
  TEqRev.proof_nodeRel_weaken hQ hSp hG h

/-- (G5) (d), a thread node, for postconditions that are monotone in the names known: two nodes
with the same action, both safe, are equal if their continuations are, at each result and each part
that the clause of the node gives. -/
theorem TEqRev.thr' (hQ : Monotone Q) (hSp : Monotone Sp) {k : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k} {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hp : supp p ⊆ D)
    (hs : M.SafeDRev sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hs' : M.SafeDRev sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p)
    (hκ : NodeRel sem (M.TEqRev sem) Q Sp D k v κ κ' p) :
    M.TEqRev sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p :=
  TEqRev.thr hp hs hs' fun _ hG => TEqRev.nodeRel_weaken hQ hSp hG hκ

/-- Two trees of the model that agree along frames at the part of the state, and are safe as thread
trees, are equal at the type. -/
theorem TEqRev.thrF (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c c' : Tree S.R X} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c')
    (hs : M.SafeDRev sem Q Sp D (Tree.thrF c) p) (hs' : M.SafeDRev sem Q Sp D (Tree.thrF c') p)
    (hag : M.AgreeNom D c c' p.1) : M.TEqRev sem Q Sp D (Tree.thrF c) (Tree.thrF c') p :=
  TEqRev.proof_thrF hE hI hW hp hc hc' hs hs' hag

/-- A tree of the model that is safe as a thread tree is equal to itself. -/
theorem TEqRev.thrF_refl (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c : Tree S.R X} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hs : M.SafeDRev sem Q Sp D (Tree.thrF c) p) : M.TEqRev sem Q Sp D (Tree.thrF c) (Tree.thrF c) p :=
  TEqRev.proof_thrF_refl hE hI hW hp hc hs

/-! ## Sequencing -/

/-- (G5) (c), sequencing.  The continuations are equal at each part of the postcondition of the
first trees, whatever names they have shown.  The postconditions are monotone in the names known. -/
theorem TEqRev.bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {Y : Type u}
    [Nominal 𝔸 Y] {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    (hQ : Monotone Q) (hQ' : Monotone Q') (hSp : Monotone Sp)
    {d d' : X → Tree (thrSigF 𝔸 Fml S).R Y} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : M.TEqRev sem Q Sp D c c' p)
    (hk : ∀ D' x p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → supp p' ⊆ D' →
      (x, p') ∈ Q D' → M.TEqRev sem Q' Sp D' (d x) (d' x) p') :
    M.TEqRev sem Q' Sp D (Tree.bind c d) (Tree.bind c' d') p :=
  TEqRev.proof_bind hE hI hW hQ hQ' hSp hd hd' hsd hc hk

/-! ## An action of the machine -/

/-- (G5) (d), an action of the machine: two nodes with the same action of the machine are equal if
the action does not fault from the part and a frame, each step keeps the frame, and the
continuations are equal at the part after the step.  This is the clause of the action in safety,
with the continuations related; it is (c) with the action first. -/
theorem TEqRev.act (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hQ : Monotone Q) (hSp : Monotone Sp) {k : S.Kind} {v : S.Arg k}
    {κ κ' : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X} (hp : supp p ⊆ D)
    (hs : Supports (↑D : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ κ))
    (hs' : Supports (↑D : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ κ'))
    (h : ∀ g w, Join p.1 g w → M.step ⟨k, v⟩ w ≠ none ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
        ∃ h', Join h' g w' ∧
          M.TEqRev sem Q Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (κ' b) (h', p.2)) :
    M.TEqRev sem Q Sp D (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ κ)
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ κ') p :=
  TEqRev.proof_act hE hI hW hQ hSp hp hs hs' h

end Machine

end SSA
