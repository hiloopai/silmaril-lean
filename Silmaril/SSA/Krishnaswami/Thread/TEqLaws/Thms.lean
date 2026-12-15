module

public import Silmaril.SSA.Krishnaswami.Thread.TEq.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.TEqLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws of equality at a type ((G5) of notes/concurrent/theorems.md)

* `Gives.subset`, `Gives.anti`: what a clause gives knows the names known before; with fewer names
  known before, the clause gives the same part, with fewer names known.
* `SafeD.namesAt`: a safe thread that knows the names of its part ends with a part whose names are
  known.
* `SafeD.aexits`: safety follows a run of the first segment beside an environment: an exit is in the
  postcondition, and a thread node is safe with the part there.  The names known there are among
  those known after the run.
* `TEq.weaken`: more names known, weaker postconditions.
* `TEq.thrF`: two trees of the model that agree along frames at the part, and are safe, are equal at
  the type.
* `TEq.bind`: (G5) (c), sequencing.
* `TEq.act`: (G5) (d), an action of the machine with related continuations.
* `TEq.thr'`: (G5) (d), a thread node, for postconditions that are monotone in the names known.

## Hypotheses that the proofs by hand do not have

The proofs by hand do not track names.  Here the postconditions read the names known, and
sequencing asks that they are monotone in them (`Monotone Q`): an end of the first segment of the
first tree knows the names that its run made, an end of the first segment of the other tree those
that the other run made, and the two continuations are compared knowing the names of both.  The
machine is equivariant, invents no name, and the names of a join are those of its sides (W1).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace EndMode

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [Nominal 𝔸 X] [NomSepAlg 𝔸 W] in
theorem post_sub {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q' D₂) (m : EndMode Fml) :
    ∀ D₁ D₂, D₁ ⊆ D₂ → m.post Q D₁ ⊆ m.post Q' D₂ :=
  proof_post_sub hQ m

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [NomSepAlg 𝔸 W] in
theorem stop_sub (sem : Fml → Set (Part 𝔸 W Fml)) {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp' D₂) (m : EndMode Fml) :
    ∀ D₁ D₂, D₁ ⊆ D₂ → m.stop sem Sp D₁ ⊆ m.stop sem Sp' D₂ :=
  proof_stop_sub sem hSp m

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [Nominal 𝔸 X] [NomSepAlg 𝔸 W] in
theorem post_mono {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} (hQ : Monotone Q) (m : EndMode Fml) :
    Monotone (m.post Q) := by
  cases m
  · exact hQ
  · exact monotone_const

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [NomSepAlg 𝔸 W] in
theorem stop_mono (sem : Fml → Set (Part 𝔸 W Fml)) {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hSp : Monotone Sp) (m : EndMode Fml) : Monotone (m.stop sem Sp) := by
  cases m
  · exact hSp
  · exact monotone_const

end EndMode

section Gives

variable {sem : Fml → Set (Part 𝔸 W Fml)} {G G' G₂ G₂' : Finset 𝔸} {p p' : Part 𝔸 W Fml}
  {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k} {r : ThrKind.Ret 𝔸 k} {m : EndMode Fml}

/-- What a clause gives knows the names known before. -/
theorem Gives.subset (h : Gives sem G p k v r m G' p') : G ⊆ G' :=
  Gives.proof_subset h

/-- With fewer names known before, the clause gives the same part, with fewer names known. -/
theorem Gives.anti (hG : G ⊆ G₂) (h : Gives sem G₂ p k v r m G₂' p') :
    ∃ G', G' ⊆ G₂' ∧ Gives sem G p k v r m G' p' :=
  Gives.proof_anti hG h

end Gives

section Map

variable {sem : Fml → Set (Part 𝔸 W Fml)} {R R' : TEqRel 𝔸 S W Fml X}
  {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {G : Finset 𝔸} {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
  {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} {e e' : Tree.End 𝔸 Fml S X}
  {p : Part 𝔸 W Fml}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- Other postconditions, and another relation. -/
theorem NodeRel.map
    (hR : ∀ (m : EndMode Fml) G' c c' p', R (m.post Q) (m.stop sem Sp) G' c c' p' →
      R' (m.post Q') (m.stop sem Sp') G' c c' p')
    (h : NodeRel sem R Q Sp G k v κ κ' p) : NodeRel sem R' Q' Sp' G k v κ κ' p :=
  NodeRel.proof_map hR h

theorem EndRel.map
    (hR : ∀ (m : EndMode Fml) G' c c' p', R (m.post Q) (m.stop sem Sp) G' c c' p' →
      R' (m.post Q') (m.stop sem Sp') G' c c' p')
    (h : EndRel sem R Q Sp G e e' p) : EndRel sem R' Q' Sp' G e e' p :=
  EndRel.proof_map hR h

end Map

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-! ## Safety: the names of the part, and a run beside an environment -/

/-- A safe thread that knows the names of its part ends with a part whose names are known. -/
theorem SafeD.namesAt (hW1 : NomSepAlg.W1 𝔸 W) (hp : supp p ⊆ D)
    (hs : M.SafeD sem Q Sp D c p) :
    M.SafeD sem (fun D => {y | y ∈ Q D ∧ supp y.2 ⊆ D}) (fun D => {y | y ∈ Sp D ∧ supp y ⊆ D})
      D c p :=
  SafeD.proof_namesAt hW1 hp hs

/-- Safety follows a run of the first segment beside an environment to its end: an exit is in the
postcondition, and the other ends are thread nodes (`AExits.cut_end`), safe with the part there.
The names known at the end are among those known after the run. -/
theorem SafeD.aexits (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W}
    [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸} {T : Tree S.R (Tree.End 𝔸 Fml S X)}
    {h h₁ : W} {q q₁ : E.Q} {B N : Finset 𝔸} {z : Tree.End 𝔸 Fml S X} {τ : Tok 𝔸 Fml}
    (e : M.AExits E D₁ T h q B N z h₁ q₁) :
    ∀ {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}, Tree.cut c = T → AKnown E D₁ T h q →
      D ⊆ D₁ → M.SafeD sem Q Sp D c (h, τ) →
      ∃ D', D' ⊆ D₁ ∪ B ∪ N ∧
        (∀ x, z = Sum.inl x → (x, ((h₁, τ) : Part 𝔸 W Fml)) ∈ Q D') ∧
        ∀ t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, z = Sum.inr t → M.SafeD sem Q Sp D' t.1 (h₁, τ) ∧
          ∃ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
            (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X),
            t.1 = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ :=
  @SafeD.proof_aexits 𝔸 _ _ S W _ _ _ Fml _ X _ M sem Q Sp hI hW E _ D₁ T h h₁ q q₁ B N z τ e

/-! ## More names known -/

/-- A thread that knows more names is equal at the type, for weaker postconditions. -/
theorem TEq.weaken {Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D' : Finset 𝔸} (h : M.TEq sem Q Sp D c c' p)
    (hD : D ⊆ D') (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q' D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp' D₂) : M.TEq sem Q' Sp' D' c c' p :=
  TEq.proof_weaken h hD hQ hSp

/-- Related continuations of a node, with more names known. -/
theorem TEq.nodeRel_weaken (hQ : Monotone Q) (hSp : Monotone Sp) {G G₂ : Finset 𝔸}
    {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} (hG : G ⊆ G₂)
    (h : NodeRel sem (M.TEq sem) Q Sp G k v κ κ' p) :
    NodeRel sem (M.TEq sem) Q Sp G₂ k v κ κ' p :=
  TEq.proof_nodeRel_weaken hQ hSp hG h

/-- (G5) (d), a thread node, for postconditions that are monotone in the names known: two nodes
with the same action, both safe, are equal if their continuations are, at each result and each part
that the clause of the node gives. -/
theorem TEq.thr' (hQ : Monotone Q) (hSp : Monotone Sp) {k : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k} {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hp : supp p ⊆ D)
    (hs : M.SafeD sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hs' : M.SafeD sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p)
    (hκ : NodeRel sem (M.TEq sem) Q Sp D k v κ κ' p) :
    M.TEq sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p :=
  TEq.thr hp hs hs' fun _ hG => TEq.nodeRel_weaken hQ hSp hG hκ

/-! ## Trees of the model -/

theorem supp_fst_sub (hp : supp p ⊆ D) : supp p.1 ⊆ D :=
  proof_supp_fst_sub hp

theorem supp_snd_sub (hp : supp p ⊆ D) : supp p.2 ⊆ D :=
  proof_supp_snd_sub hp

/-- Two trees of the model that agree along frames at the part of the state, and are safe as thread
trees, are equal at the type. -/
theorem TEq.thrF (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c c' : Tree S.R X} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c')
    (hs : M.SafeD sem Q Sp D (Tree.thrF c) p) (hs' : M.SafeD sem Q Sp D (Tree.thrF c') p)
    (hag : M.AgreeNom D c c' p.1) : M.TEq sem Q Sp D (Tree.thrF c) (Tree.thrF c') p :=
  TEq.proof_thrF hE hI hW hp hc hc' hs hs' hag

/-- A tree of the model that is safe as a thread tree is equal to itself. -/
theorem TEq.thrF_refl (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c : Tree S.R X} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hs : M.SafeD sem Q Sp D (Tree.thrF c) p) : M.TEq sem Q Sp D (Tree.thrF c) (Tree.thrF c) p :=
  TEq.proof_thrF_refl hE hI hW hp hc hs

/-! ## Sequencing -/

/-- (G5) (c), sequencing.  The continuations are equal at each part of the postcondition of the
first trees, whatever names they have shown.  The postconditions are monotone in the names known. -/
theorem TEq.bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {Y : Type u}
    [Nominal 𝔸 Y] {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    (hQ : Monotone Q) (hQ' : Monotone Q') (hSp : Monotone Sp)
    {d d' : X → Tree (thrSigF 𝔸 Fml S).R Y} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : M.TEq sem Q Sp D c c' p)
    (hk : ∀ D' x p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → supp p' ⊆ D' →
      (x, p') ∈ Q D' → M.TEq sem Q' Sp D' (d x) (d' x) p') :
    M.TEq sem Q' Sp D (Tree.bind c d) (Tree.bind c' d') p :=
  TEq.proof_bind hE hI hW hQ hQ' hSp hd hd' hsd hc hk

/-! ## An action of the machine -/

/-- (G5) (d), an action of the machine: two nodes with the same action of the machine are equal if
the action does not fault from the part and a frame, each step keeps the frame, and the
continuations are equal at the part after the step.  This is the clause of the action in safety,
with the continuations related; it is (c) with the action first. -/
theorem TEq.act (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hQ : Monotone Q) (hSp : Monotone Sp) {k : S.Kind} {v : S.Arg k}
    {κ κ' : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X} (hp : supp p ⊆ D)
    (hs : Supports (↑D : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ κ))
    (hs' : Supports (↑D : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ κ'))
    (h : ∀ g w, Join p.1 g w → M.step ⟨k, v⟩ w ≠ none ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
        ∃ h', Join h' g w' ∧
          M.TEq sem Q Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (κ' b) (h', p.2)) :
    M.TEq sem Q Sp D (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ κ)
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ κ') p :=
  TEq.proof_act hE hI hW hQ hSp hp hs hs' h

end Machine

end SSA
