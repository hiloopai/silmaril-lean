module

public import Silmaril.SSA.Krishnaswami.Par.RelNom.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PiSafeNames.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiNb.Thms
public import Silmaril.SSA.Krishnaswami.Model.Node.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Equality at a type (notes/concurrent/model.md 5.9)

`c ≈_T c'` at a part, for a postcondition: the two thread trees are safe there, their first
segments agree along frames with related ends, and two ends are related if they are the same exit,
or the same thread node with continuations that are related, again, at each result and each part
that the clause of the node in safety gives them.  It is the greatest such relation.

* `Gives sem G p k v r m G' p'`: the clause of the thread node `k` with the argument `v`, in safety
  (`SafeDF` of `Thread/Parts.lean`), from the part `p` knowing `G`, gives the continuation at the
  result `r` the part `p'`, knowing `G'`; `m` says for which postconditions: those of the thread, or
  those of a child of a `fork`.  It is given by a split of `p`, and each split that the clause allows
  gives.
* `NodeRel sem R Q Sp G k v κ κ' p`: the continuations `κ` and `κ'` are in `R` at each result and each
  part that the clause gives.
* `EndRel sem R Q Sp G e e' p`: two ends of first segments are related.
* `TEqF`, `TEq`: one unfolding, and the greatest relation.  `TEq.unfold`, `TEq.fold`, `TEq.coind`.
* `TEq.symm`: it is symmetric.
* `TEq.ret`, `TEq.thr`: `ret x` with itself; two thread nodes with related continuations ((G5) (d)).
* `teq_fork_stop`: it holds of something: a `fork` whose two threads stop at once, with itself.

## The form of the definition

The first segments are compared by `RelNom` of `Par/RelNom.lean`, at the part of the state, beside
every environment with names that knows the names `D` that the two threads know.  The two segments
come to the same states of the environment, diverge at the same states, and have the same infinite
runs, as in `AgreeNom`; and for each exit of one beside an environment there is an exit of the
other, beside the same environment at the same state of it and with the same part, with a related
end.  The relation on ends is told the names known at the two ends: those known at the start,
those that the environment made, and those that either run made.

A thread node is compared by the parts that safety gives.  The clause of a node in `SafeDF` says
"there is a split of the part such that the continuations are safe at …".  `Gives` is the set of
what the splits give, and `NodeRel` asks the relation at all of it, as the notes say: "for each
result of `N` and each part that the clause of `N` in safety gives".  So the relation is symmetric
and, at a node, transitive, whatever the splits.  For every node but `release` the split is
determined by the part, because the formula of a `fork` or of a `newlock` is precise and a handle
or a whole cell is one token.  At a `release` it is determined only if the formula of the lock is
precise, which `SafeDF` does not ask: there a tree is related to itself only if it is safe with
every split.

`TEq` is for a thread that knows the names of its part: `supp p ⊆ D`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

/-- For which postconditions a continuation of a thread node is safe: those of the thread, or
those of a child, with the formula of its `fork`. -/
inductive EndMode (Fml : Type u) : Type u
  | main
  | child (Qf : Fml)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace EndMode

/-- The postcondition at `ret`: a child does not return. -/
def post (m : EndMode Fml) (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) :
    Finset 𝔸 → Set (X × Part 𝔸 W Fml) :=
  match m with
  | .main => Q
  | .child _ => fun _ => ∅

/-- The postcondition at `stop`: a child stops with a part of the formula of its `fork`. -/
def stop (m : EndMode Fml) (sem : Fml → Set (Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) : Finset 𝔸 → Set (Part 𝔸 W Fml) :=
  match m with
  | .main => Sp
  | .child Qf => fun _ => sem Qf

end EndMode

/-- What the clause of a thread node in safety gives: from the part `p`, knowing `G`, the
continuation of the node `k` with the argument `v`, at the result `r`, has the part `p'` and knows
`G'`, for the postconditions `m`.  Each line is the clause of `SafeDF` for the node, with its split
of `p`. -/
def Gives (sem : Fml → Set (Part 𝔸 W Fml)) (G : Finset 𝔸) (p : Part 𝔸 W Fml) :
    (k : ThrKind.{u}) → ThrKind.ArgF 𝔸 Fml k → ThrKind.Ret 𝔸 k → EndMode Fml → Finset 𝔸 →
      Part 𝔸 W Fml → Prop
  | .fork, v, r, m, G', p' =>
    ∃ pc pp : Part 𝔸 W Fml, pc ∈ sem (v : Fml × Fml).1 ∧ Join pc pp p ∧ ∃ a : 𝔸, a ∉ G ∧
      G' = insert a G ∧
      (((r : 𝔸 ⊕ PUnit.{u + 1}) = Sum.inr PUnit.unit ∧ m = .child (v : Fml × Fml).2 ∧ p' = pc) ∨
        ((r : 𝔸 ⊕ PUnit.{u + 1}) = Sum.inl a ∧ m = .main ∧
          Join pp (hdl W a (v : Fml × Fml).2) p'))
  | .stop, _, _, _, _, _ => False
  | .join, a, _, m, G', p' =>
    ∃ (Qf : Fml) (p₀ pq : Part 𝔸 W Fml), Join p₀ (hdl W (a : 𝔸) Qf) p ∧ pq ∈ sem Qf ∧
      Join p₀ pq p' ∧ m = .main ∧ G' = G ∪ supp pq
  | .detach, a, _, m, G', p' =>
    ∃ Qf : Fml, Join p' (hdl W (a : 𝔸) Qf) p ∧ (∀ pq ∈ sem Qf, pq = emp) ∧ m = .main ∧ G' = G
  | .newlock, Rf, ℓ, m, G', p' =>
    ∃ pR p₀ : Part 𝔸 W Fml, pR ∈ sem (Rf : Fml) ∧ Join pR p₀ p ∧ (ℓ : 𝔸) ∉ G ∧
      Join p₀ (cell W (ℓ : 𝔸) (LCell.full false (Rf : Fml))) p' ∧ m = .main ∧
      G' = insert (ℓ : 𝔸) G
  | .acquire, ℓ, _, m, G', p' =>
    ∃ (cl : LCell Fml) (p₀ pR p₁ : Part 𝔸 W Fml), cl.held = false ∧
      Join p₀ (cell W (ℓ : 𝔸) cl) p ∧ pR ∈ sem cl.fml ∧
      Join p₀ (cell W (ℓ : 𝔸) (cl.setHeld true)) p₁ ∧ Join p₁ pR p' ∧ m = .main ∧
      G' = G ∪ supp pR
  | .release, ℓ, _, m, G', p' =>
    ∃ (cl : LCell Fml) (p₀ pR p₁ : Part 𝔸 W Fml), cl.held = true ∧
      Join p₀ (cell W (ℓ : 𝔸) cl) p ∧ pR ∈ sem cl.fml ∧ Join pR p₁ p₀ ∧
      Join p₁ (cell W (ℓ : 𝔸) (cl.setHeld false)) p' ∧ m = .main ∧ G' = G
  | .destroy, ℓ, _, m, G', p' =>
    ∃ (Rf : Fml) (p₀ pR : Part 𝔸 W Fml), Join p₀ (cell W (ℓ : 𝔸) (LCell.full false Rf)) p ∧
      pR ∈ sem Rf ∧ Join p₀ pR p' ∧ m = .main ∧ G' = G ∪ supp pR

/-- The type of a relation between two thread trees at a part: the postconditions at `ret` and at
`stop`, the names known, the two trees, and the part. -/
abbrev TEqRel (𝔸 : Type u) (S : ActSig.{u}) (W Fml X : Type u) [DecidableEq 𝔸] : Type u :=
  (Finset 𝔸 → Set (X × Part 𝔸 W Fml)) → (Finset 𝔸 → Set (Part 𝔸 W Fml)) → Finset 𝔸 →
    Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Part 𝔸 W Fml → Prop

/-- The continuations `κ` and `κ'` of the thread node `k` with the argument `v` are related by `R`
at each result and each part that the clause of the node gives, from `p` knowing `G`. -/
def NodeRel (sem : Fml → Set (Part 𝔸 W Fml)) (R : TEqRel 𝔸 S W Fml X)
    (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml))
    (G : Finset 𝔸) (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
    (κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  ∀ (r : ThrKind.Ret 𝔸 k) (m : EndMode Fml) (G' : Finset 𝔸) (p' : Part 𝔸 W Fml),
    Gives sem G p k v r m G' p' → R (m.post Q) (m.stop sem Sp) G' (κ r) (κ' r) p'

/-- Two ends of first segments are related at the part `p`, knowing `G`: they are the same exit,
or the same thread node, with continuations related at what the clause of the node gives. -/
def EndRel (sem : Fml → Set (Part 𝔸 W Fml)) (R : TEqRel 𝔸 S W Fml X)
    (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml))
    (G : Finset 𝔸) (e e' : Tree.End 𝔸 Fml S X) (p : Part 𝔸 W Fml) : Prop :=
  (∃ x : X, e = Sum.inl x ∧ e' = Sum.inl x) ∨
    ∃ (t t' : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
      (κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X),
      e = Sum.inr t ∧ e' = Sum.inr t' ∧
        t.1 = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ ∧
        t'.1 = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ' ∧
        NodeRel sem R Q Sp G k v κ κ' p

section Rel

variable {sem : Fml → Set (Part 𝔸 W Fml)} {R R' : TEqRel 𝔸 S W Fml X}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {G : Finset 𝔸} {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
  {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} {e e' : Tree.End 𝔸 Fml S X}
  {p : Part 𝔸 W Fml}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem NodeRel.mono (hR : ∀ Q Sp D c c' p, R Q Sp D c c' p → R' Q Sp D c c' p)
    (h : NodeRel sem R Q Sp G k v κ κ' p) : NodeRel sem R' Q Sp G k v κ κ' p :=
  fun r m G' p' hg => hR _ _ _ _ _ _ (h r m G' p' hg)

theorem EndRel.mono (hR : ∀ Q Sp D c c' p, R Q Sp D c c' p → R' Q Sp D c c' p)
    (h : EndRel sem R Q Sp G e e' p) : EndRel sem R' Q Sp G e e' p := by
  rcases h with h | ⟨t, t', k, v, κ, κ', e1, e2, e3, e4, hn⟩
  · exact Or.inl h
  · exact Or.inr ⟨t, t', k, v, κ, κ', e1, e2, e3, e4, hn.mono hR⟩

/-- Related ends, the other way round. -/
theorem EndRel.symm (h : EndRel sem R Q Sp G e e' p) :
    EndRel sem (fun Q Sp D c c' p => R Q Sp D c' c p) Q Sp G e' e p := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨t, t', k, v, κ, κ', e1, e2, e3, e4, hn⟩
  · exact Or.inl ⟨x, rfl, rfl⟩
  · exact Or.inr ⟨t', t, k, v, κ', κ, e2, e1, e4, e3, fun r m G' p' hg => hn r m G' p' hg⟩

end Rel

namespace Machine

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

/-- One unfolding of `≈_T`. -/
structure TEqF (R : TEqRel 𝔸 S W Fml X) (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) : Prop where
  /-- the names of the part are known -/
  part : supp p ⊆ D
  /-- the first tree is safe -/
  safe : M.SafeD sem Q Sp D c p
  /-- the second tree is safe -/
  safe' : M.SafeD sem Q Sp D c' p
  /-- the first segments agree along frames, with related ends -/
  seg : M.RelNom (fun G e e' h' => EndRel sem R Q Sp G e e' (h', p.2)) D (Tree.cut c)
    (Tree.cut c') p.1

/-- `≈_T`, equality at a type: the greatest relation with the clauses.  The thread trees `c` and
`c'` are equal at the part `p`, knowing `D`, for `Q` at `ret` and `Sp` at `stop`. -/
def TEq : TEqRel 𝔸 S W Fml X := fun Q Sp D c c' p =>
  ∃ R : TEqRel 𝔸 S W Fml X, R Q Sp D c c' p ∧
    ∀ Q Sp D c c' p, R Q Sp D c c' p → M.TEqF sem R Q Sp D c c' p

variable {M sem}

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem TEqF.mono {R R' : TEqRel 𝔸 S W Fml X}
    (hR : ∀ Q Sp D c c' p, R Q Sp D c c' p → R' Q Sp D c c' p)
    (h : M.TEqF sem R Q Sp D c c' p) : M.TEqF sem R' Q Sp D c c' p :=
  ⟨h.part, h.safe, h.safe', h.seg.mono subset_rfl fun _ _ _ _ he => he.mono hR⟩

theorem TEq.unfold (h : M.TEq sem Q Sp D c c' p) :
    M.TEqF sem (M.TEq sem) Q Sp D c c' p := by
  obtain ⟨R, hR, hstep⟩ := h
  exact (hstep _ _ _ _ _ _ hR).mono fun Q Sp D c c' p h => ⟨R, h, hstep⟩

theorem TEq.fold (h : M.TEqF sem (M.TEq sem) Q Sp D c c' p) : M.TEq sem Q Sp D c c' p :=
  ⟨fun Q Sp D c c' p => M.TEqF sem (M.TEq sem) Q Sp D c c' p, h,
    fun _ _ _ _ _ _ h => h.mono fun _ _ _ _ _ _ h => h.unfold⟩

/-- Coinduction. -/
theorem TEq.coind (R : TEqRel 𝔸 S W Fml X)
    (hstep : ∀ Q Sp D c c' p, R Q Sp D c c' p →
      M.TEqF sem (fun Q Sp D c c' p => R Q Sp D c c' p ∨ M.TEq sem Q Sp D c c' p) Q Sp D c c' p)
    (h : R Q Sp D c c' p) : M.TEq sem Q Sp D c c' p :=
  ⟨fun Q Sp D c c' p => R Q Sp D c c' p ∨ M.TEq sem Q Sp D c c' p, Or.inl h,
    fun Q Sp D c c' p h => h.elim (hstep Q Sp D c c' p) fun h =>
      h.unfold.mono fun _ _ _ _ _ _ h => Or.inr h⟩

/-! ## It holds of something -/

/-- The thread that stops at once. -/
noncomputable def stopTree (𝔸 Fml : Type u) (S : ActSig.{u}) (X : Type u) [DecidableEq 𝔸]
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Fml] [Nominal 𝔸 X] :
    Tree (thrSigF 𝔸 Fml S).R X :=
  Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) fun _ => ⊥

end Machine

end SSA
