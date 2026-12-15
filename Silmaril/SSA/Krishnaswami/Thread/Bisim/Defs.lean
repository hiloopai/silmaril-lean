module

public import Silmaril.SSA.Krishnaswami.Thread.TEqSmul.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Bisim.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The bisimulation of the first segment (notes/concurrent/model.md 5.9, (G4))

`c ~ c'`, on thread trees with a finite support: the greatest relation such that, at every state
`h`, knowing names that support the two trees and `h`, the first segments of `c` and `c'` agree
along frames (`RelNom` of `Par/RelNom.lean`: the same states that a run comes to, the same
divergences at a state, the same infinite runs) and each end of one is matched by an end of the
other that is the same exit, or a thread node with the same action whose continuations are related
at every result.  `R X` of the notes is the trees with a finite support up to `~`
(`Seg/Res.lean`).

It is `≈_T` of `Thread/TEq.lean` without the type: no part, no safety, and the continuations of a
thread node are related at every result in place of at those that the clause of the node gives.

## The names known

The relation is not indexed by a set of names.  `≈_T` is, because the clause of a thread node
gives a name apart from those known.  Here the relation on ends does not read the names: an
unfolding is asked at every finite set `D` that supports the two trees and the state, and
nothing is lost by asking it at one set only, whatever it is (`bisim_iff_exists`).  So the
relation on trees with a finite support is at every `D` that supports both, and it is at some `D`.

* `EndBisim R e e'`: two ends are the same exit, or thread nodes with the same action and
  continuations in `R` at every result.
* `BisimF M R c c'`, `Bisim M c c'`: one unfolding, and the greatest relation.  `Bisim.unfold`,
  `Bisim.fold`, `Bisim.coind`.
* `Bisim.symm`, `Bisim.smul`: `~` is symmetric, and equivariant.
* `Bisim.coind_perm`: coinduction up to names and permutations: a relation whose first segments
  agree at each state knowing some set of names, with ends related by it or by `~`, is in `~`.
* `Bisim.refl`, `Bisim.trans`: `~` is reflexive on the trees with a finite support, and
  transitive.  The names of the middle tree are forgotten by `RelNom.forget`.

No lemma here opens a run along frames.  The ends of a run of a first segment are exits and thread
nodes by `AExits.cut_end` of `Thread/Cut.lean`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

/-! ## The relation on ends -/

section Ends

/-- Two ends of first segments are related: they are the same exit, or they are thread nodes with
the same action, whose continuations are in `R` at every result. -/
def EndBisim (R : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop)
    (e e' : Tree.End 𝔸 Fml S X) : Prop :=
  (∃ x, e = Sum.inl x ∧ e' = Sum.inl x) ∨
    ∃ (t t' : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
      (κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X),
      e = Sum.inr t ∧ e' = Sum.inr t' ∧
        t.1 = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ ∧
        t'.1 = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ' ∧ ∀ r, R (κ r) (κ' r)

variable {R R' R₁ R₂ : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop}
  {e e' e'' : Tree.End 𝔸 Fml S X}

omit [Infinite 𝔸] in
theorem EndBisim.mono (hR : ∀ a b, R a b → R' a b) (h : EndBisim R e e') : EndBisim R' e e' := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨t, t', k, v, κ, κ', e1, e2, e3, e4, hn⟩
  · exact Or.inl ⟨x, rfl, rfl⟩
  · exact Or.inr ⟨t, t', k, v, κ, κ', e1, e2, e3, e4, fun r => hR _ _ (hn r)⟩

omit [Infinite 𝔸] in
theorem EndBisim.symm (h : EndBisim R e e') : EndBisim (fun a b => R b a) e' e := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨t, t', k, v, κ, κ', e1, e2, e3, e4, hn⟩
  · exact Or.inl ⟨x, rfl, rfl⟩
  · exact Or.inr ⟨t', t, k, v, κ', κ, e2, e1, e4, e3, hn⟩

end Ends

namespace Machine

variable (M : Machine 𝔸 S W)

/-- One unfolding of `~`: the two trees have finite supports, and at every state, knowing names
that support the two trees and the state, their first segments agree along frames, with ends
related by `R`. -/
structure BisimF (R : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) : Prop where
  /-- the first tree has a finite support -/
  fs : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c
  /-- the second tree has a finite support -/
  fs' : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c'
  /-- the first segments agree along frames, with related ends -/
  seg : ∀ (D : Finset 𝔸) (h : W), Supports (↑D : Set 𝔸) c → Supports (↑D : Set 𝔸) c' →
    supp h ⊆ D → M.RelNom (fun _ e e' _ => EndBisim R e e') D (Tree.cut c) (Tree.cut c') h

/-- `~`, the bisimulation of the first segment: the greatest relation with the clause. -/
def Bisim (c c' : Tree (thrSigF 𝔸 Fml S).R X) : Prop :=
  ∃ R : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop, R c c' ∧
    ∀ c c', R c c' → M.BisimF R c c'

end Machine

end SSA
