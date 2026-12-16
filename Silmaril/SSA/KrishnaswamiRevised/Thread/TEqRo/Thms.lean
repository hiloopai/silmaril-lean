module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRo.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqRefl.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDNames.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.TEqRo

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqRo.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## Safety of the continuation -/

section Safe

variable {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {d : X → Tree (thrSigF 𝔸 Fml S).R Y}

/-- Safety of `c ; d` follows a run of the first segment of `c` to an exit: the continuation is
safe there. -/
theorem SafeDRev.of_bind_segEnd {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {h h' : W}
    {τ : Tok 𝔸 Fml} {e : Tree.End 𝔸 Fml S X}
    (hs : M.SafeDRev sem Q' Sp D (Tree.bind c d) (h, τ))
    (hx : M.SegEnd D (Tree.cut c) h D' e h') :
    ∀ x, e = Sum.inl x → M.SafeDRev sem Q' Sp D' (d x) (h', τ) :=
  SafeDRev.proof_of_bind_segEnd hs hx

/-- Safety of `c ; d`, for `c` whose first segment agrees with `ret (inl x)` and does not fault:
`d x` is safe with the part of the entry, knowing the names known at the entry.  The
postconditions do not read the names known. -/
theorem SafeDRev.of_bind_ret (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q₀ : Set (Y × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hQ : Supports (↑D : Set 𝔸) Q₀)
    (hS : Supports (↑D : Set 𝔸) S₀) (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hd : FunSupports (↑D : Set 𝔸) d) (hnf : ¬ M.Faults (Tree.cut c) p.1) {x : X}
    (hx : M.AgreeNom D (Tree.cut c) (Tree.ret (Sum.inl x)) p.1)
    (hs : M.SafeDRev sem (fun _ => Q₀) (fun _ => S₀) D (Tree.bind c d) p) :
    M.SafeDRev sem (fun _ => Q₀) (fun _ => S₀) D (d x) p :=
  SafeDRev.proof_of_bind_ret hE hI hW hP hsem hQ hS hp hc hd hnf hx hs

end Safe

/-! ## In the total mode the first segment does not diverge -/

/-- In the total mode, the first segment of a safe thread has no run that diverges, from the part
in any frame. -/
theorem SafeDTotRev.not_diverges_cut (hE : M.Equivariant) (hI : M.NoInvent) {tot : Prop} (ht : tot)
    {lvl : Fml → ℕ} {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeDTotRev tot sem lvl Q Sp D c p m O) :
    ∀ g w, Join p.1 g w → ¬ M.Diverges (Tree.cut c) w :=
  SafeDTotRev.proof_not_diverges_cut hE hI ht hs

/-! ## Equality at a type -/

section Eq

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- Two safe trees whose first segments agree along frames with `⊥` are equal at the type. -/
theorem TEqRev.of_bot (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} (hp : supp p ⊆ D) (hs : M.SafeDRev sem Q Sp D c p)
    (hs' : M.SafeDRev sem Q Sp D c' p) (h0 : M.AgreeNom D (Tree.cut c) ⊥ p.1)
    (h0' : M.AgreeNom D (Tree.cut c') ⊥ p.1) : M.TEqRev sem Q Sp D c c' p :=
  TEqRev.proof_of_bot hE hI hW hp hs hs' h0 h0'

/-- A tree whose first segment agrees along frames with `ret (inl x)` can be replaced by `ret x`
before `;`: if `d x ≈_T t'`, then `c ; d ≈_T t'`.  The postconditions are monotone in the names
known. -/
theorem TEqRev.bind_ret_left (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} (hQ : Monotone Q) (hSp : Monotone Sp)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {d : X → Tree (thrSigF 𝔸 Fml S).R Y}
    {t' : Tree (thrSigF 𝔸 Fml S).R Y} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hd : FunSupports (↑D : Set 𝔸) d) {x : X}
    (hx : M.AgreeNom D (Tree.cut c) (Tree.ret (Sum.inl x)) p.1)
    (hs : M.SafeDRev sem Q Sp D (Tree.bind c d) p) (ht : M.TEqRev sem Q Sp D (d x) t' p) :
    M.TEqRev sem Q Sp D (Tree.bind c d) t' p :=
  TEqRev.proof_bind_ret_left hE hI hW hQ hSp hp hc hd hx hs ht

end Eq

/-! ## The three laws -/

section Laws

variable {D : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- **`discard`**, for thread trees: a read-only region whose first segment does not diverge from
the part alone can be left out. -/
theorem TEqRev.discard_ro (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a)
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQ : Monotone Q) (hSp : Monotone Sp) (hp : supp p ⊆ D)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {r : Tree (thrSigF 𝔸 Fml S).R Y}
    (hc : Supports (↑D : Set 𝔸) c) (hro : M.RoSeg D c p.1)
    (htot : ¬ M.Diverges (Tree.cut c) p.1)
    (hs : M.SafeDRev sem Q Sp D (Tree.bind c fun _ => r) p) (hs' : M.SafeDRev sem Q Sp D r p) :
    M.TEqRev sem Q Sp D (Tree.bind c fun _ => r) r p :=
  TEqRev.proof_discard_ro hE hI hW hP hQ hSp hp hc hro htot hs hs'

variable (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  {Q₀ : Set (Z × Part 𝔸 W Fml)}
  {S₀ : Set (Part 𝔸 W Fml)} (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
  (hp : supp p ⊆ D)

include hE hI hW hP hsem hQ hS hp

/-- **`duplicate`**, for thread trees: a read-only region run twice is the region run once, with
its result used twice. -/
theorem TEqRev.duplicate_ro {c : Tree (thrSigF 𝔸 Fml S).R X}
    {r : X → X → Tree (thrSigF 𝔸 Fml S).R Z} (hc : Supports (↑D : Set 𝔸) c)
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × X => r z.1 z.2) (hro : M.RoSeg D c p.1)
    (hs : M.SafeDRev sem (fun _ => Q₀) (fun _ => S₀) D
      (Tree.bind c fun x => Tree.bind c fun y => r x y) p)
    (hs' : M.SafeDRev sem (fun _ => Q₀) (fun _ => S₀) D (Tree.bind c fun x => r x x) p) :
    M.TEqRev sem (fun _ => Q₀) (fun _ => S₀) D (Tree.bind c fun x => Tree.bind c fun y => r x y)
      (Tree.bind c fun x => r x x) p :=
  TEqRev.proof_duplicate_ro hE hI hW hP hsem hQ hS hp hc hr hro hs hs'

/-- **`commute-ro`**, for thread trees: two read-only regions, at one part, in either order. -/
theorem TEqRev.commute_ro {c₁ : Tree (thrSigF 𝔸 Fml S).R X} {c₂ : Tree (thrSigF 𝔸 Fml S).R Y}
    {r : X → Y → Tree (thrSigF 𝔸 Fml S).R Z} (hc₁ : Supports (↑D : Set 𝔸) c₁)
    (hc₂ : Supports (↑D : Set 𝔸) c₂)
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × Y => r z.1 z.2) (hro₁ : M.RoSeg D c₁ p.1)
    (hro₂ : M.RoSeg D c₂ p.1)
    (hs : M.SafeDRev sem (fun _ => Q₀) (fun _ => S₀) D
      (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y) p)
    (hs' : M.SafeDRev sem (fun _ => Q₀) (fun _ => S₀) D
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p) :
    M.TEqRev sem (fun _ => Q₀) (fun _ => S₀) D (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y)
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p :=
  TEqRev.proof_commute_ro hE hI hW hP hsem hQ hS hp hc₁ hc₂ hr hro₁ hro₂ hs hs'

end Laws

end Machine

end SSA
