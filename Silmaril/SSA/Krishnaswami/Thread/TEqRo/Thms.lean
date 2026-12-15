module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRo.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.TEqRo

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqRo.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-! ## A tree with no exit -/

section NoExit

variable {X' : Type u} [Nominal 𝔸 X'] {s : Finset 𝔸} {h : W}

/-- A tree that has no exit, because it is related to `⊥`, is related by any relation on results
to a tree to which it is related by one. -/
theorem RelHalf.of_no_exit {ρ ρ' : Finset 𝔸 → X → X' → W → Prop}
    {ρ₀ : Finset 𝔸 → X → X → W → Prop} {c : Tree S.R X} {c' : Tree S.R X'}
    (r : M.RelHalf ρ s c c' h) (r0 : M.RelHalf ρ₀ s c ⊥ h) : M.RelHalf ρ' s c c' h :=
  RelHalf.proof_of_no_exit r r0

/-- Two trees that agree along frames with `⊥` are related by any relation on results. -/
theorem RelNom.of_bot {ρ : Finset 𝔸 → X → X → W → Prop} (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {c c' : Tree S.R X} (hc : Supports (↑s : Set 𝔸) c)
    (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s) (h0 : M.AgreeNom s c ⊥ h)
    (h0' : M.AgreeNom s c' ⊥ h) : M.RelNom ρ s c c' h :=
  RelNom.proof_of_bot hE hI hW hc hc' hh h0 h0'

end NoExit

variable {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## The first segment of `c ; d` -/

section Cut

variable {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {d : X → Tree (thrSigF 𝔸 Fml S).R Y}
  {h : W}

/-- If the first segment of `c` agrees with `⊥`, so does that of `c ; d`. -/
theorem cut_bind_bot (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑D : Set 𝔸) c) (hh : supp h ⊆ D) (hd : FunSupports (↑D : Set 𝔸) d)
    (h0 : M.AgreeNom D (Tree.cut c) ⊥ h) : M.AgreeNom D (Tree.cut (Tree.bind c d)) ⊥ h :=
  proof_cut_bind_bot hE hI hW hc hh hd h0

/-- If the first segment of `c` agrees with `ret (inl x)`, that of `c ; d` agrees with that of
`d x`. -/
theorem cut_bind_ret (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑D : Set 𝔸) c) (hh : supp h ⊆ D) (hd : FunSupports (↑D : Set 𝔸) d) {x : X}
    (hx : M.AgreeNom D (Tree.cut c) (Tree.ret (Sum.inl x)) h) :
    M.AgreeNom D (Tree.cut (Tree.bind c d)) (Tree.cut (d x)) h :=
  proof_cut_bind_ret hE hI hW hc hh hd hx

/-- The names known at the entry support the result of a first segment that agrees with
`ret (inl x)`. -/
theorem supports_of_agree_inl (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑D : Set 𝔸) c) (hh : supp h ⊆ D) {x : X}
    (hx : M.AgreeNom D (Tree.cut c) (Tree.ret (Sum.inl x)) h) : Supports (↑D : Set 𝔸) x :=
  proof_supports_of_agree_inl hI hW hc hh hx

/-- The continuation at such a result. -/
theorem supports_cont_of_agree_inl (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑D : Set 𝔸) c) (hh : supp h ⊆ D) (hd : FunSupports (↑D : Set 𝔸) d) {x : X}
    (hx : M.AgreeNom D (Tree.cut c) (Tree.ret (Sum.inl x)) h) : Supports (↑D : Set 𝔸) (d x) :=
  proof_supports_cont_of_agree_inl hI hW hc hh hd hx

end Cut

/-! ## Safety of the continuation -/

section Safe

variable {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {d : X → Tree (thrSigF 𝔸 Fml S).R Y}

/-- Safety of `c ; d` follows a run of the first segment of `c` to an exit: the continuation is
safe there. -/
theorem SafeD.of_bind_segEnd {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {h h' : W}
    {τ : Tok 𝔸 Fml} {e : Tree.End 𝔸 Fml S X}
    (hs : M.SafeD sem Q' Sp D (Tree.bind c d) (h, τ))
    (hx : M.SegEnd D (Tree.cut c) h D' e h') :
    ∀ x, e = Sum.inl x → M.SafeD sem Q' Sp D' (d x) (h', τ) :=
  SafeD.proof_of_bind_segEnd hs hx

/-- Safety of `c ; d`, for `c` whose first segment agrees with `ret (inl x)` and does not fault:
`d x` is safe with the part of the entry, knowing the names known at the entry.  The
postconditions do not read the names known. -/
theorem SafeD.of_bind_ret (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q₀ : Set (Y × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hQ : Supports (↑D : Set 𝔸) Q₀)
    (hS : Supports (↑D : Set 𝔸) S₀) (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hd : FunSupports (↑D : Set 𝔸) d) (hnf : ¬ M.Faults (Tree.cut c) p.1) {x : X}
    (hx : M.AgreeNom D (Tree.cut c) (Tree.ret (Sum.inl x)) p.1)
    (hs : M.SafeD sem (fun _ => Q₀) (fun _ => S₀) D (Tree.bind c d) p) :
    M.SafeD sem (fun _ => Q₀) (fun _ => S₀) D (d x) p :=
  SafeD.proof_of_bind_ret hE hI hW hP hsem hQ hS hp hc hd hnf hx hs

end Safe

/-! ## In the total mode the first segment does not diverge -/

/-- In the total mode, the first segment of a safe thread has no run that diverges, from the part
in any frame. -/
theorem SafeDTot.not_diverges_cut (hE : M.Equivariant) (hI : M.NoInvent) {tot : Prop} (ht : tot)
    {lvl : Fml → ℕ} {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeDTot tot sem lvl Q Sp D c p m O) :
    ∀ g w, Join p.1 g w → ¬ M.Diverges (Tree.cut c) w :=
  SafeDTot.proof_not_diverges_cut hE hI ht hs

/-! ## Equality at a type -/

section Eq

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- Two safe trees whose first segments agree along frames with `⊥` are equal at the type. -/
theorem TEq.of_bot (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} (hp : supp p ⊆ D) (hs : M.SafeD sem Q Sp D c p)
    (hs' : M.SafeD sem Q Sp D c' p) (h0 : M.AgreeNom D (Tree.cut c) ⊥ p.1)
    (h0' : M.AgreeNom D (Tree.cut c') ⊥ p.1) : M.TEq sem Q Sp D c c' p :=
  TEq.proof_of_bot hE hI hW hp hs hs' h0 h0'

/-- A tree whose first segment agrees along frames with `ret (inl x)` can be replaced by `ret x`
before `;`: if `d x ≈_T t'`, then `c ; d ≈_T t'`.  The postconditions are monotone in the names
known. -/
theorem TEq.bind_ret_left (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} (hQ : Monotone Q) (hSp : Monotone Sp)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {d : X → Tree (thrSigF 𝔸 Fml S).R Y}
    {t' : Tree (thrSigF 𝔸 Fml S).R Y} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hd : FunSupports (↑D : Set 𝔸) d) {x : X}
    (hx : M.AgreeNom D (Tree.cut c) (Tree.ret (Sum.inl x)) p.1)
    (hs : M.SafeD sem Q Sp D (Tree.bind c d) p) (ht : M.TEq sem Q Sp D (d x) t' p) :
    M.TEq sem Q Sp D (Tree.bind c d) t' p :=
  TEq.proof_bind_ret_left hE hI hW hQ hSp hp hc hd hx hs ht

end Eq

/-- A read-only first segment agrees along frames with `⊥`, or with one `ret (inl x)`. -/
theorem RoSeg.cases (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W} (hc : Supports (↑D : Set 𝔸) c)
    (hh : supp h ⊆ D) (hro : M.RoSeg D c h) :
    M.AgreeNom D (Tree.cut c) ⊥ h ∨
      ∃ x : X, M.AgreeNom D (Tree.cut c) (Tree.ret (Sum.inl x)) h :=
  RoSeg.proof_cases hE hW hP hc hh hro

/-! ## The three laws -/

section Laws

variable {D : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- **`discard`**, for thread trees: a read-only region whose first segment does not diverge from
the part alone can be left out. -/
theorem TEq.discard_ro (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p)
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQ : Monotone Q) (hSp : Monotone Sp) (hp : supp p ⊆ D) (hL : LocksPrecise sem p)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {r : Tree (thrSigF 𝔸 Fml S).R Y}
    (hc : Supports (↑D : Set 𝔸) c) (hro : M.RoSeg D c p.1)
    (htot : ¬ M.Diverges (Tree.cut c) p.1)
    (hs : M.SafeD sem Q Sp D (Tree.bind c fun _ => r) p) (hs' : M.SafeD sem Q Sp D r p) :
    M.TEq sem Q Sp D (Tree.bind c fun _ => r) r p :=
  TEq.proof_discard_ro hE hI hW hP hsemL hQ hSp hp hL hc hro htot hs hs'

variable (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) {Q₀ : Set (Z × Part 𝔸 W Fml)}
  {S₀ : Set (Part 𝔸 W Fml)} (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
  (hp : supp p ⊆ D) (hL : LocksPrecise sem p)

include hE hI hW hP hsem hsemL hQ hS hp hL

/-- **`duplicate`**, for thread trees: a read-only region run twice is the region run once, with
its result used twice. -/
theorem TEq.duplicate_ro {c : Tree (thrSigF 𝔸 Fml S).R X}
    {r : X → X → Tree (thrSigF 𝔸 Fml S).R Z} (hc : Supports (↑D : Set 𝔸) c)
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × X => r z.1 z.2) (hro : M.RoSeg D c p.1)
    (hs : M.SafeD sem (fun _ => Q₀) (fun _ => S₀) D
      (Tree.bind c fun x => Tree.bind c fun y => r x y) p)
    (hs' : M.SafeD sem (fun _ => Q₀) (fun _ => S₀) D (Tree.bind c fun x => r x x) p) :
    M.TEq sem (fun _ => Q₀) (fun _ => S₀) D (Tree.bind c fun x => Tree.bind c fun y => r x y)
      (Tree.bind c fun x => r x x) p :=
  TEq.proof_duplicate_ro hE hI hW hP hsem hsemL hQ hS hp hL hc hr hro hs hs'

/-- **`commute-ro`**, for thread trees: two read-only regions, at one part, in either order. -/
theorem TEq.commute_ro {c₁ : Tree (thrSigF 𝔸 Fml S).R X} {c₂ : Tree (thrSigF 𝔸 Fml S).R Y}
    {r : X → Y → Tree (thrSigF 𝔸 Fml S).R Z} (hc₁ : Supports (↑D : Set 𝔸) c₁)
    (hc₂ : Supports (↑D : Set 𝔸) c₂)
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × Y => r z.1 z.2) (hro₁ : M.RoSeg D c₁ p.1)
    (hro₂ : M.RoSeg D c₂ p.1)
    (hs : M.SafeD sem (fun _ => Q₀) (fun _ => S₀) D
      (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y) p)
    (hs' : M.SafeD sem (fun _ => Q₀) (fun _ => S₀) D
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p) :
    M.TEq sem (fun _ => Q₀) (fun _ => S₀) D (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y)
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p :=
  TEq.proof_commute_ro hE hI hW hP hsem hsemL hQ hS hp hL hc₁ hc₂ hr hro₁ hro₂ hs hs'

end Laws

end Machine

end SSA
