module

public import Silmaril.SSA.Krishnaswami.Par.AlongNom.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.AlongSeq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/AlongSeq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `≈_∥` and sequencing ((A3) (b) of notes/concurrent/proofs-machine.md)

A run of `c ; d` beside an environment is a run of `c` to an exit and then a run of `d x` from
the state of the environment there, or a run of `c` that does not exit.

* `AExits.bind`, `AExits.of_bind`: the runs of `c ; d` that exit.
* `ARuns.bind_left`, `AExits.bind_runs`, `ARuns.of_bind`: the runs of `c ; d` to a configuration.
* `ADiv.bind_left`, `ADiv.of_bind`: `c ; d` diverges at a state if `c` does, or `c` exits there by
  steps and `d x` diverges.
* `AInfs.bind_left`, `AInfs.of_bind`: the infinite runs of `c ; d`.
* `AExitsTo.bind_of`, `AExitsTo.bind_runs_of`, `AExitsTo.bind_covers`, `AExitsTo.bind_divAt`,
  `AExitsTo.bind_infs`: the first part of a run of `c ; d` can be any run of `c` with the same
  outcome.
* `AgreeNom.bind`: (A3) (b).  If `c ≈_∥ c'` at `h`, and `d x ≈_∥ d' x` at each exit `(x, h')` of `c` from
  `h`, then `c ; d ≈_∥ c' ; d'` at `h`.

The composition needs nothing of the machine.  The decomposition needs the names of the
configuration to be known: otherwise `c ; d` may make a name that `c` has and `d` forgets, and
`c` may not.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

section Compose

variable {E : Env 𝔸 W} {sd : Finset 𝔸} {d : X → Tree S.R Y}

/-- A run of `c` to an exit, then a run of `d x` that exits, is a run of `c ; d`. -/
theorem AExits.bind (hd : FunSupports (↑sd : Set 𝔸) d) {D : Finset 𝔸} {c : Tree S.R X}
    {h h₁ : W} {q q₁ : E.Q} {B₁ N₁ : Finset 𝔸} {x : X}
    (e₁ : M.AExits E D c h q B₁ N₁ x h₁ q₁) :
    ∀ {B₂ N₂ : Finset 𝔸} {y : Y} {h₂ : W} {q₂ : E.Q}, sd ⊆ D →
      M.AExits E (D ∪ B₁ ∪ N₁) (d x) h₁ q₁ B₂ N₂ y h₂ q₂ →
      M.AExits E D (Tree.bind c d) h q (B₁ ∪ B₂) (N₁ ∪ N₂) y h₂ q₂ :=
  @AExits.proof_bind 𝔸 _ _ S W _ _ _ M X Y _ _ E sd d hd D c h h₁ q q₁ B₁ N₁ x e₁

/-- A run of `c` is a run of `c ; d`. -/
theorem ARuns.bind_left (hd : FunSupports (↑sd : Set 𝔸) d) {D : Finset 𝔸} {c c' : Tree S.R X}
    {h h' : W} {q q' : E.Q} {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') :
    sd ⊆ D → M.ARuns E D (Tree.bind c d) h q B N (Tree.bind c' d) h' q' :=
  ARuns.proof_bind_left hd r

/-- A run of `c` to an exit is a run of `c ; d` to `d x`. -/
theorem AExits.bind_ret (hd : FunSupports (↑sd : Set 𝔸) d) {D : Finset 𝔸} {c : Tree S.R X}
    {h h₁ : W} {q q₁ : E.Q} {B₁ N₁ : Finset 𝔸} {x : X}
    (e₁ : M.AExits E D c h q B₁ N₁ x h₁ q₁) (hsd : sd ⊆ D) :
    M.ARuns E D (Tree.bind c d) h q B₁ N₁ (d x) h₁ q₁ :=
  AExits.proof_bind_ret hd e₁ hsd

/-- A run of `c` to an exit, then a run of `d x`, is a run of `c ; d`. -/
theorem AExits.bind_runs (hd : FunSupports (↑sd : Set 𝔸) d) {D : Finset 𝔸} {c : Tree S.R X}
    {h h₁ h' : W} {q q₁ q' : E.Q} {B₁ N₁ B₂ N₂ : Finset 𝔸} {x : X} {t' : Tree S.R Y}
    (e₁ : M.AExits E D c h q B₁ N₁ x h₁ q₁) (hsd : sd ⊆ D)
    (r₂ : M.ARuns E (D ∪ B₁ ∪ N₁) (d x) h₁ q₁ B₂ N₂ t' h' q') :
    M.ARuns E D (Tree.bind c d) h q (B₁ ∪ B₂) (N₁ ∪ N₂) t' h' q' :=
  AExits.proof_bind_runs hd e₁ hsd r₂

/-- If `c` diverges at a state, so does `c ; d`. -/
theorem ADiv.bind_left (hd : FunSupports (↑sd : Set 𝔸) d) {D : Finset 𝔸} {c : Tree S.R X}
    {h : W} {q : E.Q} (hsd : sd ⊆ D) (hdiv : M.ADiv E D c h q) :
    M.ADiv E D (Tree.bind c d) h q :=
  ADiv.proof_bind_left hd hsd hdiv

/-- An infinite run of `c` is one of `c ; d`. -/
theorem AInfs.bind_left (hd : FunSupports (↑sd : Set 𝔸) d) {D : Finset 𝔸} {c : Tree S.R X}
    {h : W} {q : E.Q} (hsd : sd ⊆ D) (hi : M.AInfs E D c h q) :
    M.AInfs E D (Tree.bind c d) h q :=
  AInfs.proof_bind_left hd hsd hi

/-- A run of `c` to an exit with the environment standing still, then a divergence of `d x`,
is a divergence of `c ; d`. -/
theorem AExits.bind_div (hd : FunSupports (↑sd : Set 𝔸) d) {D : Finset 𝔸} {c : Tree S.R X}
    {h h₁ : W} {q q₁ : E.still.Q} {B₁ N₁ : Finset 𝔸} {x : X} (hsd : sd ⊆ D)
    (e₁ : M.AExits E.still D c h q B₁ N₁ x h₁ q₁)
    (hdiv : M.ADiv E.still (D ∪ B₁ ∪ N₁) (d x) h₁ q₁) :
    M.ADiv E.still D (Tree.bind c d) h q :=
  aDiv_still_iff.2 ((e₁.bind_ret hd hsd).div (aDiv_still_iff.1 hdiv))

/-- The runs of `c` are runs of `c ; d`: each step, each move and `⊥`. -/
theorem asys_bind (hd : FunSupports (↑sd : Set 𝔸) d) :
    Sys.Sim (M.asys E) (M.asys E) (fun (s : Finset 𝔸 × Tree S.R X × W × E.Q)
      (s' : Finset 𝔸 × Tree S.R Y × W × E.Q) =>
      sd ⊆ s.1 ∧ s' = (s.1, Tree.bind s.2.1 d, s.2.2.1, s.2.2.2)) :=
  proof_asys_bind hd

end Compose

section Decompose

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {d : X → Tree S.R Y}

/-- A run of `c ; d` that exits is a run of `c` to an exit and then a run of `d x`. -/
theorem AExits.of_bind (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸}
    {t : Tree S.R Y} {h h₂ : W} {q q₂ : E.Q} {B N : Finset 𝔸} {y : Y}
    (e : M.AExits E D t h q B N y h₂ q₂) :
    ∀ {c : Tree S.R X}, t = Tree.bind c d → AKnown E D c h q →
      ∃ B₁ N₁ x h₁ q₁ B₂ N₂, M.AExits E D c h q B₁ N₁ x h₁ q₁ ∧
        M.AExits E (D ∪ B₁ ∪ N₁) (d x) h₁ q₁ B₂ N₂ y h₂ q₂ ∧ B = B₁ ∪ B₂ ∧ N = N₁ ∪ N₂ :=
  @AExits.proof_of_bind 𝔸 _ _ S W _ _ _ M X Y _ _ E _ d hI hW D t h h₂ q q₂ B N y e

/-- A run of `c ; d` to a configuration is a run of `c`, or a run of `c` to an exit and then
a run of `d x`. -/
theorem ARuns.of_bind (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸}
    {t t' : Tree S.R Y} {h h' : W} {q q' : E.Q} {B N : Finset 𝔸}
    (r : M.ARuns E D t h q B N t' h' q') :
    ∀ {c : Tree S.R X}, t = Tree.bind c d → AKnown E D c h q →
      (∃ c', M.ARuns E D c h q B N c' h' q' ∧ t' = Tree.bind c' d) ∨
      ∃ B₁ N₁ x h₁ q₁ B₂ N₂, M.AExits E D c h q B₁ N₁ x h₁ q₁ ∧
        M.ARuns E (D ∪ B₁ ∪ N₁) (d x) h₁ q₁ B₂ N₂ t' h' q' ∧ B = B₁ ∪ B₂ ∧ N = N₁ ∪ N₂ :=
  @ARuns.proof_of_bind 𝔸 _ _ S W _ _ _ M X Y _ _ E _ d hI hW D t t' h h' q q' B N r

/-- If `c ; d` diverges at a state, then `c` diverges there, or `c` exits there by steps and
`d x` diverges. -/
theorem ADiv.of_bind (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸}
    {c : Tree S.R X} {h : W} {q : E.Q} (k : AKnown E D c h q)
    (hdiv : M.ADiv E D (Tree.bind c d) h q) :
    M.ADiv E D c h q ∨ ∃ B₁ x h₁, M.AExits E.still D c h q B₁ ∅ x h₁ q ∧
      M.ADiv E (D ∪ B₁) (d x) h₁ q :=
  ADiv.proof_of_bind hI hW k hdiv

/-- An infinite run of `c ; d` is one of `c`, or a run of `c` to an exit and then an infinite
run of `d x`. -/
theorem AInfs.of_bind (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸}
    {c : Tree S.R X} {h : W} {q : E.Q} (k : AKnown E D c h q)
    (hi : M.AInfs E D (Tree.bind c d) h q) :
    M.AInfs E D c h q ∨ ∃ B₁ N₁ x h₁ q₁, M.AExits E D c h q B₁ N₁ x h₁ q₁ ∧
      M.AInfs E (D ∪ B₁ ∪ N₁) (d x) h₁ q₁ :=
  AInfs.proof_of_bind hI hW k hi

end Decompose

section Replace

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {sk : Finset 𝔸} {k : X → Tree S.R Y}

/-- The names at an exit of a run, for the tree that goes on from it. -/
theorem AExits.known_next (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hk : FunSupports (↑sk : Set 𝔸) k) {D : Finset 𝔸} {c : Tree S.R X} {h h₁ : W} {q q₁ : E.Q}
    {B N : Finset 𝔸} {x : X} (kn : AKnown E D c h q) (hsk : sk ⊆ D)
    (e : M.AExits E D c h q B N x h₁ q₁) :
    AKnown E (D ∪ N ∪ supp (𝔸 := 𝔸) (x, h₁)) (k x) h₁ q₁ ∧
      supp (𝔸 := 𝔸) (x, h₁) ⊆ D ∪ B ∪ N :=
  AExits.proof_known_next hI hW hk kn hsk e

/-- The first part of a run of `c ; k` that exits can be any run of `c` with the same
outcome. -/
theorem AExitsTo.bind_of (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hk : FunSupports (↑sk : Set 𝔸) k) {D : Finset 𝔸} {c : Tree S.R X} {h h₁ h₂ : W}
    {q q₁ q₂ : E.Q} {B₁ N₁ B₂ N₂ : Finset 𝔸} {x : X} {y : Y} (kn : AKnown E D c h q)
    (hsk : sk ⊆ D) (hB₁ : Disjoint B₁ (D ∪ N₁))
    (ho : M.AExitsTo E D c h q N₁ q₁ (Res.mk B₁ (x, h₁)))
    (e₂ : M.AExits E (D ∪ B₁ ∪ N₁) (k x) h₁ q₁ B₂ N₂ y h₂ q₂) :
    M.AExitsTo E D (Tree.bind c k) h q (N₁ ∪ N₂) q₂ (Res.mk (B₁ ∪ B₂) (y, h₂)) :=
  AExitsTo.proof_bind_of hE hI hW hk kn hsk hB₁ ho e₂

/-- The first part of a run of `c ; k` to a configuration can be any run of `c` with the same
outcome. -/
theorem AExitsTo.bind_runs_of (hE : M.Equivariant)
    (hk : FunSupports (↑sk : Set 𝔸) k) {D : Finset 𝔸} {c : Tree S.R X} {h h₁ h₂ : W}
    {q q₁ q₂ : E.Q} {B₁ N₁ B₂ N₂ : Finset 𝔸} {x : X} {t' : Tree S.R Y} (kn : AKnown E D c h q)
    (hsk : sk ⊆ D) (hB₁ : Disjoint B₁ (D ∪ N₁))
    (ho : M.AExitsTo E D c h q N₁ q₁ (Res.mk B₁ (x, h₁)))
    (r₂ : M.ARuns E (D ∪ B₁ ∪ N₁) (k x) h₁ q₁ B₂ N₂ t' h₂ q₂) :
    ∃ B', M.AExits E D c h q B' N₁ x h₁ q₁ ∧
      (∀ a ∈ supp (𝔸 := 𝔸) (x, h₁), (a ∈ B' ↔ a ∈ B₁)) ∧
      M.ARuns E (D ∪ B' ∪ N₁) (k x) h₁ q₁ B₂ N₂ t' h₂ q₂ ∧
      M.ARuns E D (Tree.bind c k) h q (B' ∪ B₂) (N₁ ∪ N₂) t' h₂ q₂ :=
  AExitsTo.proof_bind_runs_of hE hk kn hsk hB₁ ho r₂

/-- What `k x` covers after an outcome of `c`, the tree `c ; k` covers. -/
theorem AExitsTo.bind_covers (hE : M.Equivariant)
    (hk : FunSupports (↑sk : Set 𝔸) k) {D : Finset 𝔸} {c : Tree S.R X} {h h₁ : W}
    {q q₁ q' : E.Q} {B₁ N₁ : Finset 𝔸} {x : X} (kn : AKnown E D c h q) (hsk : sk ⊆ D)
    (hB₁ : Disjoint B₁ (D ∪ N₁)) (ho : M.AExitsTo E D c h q N₁ q₁ (Res.mk B₁ (x, h₁)))
    (hc : M.ACovers E (D ∪ B₁ ∪ N₁) (k x) h₁ q₁ q') : M.ACovers E D (Tree.bind c k) h q q' :=
  AExitsTo.proof_bind_covers hE hk kn hsk hB₁ ho hc

/-- The names of the tree that goes on from an outcome of `c`, for two representatives of the
outcome. -/
theorem AExits.known_rep (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hk : FunSupports (↑sk : Set 𝔸) k) {D : Finset 𝔸} {c : Tree S.R X} {h h₁ : W} {q q₁ : E.Q}
    {B₁ B' N₁ : Finset 𝔸} {x : X} (kn : AKnown E D c h q) (hsk : sk ⊆ D)
    (e₁ : M.AExits E D c h q B' N₁ x h₁ q₁)
    (hrel : ∀ a ∈ supp (𝔸 := 𝔸) (x, h₁), (a ∈ B' ↔ a ∈ B₁)) :
    AKnown E (D ∪ N₁ ∪ supp (𝔸 := 𝔸) (x, h₁)) (k x) h₁ q₁ ∧
      D ∪ N₁ ∪ supp (𝔸 := 𝔸) (x, h₁) ⊆ D ∪ B₁ ∪ N₁ ∧
      D ∪ N₁ ∪ supp (𝔸 := 𝔸) (x, h₁) ⊆ D ∪ B' ∪ N₁ :=
  AExits.proof_known_rep hI hW hk kn hsk e₁ hrel

/-- A divergence of `k x` after an outcome of `c` is a divergence of `c ; k`. -/
theorem AExitsTo.bind_divAt (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hk : FunSupports (↑sk : Set 𝔸) k) {D : Finset 𝔸} {c : Tree S.R X} {h h₁ : W}
    {q q₁ q' : E.Q} {B₁ N₁ : Finset 𝔸} {x : X} (kn : AKnown E D c h q) (hsk : sk ⊆ D)
    (hB₁ : Disjoint B₁ (D ∪ N₁)) (ho : M.AExitsTo E D c h q N₁ q₁ (Res.mk B₁ (x, h₁)))
    (hd : M.ADivAt E (D ∪ B₁ ∪ N₁) (k x) h₁ q₁ q') : M.ADivAt E D (Tree.bind c k) h q q' :=
  AExitsTo.proof_bind_divAt hE hI hW hk kn hsk hB₁ ho hd

/-- An infinite run of `k x` after an outcome of `c` is an infinite run of `c ; k`. -/
theorem AExitsTo.bind_infs (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hk : FunSupports (↑sk : Set 𝔸) k) {D : Finset 𝔸} {c : Tree S.R X} {h h₁ : W}
    {q q₁ : E.Q} {B₁ N₁ : Finset 𝔸} {x : X} (kn : AKnown E D c h q) (hsk : sk ⊆ D)
    (hB₁ : Disjoint B₁ (D ∪ N₁)) (ho : M.AExitsTo E D c h q N₁ q₁ (Res.mk B₁ (x, h₁)))
    (hi : M.AInfs E (D ∪ B₁ ∪ N₁) (k x) h₁ q₁) : M.AInfs E D (Tree.bind c k) h q :=
  AExitsTo.proof_bind_infs hE hI hW hk kn hsk hB₁ ho hi

end Replace

/-! ## (A3) (b) -/

section Bind

variable {s : Finset 𝔸} {c c' : Tree S.R X} {d d' : X → Tree S.R Y} {h : W}

/-- One half of `AgreeNom.bind`. -/
theorem AgreeNom.bind_aux (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (hd' : FunSupports (↑s : Set 𝔸) d') (hcc : M.AgreeNom s c c' h)
    (hdd : ∀ x h', M.AExit s c h x h' → M.AgreeNom (s ∪ supp x ∪ supp h') (d x) (d' x) h')
    (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (hsD : s ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) :
    (∀ (N : Finset 𝔸) (q'' : E.Q) (o : Res 𝔸 (Y × W)),
      M.AExitsTo E D (Tree.bind c d) h q N q'' o → M.AExitsTo E D (Tree.bind c' d') h q N q'' o) ∧
    (∀ q' : E.Q, M.ACovers E D (Tree.bind c d) h q q' →
      M.ACovers E D (Tree.bind c' d') h q q') ∧
    (∀ q' : E.Q, M.ADivAt E D (Tree.bind c d) h q q' →
      M.ADivAt E D (Tree.bind c' d') h q q') ∧
    (M.AInfs E D (Tree.bind c d) h q → M.AInfs E D (Tree.bind c' d') h q) :=
  AgreeNom.proof_bind_aux hE hI hW hc hc' hh hd' hcc hdd E D q hsD hN hq hf

/-- (A3) (b): `≈_∥` is a congruence for `;`.  The continuations need agree only at the exits of
the prefix, with the names of the exit known. -/
theorem AgreeNom.bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (hd : FunSupports (↑s : Set 𝔸) d) (hd' : FunSupports (↑s : Set 𝔸) d')
    (hcc : M.AgreeNom s c c' h)
    (hdd : ∀ x h', M.AExit s c h x h' → M.AgreeNom (s ∪ supp x ∪ supp h') (d x) (d' x) h') :
    M.AgreeNom s (Tree.bind c d) (Tree.bind c' d') h :=
  AgreeNom.proof_bind hE hI hW hc hc' hh hd hd' hcc hdd

end Bind

end Machine

end SSA
