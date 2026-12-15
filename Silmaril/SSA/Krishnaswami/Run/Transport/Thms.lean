module

public import Silmaril.SSA.Krishnaswami.Run.Triple.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Run.Transport

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Transport.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# What follows an outcome does not depend on its representative (theory 3.4, `o ≫ d`)

Let `d : X → T Y` be supported by the finite set `sd`, and let `(B, (x, w'))` and `(B*, (x*, w*))`
represent the same outcome, with `B` and `B*` avoiding `sd`.

* `Exits.transport`: a run of `d x` from `w'` that exits gives a run of `d x*` from `w*` that
  exits, and the two composite outcomes are equal.
* `Halts.transport`, `Diverges.transport`: likewise for the other endings.

`Exits.transport` is the first place where the machine must invent no name, (I8).  Without it
a run of `d x` may show a name that is private in the other representative, and the two
composite outcomes differ.  The lemmas before this file, and the rule of sequencing for
triples, hold for every equivariant machine.
-/

@[expose] public section

universe u

namespace SSA

open Nom

/-- A function supported by `s` is, at `x`, supported by `s` and the names of `x`. -/
theorem FunSupports.apply {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X Y : Type*} [Nominal 𝔸 X]
    [MulAction (FinPerm 𝔸) Y] {s : Finset 𝔸} {d : X → Y} (hd : FunSupports (↑s : Set 𝔸) d)
    (x : X) : Supports (↑(s ∪ supp x) : Set 𝔸) (d x) :=
  FunSupports.proof_apply hd x

/-- A function supported by `s`, at a value: a set of names that has `s` and supports the value
supports the result. -/
theorem FunSupports.apply_of {𝔸 : Type*} {X Y : Type*} [MulAction (FinPerm 𝔸) X]
    [MulAction (FinPerm 𝔸) Y] {s G : Finset 𝔸} {d : X → Y} (hd : FunSupports (↑s : Set 𝔸) d)
    (hs : s ⊆ G) {x : X} (hx : Supports (↑G : Set 𝔸) x) : Supports (↑G : Set 𝔸) (d x) :=
  fun π hπ => by
    rw [hd π (fun a ha => hπ a (Finset.mem_coe.2 (hs (Finset.mem_coe.1 ha)))), hx π hπ]

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem Halts.smul (hM : M.Equivariant) {P : S.Act → W → Prop}
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w)) {c : Tree S.R X} {w : W}
    (h : M.Halts P c w) (π : FinPerm 𝔸) : M.Halts P (π • c) (π • w) :=
  Halts.proof_smul hM hP h π

theorem Halts.transport (hE : M.Equivariant) {P : S.Act → W → Prop}
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w)) {sd : Finset 𝔸}
    {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d) {B B' : Finset 𝔸} {x x' : X}
    {w w' : W} (heq : Res.mk B (x, w) = Res.mk B' (x', w')) (hB : Disjoint B sd)
    (hB' : Disjoint B' sd) (h : M.Halts P (d x) w) : M.Halts P (d x') w' :=
  Halts.proof_transport hE hP hd heq hB hB' h

theorem Diverges.transport (hE : M.Equivariant) {sd : Finset 𝔸}
    {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d) {B B' : Finset 𝔸} {x x' : X}
    {w w' : W} (heq : Res.mk B (x, w) = Res.mk B' (x', w')) (hB : Disjoint B sd)
    (hB' : Disjoint B' sd) (h : M.Diverges (d x) w) : M.Diverges (d x') w' :=
  Diverges.proof_transport hE hd heq hB hB' h

/-- The composite outcome does not depend on the representative of the first outcome. -/
theorem Exits.transport (hE : M.Equivariant) (hI : M.NoInvent) {sd : Finset 𝔸}
    {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d) {B Bs : Finset 𝔸} {x xs : X}
    {w ws : W} (heq : Res.mk B (x, w) = Res.mk Bs (xs, ws)) (hB : Disjoint B sd)
    (hBs : Disjoint Bs sd) {B' : Finset 𝔸} {y : Y} {w'' : W} (h : M.Exits (d x) w B' y w'') :
    ∃ B'' y' w''', M.Exits (d xs) ws B'' y' w''' ∧
      Res.mk (B ∪ B') (y, w'') = Res.mk (Bs ∪ B'') (y', w''') :=
  Exits.proof_transport hE hI hd heq hB hBs h

end Machine

end SSA
