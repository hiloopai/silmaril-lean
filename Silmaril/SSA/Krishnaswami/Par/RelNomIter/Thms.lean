module

public import Silmaril.SSA.Krishnaswami.Par.RelNomIter.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.RelNomIter

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/RelNomIter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' Y Y' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X'] [Nominal 𝔸 Y]
  [Nominal 𝔸 Y']

variable {b : X → Tree S.R (Y ⊕ X)} {b' : X' → Tree S.R (Y' ⊕ X')}
  {ρ : Finset 𝔸 → Y → Y' → W → Prop} {ι : Finset 𝔸 → X → X' → W → Prop} {s₀ G₀ : Finset 𝔸}

/-! ## The runs that exit -/

section Exits

variable {E : Env 𝔸 W}

/-- The names that a run of rounds makes are apart from those known, and from each other. -/
theorem ARExits.disjoint {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {h h' : W} {q q'' : E.Q}
    {B N : Finset 𝔸} {y : Y} (r : M.ARExits b E D e h q B N y h' q'') :
    Disjoint B (D ∪ N) ∧ Disjoint N D :=
  ARExits.proof_disjoint r

variable [MulAction (FinPerm 𝔸) E.Q]

/-- A run of rounds of `b` that exits gives a run of `b'†` that exits, beside the same
environment, with the same names made by it, to the same state and the same part, with a related
result.  The run of `b` may know other names than `D'`, apart from those it makes. -/
theorem ARExits.rel (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hι : ∀ G x x' h, ι G x x' h → s₀ ⊆ G)
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {h h₂ : W} {q q₂ : E.Q} {B N : Finset 𝔸} {y : Y}
    (r : M.ARExits b E D e h q B N y h₂ q₂) :
    ∀ (x : X) (x' : X') (G D' : Finset 𝔸), e = b x → ι G x x' h → G ⊆ D' →
      Disjoint (B ∪ N) D' → E.Named D' → Supports (↑D' : Set 𝔸) q → E.Fits h q →
      ∀ F : Finset 𝔸, ∃ (B' : Finset 𝔸) (y' : Y'),
        M.AExits E D' (Tree.dagger b' x') h q B' N y' h₂ q₂ ∧ Disjoint (B' \ B) F ∧
          ρ (D' ∪ N ∪ (B ∪ B')) y y' h₂ :=
  ARExits.proof_rel hb' hι hbody r

end Exits

section Round

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q]

/-- An exit of a tree gives an exit of a tree related to it, with other names known: the names
that the run makes are taken apart from them by a permutation that fixes the names of the
tree, of the part and of the state. -/
theorem AExits.rel {Z Z' : Type u} [Nominal 𝔸 Z] [Nominal 𝔸 Z'] (hE : M.Equivariant)
    {r : Finset 𝔸 → Z → Z' → W → Prop} {G : Finset 𝔸} {t : Tree S.R Z} {t' : Tree S.R Z'}
    {h : W} (hr : M.RelHalf r G t t' h) {K D D' : Finset 𝔸} {q : E.Q} (kK : AKnown E K t h q)
    (hK : K ⊆ D) (kD' : AKnown E D' t' h q) (hf : E.Fits h q)
    {B N : Finset 𝔸} {z : Z} {h₁ : W} {q₁ : E.Q} (e : M.AExits E D t h q B N z h₁ q₁) :
    ∃ (σ : FinPerm 𝔸) (B' G₁ : Finset 𝔸) (z' : Z'), (∀ a ∈ K, σ a = a) ∧
      M.AExits E D' t' h q B' (N.map σ.toEmbedding) z' (σ • h₁) (σ • q₁) ∧
      r G₁ (σ • z) z' (σ • h₁) :=
  AExits.proof_rel hE hr kK hK kD' hf e

/-- An infinite run of a tree that has ended is one of the environment: it does not depend on
the result, nor on the names known that are not names of the part or of the state. -/
theorem AInfs.ret_change {Z Z' : Type u} [Nominal 𝔸 Z] [Nominal 𝔸 Z'] (hE : M.Equivariant)
    (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {K D D' : Finset 𝔸} {z : Z} {z' : Z'} {h : W}
    {q : E.Q} (hN : E.Named K) (hh : supp h ⊆ K) (hq : Supports (↑K : Set 𝔸) q) (hK : K ⊆ D)
    (hK' : K ⊆ D') (hi : M.AInfs E D (Tree.ret z : Tree S.R Z) h q) :
    M.AInfs E D' (Tree.ret z' : Tree S.R Z') h q :=
  AInfs.proof_ret_change hE hI hW hN hh hq hK hK' hi

/-- Two states in `ι`, with the names of `ι` known, are such a pair. -/
theorem HPair.start (hι : ∀ G x x' h, ι G x x' h → s₀ ∪ supp x ∪ supp x' ∪ supp h ⊆ G)
    {G D : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q} (hx : ι G x x' h) (hGD : G ⊆ D)
    (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) : HPair D ι E D x D x' h q :=
  HPair.proof_start hι hx hGD hq hf

theorem HPair.sub {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q}
    (hp : HPair G₀ ι E Db x D' x' h q) : G₀ ⊆ D' :=
  HPair.proof_sub hp

theorem HPair.flag {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q} (f : Bool)
    (hp : HPair G₀ ι E Db x D' x' h q) : HPair G₀ ι E.flag Db x D' x' h (E.withFlag q f) :=
  HPair.proof_flag f hp

theorem HPair.of_flag {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q} {f : Bool}
    (hp : HPair G₀ ι E.flag Db x D' x' h (E.withFlag q f)) : HPair G₀ ι E Db x D' x' h q :=
  HPair.proof_of_flag hp

/-- An exit of the body of `b` from a pair gives an exit of the body of `b'`, carried by a
permutation that fixes `G₀`, to related results; the names of the part and of the state after
it are known on both sides. -/
theorem HPair.exits (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q}
    (hp : HPair G₀ ι E Db x D' x' h q) {B N : Finset 𝔸} {z : Y ⊕ X} {h₁ : W} {q₁ : E.Q}
    (e : M.AExits E Db (b x) h q B N z h₁ q₁) :
    ∃ (σ : FinPerm 𝔸) (B' : Finset 𝔸) (z' : Y' ⊕ X') (G₁ Kc₁ : Finset 𝔸),
      (∀ a ∈ G₀, σ a = a) ∧
      M.AExits E D' (b' x') h q B' (N.map σ.toEmbedding) z' (σ • h₁) (σ • q₁) ∧
      sumRel ρ ι G₁ (σ • z) z' (σ • h₁) ∧ E.Fits (σ • h₁) (σ • q₁) ∧
      AKnown E (Db ∪ B ∪ N) (Tree.ret z : Tree S.R (Y ⊕ X)) h₁ q₁ ∧
      AKnown E (D' ∪ B' ∪ N.map σ.toEmbedding) (Tree.ret z' : Tree S.R (Y' ⊕ X')) (σ • h₁)
        (σ • q₁) ∧
      G₀ ⊆ Kc₁ ∧ supp (σ • h₁) ⊆ Kc₁ ∧ Supports (↑Kc₁ : Set 𝔸) (σ • q₁) ∧
      Kc₁ ⊆ (Db ∪ B ∪ N).map σ.toEmbedding ∧ Kc₁ ⊆ D' ∪ B' ∪ N.map σ.toEmbedding :=
  HPair.proof_exits hE hI hW hb hb' hbody hN₀ hs₀ hp e

/-- A round of `b` from a pair, that exits to the next, gives a round of `b'`, to a pair. -/
theorem HPair.round (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q}
    (hp : HPair G₀ ι E Db x D' x' h q) {B N : Finset 𝔸} {x₁ : X} {h₁ : W} {q₁ : E.Q}
    (e : M.AExits E Db (b x) h q B N (Sum.inr x₁) h₁ q₁) :
    ∃ (σ : FinPerm 𝔸) (B' : Finset 𝔸) (x₁' : X'), (∀ a ∈ G₀, σ a = a) ∧
      M.AExits E D' (b' x') h q B' (N.map σ.toEmbedding) (Sum.inr x₁') (σ • h₁) (σ • q₁) ∧
      HPair G₀ ι E ((Db ∪ B ∪ N).map σ.toEmbedding) (σ • x₁)
        (D' ∪ B' ∪ N.map σ.toEmbedding) x₁' (σ • h₁) (σ • q₁) :=
  HPair.proof_round hE hI hW hb hb' hbody hN₀ hs₀ hp e

/-- What the body of `b` covers from a pair, the body of `b'` covers, carried by a permutation
that fixes `G₀`. -/
theorem HPair.covers (hE : M.Equivariant)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q}
    (hp : HPair G₀ ι E Db x D' x' h q) {B N : Finset 𝔸} {e' : Tree S.R (Y ⊕ X)} {h' : W}
    {q' : E.Q} (r : M.ARuns E Db (b x) h q B N e' h' q') :
    ∃ σ : FinPerm 𝔸, (∀ a ∈ G₀, σ a = a) ∧ M.ACovers E D' (b' x') h q (σ • q') :=
  HPair.proof_covers hE hb hb' hbody hN₀ hs₀ hp r

/-- Where the body of `b` diverges from a pair, the body of `b'` diverges, carried by a
permutation that fixes `G₀`. -/
theorem HPair.divAt (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q}
    (hp : HPair G₀ ι E Db x D' x' h q) {B N : Finset 𝔸} {e' : Tree S.R (Y ⊕ X)} {h' : W}
    {q' : E.Q} (r : M.ARuns E Db (b x) h q B N e' h' q')
    (hd : M.ADiv E (Db ∪ B ∪ N) e' h' q') :
    ∃ σ : FinPerm 𝔸, (∀ a ∈ G₀, σ a = a) ∧ M.ADivAt E D' (b' x') h q (σ • q') :=
  HPair.proof_divAt hE hI hW hb hb' hbody hN₀ hs₀ hp r hd

/-- A divergence of the body of `b` at the state of a pair is one of the body of `b'`. -/
theorem HPair.div (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q}
    (hp : HPair G₀ ι E Db x D' x' h q) (hd : M.ADiv E Db (b x) h q) :
    M.ADiv E D' (b' x') h q :=
  HPair.proof_div hE hI hW hb hb' hbody hN₀ hs₀ hp hd

/-- An infinite run of the body of `b` from a pair gives one of the body of `b'`. -/
theorem HPair.infs (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q}
    (hp : HPair G₀ ι E Db x D' x' h q) (hi : M.AInfs E Db (b x) h q) :
    M.AInfs E D' (b' x') h q :=
  HPair.proof_infs hE hI hW hb hb' hbody hN₀ hs₀ hp hi

/-- Rounds of `b` that do not end, from a pair, give rounds of `b'` that do not end. -/
theorem ALoopDiv.rel (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q}
    (hp : HPair G₀ ι E Db x D' x' h q) (hl : M.ALoopDiv b E.still Db x h q) :
    M.ALoopDiv b' E.still D' x' h q :=
  ALoopDiv.proof_rel hE hI hW hb hb' hbody hN₀ hs₀ hp hl

/-- A divergence of `b† x` at the state of a pair is one of `b'† x'`. -/
theorem HPair.loop_div (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {Db D' : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q}
    (hp : HPair G₀ ι E Db x D' x' h q) (hd : M.ADiv E Db (Tree.dagger b x) h q) :
    M.ADiv E D' (Tree.dagger b' x') h q :=
  HPair.proof_loop_div hE hI hW hb hb' hbody hN₀ hs₀ hp hd

end Round

section Heads

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q]

/-- A run of rounds to a configuration is a run of rounds to the head of a round, and a run of
the body from there. -/
theorem ARRuns.head (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {t' : Tree S.R Y}
    {h h' : W} {q q' : E.Q} {B N : Finset 𝔸} (r : M.ARRuns b E D e h q B N t' h' q') :
    ∀ x, e = b x → HKnown s₀ E (D, x, h, q) →
      ∃ (u : Finset 𝔸 × X × W × E.Q) (B₁ N₁ : Finset 𝔸) (e' : Tree S.R (Y ⊕ X)),
        (M.rsys b E).Reach (D, x, h, q) u ∧ HKnown s₀ E u ∧
        M.ARuns E u.1 (b u.2.1) u.2.2.1 u.2.2.2 B₁ N₁ e' h' q' ∧
        t' = Tree.bind e' (Sum.elim Tree.ret (Tree.dagger b)) ∧ D ∪ B ∪ N = u.1 ∪ B₁ ∪ N₁ :=
  ARRuns.proof_head hI hW hb r

/-- Two states in `ι`, with the names of `ι` known, are heads so related. -/
theorem HRel.start (hι : ∀ G x x' h, ι G x x' h → s₀ ∪ supp x ∪ supp x' ∪ supp h ⊆ G)
    {G D : Finset 𝔸} {x : X} {x' : X'} {h : W} {q : E.Q} (hx : ι G x x' h) (hGD : G ⊆ D)
    (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) :
    HRel D ι E (D, x, h, q) (D, x', h, q) :=
  HRel.proof_start hι hx hGD hq hf

/-- A round of `b` is a round of `b'`, marked if it is. -/
theorem rsys_rel (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) :
    Sys.Sim (M.rsys b E) (M.rsys b' E) (HRel G₀ ι E) :=
  proof_rsys_rel hE hI hW hb hb' hbody hN₀ hs₀

/-- What the body of `b` covers from the head of a round, `b'†` covers from a related head,
carried by a permutation that fixes `G₀`. -/
theorem HRel.covers (hE : M.Equivariant)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {u : Finset 𝔸 × X × W × E.Q}
    {v : Finset 𝔸 × X' × W × E.Q} (hR : HRel G₀ ι E u v) {B N : Finset 𝔸}
    {e' : Tree S.R (Y ⊕ X)} {h' : W} {q' : E.Q}
    (r : M.ARuns E u.1 (b u.2.1) u.2.2.1 u.2.2.2 B N e' h' q') :
    ∃ τ : FinPerm 𝔸, (∀ a ∈ G₀, τ a = a) ∧
      M.ACovers E v.1 (Tree.dagger b' v.2.1) v.2.2.1 v.2.2.2 (τ • q') :=
  HRel.proof_covers hE hb hb' hbody hN₀ hs₀ hR r

/-- Where the rest of the loop `b` diverges, after a run of the body from the head of a round,
`b'†` diverges from a related head, carried by a permutation that fixes `G₀`. -/
theorem HRel.divAt (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {u : Finset 𝔸 × X × W × E.Q}
    {v : Finset 𝔸 × X' × W × E.Q} (hR : HRel G₀ ι E u v) (hk : HKnown s₀ E u)
    {B N : Finset 𝔸} {e' : Tree S.R (Y ⊕ X)} {h' : W} {q' : E.Q}
    (r : M.ARuns E u.1 (b u.2.1) u.2.2.1 u.2.2.2 B N e' h' q')
    (hd : M.ADiv E (u.1 ∪ B ∪ N) (Tree.bind e' (Sum.elim Tree.ret (Tree.dagger b))) h' q') :
    ∃ τ : FinPerm 𝔸, (∀ a ∈ G₀, τ a = a) ∧
      M.ADivAt E v.1 (Tree.dagger b' v.2.1) v.2.2.1 v.2.2.2 (τ • q') :=
  HRel.proof_divAt hE hI hW hb hb' hbody hN₀ hs₀ hR hk r hd

/-- A round of `b` with an infinite run, or that exits the loop to one, gives an infinite run
of `b'†` from a related head. -/
theorem HRel.term (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    (hN₀ : E.Named G₀) (hs₀ : s₀ ⊆ G₀) {u : Finset 𝔸 × X × W × E.Q}
    {v : Finset 𝔸 × X' × W × E.Q} (hR : HRel G₀ ι E u v) (ht : M.ATerm b E u) :
    M.AInfs E v.1 (Tree.dagger b' v.2.1) v.2.2.1 v.2.2.2 :=
  HRel.proof_term hE hI hW hb hb' hbody hN₀ hs₀ hR ht

end Heads

/-! ## The congruence -/

section Dagger

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q]

/-- The four clauses of `RelHalf.dagger`, beside one environment. -/
theorem RelHalf.dagger_aux (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hι : ∀ G x x' h, ι G x x' h → s₀ ∪ supp x ∪ supp x' ∪ supp h ⊆ G)
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    {G : Finset 𝔸} {x : X} {x' : X'} {h : W} (hx : ι G x x' h) {D : Finset 𝔸} {q : E.Q}
    (hGD : G ⊆ D) (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) :
    (∀ (B N : Finset 𝔸) (y : Y) (h' : W) (q'' : E.Q),
      M.AExits E D (Tree.dagger b x) h q B N y h' q'' →
        ∀ F : Finset 𝔸, ∃ (B' : Finset 𝔸) (y' : Y'),
          M.AExits E D (Tree.dagger b' x') h q B' N y' h' q'' ∧ Disjoint (B' \ B) F ∧
            ρ (D ∪ N ∪ (B ∪ B')) y y' h') ∧
    (∀ q' : E.Q, M.ACovers E D (Tree.dagger b x) h q q' →
      M.ACovers E D (Tree.dagger b' x') h q q') ∧
    (∀ q' : E.Q, M.ADivAt E D (Tree.dagger b x) h q q' →
      M.ADivAt E D (Tree.dagger b' x') h q q') ∧
    (M.AInfs E D (Tree.dagger b x) h q → M.AInfs E D (Tree.dagger b' x') h q) :=
  RelHalf.proof_dagger_aux hE hI hW hb hb' hι hbody hx hGD hN hq hf

end Dagger

/-- One half of `RelNom.dagger`. -/
theorem RelHalf.dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hι : ∀ G x x' h, ι G x x' h → s₀ ∪ supp x ∪ supp x' ∪ supp h ⊆ G)
    (hbody : ∀ G x x' h, ι G x x' h → M.RelHalf (sumRel ρ ι) G (b x) (b' x') h)
    {G : Finset 𝔸} {x : X} {x' : X'} {h : W} (hx : ι G x x' h) :
    M.RelHalf ρ G (Tree.dagger b x) (Tree.dagger b' x') h :=
  RelHalf.proof_dagger hE hI hW hb hb' hι hbody hx

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 X] [Nominal 𝔸 X'] [Nominal 𝔸 Y]
  [Nominal 𝔸 Y'] in
/-- The relation on the results of two rounds, with the sides exchanged. -/
theorem sumRel_flip {G : Finset 𝔸} {z : Y ⊕ X} {z' : Y' ⊕ X'} {h : W} :
    sumRel (fun G y' y h => ρ G y y' h) (fun G x' x h => ι G x x' h) G z' z h ↔
      sumRel ρ ι G z z' h :=
  proof_sumRel_flip

/-- (A3) (c) for related ends: agreement along frames with related ends is a congruence for
loops.  `ι` is an invariant on the states of the two loops, with the names it is told: it has
the names of the bodies, of the two states and of the part; at two states in `ι` the bodies
agree, up to `ρ` at two results that leave the loop and up to `ι` at two that go round. -/
theorem RelNom.dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : FunSupports (↑s₀ : Set 𝔸) b) (hb' : FunSupports (↑s₀ : Set 𝔸) b')
    (hι : ∀ G x x' h, ι G x x' h → s₀ ∪ supp x ∪ supp x' ∪ supp h ⊆ G)
    (hbody : ∀ G x x' h, ι G x x' h → M.RelNom (sumRel ρ ι) G (b x) (b' x') h)
    {G : Finset 𝔸} {x : X} {x' : X'} {h : W} (hx : ι G x x' h) :
    M.RelNom ρ G (Tree.dagger b x) (Tree.dagger b' x') h :=
  RelNom.proof_dagger hE hI hW hb hb' hι hbody hx

end Machine

end SSA
