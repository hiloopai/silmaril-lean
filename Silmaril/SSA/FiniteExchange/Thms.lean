module

public import Silmaril.SSA.FiniteExchange.Defs
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms
import Silmaril.Proofs.SSA.FiniteExchange.Primitive
import Silmaril.Proofs.SSA.FiniteExchange.Regions

/-! New results on Neel Krishnaswami's sequential M8 (ssa-v2, theory §8.2).
See [the guide](../../../docs/projects/compilers/ssa-finite-exchange.md). -/

@[expose] public section
namespace SSA.FiniteExchange

section Trees

open Nom Machine SepAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

open scoped Pointwise
variable {R : Tree S.R X → Tree S.R Y → W → Prop} {u : Tree S.R X} {v : Tree S.R Y}
  {D U V : Finset 𝔸} {c : Tree S.R X} {d : Tree S.R Y} {k : X × Y → Tree S.R Z}
  {w : W} {P Q : Set W} {T : Set (X × W)} {H : Set (Y × W)}

/-- A result-retaining square suffices before any finitely supported continuation. -/
theorem square_follow {a b : S.Act} (e : M.Equivariant) (i : M.NoInvent) (j : Square M a b w)
    {k : S.R a × S.R b → Tree S.R Z} (h : FunSupports (↑D : Set 𝔸) k) :
    M.out (Tree.node a (fun x => Tree.node b (fun y => k (x, y)))) w =
      M.out (Tree.node b (fun y => Tree.node a (fun x => k (x, y)))) w :=
  Proofs.square_follow e i j h

/-- Primitive squares suffice at a single input if both result-retaining orders
exclude divergence or both branch finitely there. The continuation is unrestricted apart from support. -/
theorem exchange (e : M.Equivariant) (i : M.NoInvent) (g : Guard M R) (a : R u v w)
    (h : (¬ M.Diverges (order u v Prod.mk) w ∧ ¬ M.Diverges (order v u (fun y x => (x, y))) w) ∨
      (FiniteAt M (order u v Prod.mk) w ∧ FiniteAt M (order v u (fun y x => (x, y))) w))
    {k : X × Y → Tree S.R Z} (t : FunSupports (↑D : Set 𝔸) k) :
    M.out (u.bind fun x => v.bind fun y => k (x, y)) w =
      M.out (v.bind fun y => u.bind fun x => k (x, y)) w :=
  Proofs.exchange e i g a h t

/-- Build a single-prefix invariant using ordinary framed triples for the
head primitives. The supported post must authorize the chosen residual. -/
theorem cover_of_triples {pre : S.Act → W → Prop} {A : Tree S.R X → W → Prop}
    (fs : ∀ c p, A c p → ∃ D : Finset 𝔸, Supports (↑D : Set 𝔸) c)
    (heads : ∀ a f p, A (Tree.node a f) p → pre a p ∧
      ∃ (T : Set (S.R a × W)) (D : Finset 𝔸), Supports (↑D : Set 𝔸) T ∧
        M.TripleTotal (Tree.op a) {p} T ∧ ∀ x q, (x, q) ∈ T → A (f x) q) :
    Cover M pre A :=
  Proofs.cover_of_triples fs heads

/-- Exchange in every frame. Either both prefixes have total triples or both
branch finitely under every frame. No finiteness condition on the continuation. -/
theorem agree (e : M.Equivariant) (i : M.NoInvent) (h : Separated M c d P Q)
    (s : Supports (↑U : Set 𝔸) T) (t : Supports (↑V : Set 𝔸) H)
    (l : M.Triple c P T) (r : M.Triple d Q H)
    (b : (M.TripleTotal c P T ∧ M.TripleTotal d Q H) ∨ (FiniteOn M c P ∧ FiniteOn M d Q))
    (z : FunSupports (↑D : Set 𝔸) k) :
    M.Agree (c.bind fun x => d.bind fun y => k (x, y))
      (d.bind fun y => c.bind fun x => k (x, y)) (SepAlg.star P Q) :=
  Proofs.agree e i h s t l r b z

end Trees

open Nom SepAlg Machine Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {𝓔 : EffAlg I} {Γ : Ctx S} {l k k' : S.LTy}

/-- Evaluate the agreement clause of §4.7 with a continuation returning the two
results in their original order. The precondition may be extended by any frame. -/
theorem square_of_commute {f g : S.EOp}
    (v : Tm S .pure Γ (S.esrc f)) (u : Tm S .pure Γ (S.esrc g)) (P : Assn I Γ)
    (hc : AgreeReg
      (.op f v (.op g (u.ren Ren.wk) (.exit (.pair (.var (.s .z)) (.var .z)))))
      (.op g u (.op f (v.ren Ren.wk) (.exit (.pair (.var .z) (.var (.s .z)))))) P)
    (γ : I.env Γ) {p t w : W} (hp : p ∈ P.sat γ) (j : Join p t w) :
    Square I.M ⟨.inl f, I.val v γ⟩ ⟨.inl g, I.val u γ⟩ w :=
  Proofs.square_of_commute v u P hc γ hp j

/-- Semantic rewrite with separate triples. The branch of the disjunction may
depend on the environment. Both orders have the required triple. -/
theorem eqReg (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {L : LTyR I Γ l} {A B : S.Ty} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)}
    {P₁ P₂ F : Assn I Γ} {r₁ : RTm I Γ (.arr A) .reg} {r₂ : RTm I Γ (.arr B) .reg}
    {r : RTm I (B :: A :: Γ) l .reg} {φ₁ φ₂ : Fx}
    (h₁ : TypReg (.arr A Q₁ φ₁) r₁ P₁) (h₂ : TypReg (.arr B Q₂ φ₂) r₂ P₂)
    (h : TypReg L.wk.wk r ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk))
    (hs : ∀ γ, Separated I.M (r₁.den γ) (r₂.den γ) (P₁.sat γ) (P₂.sat γ))
    (hb : ∀ γ, (I.M.TripleTotal (r₁.den γ) (P₁.sat γ) ((LTyR.arr A Q₁ φ₁).post γ) ∧
                 I.M.TripleTotal (r₂.den γ) (P₂.sat γ) ((LTyR.arr B Q₂ φ₂).post γ)) ∨
               (FiniteOn I.M (r₁.den γ) (P₁.sat γ) ∧ FiniteOn I.M (r₂.den γ) (P₂.sat γ))) :
    EqReg L (.slet (.lam (.slet (.lam r) r₂.wk)) r₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) r₁.wk)) r₂) ((P₁.star P₂).star F) :=
  Proofs.eqReg hE hI hW1 h₁ h₂ h hs hb

/-- The note §4.10 rewrite from the three pinned typings and stepwise
independence. Only the prefixes require totality or finite branching. -/
theorem m8
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Δ : Ctx S} {z : S.LTy} (L : LTyR I Δ z) (r r' : RTm I Δ z .reg) (P : Assn I Δ),
      Sg.ax L r r' P → EqReg L r r' P)
    {L : LTyR I Γ l} {A B : S.Ty} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)}
    {P₁ P₂ F : Assn I Γ} {r₁ : RTm I Γ (.arr A) .reg} {r₂ : RTm I Γ (.arr B) .reg}
    {r : RTm I (B :: A :: Γ) l .reg} {m₁ m₂ m : Mode} {φ₁ φ₂ : Fx}
    {ε₁ ε₂ : 𝓔.E Γ} {ε : 𝓔.E (B :: A :: Γ)}
    (d₁ : Der Sg 𝓔 (.reg m₁ (.arr A Q₁ φ₁) r₁ P₁ ε₁))
    (d₂ : Der Sg 𝓔 (.reg m₂ (.arr B Q₂ φ₂) r₂ P₂ ε₂))
    (d : Der Sg 𝓔 (.reg m L.wk.wk r ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk) ε))
    (hs : ∀ γ, Separated I.M (r₁.den γ) (r₂.den γ) (P₁.sat γ) (P₂.sat γ))
    (hb : (m₁ = .tot ∧ m₂ = .tot) ∨
      ∀ γ, FiniteOn I.M (r₁.den γ) (P₁.sat γ) ∧ FiniteOn I.M (r₂.den γ) (P₂.sat γ)) :
    EqReg L (.slet (.lam (.slet (.lam r) r₂.wk)) r₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) r₁.wk)) r₂) ((P₁.star P₂).star F) :=
  Proofs.m8 hE hI hW1 hW2 hSg hAx d₁ d₂ d hs hb

end SSA.FiniteExchange
