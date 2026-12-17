module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.FreshWorld.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.FreshWorld.Transport
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.FreshWorld.Advance

/-!
# Test only one fresh spelling of one forgotten atom

Independent work on **Neel Krishnaswami**, *ssa-v2*, concurrent refinement
§4.15 (O-env) at `8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact.FreshWorld

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {p : Part 𝔸 W Fml} {D : Finset 𝔸}

variable {x : A} (s : Test sem sd c τ x p) {j k : 𝔸}
  (H : RunSquare M sem J J' sd c c' τ)

include H

/-- A private swap for the square, including freshness for the image. -/
theorem Test.privateSwap (hj : j ∉ s.names) : PrivateSwap sd τ x p s.atom j :=
  Proofs.data s H hj

/-- Both sides are legal starts even if an exchanged atom occurs in the table. -/
theorem Test.moved_start (hj : j ∉ s.names) :
    letI := s.action
    let π := FinPerm.swap s.atom j
    Start s.env (insert j s.names) (π • s.table) s.root p s.token (π • s.state) ∧
      Fits sem (Cfg.one (π • s.table) s.root (Tree.dagger c x) p s.token) (s.env.part (π • s.state)) :=
  Proofs.moved_start s H hj

/-- After reserving both spellings, one can exchange the world
or exchange the input. This comparison is pure transport. -/
theorem Test.moved_iff (hj : j ∉ s.names) :
    s.moved M j ↔ Infs M sem s.env (insert j s.names)
      (Cfg.one s.table s.root (Tree.dagger c (FinPerm.swap s.atom j • x)) p s.token) s.state :=
  Proofs.moved_iff s H hj

/-- For endpoint divergence, transport the endpoint too. -/
theorem Test.endpoint_iff (hj : j ∉ s.names) (z : s.env.Q) :
    letI := s.action
    let π := FinPerm.swap s.atom j
    DivAt M sem s.env (insert j s.names) (Cfg.one (π • s.table) s.root (Tree.dagger c x) p s.token)
      (π • s.state) (π • z) ↔
    DivAt M sem s.env (insert j s.names) (Cfg.one s.table s.root (Tree.dagger c (π • x)) p s.token) s.state z :=
  Proofs.endpoint_iff s H hj z

/-- Only one probe outside the initial reservation needs to be tested. -/
theorem Test.probe_iff (hj : j ∉ s.names) (hk : k ∉ s.names) : s.moved M j ↔ s.moved M k :=
  ⟨Proofs.change_probe s H hj hk, Proofs.change_probe s H hk hj⟩

/-- The reverse body comparison restores soundness while changing
private atoms one at a time. A failure of forward marked transfer
requires a source-only test that fails for *every* fresh spelling. -/
theorem infs
    (back : ∀ D x p, sd ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R A) →
      (x, p) ∈ Machine.namesPost J D → LeRet M sem D (c' (τ x)) (Tree.bind (c x) (Tree.rmap τ)) p)
    (no : ¬ Obstruction M sem J sd c τ)
    {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hd : sd ∪ supp x ⊆ D) (hx : (x, p) ∈ J)
    (st : Start E D T t p o q) (fit : Fits sem (Cfg.one T t (Tree.dagger c x) p o) (E.part q))
    (yes : Infs M sem E D (Cfg.one T t (Tree.dagger c x) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ x)) p o) q :=
  Proofs.infs H back no hd hx st fit yes

end SSA.Pool.UniformSwap.Contact.FreshWorld
