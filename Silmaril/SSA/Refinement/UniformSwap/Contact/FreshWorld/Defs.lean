module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Swap.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms

/-!
# A fresh-atom test of the world beside a source loop

Independent work on **Neel Krishnaswami**, *ssa-v2*, concurrent refinement
§4.15 (O-env) at `8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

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

/-- One named, fitting start. The fixed parameters include the root
and its token. The ambient table and observer *state* may mention
the forgotten input name. No second spelling is reserved yet. -/
structure Test (sem : Fml → Set (Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') (x : A) (p : Part 𝔸 W Fml) where
  env : Env 𝔸 W Fml Y
  action : MulAction (FinPerm 𝔸) env.Q
  fixed : Finset 𝔸
  names : Finset 𝔸
  table : Tbl 𝔸 W Fml
  root : 𝔸
  token : Option Fml
  state : env.Q
  atom : 𝔸
  base : sd ⊆ fixed
  sub : fixed ⊆ names
  input : supp x ⊆ names
  hidden : atom ∈ privateNames fixed τ x p
  named : letI := action
    env.Named fixed
  id : root ∈ fixed
  tok : supp token ⊆ fixed
  start : letI := action
    Start env names table root p token state
  fit : Fits sem (Cfg.one table root (Tree.dagger c x) p token) (env.part state)

variable {x : A}

/-- Infinitely many marked moves on one run. -/
def Test.marked (s : Test sem sd c τ x p) (M : Machine 𝔸 S W) : Prop :=
  Infs M sem s.env s.names (Cfg.one s.table s.root (Tree.dagger c x) p s.token) s.state

/-- Exchange one private atom throughout the table and observer
state. Hold the input fixed and reserve both spellings. -/
def Test.moved (s : Test sem sd c τ x p) (M : Machine 𝔸 S W) (j : 𝔸) : Prop :=
  letI := s.action
  let π := FinPerm.swap s.atom j
  Infs M sem s.env (insert j s.names) (Cfg.one (π • s.table) s.root (Tree.dagger c x) p s.token) (π • s.state)

/-- One successful source context rejects *every* fresh spelling.
Neither test runs the projected body. -/
def Obstruction (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (J : Set (A × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') : Prop :=
  ∃ x p, (x, p) ∈ J ∧ ∃ s : Test sem sd c τ x p, s.marked M ∧ ∀ j ∉ s.names, ¬ s.moved M j

end SSA.Pool.UniformSwap.Contact.FreshWorld
