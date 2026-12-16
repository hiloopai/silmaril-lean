module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolShows.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolShows

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolShows.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Sys

variable {St St' : Type*}

namespace Lead

variable {U : Sys St} {V : Sys St'} {R Sw : St → St' → Prop}

/-- A finite run of `U` is a run of `V`, or `V` comes to a state in `Sw` with a state of the run. -/
theorem reach (h : Lead U V R Sw) {u u' : St} {v : St'} (hR : R u v) (hr : U.Reach u u') :
    (∃ v', V.Reach v v' ∧ R u' v') ∨
      ∃ u₁ v₁, U.Reach u u₁ ∧ V.Reach v v₁ ∧ Sw u₁ v₁ ∧ U.Reach u₁ u' :=
  proof_reach h hR hr

/-- An infinite run of `U` is one of `V`, or `V` comes to a state in `Sw` with a state that has an
infinite run. -/
theorem inf (h : Lead U V R Sw) {u : St} {v : St'} (hR : R u v) (hi : U.Inf u) :
    V.Inf v ∨ ∃ u₁ v₁, U.Reach u u₁ ∧ V.Reach v v₁ ∧ Sw u₁ v₁ ∧ U.Inf u₁ :=
  proof_inf h hR hi

end Lead

end Sys

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A run knows more names. -/
theorem names_of_reach {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).Reach u u') : u.1 ⊆ u'.1 :=
  proof_names_of_reach h

variable [MulAction (FinPerm 𝔸) E.Q]

omit [Infinite 𝔸] in
theorem Shown.upTo {Φ : Cfg 𝔸 S W Fml X × E.Q → Prop} {d : Bool} (h : Shown Φ d)
    (D : Finset 𝔸) : Shown (UpTo D Φ) d :=
  Shown.proof_upTo h D

omit [Infinite 𝔸] in
/-- Up to a renaming that fixes fewer names. -/
theorem UpTo.mono {Φ : Cfg 𝔸 S W Fml X × E.Q → Prop} {D D' : Finset 𝔸} (hD : D ⊆ D')
    {x : Cfg 𝔸 S W Fml X × E.Q} (h : UpTo D' Φ x) : UpTo D Φ x :=
  UpTo.proof_mono hD h

omit [Infinite 𝔸] in
/-- Up to a renaming that fixes more names, and then one that fixes fewer. -/
theorem UpTo.upTo {Φ : Cfg 𝔸 S W Fml X × E.Q → Prop} {D D' : Finset 𝔸} (hD : D ⊆ D')
    {x : Cfg 𝔸 S W Fml X × E.Q} (h : UpTo D' (UpTo D Φ) x) : UpTo D Φ x :=
  UpTo.proof_upTo hD h

namespace ShLe

variable {u v w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {D D' : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q}

/-- Two pools in the order, from the same names known. -/
theorem of_poolLe (h : PoolLe M sem E D σ σ' q) : ShLe M sem E (D, σ, q) (D, σ', q) :=
  proof_of_poolLe h

/-- **Two states in the order that know the same names are two pools in the order**, if the
names of the second are known. -/
theorem poolLe (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShLe M sem E (D, σ, q) (D, σ', q)) (hK : Known E D σ' q) : PoolLe M sem E D σ σ' q :=
  proof_poolLe hE hsem h hK

/-- The order is transitive, where the names known grow. -/
theorem trans (h₁ : ShLe M sem E u v) (h₂ : ShLe M sem E v w) (hD : u.1 ⊆ v.1) :
    ShLe M sem E u w where
  fin Φ d hΦ hf :=
    (h₂.fin (UpTo u.1 Φ) d (hΦ.upTo u.1) (h₁.fin Φ d hΦ hf)).mono fun _ hx => UpTo.upTo hD hx
  inf hi := h₂.inf (h₁.inf hi)

/-- A state that comes to a state above is above. -/
theorem of_reach {v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach v v')
    (h : ShLe M sem E u v') : ShLe M sem E u v where
  fin Φ d hΦ hf := Sys.Fin.of_reach hr (h.fin Φ d hΦ hf)
  inf hi := Sys.Inf.of_reach hr (h.inf hi)

/-- The state above may know fewer names. -/
theorem fewer (h : ShLe M sem E u (D, σ, q)) (hD : D' ⊆ D) : ShLe M sem E u (D', σ, q) :=
  proof_fewer h hD

/-- **A state whose names are known is below itself knowing more.** -/
theorem more (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (hD : D ⊆ D') : ShLe M sem E (D, σ, q) (D', σ, q) :=
  proof_more hW hE hsem hK hD

/-- **A pool whose thread runs first is below a state that the pools after those steps are
below.** -/
theorem of_runsFirst {Y : Type u} {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y}
    {k : Y → Tree (thrSigF 𝔸 Fml S).R X} (h : RunsFirst M sem E s D σ q c k)
    (hle : ∀ D₁ y p', TRun M sem E s k c (D, σ, q) y (D₁, σ.setThr s (k y) p', q) →
      ShLe M sem E (D₁, σ.setThr s (k y) p', q) v) : ShLe M sem E (D, σ, q) v :=
  proof_of_runsFirst h hle

/-- **Two states in a relation that the moves keep, where a step takes them to states in the
order.**  States in `R` have the same state of the environment, and the same pool when it has no
thread. -/
theorem of_lead
    {R Sw : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (h : (sys M sem E).Lead (sys M sem E) R Sw)
    (hq : ∀ u v, R u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    (hSw : ∀ u v, Sw u v → ShLe M sem E u v) (hR : R u v) : ShLe M sem E u v :=
  proof_of_lead h hq hSw hR

end ShLe

end Pool

end SSA
