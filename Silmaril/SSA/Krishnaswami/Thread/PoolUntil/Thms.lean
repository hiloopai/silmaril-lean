module

public import Silmaril.SSA.Krishnaswami.Thread.PoolUntil.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolUntil

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUntil.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Sys

variable {St St' : Type*}

namespace Until

variable {U : Sys St} {V : Sys St'} {R Sw : St → St' → Prop}

/-- A finite run of `U` is a run of `V`, or `V` comes to a state in `Sw` with a state of the run. -/
theorem reach (h : Until U V R Sw) {u u' : St} {v : St'} (hR : R u v) (hr : U.Reach u u') :
    (∃ v', V.Reach v v' ∧ R u' v') ∨ ∃ u₁ v₁, V.Reach v v₁ ∧ Sw u₁ v₁ ∧ U.Reach u₁ u' :=
  proof_reach h hR hr

/-- A divergence of `U` is a divergence of `V`, or `V` comes by steps to a state in `Sw` with a state
that diverges. -/
theorem div (h : Until U V R Sw) {u : St} {v : St'} (hR : R u v) (hd : U.Div u) :
    V.Div v ∨ ∃ u₁ v₁, V.SReach v v₁ ∧ Sw u₁ v₁ ∧ U.Div u₁ :=
  proof_div h hR hd

/-- An infinite run of `U` is one of `V`, or `V` comes to a state in `Sw` with a state that has an
infinite run. -/
theorem inf (h : Until U V R Sw) {u : St} {v : St'} (hR : R u v) (hi : U.Inf u) :
    V.Inf v ∨ ∃ u₁ v₁, V.Reach v v₁ ∧ Sw u₁ v₁ ∧ U.Inf u₁ :=
  proof_inf h hR hi

end Until

/-- A relation that the steps and the moves keep is kept until any states. -/
theorem Sim.until {U : Sys St} {V : Sys St'} {R : St → St' → Prop} (h : Sim U V R)
    (Sw : St → St' → Prop) : Until U V R Sw :=
  Sim.proof_until h Sw

end Sys

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml X}

namespace PoolLe

variable {D : Finset 𝔸} {σ σ' σ'' : Cfg 𝔸 S W Fml X} {q : E.Q}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem refl (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (q : E.Q) : PoolLe M sem E D σ σ q :=
  ⟨fun _ _ h => h, fun _ h => h, fun _ h => h, fun h => h⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem trans (h : PoolLe M sem E D σ σ' q) (h' : PoolLe M sem E D σ' σ'' q) :
    PoolLe M sem E D σ σ'' q :=
  ⟨fun σf q' hs => h'.ends σf q' (h.ends σf q' hs), fun q' hs => h'.covers q' (h.covers q' hs),
    fun q' hs => h'.divAt q' (h.divAt q' hs), fun hs => h'.infs (h.infs hs)⟩

end PoolLe

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- `ShowsLeS` is the order between the pools of one thread, beside every environment with names
that the pool fits, from a state whose names are known, for every table, and every run token, or
none, by which the thread may stop with a part of `Sp`. -/
theorem showsLeS_iff {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} :
    ShowsLeS M sem Sp s c c' p ↔
      ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (t : 𝔸)
        (T : Tbl 𝔸 W Fml) (o : Option Fml), s ⊆ D → Start E D T t p o q → StopOk sem Sp o →
        Fits sem (Cfg.one T t c p o) (E.part q) →
          PoolLe M sem E D (Cfg.one T t c p o) (Cfg.one T t c' p o) q :=
  proof_showsLeS_iff

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- `ShowsLe` is the order between the pools of one thread, beside every environment with names
that the pool fits, from a state whose names are known. -/
theorem showsLe_iff {s : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} :
    ShowsLe M sem s c c' p ↔ ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸)
      (q : E.Q) (t : 𝔸) (T : Tbl 𝔸 W Fml) (o : Option Fml), s ⊆ D → Start E D T t p o q →
      Fits sem (Cfg.one T t c p o) (E.part q) →
        PoolLe M sem E D (Cfg.one T t c p o) (Cfg.one T t c' p o) q :=
  showsLeS_iff.trans ⟨fun h E _ D q t T o hD hK hF => h E D q t T o hD hK (stopOk_empty o) hF,
    fun h E _ D q t T o hD hK _ hF => h E D q t T o hD hK hF⟩

/-- **(P3), as an order between pools.**  If `c ≤ c'` at `p`, for a thread that may stop with a part of
`Sp`, a good pool with the thread `t` at `c`, beside an environment with names and with the names of
the state known, is below the pool with `t` at `c'`: if `t` may stop with a part of `Sp` by its run token
in the pool. -/
theorem LeS.poolLe [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : LeS M sem Sp s c c' p)
    (hsD : s ⊆ D) {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} (ht : σ.pool.val t = some (c, p)) {q : E.Q}
    (hK : Known E D σ q) (hG : Good M sem D σ (E.part q)) (hSp : StopOk sem Sp (σ.tok.val t)) :
    PoolLe M sem E D σ (σ.setThr t c' p) q := by
  obtain ⟨h1, h2, h3, h4⟩ := h.replace hW hM hE hI hsem hsD ht hK hG hSp
  exact ⟨h1, h2, h3, h4⟩

/-- **(P3), as an order between pools, for a thread that does not stop.** -/
theorem Le.poolLe [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {s D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : Le M sem s c c' p) (hsD : s ⊆ D) {σ : Cfg 𝔸 S W Fml X} {t : 𝔸}
    (ht : σ.pool.val t = some (c, p)) {q : E.Q} (hK : Known E D σ q)
    (hG : Good M sem D σ (E.part q)) : PoolLe M sem E D σ (σ.setThr t c' p) q :=
  LeS.poolLe hW hM hE hI hsem h hsD ht hK hG (stopOk_empty _)

/-! ## Two pools in a relation that is kept until they are in the order -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step of the pool does not change the state of the environment. -/
theorem sreach_env {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E).SReach u u') :
    u'.2.2 = u.2.2 :=
  proof_sreach_env h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **Two pools in a relation that is kept until they are in the order.**  Let `R` be kept by the
steps and the moves until states in `Sw`.  Let states in `R` have the same state of the
environment, and the same pool when it has no thread.  Let states in `Sw` know the same names and
be in the order.  Then two pools in `R` are in the order. -/
theorem PoolLe.of_until
    {R Sw : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (h : (sys M sem E).Until (sys M sem E) R Sw)
    (hq : ∀ u v, R u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    (hSw : ∀ u v, Sw u v → v.1 = u.1 ∧ v.2.2 = u.2.2 ∧ PoolLe M sem E u.1 u.2.1 v.2.1 u.2.2)
    {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} (hR : R (D, σ, q) (D', σ', q)) :
    (∀ σf q', Ends M sem E D σ q σf q' → Ends M sem E D' σ' q σf q') ∧
      (∀ q', Covers M sem E D σ q q' → Covers M sem E D' σ' q q') ∧
      (∀ q', DivAt M sem E D σ q q' → DivAt M sem E D' σ' q q') ∧
      (Infs M sem E D σ q → Infs M sem E D' σ' q) :=
  PoolLe.proof_of_until h hq hSw hR

end Pool

end SSA
