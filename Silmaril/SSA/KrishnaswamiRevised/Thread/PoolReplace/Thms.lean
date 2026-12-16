module

public import Silmaril.SSA.Krishnaswami.Thread.PoolReplace.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBeside.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolEnv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolReplace

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolReplace.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-! ## One thread replaced, beside any environment -/

section Core

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D s : Finset 𝔸} {t : 𝔸}
  {T : Tbl 𝔸 W Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q} {u u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {o : Option Fml}

/-- A run of the pool with `c` to a state of `E` is one of the pool with `c'`. -/
theorem replace_reachRev (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (hN : E.Named D) (htD : t ∈ D)
    (hT : Supports (↑D : Set 𝔸) T) (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) x)
    (ho : ∀ Q, o = some Q → supp Q ⊆ D)
    (hSp : StopOk sem Sp o) (hJ : JRel sem E u (D, Cfg.one T t c p o, x))
    (hD : u.1 = D)
    (hG : GoodRev M sem u.1 u.2.1 (E.part u.2.2)) (hJ₂ : JRel sem E u₂ (D, Cfg.one T t c' p o, x))
    (hfit : Fits sem (Cfg.one T t c p o) x.2.1) {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).Reach u u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ u₂'.2.2 = u'.2.2 :=
  proof_replace_reachRev hW hM hE hI hsem h hsD hN htD hT hp hx ho hSp hJ hD hG hJ₂ hfit hr

/-- A run of the pool with `c` that ends with no thread is one of the pool with `c'`. -/
theorem replace_endsRev (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (hN : E.Named D) (htD : t ∈ D)
    (hT : Supports (↑D : Set 𝔸) T) (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) x)
    (ho : ∀ Q, o = some Q → supp Q ⊆ D)
    (hSp : StopOk sem Sp o) (hJ : JRel sem E u (D, Cfg.one T t c p o, x))
    (hD : u.1 = D)
    (hG : GoodRev M sem u.1 u.2.1 (E.part u.2.2)) (hJ₂ : JRel sem E u₂ (D, Cfg.one T t c' p o, x))
    (hfit : Fits sem (Cfg.one T t c p o) x.2.1) {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml X} {q' : E.Q}
    (hr : (sys M sem E).Reach u (D', σ', q')) (he : σ'.pool.dom = ∅) :
    ∃ D'', (sys M sem E).Reach u₂ (D'', σ', q') :=
  proof_replace_endsRev hW hM hE hI hsem h hsD hN htD hT hp hx ho hSp hJ hD hG hJ₂ hfit hr he

/-- An infinite run of the pool with `c` is one of the pool with `c'`. -/
theorem replace_infsRev (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (hN : E.Named D) (htD : t ∈ D)
    (hT : Supports (↑D : Set 𝔸) T) (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) x)
    (ho : ∀ Q, o = some Q → supp Q ⊆ D)
    (hSp : StopOk sem Sp o) (hJ : JRel sem E u (D, Cfg.one T t c p o, x))
    (hD : u.1 = D)
    (hG : GoodRev M sem u.1 u.2.1 (E.part u.2.2)) (hJ₂ : JRel sem E u₂ (D, Cfg.one T t c' p o, x))
    (hfit : Fits sem (Cfg.one T t c p o) x.2.1) (hi : (sys M sem E).Inf u) :
    (sys M sem E).Inf u₂ :=
  proof_replace_infsRev hW hM hE hI hsem h hsD hN htD hT hp hx ho hSp hJ hD hG hJ₂ hfit hi

/-- A divergence of the pool with `c`, after a run to a state of `E` in `F`, is one of the pool with `c'`:
when no move of `E` is marked, `E` has no move from a state in `F`, and the permutations that fix the
names known keep `F`. -/
theorem replace_divRev (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (hN : E.Named D) (htD : t ∈ D)
    (hT : Supports (↑D : Set 𝔸) T) (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) x)
    (ho : ∀ Q, o = some Q → supp Q ⊆ D)
    (hSp : StopOk sem Sp o) (hJ : JRel sem E u (D, Cfg.one T t c p o, x))
    (hD : u.1 = D)
    (hG : GoodRev M sem u.1 u.2.1 (E.part u.2.2)) (hJ₂ : JRel sem E u₂ (D, Cfg.one T t c' p o, x))
    (hfit : Fits sem (Cfg.one T t c p o) x.2.1) (F : E.Q → Prop)
    (hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u') (hFu : F u'.2.2)
    (hd : (sys M sem E).Div u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ F u₂'.2.2 ∧ (sys M sem E).Div u₂' :=
  proof_replace_divRev hW hM hE hI hsem h hsD hN htD hT hp hx ho hSp hJ hD hG hJ₂ hfit F hFπ hmk hstuck hr hFu hd

end Core

/-! ## (P3) -/

section Replace

variable {E : Env 𝔸 W Fml X} {D s : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- A good pool with another tree for the thread `t`, safe with the same part knowing some of the names
known, is good: if the thread may stop as the tree does, by the table. -/
theorem GoodRev.setThr {g : Part 𝔸 W Fml} (hG : GoodRev M sem D σ g) (ht : σ.pool.val t = some (c, p))
    (hc' : M.SafeDRev sem (fun _ => Set.univ) Sp s c' p) (hsD : s ⊆ D)
    (hSp : StopOk sem Sp (σ.tok.val t)) : GoodRev M sem D (σ.setThr t c' p) g :=
  GoodRev.proof_setThr hG ht hc' hsD hSp

variable [MulAction (FinPerm 𝔸) E.Q]

/-- **(P3), one thread replaced.**  If `c ≤ c'` at `p`, for a thread that may stop with a part of `Sp`, and
the pool `σ` with the thread `t` at `c` with the part `p` is good beside `E`, an environment with names, and
the names of the state are known, and `t` may stop with a part of `Sp` by the table of `σ`, then what `σ`
shows beside `E`, the pool with `c'` for `t` shows. -/
theorem LeSRev.replace (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : LeSRev M sem Sp s c c' p) (hsD : s ⊆ D) (ht : σ.pool.val t = some (c, p)) {q : E.Q}
    (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q)) (hSp : StopOk sem Sp (σ.tok.val t)) :
    (∀ σ' q', Ends M sem E D σ q σ' q' → Ends M sem E D (σ.setThr t c' p) q σ' q') ∧
    (∀ q', Covers M sem E D σ q q' → Covers M sem E D (σ.setThr t c' p) q q') ∧
    (∀ q', DivAt M sem E D σ q q' → DivAt M sem E D (σ.setThr t c' p) q q') ∧
    (Infs M sem E D σ q → Infs M sem E D (σ.setThr t c' p) q) :=
  LeSRev.proof_replace hW hM hE hI hsem h hsD ht hK hG hSp

/-- **(P3), for a thread that does not stop.** -/
theorem LeRev.replace (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : LeRev M sem s c c' p) (hsD : s ⊆ D) (ht : σ.pool.val t = some (c, p)) {q : E.Q}
    (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q)) :
    (∀ σ' q', Ends M sem E D σ q σ' q' → Ends M sem E D (σ.setThr t c' p) q σ' q') ∧
    (∀ q', Covers M sem E D σ q q' → Covers M sem E D (σ.setThr t c' p) q q') ∧
    (∀ q', DivAt M sem E D σ q q' → DivAt M sem E D (σ.setThr t c' p) q q') ∧
    (Infs M sem E D σ q → Infs M sem E D (σ.setThr t c' p) q) :=
  LeSRev.replace hW hM hE hI hsem h hsD ht hK hG (stopOk_empty _)

/-- **(P3), for `≃`.**  If `c ≃ c'` at `p`, the pool with `c` and the pool with `c'` show the same beside `E`. -/
theorem EquivSRev.replace (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : EquivSRev M sem Sp s c c' p) (hsD : s ⊆ D)
    (ht : σ.pool.val t = some (c, p)) {q : E.Q} (hK : Known E D σ q)
    (hG : GoodRev M sem D σ (E.part q)) (hSp : StopOk sem Sp (σ.tok.val t)) :
    (∀ σ' q', Ends M sem E D σ q σ' q' ↔ Ends M sem E D (σ.setThr t c' p) q σ' q') ∧
    (∀ q', Covers M sem E D σ q q' ↔ Covers M sem E D (σ.setThr t c' p) q q') ∧
    (∀ q', DivAt M sem E D σ q q' ↔ DivAt M sem E D (σ.setThr t c' p) q q') ∧
    (Infs M sem E D σ q ↔ Infs M sem E D (σ.setThr t c' p) q) :=
  EquivSRev.proof_replace hW hM hE hI hsem h hsD ht hK hG hSp

/-- **(P3), for `≃` and a thread that does not stop.** -/
theorem EquivRev.replace (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : EquivRev M sem s c c' p) (hsD : s ⊆ D)
    (ht : σ.pool.val t = some (c, p)) {q : E.Q} (hK : Known E D σ q)
    (hG : GoodRev M sem D σ (E.part q)) :
    (∀ σ' q', Ends M sem E D σ q σ' q' ↔ Ends M sem E D (σ.setThr t c' p) q σ' q') ∧
    (∀ q', Covers M sem E D σ q q' ↔ Covers M sem E D (σ.setThr t c' p) q q') ∧
    (∀ q', DivAt M sem E D σ q q' ↔ DivAt M sem E D (σ.setThr t c' p) q q') ∧
    (Infs M sem E D σ q ↔ Infs M sem E D (σ.setThr t c' p) q) :=
  EquivSRev.replace hW hM hE hI hsem h hsD ht hK hG (stopOk_empty _)

end Replace

end Pool

end SSA
