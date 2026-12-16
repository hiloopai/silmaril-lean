module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolReplace.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolBeside.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRuns.Thread.PoolReplace

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolReplace.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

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

/-! ## One thread replaced, beside any environment

The pool has the invariant `Sound` (`PoolInv.lean`): none of its runs beside `E` comes to a fault.
A good pool has it. -/

section Core

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D s : Finset 𝔸} {t : 𝔸}
  {T : Tbl 𝔸 W Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q} {u u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {o : Option Fml}

/-- A run of the pool with `c` to a state of `E` is one of the pool with `c'`. -/
theorem replace_reach_sound (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (hN : E.Named D) (htD : t ∈ D)
    (hT : Supports (↑D : Set 𝔸) T) (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) x)
    (ho : ∀ Q, o = some Q → supp Q ⊆ D)
    (hSp : StopOk sem Sp o) (hJ : JRel sem E u (D, Cfg.one T t c p o, x))
    (hD : u.1 = D)
    (hG : Sound M sem E u) (hJ₂ : JRel sem E u₂ (D, Cfg.one T t c' p o, x))
    (hfit : Fits sem (Cfg.one T t c p o) x.2.1) {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).Reach u u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ u₂'.2.2 = u'.2.2 :=
  proof_replace_reach_sound hW hM hE hI hsem h hsD hN htD hT hp hx ho hSp hJ hD hG hJ₂ hfit hr

/-- A run of the pool with `c` that ends with no thread is one of the pool with `c'`. -/
theorem replace_ends_sound (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (hN : E.Named D) (htD : t ∈ D)
    (hT : Supports (↑D : Set 𝔸) T) (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) x)
    (ho : ∀ Q, o = some Q → supp Q ⊆ D)
    (hSp : StopOk sem Sp o) (hJ : JRel sem E u (D, Cfg.one T t c p o, x))
    (hD : u.1 = D)
    (hG : Sound M sem E u) (hJ₂ : JRel sem E u₂ (D, Cfg.one T t c' p o, x))
    (hfit : Fits sem (Cfg.one T t c p o) x.2.1) {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml X} {q' : E.Q}
    (hr : (sys M sem E).Reach u (D', σ', q')) (he : σ'.pool.dom = ∅) :
    ∃ D'', (sys M sem E).Reach u₂ (D'', σ', q') :=
  proof_replace_ends_sound hW hM hE hI hsem h hsD hN htD hT hp hx ho hSp hJ hD hG hJ₂ hfit hr he

/-- An infinite run of the pool with `c` is one of the pool with `c'`. -/
theorem replace_infs_sound (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (hN : E.Named D) (htD : t ∈ D)
    (hT : Supports (↑D : Set 𝔸) T) (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) x)
    (ho : ∀ Q, o = some Q → supp Q ⊆ D)
    (hSp : StopOk sem Sp o) (hJ : JRel sem E u (D, Cfg.one T t c p o, x))
    (hD : u.1 = D)
    (hG : Sound M sem E u) (hJ₂ : JRel sem E u₂ (D, Cfg.one T t c' p o, x))
    (hfit : Fits sem (Cfg.one T t c p o) x.2.1) (hi : (sys M sem E).Inf u) :
    (sys M sem E).Inf u₂ :=
  proof_replace_infs_sound hW hM hE hI hsem h hsD hN htD hT hp hx ho hSp hJ hD hG hJ₂ hfit hi

/-- A divergence of the pool with `c`, after a run to a state of `E` in `F`, is one of the pool with `c'`:
when no move of `E` is marked, `E` has no move from a state in `F`, and the permutations that fix the
names known keep `F`. -/
theorem replace_div_sound (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (hN : E.Named D) (htD : t ∈ D)
    (hT : Supports (↑D : Set 𝔸) T) (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) x)
    (ho : ∀ Q, o = some Q → supp Q ⊆ D)
    (hSp : StopOk sem Sp o) (hJ : JRel sem E u (D, Cfg.one T t c p o, x))
    (hD : u.1 = D)
    (hG : Sound M sem E u) (hJ₂ : JRel sem E u₂ (D, Cfg.one T t c' p o, x))
    (hfit : Fits sem (Cfg.one T t c p o) x.2.1) (F : E.Q → Prop)
    (hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u') (hFu : F u'.2.2)
    (hd : (sys M sem E).Div u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ F u₂'.2.2 ∧ (sys M sem E).Div u₂' :=
  proof_replace_div_sound hW hM hE hI hsem h hsD hN htD hT hp hx ho hSp hJ hD hG hJ₂ hfit F hFπ hmk hstuck hr hFu hd

end Core

section Halt

variable {E : Env 𝔸 W Fml X}

/-- The invariant beside `E` is the invariant beside `E.halt H`, which has fewer runs. -/
theorem Sound.halt {H : E.Q → Prop} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (h : Sound M sem E (D, σ, q)) (b : Bool) : Sound M sem (E.halt H) (D, σ, (q, b)) :=
  Sound.proof_halt h b

end Halt

/-! ## (P3) -/

section Replace

variable {E : Env 𝔸 W Fml X} {D s : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

variable [MulAction (FinPerm 𝔸) E.Q]

/-- **(P3), one thread replaced, with the invariant.**  If what `c` shows at `p`, `c'` shows, for a thread
that may stop with a part of `Sp`, and no run beside `E` of the pool `σ` with the thread `t` at `c` with
the part `p` comes to a fault, where `E` is an environment with names and the names of the state
are known, and they support `c'`, and `t` may stop with a part of `Sp` by the table of `σ`, then what
`σ` shows beside `E`, the pool with `c'` for `t` shows.  Nothing is asked of the pool with `c'`. -/
theorem ShowsLeS.replace (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hc' : Supports (↑s : Set 𝔸) c') (hsD : s ⊆ D)
    (ht : σ.pool.val t = some (c, p)) {q : E.Q}
    (hK : Known E D σ q) (hG : Sound M sem E (D, σ, q)) (hSp : StopOk sem Sp (σ.tok.val t)) :
    (∀ σ' q', Ends M sem E D σ q σ' q' → Ends M sem E D (σ.setThr t c' p) q σ' q') ∧
    (∀ q', Covers M sem E D σ q q' → Covers M sem E D (σ.setThr t c' p) q q') ∧
    (∀ q', DivAt M sem E D σ q q' → DivAt M sem E D (σ.setThr t c' p) q q') ∧
    (Infs M sem E D σ q → Infs M sem E D (σ.setThr t c' p) q) :=
  ShowsLeS.proof_replace hW hM hE hI hsem h hc' hsD ht hK hG hSp

/-- **(P3), one thread replaced.**  If `c ≤ c'` at `p`, for a thread that may stop with a part of `Sp`, and
the pool `σ` with the thread `t` at `c` with the part `p` is good beside `E`, an environment with names, and
the names of the state are known, and `t` may stop with a part of `Sp` by the table of `σ`, then what `σ`
shows beside `E`, the pool with `c'` for `t` shows. -/
theorem LeSRev.replace_via_sound (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : LeSRev M sem Sp s c c' p) (hsD : s ⊆ D) (ht : σ.pool.val t = some (c, p)) {q : E.Q}
    (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q)) (hSp : StopOk sem Sp (σ.tok.val t)) :
    (∀ σ' q', Ends M sem E D σ q σ' q' → Ends M sem E D (σ.setThr t c' p) q σ' q') ∧
    (∀ q', Covers M sem E D σ q q' → Covers M sem E D (σ.setThr t c' p) q q') ∧
    (∀ q', DivAt M sem E D σ q q' → DivAt M sem E D (σ.setThr t c' p) q q') ∧
    (Infs M sem E D σ q → Infs M sem E D (σ.setThr t c' p) q) :=
  h.shows.replace hW hM hE hI hsem h.safe'.supports hsD ht hK (GoodRev.sound (u := (D, σ, q)) hG) hSp

end Replace

end Pool

end SSA
