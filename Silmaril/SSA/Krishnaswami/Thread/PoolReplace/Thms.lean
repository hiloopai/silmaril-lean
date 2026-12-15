module

public import Silmaril.SSA.Krishnaswami.Thread.PoolReplace.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolReplace

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolReplace.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- A pool that fits is one of its threads and the rest of it, side by side; so is the pool with
another tree for that thread, and it fits. -/
theorem replace_start {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p g : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) (hfit : Fits sem σ g) :
    ∃ g₁, BigJoin ((((σ.dropThr t).dropTok t).withTbl Tbl.nil).part g)
        (((σ.dropThr t).dropTok t).withTbl Tbl.nil).slots g₁ ∧
      Fits sem (Cfg.one σ.toTbl t c p (σ.tok.val t)) g₁ ∧
      ∀ c', Split (σ.setThr t c' p) (Cfg.one σ.toTbl t c' p (σ.tok.val t))
          (((σ.dropThr t).dropTok t).withTbl Tbl.nil) ∧
        Fits sem (σ.setThr t c' p) g :=
  proof_replace_start ht hfit

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-! ## The runs beside an environment with a pool -/

section Beside

variable {E : Env 𝔸 W Fml X} {F : E.Q → Prop}
  {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}

omit [Nominal 𝔸 X] in
theorem reach_beside_iff :
    (sys M sem (E.beside M sem F)).Reach v v' ↔ (W3 M sem E).joined.Reach v v' :=
  proof_reach_beside_iff

omit [Nominal 𝔸 X] in
theorem div_beside_iff :
    (sys M sem (E.beside M sem F)).Div v ↔ ((W3 M sem E).apart fun v => F v.2.2.2.2).Div v :=
  proof_div_beside_iff

omit [Nominal 𝔸 X] in
theorem inf_beside_iff :
    (sys M sem (E.beside M sem F)).Inf v ↔ ((W3 M sem E).apart fun v => F v.2.2.2.2).Inf v :=
  proof_inf_beside_iff

omit [Nominal 𝔸 X] in
/-- A step of either pool keeps the state of `E`. -/
theorem w3_keep (F : E.Q → Prop)
    (s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q))
    (hs : F s.2.2.2.2) (h : (W3 M sem E).a s s' ∨ (W3 M sem E).b s s') : F s'.2.2.2.2 :=
  proof_w3_keep F s s' hs h

omit [Nominal 𝔸 X] in
/-- A move of `E` beside the two pools is a move of `E`. -/
theorem w3_move {acc : Bool}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (h : (W3 M sem E).m s acc s') : ∃ B N l, E.move s.2.2.2.2 B N l acc s'.2.2.2.2 :=
  proof_w3_move h

end Beside

/-! ## One thread replaced, beside any environment -/

section Core

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D s : Finset 𝔸} {t : 𝔸}
  {T : Tbl 𝔸 W Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q} {u u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {o : Option Fml}

/-- A run of the pool with `c` to a state of `E` is one of the pool with `c'`. -/
theorem replace_reach (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (hN : E.Named D) (htD : t ∈ D)
    (hT : Supports (↑D : Set 𝔸) T) (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) x)
    (ho : ∀ Q, o = some Q → supp Q ⊆ D)
    (hSp : StopOk sem Sp o) (hJ : JRel sem E u (D, Cfg.one T t c p o, x))
    (hD : u.1 = D)
    (hG : Good M sem u.1 u.2.1 (E.part u.2.2)) (hJ₂ : JRel sem E u₂ (D, Cfg.one T t c' p o, x))
    (hfit : Fits sem (Cfg.one T t c p o) x.2.1) {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).Reach u u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ u₂'.2.2 = u'.2.2 :=
  proof_replace_reach hW hM hE hI hsem h hsD hN htD hT hp hx ho hSp hJ hD hG hJ₂ hfit hr

/-- A run of the pool with `c` that ends with no thread is one of the pool with `c'`. -/
theorem replace_ends (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (hN : E.Named D) (htD : t ∈ D)
    (hT : Supports (↑D : Set 𝔸) T) (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) x)
    (ho : ∀ Q, o = some Q → supp Q ⊆ D)
    (hSp : StopOk sem Sp o) (hJ : JRel sem E u (D, Cfg.one T t c p o, x))
    (hD : u.1 = D)
    (hG : Good M sem u.1 u.2.1 (E.part u.2.2)) (hJ₂ : JRel sem E u₂ (D, Cfg.one T t c' p o, x))
    (hfit : Fits sem (Cfg.one T t c p o) x.2.1) {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml X} {q' : E.Q}
    (hr : (sys M sem E).Reach u (D', σ', q')) (he : σ'.pool.dom = ∅) :
    ∃ D'', (sys M sem E).Reach u₂ (D'', σ', q') :=
  proof_replace_ends hW hM hE hI hsem h hsD hN htD hT hp hx ho hSp hJ hD hG hJ₂ hfit hr he

/-- An infinite run of the pool with `c` is one of the pool with `c'`. -/
theorem replace_infs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (hN : E.Named D) (htD : t ∈ D)
    (hT : Supports (↑D : Set 𝔸) T) (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) x)
    (ho : ∀ Q, o = some Q → supp Q ⊆ D)
    (hSp : StopOk sem Sp o) (hJ : JRel sem E u (D, Cfg.one T t c p o, x))
    (hD : u.1 = D)
    (hG : Good M sem u.1 u.2.1 (E.part u.2.2)) (hJ₂ : JRel sem E u₂ (D, Cfg.one T t c' p o, x))
    (hfit : Fits sem (Cfg.one T t c p o) x.2.1) (hi : (sys M sem E).Inf u) :
    (sys M sem E).Inf u₂ :=
  proof_replace_infs hW hM hE hI hsem h hsD hN htD hT hp hx ho hSp hJ hD hG hJ₂ hfit hi

/-- A divergence of the pool with `c`, after a run to a state of `E` in `F`, is one of the pool with `c'`:
when no move of `E` is marked, `E` has no move from a state in `F`, and the permutations that fix the
names known keep `F`. -/
theorem replace_div (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (hN : E.Named D) (htD : t ∈ D)
    (hT : Supports (↑D : Set 𝔸) T) (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) x)
    (ho : ∀ Q, o = some Q → supp Q ⊆ D)
    (hSp : StopOk sem Sp o) (hJ : JRel sem E u (D, Cfg.one T t c p o, x))
    (hD : u.1 = D)
    (hG : Good M sem u.1 u.2.1 (E.part u.2.2)) (hJ₂ : JRel sem E u₂ (D, Cfg.one T t c' p o, x))
    (hfit : Fits sem (Cfg.one T t c p o) x.2.1) (F : E.Q → Prop)
    (hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u') (hFu : F u'.2.2)
    (hd : (sys M sem E).Div u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ F u₂'.2.2 ∧ (sys M sem E).Div u₂' :=
  proof_replace_div hW hM hE hI hsem h hsD hN htD hT hp hx ho hSp hJ hD hG hJ₂ hfit F hFπ hmk hstuck hr hFu hd

end Core

section Halt

variable {E : Env 𝔸 W Fml X}

/-- **`E.halt H` has names**, if `E` has, and the permutations that fix them keep `H`. -/
theorem Env.Named.halt [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {H : E.Q → Prop}
    (hN : E.Named G) (hH : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, H q → H (π • q)) :
    (E.halt H).Named G :=
  Env.Named.proof_halt hN hH

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A run beside `E` to a state in `H` is a run beside `E.halt H` to that state, halted. -/
theorem halt_reach {H : E.Q → Prop} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).Reach u u') (hq : H u'.2.2) :
    ∃ b, (b = true → H u.2.2) ∧
      (sys M sem (E.halt H)).Reach (u.1, u.2.1, (u.2.2, b)) (u'.1, u'.2.1, (u'.2.2, true)) :=
  proof_halt_reach h hq

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A divergence beside `E` is one beside `E.halt H`. -/
theorem halt_div {H : E.Q → Prop} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (b : Bool)
    (h : (sys M sem E).Div u) : (sys M sem (E.halt H)).Div (u.1, u.2.1, (u.2.2, b)) :=
  proof_halt_div b h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The runs beside `E.halt H` are runs beside `E`. -/
theorem halt_sim (H : E.Q → Prop) :
    Sys.Sim (sys M sem (E.halt H)) (sys M sem E) (fun v u => u = (v.1, v.2.1, v.2.2.1)) :=
  proof_halt_sim H

end Halt

/-! ## (P3) -/

section Replace

variable {E : Env 𝔸 W Fml X} {D s : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- A good pool with another tree for the thread `t`, safe with the same part knowing some of the names
known, is good: if the thread may stop as the tree does, by the table. -/
theorem Good.setThr {g : Part 𝔸 W Fml} (hG : Good M sem D σ g) (ht : σ.pool.val t = some (c, p))
    (hc' : M.SafeD sem (fun _ => Set.univ) Sp s c' p) (hsD : s ⊆ D)
    (hSp : StopOk sem Sp (σ.tok.val t)) : Good M sem D (σ.setThr t c' p) g :=
  Good.proof_setThr hG ht hc' hsD hSp

variable [MulAction (FinPerm 𝔸) E.Q]

/-- A pool whose names are known, with another tree for a thread, which the names known support. -/
theorem Known.setThr {q : E.Q} (hK : Known E D σ q) (ht : σ.pool.val t = some (c, p))
    (hc' : Supports (↑D : Set 𝔸) c') : Known E D (σ.setThr t c' p) q :=
  Known.proof_setThr hK ht hc'

/-- **(P3), one thread replaced.**  If `c ≤ c'` at `p`, for a thread that may stop with a part of `Sp`, and
the pool `σ` with the thread `t` at `c` with the part `p` is good beside `E`, an environment with names, and
the names of the state are known, and `t` may stop with a part of `Sp` by the table of `σ`, then what `σ`
shows beside `E`, the pool with `c'` for `t` shows. -/
theorem LeS.replace (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : LeS M sem Sp s c c' p) (hsD : s ⊆ D) (ht : σ.pool.val t = some (c, p)) {q : E.Q}
    (hK : Known E D σ q) (hG : Good M sem D σ (E.part q)) (hSp : StopOk sem Sp (σ.tok.val t)) :
    (∀ σ' q', Ends M sem E D σ q σ' q' → Ends M sem E D (σ.setThr t c' p) q σ' q') ∧
    (∀ q', Covers M sem E D σ q q' → Covers M sem E D (σ.setThr t c' p) q q') ∧
    (∀ q', DivAt M sem E D σ q q' → DivAt M sem E D (σ.setThr t c' p) q q') ∧
    (Infs M sem E D σ q → Infs M sem E D (σ.setThr t c' p) q) :=
  LeS.proof_replace hW hM hE hI hsem h hsD ht hK hG hSp

/-- **(P3), for a thread that does not stop.** -/
theorem Le.replace (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : Le M sem s c c' p) (hsD : s ⊆ D) (ht : σ.pool.val t = some (c, p)) {q : E.Q}
    (hK : Known E D σ q) (hG : Good M sem D σ (E.part q)) :
    (∀ σ' q', Ends M sem E D σ q σ' q' → Ends M sem E D (σ.setThr t c' p) q σ' q') ∧
    (∀ q', Covers M sem E D σ q q' → Covers M sem E D (σ.setThr t c' p) q q') ∧
    (∀ q', DivAt M sem E D σ q q' → DivAt M sem E D (σ.setThr t c' p) q q') ∧
    (Infs M sem E D σ q → Infs M sem E D (σ.setThr t c' p) q) :=
  LeS.replace hW hM hE hI hsem h hsD ht hK hG (stopOk_empty _)

/-- **(P3), for `≃`.**  If `c ≃ c'` at `p`, the pool with `c` and the pool with `c'` show the same beside `E`. -/
theorem EquivS.replace (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : EquivS M sem Sp s c c' p) (hsD : s ⊆ D)
    (ht : σ.pool.val t = some (c, p)) {q : E.Q} (hK : Known E D σ q)
    (hG : Good M sem D σ (E.part q)) (hSp : StopOk sem Sp (σ.tok.val t)) :
    (∀ σ' q', Ends M sem E D σ q σ' q' ↔ Ends M sem E D (σ.setThr t c' p) q σ' q') ∧
    (∀ q', Covers M sem E D σ q q' ↔ Covers M sem E D (σ.setThr t c' p) q q') ∧
    (∀ q', DivAt M sem E D σ q q' ↔ DivAt M sem E D (σ.setThr t c' p) q q') ∧
    (Infs M sem E D σ q ↔ Infs M sem E D (σ.setThr t c' p) q) :=
  EquivS.proof_replace hW hM hE hI hsem h hsD ht hK hG hSp

/-- **(P3), for `≃` and a thread that does not stop.** -/
theorem Equiv.replace (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : Equiv M sem s c c' p) (hsD : s ⊆ D)
    (ht : σ.pool.val t = some (c, p)) {q : E.Q} (hK : Known E D σ q)
    (hG : Good M sem D σ (E.part q)) :
    (∀ σ' q', Ends M sem E D σ q σ' q' ↔ Ends M sem E D (σ.setThr t c' p) q σ' q') ∧
    (∀ q', Covers M sem E D σ q q' ↔ Covers M sem E D (σ.setThr t c' p) q q') ∧
    (∀ q', DivAt M sem E D σ q q' ↔ DivAt M sem E D (σ.setThr t c' p) q q') ∧
    (Infs M sem E D σ q ↔ Infs M sem E D (σ.setThr t c' p) q) :=
  EquivS.replace hW hM hE hI hsem h hsD ht hK hG (stopOk_empty _)

end Replace

end Pool

end SSA
