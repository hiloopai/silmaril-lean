module

public import Silmaril.SSA.KrishnaswamiPoolScript.Thread.PoolSidesOne.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolScript.Thread.PoolSidesOne

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesOne.lean
   Revision 289d585a765bc1737371ed5ef57352dee26cf747. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable {sem : Fml → Set (Part 𝔸 W Fml)}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- Fresh additions to a forbidden set preserve disjointness for keys already reserved. -/
theorem disjoint_grow {x NB NB' D : Finset 𝔸} (hN : ∀ b ∈ NB', b ∈ NB ∨ b ∉ D) (hx : x ⊆ D)
    (h : Disjoint x NB) : Disjoint x NB' :=
  Proofs.disjoint_grow hN hx h

omit [NomSepAlg 𝔸 W] in
/-- A satisfying part's keys are among the formula's names. -/
theorem TokNamed.tk_sub (hF : TokNamed sem) {φ : Fml} {r : Part 𝔸 W Fml} (hr : r ∈ sem φ) :
    tk r ⊆ supp φ :=
  Proofs.TokNamed.tk_sub hF hr

/-- A surviving lock has its old formula or was created with a satisfying part. -/
theorem TAct.lk_of {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') {n : 𝔸} {φ : Fml} {e : LockE (Part 𝔸 W Fml)}
    (hl : T'.lk.val n = some (φ, e)) :
    (∃ e₀, T.lk.val n = some (φ, e₀)) ∨ (n ∈ l.made ∧ ∃ pR ∈ sem φ, tk pR ⊆ tk p) :=
  Proofs.TAct.lk_of h hl

/-- Classify the thread entries after a thread action. -/
theorem TAct.th_of {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') {n : 𝔸} {φ : Fml} {e : ThrE (Part 𝔸 W Fml)}
    (hl : T'.th.val n = some (φ, e)) :
    T.th.val n = some (φ, e) ∨ (l = .fork n φ ∧ e = .running) ∨
      (∃ pq, l = .stop n pq ∧ e = .stopped pq ∧ T.th.val n = some (φ, .running) ∧ pq ∈ sem φ ∧
        tk pq ⊆ tk p) :=
  Proofs.TAct.th_of h hl

/-- Transport one-way key exclusion through a table action. -/
theorem TAct.tk_one {NB : Finset 𝔸} {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hp : Disjoint (tk p) NB) (hmade : Disjoint l.made NB)
    (hkeep : ∀ n φ r, T.Keeps n φ r → n ∉ NB → Disjoint (tk r) NB) : Disjoint (tk p') NB :=
  Proofs.TAct.tk_one h hp hmade hkeep

/-- An observer action preserves the lock formula or creates the entry. -/
theorem EAct.lk_of {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : EAct sem T g l T' g') {n : 𝔸} {φ : Fml} {e : LockE (Part 𝔸 W Fml)}
    (hl : T'.lk.val n = some (φ, e)) : (∃ e₀, T.lk.val n = some (φ, e₀)) ∨ n ∈ l.made :=
  Proofs.EAct.lk_of h hl

/-- Classify observer updates to a thread entry, including the run token used by a stop. -/
theorem EAct.th_of {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : EAct sem T g l T' g') {n : 𝔸} {φ : Fml} {e : ThrE (Part 𝔸 W Fml)}
    (hl : T'.th.val n = some (φ, e)) :
    T.th.val n = some (φ, e) ∨ n ∈ l.made ∨
      (T.th.val n = some (φ, .running) ∧ ∃ g₁, Join g₁ (runTok W n φ) g) :=
  Proofs.EAct.th_of h hl

/-- A run token held separately in the pool cannot also belong to the observer. -/
theorem FitsAt.no_env_run {σ : Cfg 𝔸 S W Fml X} {g z g₁ : Part 𝔸 W Fml} {a : 𝔸} {Q Q' : Fml}
    (hFit : FitsAt sem σ g z) (hj : Join g₁ (runTok W a Q) g) (htok : σ.tok.val a = some Q') :
    False :=
  Proofs.FitsAt.no_env_run hFit hj htok

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {E : _root_.SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {D₀ A NB D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q q' : E.Q}

/-- Begin at a known pool with no fresh outside entries. -/
theorem SidesOne.init (hK : Known E D σ q) (hA : A ⊆ D) : SidesOne sem E D A ∅ (D, σ, q) :=
  Proofs.SidesOne.init hK hA

/-- The current reservation supports a stored lock formula. -/
theorem Known.supp_lk (hK : Known E D σ q) {n : 𝔸} {φ : Fml} {e : LockE (Part 𝔸 W Fml)}
    (h : σ.lk.val n = some (φ, e)) : supp φ ⊆ D :=
  Proofs.Known.supp_lk hK h

/-- The current reservation supports a stored thread formula. -/
theorem Known.supp_th (hK : Known E D σ q) {n : 𝔸} {φ : Fml} {e : ThrE (Part 𝔸 W Fml)}
    (h : σ.th.val n = some (φ, e)) : supp φ ⊆ D :=
  Proofs.Known.supp_th hK h

/-- Extend one-way exclusion to a larger reservation under the stated conditions on the new pool and
table. -/
theorem SidesOne.frame (hF : TokNamed sem) {A' NB' : Finset 𝔸}
    (h : SidesOne sem E D₀ A NB (D, σ, q)) (hK : Known E D' σ' q') (hD : D ⊆ D')
    (hAs : A ⊆ A') (hNs : NB ⊆ NB') (hA' : A' ⊆ D') (hNB' : NB' ⊆ D')
    (hAf : ∀ a ∈ A', a ∈ A ∨ a ∉ D) (hNf : ∀ b ∈ NB', b ∈ NB ∨ b ∉ D)
    (hAN : Disjoint A' NB') (hout : σ'.out.dom ⊆ D₀)
    (hpool : ∀ t c' p', σ'.pool.val t = some (c', p') → t ∈ A' →
      (∃ c p, σ.pool.val t = some (c, p) ∧ tk p' ⊆ tk p) ∨ Disjoint (tk p') NB')
    (hlk : ∀ n φ e, σ'.lk.val n = some (φ, e) → n ∉ NB' →
      (∃ e₀, σ.lk.val n = some (φ, e₀)) ∨ ∀ r ∈ sem φ, Disjoint (tk r) NB')
    (hth : ∀ n φ e, σ'.th.val n = some (φ, e) → n ∉ NB' →
      (σ.th.val n = some (φ, e) ∧ (σ.tok.val n ≠ none → σ'.tok.val n ≠ none)) ∨
        (∀ r ∈ sem φ, Disjoint (tk r) NB') ∨
          (n ∉ D₀ ∧ n ∈ A' ∧ σ'.tok.val n ≠ none ∧ e = .running)) :
    SidesOne sem E D₀ A' NB' (D', σ', q') :=
  Proofs.SidesOne.frame hF h hK hD hAs hNs hA' hNB' hAf hNf hAN hout hpool hlk hth

/-- When existing resources suffice, the fresh names may be counted on either side. -/
theorem SidesOne.both (hF : TokNamed sem) {Bm : Finset 𝔸} (h : SidesOne sem E D₀ A NB (D, σ, q))
    (hK : Known E D' σ' q') (hD : D ⊆ D') (hBm : Disjoint Bm D) (hBm' : Bm ⊆ D')
    (hout : σ'.out.dom ⊆ D₀)
    (hpool : ∀ t c' p', σ'.pool.val t = some (c', p') →
      ∃ c p, σ.pool.val t = some (c, p) ∧ tk p' ⊆ tk p)
    (hlk : ∀ n φ e, σ'.lk.val n = some (φ, e) → ∃ e₀, σ.lk.val n = some (φ, e₀))
    (hth : ∀ n φ e, σ'.th.val n = some (φ, e) → n ∉ NB →
      (σ.th.val n = some (φ, e) ∧ (σ.tok.val n ≠ none → σ'.tok.val n ≠ none)) ∨
        ((∃ e₀, σ.th.val n = some (φ, e₀)) ∧ ∀ r ∈ sem φ, Disjoint (tk r) NB)) :
    SidesOne sem E D₀ (A ∪ Bm) NB (D', σ', q') ∧ SidesOne sem E D₀ A (NB ∪ Bm) (D', σ', q') :=
  Proofs.SidesOne.both hF h hK hD hBm hBm' hout hpool hlk hth

/-- An accessible stored payload in a good table contains no outside key. -/
theorem SidesOne.keeps (h : SidesOne sem E D₀ A NB (D, σ, q)) (hG : σ.toTbl.Good sem) {n : 𝔸}
    {φ : Fml} {r : Part 𝔸 W Fml} (hk : σ.toTbl.Keeps n φ r) (hn : n ∉ NB) :
    Disjoint (tk r) NB :=
  Proofs.SidesOne.keeps h hG hk hn

/-- Transport the invariant across an attributed thread action. -/
theorem SidesOne.node (hF : TokNamed sem) (hF' : TokSame sem) {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p₀ p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml}
    {Bm : Finset 𝔸} (h : SidesOne sem E D₀ A NB (D, σ, q)) (hG : σ.toTbl.Good sem)
    (ht : σ.pool.val t = some (c, p₀)) (hsub : tk p ⊆ tk p₀)
    (hact : TAct sem σ.toTbl p l T' p') (hlB : l.made ⊆ Bm) (hBm : Disjoint Bm D)
    (hns : ∀ a pq, l ≠ .stop a pq)
    (hK : Known E D' σ' q) (hD : D ⊆ D') (hBm' : Bm ⊆ D')
    (htbl : σ'.toTbl = T') (hout : σ'.out = σ.out)
    (htok : ∀ n, σ.tok.val n ≠ none → σ'.tok.val n ≠ none)
    (htok' : ∀ a ∈ l.new, σ'.tok.val a ≠ none)
    (hpool : ∀ t' c' p'', σ'.pool.val t' = some (c', p'') →
      (∃ c₁, σ.pool.val t' = some (c₁, p'')) ∨ (t' = t ∧ p'' = p') ∨
        (t' ∈ l.new ∧ tk p'' ⊆ tk p₀)) :
    (t ∈ A → SidesOne sem E D₀ (A ∪ Bm) NB (D', σ', q)) ∧
      (t ∉ A → SidesOne sem E D₀ A (NB ∪ Bm) (D', σ', q)) :=
  Proofs.SidesOne.node hF hF' h hG ht hsub hact hlB hBm hns hK hD hBm' htbl hout htok htok' hpool

/-- Specialize the action rule to a single updated thread. -/
theorem SidesOne.node_set (hF : TokNamed sem) (hF' : TokSame sem) {t : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml}
    {Bm : Finset 𝔸} (h : SidesOne sem E D₀ A NB (D, σ, q)) (hG : σ.toTbl.Good sem)
    (ht : σ.pool.val t = some (c, p)) (hact : TAct sem σ.toTbl p l T' p')
    (hlB : l.made ⊆ Bm) (hBm : Disjoint Bm D) (hplain : l.plain)
    (hK : Known E D' ((σ.withTbl T').setThr t c' p') q) (hD : D ⊆ D') (hBm' : Bm ⊆ D') :
    (t ∈ A → SidesOne sem E D₀ (A ∪ Bm) NB (D', (σ.withTbl T').setThr t c' p', q)) ∧
      (t ∉ A → SidesOne sem E D₀ A (NB ∪ Bm) (D', (σ.withTbl T').setThr t c' p', q)) :=
  Proofs.SidesOne.node_set hF hF' h hG ht hact hlB hBm hplain hK hD hBm'

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A native thread step learns at least the names it creates. -/
theorem Step.made_sub {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') : B ⊆ N :=
  Proofs.Step.made_sub h

/-- Update the known names along matching observer and pool moves. -/
theorem Known.move_env {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool} (z : Part 𝔸 W Fml)
    (hK : Known E D σ q) (hm : E.move q B N l acc q')
    (hmv : Move sem σ (E.part q) l σ' (E.part q')) : Known E (D ∪ N ∪ supp z.1) σ' q' :=
  Proofs.Known.move_env z hK hm hmv

/-- A native thread step preserves the invariant when a return by its actor uses an old id. -/
theorem SidesOne.step_thr (hF : TokNamed sem) (hF' : TokSame sem) (hW : NomSepAlg.W1 𝔸 W)
    {t : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    (h : SidesOne sem E D₀ A NB (D, σ, q)) (hFit : FitsAt sem σ (E.part q) z)
    (hs : Step M sem σ (E.part q) t B N σ') (hd : Disjoint B (D ∪ supp z.1))
    (hret : ∀ x p, σ.pool.val t = some (Tree.ret x, p) → t ∈ D₀) :
    (t ∈ A → SidesOne sem E D₀ (A ∪ B) NB (D ∪ N ∪ supp z.1, σ', q)) ∧
    (t ∉ A → SidesOne sem E D₀ A (NB ∪ B) (D ∪ N ∪ supp z.1, σ', q)) :=
  Proofs.SidesOne.step_thr hF hF' hW h hFit hs hd hret

/-- Count the observer's fresh names on the outside. -/
theorem SidesOne.move_env (hF : TokNamed sem) {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    {z : Part 𝔸 W Fml} {acc : Bool}
    (h : SidesOne sem E D₀ A NB (D, σ, q)) (hFit : FitsAt sem σ (E.part q) z)
    (hm : E.move q B N l acc q') (hmv : Move sem σ (E.part q) l σ' (E.part q'))
    (hfit : Fits sem σ' (E.part q')) (hd : Disjoint B (D ∪ supp z.1)) :
    SidesOne sem E D₀ A (NB ∪ B) (D ∪ N ∪ supp z.1, σ', q') :=
  Proofs.SidesOne.move_env hF h hFit hm hmv hfit hd

/-- Lift a pool step when threads at return trees have old ids. -/
theorem SidesOne.step (hF : TokNamed sem) (hF' : TokSame sem) (hW : NomSepAlg.W1 𝔸 W)
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : SidesOne sem E D₀ A NB s)
    (hs : (sys M sem E).step s s')
    (hret : ∀ t x p, s.2.1.pool.val t = some (Tree.ret x, p) → t ∈ D₀) :
    ∃ A' NB', A ⊆ A' ∧ NB ⊆ NB' ∧ (∀ a ∈ A', a ∈ A ∨ a ∉ s.1) ∧ SidesOne sem E D₀ A' NB' s' :=
  Proofs.SidesOne.step hF hF' hW h hs hret

/-- Lift a move of the environment without a return premise. -/
theorem SidesOne.move (hF : TokNamed sem) {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {acc : Bool}
    (h : SidesOne sem E D₀ A NB s) (hm : (sys M sem E).move s acc s') :
    ∃ NB', NB ⊆ NB' ∧ SidesOne sem E D₀ A NB' s' :=
  Proofs.SidesOne.move hF h hm

/-- Along finite reachability, enlarge the selection and outside set if all reachable return trees have
ids in the original reservation. -/
theorem SidesOne.reach (hF : TokNamed sem) (hF' : TokSame sem) (hW : NomSepAlg.W1 𝔸 W)
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : SidesOne sem E D₀ A NB s)
    (hr : (sys M sem E).Reach s s')
    (hret : ∀ s₁, (sys M sem E).Reach s s₁ → ∀ t x p,
      s₁.2.1.pool.val t = some (Tree.ret x, p) → t ∈ D₀) :
    ∃ A' NB', A ⊆ A' ∧ NB ⊆ NB' ∧ (∀ a ∈ A', a ∈ A ∨ a ∉ s.1) ∧ SidesOne sem E D₀ A' NB' s' :=
  Proofs.SidesOne.reach hF hF' hW h hr hret

/-- Start one-way exclusion at a known cut. A reserved selected thread may return. -/
theorem SidesOne.reach_init (hF : TokNamed sem) (hF' : TokSame sem) (hW : NomSepAlg.W1 𝔸 W)
    {s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hK : Known E D σ q) (hA : A ⊆ D)
    (hr : (sys M sem E).Reach (D, σ, q) s')
    (hret : ∀ s₁, (sys M sem E).Reach (D, σ, q) s₁ → ∀ t x p,
      s₁.2.1.pool.val t = some (Tree.ret x, p) → t ∈ D) :
    ∃ A' NB', A ⊆ A' ∧ (∀ a ∈ A', a ∈ A ∨ a ∉ D) ∧ SidesOne sem E D A' NB' s' :=
  Proofs.SidesOne.reach_init hF hF' hW hK hA hr hret

end SSA.SC.Pool

namespace SSA.Pool
export _root_.SSA.SC.Pool (disjoint_grow)
end SSA.Pool

namespace SSA.Pool.TokNamed
export _root_.SSA.SC.Pool.TokNamed (tk_sub)
end SSA.Pool.TokNamed

namespace SSA.Pool.TAct
export _root_.SSA.SC.Pool.TAct (lk_of th_of tk_one)
end SSA.Pool.TAct

namespace SSA.Pool.EAct
export _root_.SSA.SC.Pool.EAct (lk_of th_of)
end SSA.Pool.EAct

namespace SSA.Pool.FitsAt
export _root_.SSA.SC.Pool.FitsAt (no_env_run)
end SSA.Pool.FitsAt

namespace SSA.Pool.SidesOne
export _root_.SSA.SC.Pool.SidesOne (init frame both keeps node node_set step_thr move_env step move reach
  reach_init)
end SSA.Pool.SidesOne

namespace SSA.Pool.Known
export _root_.SSA.SC.Pool.Known (supp_lk supp_th move_env)
end SSA.Pool.Known

namespace SSA.Pool.Step
export _root_.SSA.SC.Pool.Step (made_sub)
end SSA.Pool.Step
