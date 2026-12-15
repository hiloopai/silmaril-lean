module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLaw.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Sys

variable {St St' : Type*}

namespace ISim

variable {U : Sys St} {V : Sys St'} {R : ℕ → St → St' → Prop}

theorem reach (hS : ISim U V R) {n : ℕ} {u u' : St} {v : St'} (hR : R n u v)
    (h : U.Reach u u') : ∃ v' m, V.Reach v v' ∧ R m u' v' :=
  proof_reach hS hR h

theorem div (hS : ISim U V R) {n : ℕ} {u : St} {v : St'} (hR : R n u v) (h : U.Div u) :
    V.Div v :=
  proof_div hS hR h

theorem inf (hS : ISim U V R) {n : ℕ} {u : St} {v : St'} (hR : R n u v) (h : U.Inf u) :
    V.Inf v :=
  proof_inf hS hR h

end ISim

end Sys

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

namespace Tbl

variable {T : Tbl 𝔸 W Fml} {ℓ ℓ₁ : 𝔸}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem lkSet_val_of_ne (hne : ℓ₁ ≠ ℓ) (o : Option (Fml × LockE (Part 𝔸 W Fml))) :
    (T.lkSet ℓ o).lk.val ℓ₁ = T.lk.val ℓ₁ :=
  proof_lkSet_val_of_ne hne o

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem lkSet_lkIns (hne : ℓ₁ ≠ ℓ) (o : Option (Fml × LockE (Part 𝔸 W Fml)))
    (e : Fml × LockE (Part 𝔸 W Fml)) :
    (T.lkIns ℓ₁ e).lkSet ℓ o = (T.lkSet ℓ o).lkIns ℓ₁ e :=
  proof_lkSet_lkIns hne o e

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem lkSet_lkDel (hne : ℓ₁ ≠ ℓ) (o : Option (Fml × LockE (Part 𝔸 W Fml))) :
    (T.lkDel ℓ₁).lkSet ℓ o = (T.lkSet ℓ o).lkDel ℓ₁ :=
  proof_lkSet_lkDel hne o

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A lock that is made and removed leaves the table as it was. -/
theorem lkDel_lkIns (hl : T.lk.val ℓ = none) (e : Fml × LockE (Part 𝔸 W Fml)) :
    (T.lkIns ℓ e).lkDel ℓ = T :=
  proof_lkDel_lkIns hl e

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A lock whose entry is set twice has the second. -/
theorem lkIns_lkIns (e e' : Fml × LockE (Part 𝔸 W Fml)) :
    (T.lkIns ℓ e).lkIns ℓ e' = T.lkIns ℓ e' := by
  show (⟨(T.lk.insert ℓ e).insert ℓ e', T.th⟩ : Tbl 𝔸 W Fml) = ⟨T.lk.insert ℓ e', T.th⟩
  rw [FMap.insert_insert]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A lock whose entry is set to what it is leaves the table as it was. -/
theorem lkIns_self {e : Fml × LockE (Part 𝔸 W Fml)} (hl : T.lk.val ℓ = some e) :
    T.lkIns ℓ e = T := by
  show (⟨T.lk.insert ℓ e, T.th⟩ : Tbl 𝔸 W Fml) = T
  rw [fmap_insert_eq_self hl]

end Tbl

/-- **A node that is not at `ℓ`** is done in the same way on the table whose entry of `ℓ` is `o`, and it
leaves the entry of `ℓ` as it was. -/
theorem TAct.lkSet {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : TAct sem T g l T' g') {ℓ : 𝔸} (hl : l.lockOf ≠ some ℓ)
    (o : Option (Fml × LockE (Part 𝔸 W Fml))) :
    TAct sem (T.lkSet ℓ o) g l (T'.lkSet ℓ o) g' ∧ T'.lk.val ℓ = T.lk.val ℓ :=
  TAct.proof_lkSet h hl o

/-! ## Who has a cell of a lock -/

/-- The cell of a part that has a share. -/
theorem cell_of_join {ℓ : 𝔸} {c : LCell Fml} {p₀ p : Part 𝔸 W Fml}
    (h : Join p₀ (cell W ℓ c) p) :
    ∃ cz, p.2.2.1.val ℓ = some cz ∧ c.q ≤ cz.q ∧ (c.held = true → cz.held = true) :=
  proof_cell_of_join h

/-- Beside a part with the whole cell of `ℓ`, no part has a share of `ℓ`. -/
theorem no_cell_of_full {ℓ : 𝔸} {b : Bool} {R : Fml} {cl : LCell Fml}
    {p₀ p g₀ g x : Part 𝔸 W Fml} (hp : Join p₀ (cell W ℓ (LCell.full b R)) p)
    (hg : Join g₀ (cell W ℓ cl) g) (hx : Join p g x) : False :=
  proof_no_cell_of_full hp hg hx

/-- Two parts side by side do not both have a held share of `ℓ`. -/
theorem no_two_held {ℓ : 𝔸} {cl cl' : LCell Fml} {p₀ p g₀ g x : Part 𝔸 W Fml}
    (hp : Join p₀ (cell W ℓ cl) p) (hcl : cl.held = true) (hg : Join g₀ (cell W ℓ cl') g)
    (hcl' : cl'.held = true) (hx : Join p g x) : False :=
  proof_no_two_held hp hcl hg hcl' hx

/-- Beside a part with the whole cell of `ℓ`, which is in the table, no node is at `ℓ`. -/
theorem TAct.lockOf_ne_of_full {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : TAct sem T g l T' g') {ℓ : 𝔸} {b : Bool} {R : Fml} {p₀ p x : Part 𝔸 W Fml}
    (hp : Join p₀ (cell W ℓ (LCell.full b R)) p) (hx : Join p g x) (hT : T.lk.val ℓ ≠ none) :
    l.lockOf ≠ some ℓ :=
  TAct.proof_lockOf_ne_of_full h hp hx hT

/-- Beside a part with a held share of `ℓ`, which is held in the table, no node is at `ℓ`. -/
theorem TAct.lockOf_ne_of_held {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : TAct sem T g l T' g') {ℓ : 𝔸} {cl : LCell Fml} {R : Fml} {p₀ p x : Part 𝔸 W Fml}
    (hp : Join p₀ (cell W ℓ cl) p) (hcl : cl.held = true) (hx : Join p g x)
    (hT : T.lk.val ℓ = some (R, .held)) : l.lockOf ≠ some ℓ :=
  TAct.proof_lockOf_ne_of_held h hp hcl hx hT

/-! ## The fit after a node of a lock, with the whole -/

/-- An `acquire`, a `release` or a `destroy` done by a thread of the pool, with its part: the pool
fits again, and the whole has the same first component and the same run tokens. -/
theorem TAct.fitsAt_thr_lk {σ : Cfg 𝔸 S W Fml X} {g z p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    (h : TAct sem σ.toTbl p l T' p') (hlk : l.IsLk) (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, p)) (c' : Tree (thrSigF 𝔸 Fml S).R X) :
    ∃ z', FitsAt sem ((σ.withTbl T').setThr t c' p') g z' ∧ z'.1 = z.1 ∧
      z'.2.2.2 = z.2.2.2 :=
  TAct.proof_fitsAt_thr_lk h hlk hF ht c'

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-! ## The step of a thread at a node of a lock -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.newlock_inv {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {R : Fml} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, R⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .newlock, R⟩ κ, p)) :
    ∃ (ℓ : 𝔸) (r p' : Part 𝔸 W Fml) (T' : Tbl 𝔸 W Fml), B = {ℓ} ∧ N = {ℓ} ∧
      TAct sem σ.toTbl p (.newlock ℓ R r) T' p' ∧ σ₁ = (σ.withTbl T').setThr s (κ ℓ) p' :=
  Step.proof_newlock_inv h hs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.destroy_inv {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {ℓ : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ, p)) :
    ∃ (r p' : Part 𝔸 W Fml) (T' : Tbl 𝔸 W Fml), B = ∅ ∧ N = supp r ∧
      TAct sem σ.toTbl p (.destroy ℓ r) T' p' ∧
      σ₁ = (σ.withTbl T').setThr s (κ PUnit.unit) p' :=
  Step.proof_destroy_inv h hs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.acquire_inv {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {ℓ : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p)) :
    ∃ (r p' : Part 𝔸 W Fml) (T' : Tbl 𝔸 W Fml), B = ∅ ∧ N = supp r ∧
      TAct sem σ.toTbl p (.acquire ℓ r) T' p' ∧
      σ₁ = (σ.withTbl T').setThr s (κ PUnit.unit) p' :=
  Step.proof_acquire_inv h hs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.release_inv {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {ℓ : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .release, ℓ⟩ κ, p)) :
    ∃ (r p' : Part 𝔸 W Fml) (T' : Tbl 𝔸 W Fml), B = ∅ ∧ N = ∅ ∧
      TAct sem σ.toTbl p (.release ℓ r) T' p' ∧
      σ₁ = (σ.withTbl T').setThr s (κ PUnit.unit) p' :=
  Step.proof_release_inv h hs

/-! ## Pools of one thread -/

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The pool of one thread after a step of the thread at a node. -/
theorem one_setThr (T T' : Tbl 𝔸 W Fml) (t : 𝔸)
    (e : Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml) (tk : FMap 𝔸 Fml)
    (out : FMap 𝔸 (X × Part 𝔸 W Fml))
    (rest : Part 𝔸 W Fml) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    ((⟨T, FMap.single t e, tk, out, rest⟩ : Cfg 𝔸 S W Fml X).withTbl T').setThr t c p =
      ⟨T', FMap.single t (c, p), tk, out, rest⟩ := by
  show (⟨T', (FMap.single t e).insert t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) = _
  rw [fmap_single_insert]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A thread of the pool of one thread is that thread. -/
theorem one_thr_eq {T : Tbl 𝔸 W Fml} {t s : 𝔸}
    {e : Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml} {tk : FMap 𝔸 Fml}
    {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml}
    (hs : s ∈ (⟨T, FMap.single t e, tk, out, rest⟩ : Cfg 𝔸 S W Fml X).pool.dom) : s = t :=
  Finset.mem_singleton.1 hs

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The pool of one thread at a node has no thread at `⊥`. -/
theorem one_not_atBot {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} :
    ¬ (⟨T, FMap.single t (Tree.node a κ, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X).AtBot :=
  proof_one_not_atBot

section Moves

variable {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A move beside the pool of one thread is a move beside another pool of one thread.**  The
table of the second is that of the first changed by `f`, which keeps the threads.  The tables of
the first are in `Inv`.  A node done with the part of the environment, beside the part of the
thread, keeps `Inv` and is done in the same way after `f`.  Where the first pool fits, the second
does, with the same first component of the whole.  The second pool may know fewer names.  The
names known before the move are known after it. -/
theorem EMove.one_tbl {f : Tbl 𝔸 W Fml → Tbl 𝔸 W Fml} {Inv : Tbl 𝔸 W Fml → Prop} {t : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml}
    (hth : ∀ T, (f T).th = T.th)
    (hact : ∀ (T : Tbl 𝔸 W Fml) g l T₁ g' x, Inv T → Join p g x → TAct sem T g l T₁ g' →
      Inv T₁ ∧ TAct sem (f T) g l (f T₁) g')
    (hfit : ∀ (T : Tbl 𝔸 W Fml) tk out rest g z, Inv T →
      FitsAt sem (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g z →
      ∃ z', FitsAt sem (⟨f T, FMap.single t (c', p'), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g z' ∧
        z'.1 = z.1)
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest : Part 𝔸 W Fml} {q : E.Q} (hD : D' ⊆ D) (hI : Inv T) {acc : Bool}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hm : (sys M sem E).move (D, ⟨T, FMap.single t (c, p), tk, out, rest⟩, q) acc u') :
    ∃ (D₁ D₁' : Finset 𝔸) (T₁ : Tbl 𝔸 W Fml) (tk₁ : FMap 𝔸 Fml)
      (out₁ : FMap 𝔸 (X × Part 𝔸 W Fml)) (q₁ : E.Q),
      u' = (D₁, ⟨T₁, FMap.single t (c, p), tk₁, out₁, rest⟩, q₁) ∧ D ⊆ D₁ ∧ D₁' ⊆ D₁ ∧ Inv T₁ ∧
      (sys M sem E).move (D', ⟨f T, FMap.single t (c', p'), tk, out, rest⟩, q) acc
        (D₁', ⟨f T₁, FMap.single t (c', p'), tk₁, out₁, rest⟩, q₁) :=
  EMove.proof_one_tbl hth hact hfit hD hI hm

end Moves

/-! ## The order between pools, from a relation -/

section Order

variable {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **Two pools in a relation with an index**, which the steps and the moves keep, are in the order,
from the same names known.  States in the relation have the same state of the environment, and
the same pool when the first has no thread. -/
theorem PoolLe.of_isim
    {R : ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (h : (sys M sem E).ISim (sys M sem E) R)
    (hq : ∀ n u v, R n u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    {n : ℕ} {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} (hR : R n (D, σ, q) (D, σ', q)) :
    PoolLe M sem E D σ σ' q :=
  PoolLe.proof_of_isim h hq hR

variable [MulAction (FinPerm 𝔸) E.Q]

/-- **A pool that comes by steps to another pool, knowing more, shows what that pool shows.**  The
pool `σ'` comes by steps to `σ`, knowing `D₂` then.  A run of `σ` knowing `D` is, renamed, a run of `σ`
knowing `D₂`; with the steps before it, it is a run of `σ'`, and the renaming fixes the names known
at the start. -/
theorem PoolLe.of_sreach (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D D₂ : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q)
    (hK' : Known E D σ' q) (hD : D ⊆ D₂)
    (hr : (sys M sem E).SReach (D, σ', q) (D₂, σ, q)) : PoolLe M sem E D σ σ' q :=
  PoolLe.proof_of_sreach hW hE hsem hK hK' hD hr

end Order

end Pool

end SSA
