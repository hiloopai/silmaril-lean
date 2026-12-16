module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Defs
import Silmaril.Proofs.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnbridge.lean
   Adapted from revision dc2923236a7349a66e9b3a9670d6590f23c112b5.
   See NOTICES/KrishnaswamiSSA for attribution. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

/-! ## Products in which few slots have something -/

namespace BigJoin

variable {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι] {f : ι → L} {s : Finset ι}
  {i j : ι} {x : L}

/-- A product of units is the unit. -/
theorem eq_emp (h0 : ∀ k ∈ s, f k = emp) (hx : BigJoin f s x) : x = emp :=
  proof_eq_emp h0 hx

/-- The unit is the product of units. -/
theorem of_emp (h0 : ∀ k ∈ s, f k = emp) : BigJoin f s emp :=
  proof_of_emp h0

/-- A product in which only the slot `i` has something is the part of `i`. -/
theorem eq_of_emp (hi : i ∈ s) (h0 : ∀ k ∈ s, k ≠ i → f k = emp) (hx : BigJoin f s x) :
    x = f i :=
  proof_eq_of_emp hi h0 hx

/-- A product in which only the slots `i` and `j` have something is the join of their parts. -/
theorem join_of_emp (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (h0 : ∀ k ∈ s, k ≠ i → k ≠ j → f k = emp) (hx : BigJoin f s x) : Join (f i) (f j) x :=
  proof_join_of_emp hi hj hij h0 hx

end BigJoin

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## The state of the whole -/

/-- If only the slot `i` of a pool that fits has state, the state of the whole is the state at `i`
with the state of the part of the environment. -/
theorem FitsAt.fst_join {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {i : Slot 𝔸}
    (hF : FitsAt sem σ g z) (hi : i ∈ σ.slots) (hie : i ≠ .env)
    (h0 : ∀ j, j ≠ i → j ≠ .env → (σ.part g j).1 = emp) : Join (σ.part g i).1 g.1 z.1 :=
  FitsAt.proof_fst_join hF hi hie h0

/-- If only the slot `i` of a pool has state, the state of the product of the other parts is the
state of the part of the environment. -/
theorem bigJoin_erase_fst {σ : Cfg 𝔸 S W Fml X} {g e : Part 𝔸 W Fml} {i : Slot 𝔸}
    (hie : i ≠ .env) (he : BigJoin (σ.part g) (σ.slots.erase i) e)
    (h0 : ∀ j, j ≠ i → j ≠ .env → (σ.part g j).1 = emp) : e.1 = g.1 :=
  proof_bigJoin_erase_fst hie he h0

/-- A run token has no state. -/
theorem optTok_fst (t : 𝔸) (o : Option Fml) : (optTok W t o).1 = emp :=
  proof_optTok_fst t o

section Shapes

variable {T : Tbl 𝔸 W Fml} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml}
  {o : Option Fml} {x : X}

/-- The pool of one thread, with another tree and another part. -/
theorem Cfg.one_setThr' (T : Tbl 𝔸 W Fml) (t : 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X)
    (p p' : Part 𝔸 W Fml) (o : Option Fml) :
    (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).setThr t c' p' = Cfg.one T t c' p' o := by
  simp [Cfg.one, Cfg.setThr, fmap_single_insert]

/-- The pool of one thread with a hole. -/
theorem Cfg.one_hole (T : Tbl 𝔸 W Fml) (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (o : Option Fml) (k : Tok 𝔸 Fml) :
    (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).hole t k = Cfg.one T t ⊥ ((emp : W), k) o :=
  Cfg.one_setThr' T t c ⊥ p _ o

/-- The pool of one thread after the step at `ret x`. -/
theorem Cfg.one_dropThr_putOut (T : Tbl 𝔸 W Fml) (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p p' : Part 𝔸 W Fml) (o : Option Fml) (x : X) :
    ((Cfg.one T t c p o : Cfg 𝔸 S W Fml X).dropThr t).putOut t x p' = Cfg.oneRet T t x p' o :=
  Cfg.proof_one_dropThr_putOut T t c p p' o x

variable {g z e : Part 𝔸 W Fml} {h : W} {k : Tok 𝔸 Fml}

/-- With the empty table, only the thread and the environment have state in the pool of one
thread. -/
theorem Cfg.one_part_fst {j : Slot 𝔸} (hj : j ≠ .thr t) (he : j ≠ .env) :
    ((Cfg.one Tbl.nil t c p o : Cfg 𝔸 S W Fml X).part g j).1 = emp :=
  Cfg.proof_one_part_fst hj he

/-- With the empty table, only the result and the environment have state in the pool of one thread
that has returned. -/
theorem Cfg.oneRet_part_fst {j : Slot 𝔸} (hj : j ≠ .out t) (he : j ≠ .env) :
    ((Cfg.oneRet Tbl.nil t x p o : Cfg 𝔸 S W Fml X).part g j).1 = emp :=
  Cfg.proof_oneRet_part_fst hj he

/-- The state of the whole of the pool of one thread with the empty table: the state of the thread
with the state of the part of the environment. -/
theorem fitsAt_one_fst (hF : FitsAt sem (Cfg.one Tbl.nil t c (h, k) o) g z) : Join h g.1 z.1 :=
  proof_fitsAt_one_fst hF

/-- The state of the whole of the pool of one thread that has returned, with the empty table: the
state of the result with the state of the part of the environment. -/
theorem fitsAt_oneRet_fst
    (hF : FitsAt sem (Cfg.oneRet Tbl.nil t x (h, k) o : Cfg 𝔸 S W Fml X) g z) :
    Join h g.1 z.1 :=
  proof_fitsAt_oneRet_fst hF

/-- The state of the product of the parts beside the thread, in the pool of one thread with the
empty table: the state of the part of the environment. -/
theorem one_rest_fst
    (he : BigJoin ((Cfg.one Tbl.nil t c p o : Cfg 𝔸 S W Fml X).part g)
      ((Cfg.one Tbl.nil t c p o : Cfg 𝔸 S W Fml X).slots.erase (.thr t)) e) : e.1 = g.1 :=
  bigJoin_erase_fst (by simp) he fun _ hj hje => Cfg.one_part_fst hj hje

/-- **The pool of one thread with the empty table and no tokens fits a part with no tokens**, if
the state of the thread and that of the part are compatible.  The whole has the state of both,
and the run token of the thread, if it has one. -/
theorem fitsAt_one {f w : W} (hj : Join h f w) :
    FitsAt sem (Cfg.one Tbl.nil t c ((h, emp) : Part 𝔸 W Fml) o : Cfg 𝔸 S W Fml X)
      ((f, emp) : Part 𝔸 W Fml) ((w, (optTok W t o).2) : Part 𝔸 W Fml) :=
  proof_fitsAt_one hj

end Shapes

end Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]

/-- An environment along frames with names is an environment of pools with names. -/
theorem Env.Named.pool {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W}
    [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G) : (E.pool Fml X).Named G :=
  Env.Named.proof_pool hN

namespace Pool

variable {S : ActSig.{u}} {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)} {E : SSA.Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q]
  {D : Finset 𝔸} {q : E.Q} {t : 𝔸} {h : W} {o : Option Fml}

/-- **The start beside `E.pool`.**  The names of the pool of one thread with the empty table and the
part `(h, ∅)`, beside `E.pool`, are known but for the tree, if those of `E`, the id of the thread, the
names of `h` and those of the formula of the run token are. -/
theorem start_pool (hN : E.Named D) (ht : t ∈ D) (hh : supp h ⊆ D)
    (hQ : ∀ Q, o = some Q → supp Q ⊆ D) (hq : Supports (↑D : Set 𝔸) q) :
    Start (E.pool Fml X) D Tbl.nil t ((h, emp) : Part 𝔸 W Fml) o q :=
  ⟨hN.pool, ht, Tbl.supports_nil, by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact hh, hQ, hq⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  [MulAction (FinPerm 𝔸) E.Q] in
/-- The pool of one thread with the empty table and the part `(h, ∅)` fits the part of `E.pool` at a
state whose frame fits `h`. -/
theorem fits_pool (c : Tree (thrSigF 𝔸 Fml S).R X) (hf : E.Fits h q) :
    Fits sem (Cfg.one Tbl.nil t c ((h, emp) : Part 𝔸 W Fml) o) ((E.pool Fml X).part q) := by
  obtain ⟨w, hj⟩ := hf
  exact ⟨_, fitsAt_one hj⟩

end Pool

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] in
theorem Env.log_smul (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (π : FinPerm 𝔸) (s : E.log.Q) :
    π • s = ((π • s.1 : E.Q), s.2.map π.toEmbedding) :=
  Env.proof_log_smul E π s

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] in
/-- A state of `E.log` whose log is empty has the names of the state of `E`. -/
theorem Env.log_supports {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {s : Set 𝔸} {q : E.Q}
    (hq : Supports s q) : Supports (X := E.log.Q) s (q, ∅) := fun π hπ =>
  Prod.ext (hq π hπ) (Finset.map_empty _)

omit [Infinite 𝔸] in
/-- An environment with names, with a log, has names. -/
theorem Env.Named.log {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    (hN : E.Named G) : E.log.Named G :=
  Env.Named.proof_log hN

namespace Machine

variable {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W}

/-- A run beside `E` that exits is a run beside `E.log`: the log at the end has the names that the
moves of the run made. -/
theorem AExits.log {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸}
    {x : X} (e : M.AExits E D c h q B N x h' q'') :
    ∀ N₀ : Finset 𝔸, M.AExits E.log D c h (q, N₀) B N x h' (q'', N₀ ∪ N) :=
  AExits.proof_log e

/-- A run beside `E.log` that exits is a run beside `E`, and the log at the end has the names that
the moves of the run made. -/
theorem AExits.of_log {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {s s' : E.log.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E.log D c h s B N x h' s') :
    M.AExits E D c h s.1 B N x h' s'.1 ∧ s'.2 = s.2 ∪ N :=
  AExits.proof_of_log e

end Machine

end SSA
