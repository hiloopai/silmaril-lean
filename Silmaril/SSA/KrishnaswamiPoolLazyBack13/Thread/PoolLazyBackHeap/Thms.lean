module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBackHeap.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBackHeap

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackHeap.lean
   Revision 35c1ddb8d54016a819c931eaf954b576c48e3f1d. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V35c1ddb8.BigJoin

open _root_.SSA.BigJoin
open Nom SepAlg

variable {L : Type*} [SepAlg L] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The product over the image of an injection, read back along it. -/
theorem of_image {f : ι → L} {g : κ → L} (e : ι → κ) {s : Finset ι} (he : Set.InjOn e ↑s)
    (h : ∀ i ∈ s, g (e i) = f i) {x : L} (hx : BigJoin g (s.image e) x) : BigJoin f s x :=
  proof_of_image e he h hx

/-- The product of units is the unit. -/
theorem of_all_emp {f : ι → L} {s : Finset ι} (h : ∀ i ∈ s, f i = emp) : BigJoin f s emp :=
  proof_of_all_emp h

/-- Indices whose part is the unit can be dropped. -/
theorem drop_emp {f : ι → L} {s t : Finset ι} (hst : s ⊆ t) (h : ∀ i ∈ t, i ∉ s → f i = emp)
    {x : L} (hx : BigJoin f t x) : BigJoin f s x :=
  proof_drop_emp hst h hx

/-- Indices whose part is the unit can be added. -/
theorem add_emp {f : ι → L} {s t : Finset ι} (hst : s ⊆ t) (h : ∀ i ∈ t, i ∉ s → f i = emp)
    {x : L} (hx : BigJoin f s x) : BigJoin f t x :=
  proof_add_emp hst h hx

/-- **The product along a map, up to the unit.**  Every part of `f` that is not the unit is the part of
`g` at its image under `e`, and `d` takes it back; every part of `g` that is not the unit is the part of
`f` at its image under `d`, and `e` takes it back.  Then the two products are the same. -/
theorem transfer {f : ι → L} {g : κ → L} {s : Finset ι} {t : Finset κ} (e : ι → κ) (d : κ → ι)
    (h1 : ∀ i ∈ s, f i = emp ∨ (e i ∈ t ∧ d (e i) = i ∧ g (e i) = f i))
    (h3 : ∀ j ∈ t, g j = emp ∨ (d j ∈ s ∧ e (d j) = j ∧ g j = f (d j)))
    {y : L} (hy : BigJoin g t y) : BigJoin f s y :=
  proof_transfer e d h1 h3 hy

end SSA.V35c1ddb8.BigJoin

namespace SSA.V35c1ddb8.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (stripTok LibSt)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

/-- The states of the model of a product of parts. -/
theorem bigJoin_fst {ι : Type*} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {s : Finset ι}
    {x : Part 𝔸 W Fml} (h : BigJoin f s x) : BigJoin (fun i => (f i).1) s x.1 :=
  proof_bigJoin_fst h

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A permutation that fixes the names of a map acts on its cells. -/
theorem FMap.smul_val_fix {β : Type*} [MulAction (FinPerm 𝔸) β] {π : FinPerm 𝔸} {m : FMap 𝔸 β}
    (h : ∀ a ∈ m.dom, π a = a) (a : 𝔸) : (π • m).val a = (m.val a).map (π • ·) :=
  FMap.proof_smul_val_fix h a

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- A run token has no state of the model. -/
theorem Cfg.part_tok_fst {X : Type u} (σ : Cfg 𝔸 S W Fml X) (g : Part 𝔸 W Fml) (t : 𝔸) :
    (σ.part g (.tok t)).1 = emp :=
  Cfg.proof_part_tok_fst σ g t

/-- **The accounting, at a slot of the pool of the source.** -/
theorem heap_src {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D U : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y Q} {ρ : FinPerm 𝔸} {gL gE g₀ gx : Part 𝔸 W Fml}
    (hTbl : BackTbl ρ gh.Pc σ x σ') (hLib : BackLib fz U gh.Pc D σ x.env gE x')
    (hInv : BackInv sem own G gh D σ x gL gE) (hout : σ.out = FMap.empty)
    (hlk : ∀ ℓ, (ρ • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (ρ • ·))
    (hth : ∀ a, (ρ • x.pool).th.val a = (x.pool.th.val a).map (ρ • ·))
    {T : Finset (RIx 𝔸)} {Fr : RIx 𝔸 → W}
    (mem_lib : ∀ k, k ≠ .rest → k ∈ x'.pool.slots → RIx.lib k ∈ T)
    (mem_tgt : ∀ k, k ≠ .env → k ≠ .rest → k ∈ σ'.slots → RIx.tgt k ∈ T)
    (mem_srest : RIx.srest ∈ T)
    (hFtgt : ∀ i, Fr (.tgt i) = (σ'.part gx i).1) (hFlib : ∀ i, Fr (.lib i) = (x'.pool.part gE i).1)
    (hFs : Fr .srest = σ.rest.1)
    (rl : 𝔸 → Prop) [DecidablePred rl]
    (hrl : ∀ ℓ, rl ℓ ↔ ∃ e0, x.pool.lk.val ℓ = some e0 ∧ (ℓ ∈ x.priv ∨ e0.2.isHeld = false))
    (k : Slot 𝔸) (hkenv : k ≠ .env) (hk : k ∈ σ.slots) :
    (σ.part g₀ k).1 = emp ∨ (LIx.toR gh.Pc x.priv σ.th.dom (.src k) ∈ T ∧
      RIx.toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl
        (LIx.toR gh.Pc x.priv σ.th.dom (.src k)) = .src k ∧
      Fr (LIx.toR gh.Pc x.priv σ.th.dom (.src k)) = (σ.part g₀ k).1) :=
  proof_heap_src hTbl hLib hInv hout hlk hth mem_lib mem_tgt mem_srest hFtgt hFlib hFs rl hrl k hkenv hk

/-- A lock that is held keeps the unit. -/
theorem LockE.part_of_isHeld {e : LockE (Part 𝔸 W Fml)} (h : e.isHeld = true) : e.part = emp :=
  LockE.proof_part_of_isHeld h

/-- **The accounting, at a slot of the old threads.** -/
theorem heap_old {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D U : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)}
    {x' : LibSt 𝔸 S W Fml Y Q} {gL gE : Part 𝔸 W Fml}
    (hLib : BackLib fz U gh.Pc D σ x.env gE x')
    (hInv : BackInv sem own G gh D σ x gL gE)
    {T : Finset (RIx 𝔸)} {Fr : RIx 𝔸 → W}
    (mem_lib : ∀ k, k ≠ .rest → k ∈ x'.pool.slots → RIx.lib k ∈ T)
    (mem_orest : RIx.orest ∈ T)
    (hFlib : ∀ i, Fr (.lib i) = (x'.pool.part gE i).1) (hFo : Fr .orest = x.env.pool.rest.1)
    (rl : 𝔸 → Prop) [DecidablePred rl]
    (k : Slot 𝔸) (hk : k ∈ x.env.pool.slots) :
    (x.env.pool.part gE k).1 = emp ∨ (LIx.toR gh.Pc x.priv σ.th.dom (.old k) ∈ T ∧
      RIx.toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl
        (LIx.toR gh.Pc x.priv σ.th.dom (.old k)) = .old k ∧
      Fr (LIx.toR gh.Pc x.priv σ.th.dom (.old k)) = (x.env.pool.part gE k).1) :=
  proof_heap_old hLib hInv mem_lib mem_orest hFlib hFo rl k hk

omit [Nominal 𝔸 Z] in
/-- **The accounting, at a slot of the rest, renamed.** -/
theorem heap_rst {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {σ' : Cfg 𝔸 S W Fml Y}
    {ρ : FinPerm 𝔸} {gL gx : Part 𝔸 W Fml}
    (hPool : BackPool ρ σ x σ') (hTbl : BackTbl ρ gh.Pc σ x σ')
    (hlk : ∀ ℓ, (ρ • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (ρ • ·))
    (hth : ∀ a, (ρ • x.pool).th.val a = (x.pool.th.val a).map (ρ • ·))
    {T : Finset (RIx 𝔸)} {Fr : RIx 𝔸 → W}
    (mem_tgt : ∀ k, k ≠ .env → k ≠ .rest → k ∈ σ'.slots → RIx.tgt k ∈ T)
    (mem_ph : ∀ a ∈ x.pool.th.dom, a ∉ x.priv → a ∉ σ.th.dom → RIx.ph a ∈ T)
    (mem_r0 : RIx.r0 ∈ T)
    (hFtgt : ∀ i, Fr (.tgt i) = (σ'.part gx i).1)
    (hFph : ∀ a, Fr (.ph a) = ((ρ • x.pool).part gL (.ent a)).1)
    (hFr0 : Fr .r0 = ((ρ • x.pool).part gL .rest).1)
    (rl : 𝔸 → Prop) [DecidablePred rl]
    (hrl : ∀ ℓ, rl ℓ ↔ ∃ e0, x.pool.lk.val ℓ = some e0 ∧ (ℓ ∈ x.priv ∨ e0.2.isHeld = false))
    (k : Slot 𝔸) (hkenv : k ≠ .env) (hk : k ∈ (ρ • x.pool).slots) :
    ((ρ • x.pool).part gL k).1 = emp ∨ (LIx.toR gh.Pc x.priv σ.th.dom (.rst k) ∈ T ∧
      RIx.toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl
        (LIx.toR gh.Pc x.priv σ.th.dom (.rst k)) = .rst k ∧
      Fr (LIx.toR gh.Pc x.priv σ.th.dom (.rst k)) = ((ρ • x.pool).part gL k).1) :=
  proof_heap_rst hPool hTbl hlk hth mem_tgt mem_ph mem_r0 hFtgt hFph hFr0 rl hrl k hkenv hk

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- **The accounting, at a slot of the liberal environment of the target.** -/
theorem heap_cover_lib {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D U : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)}
    {x' : LibSt 𝔸 S W Fml Y Q} {gE g₀ : Part 𝔸 W Fml}
    (hLib : BackLib fz U gh.Pc D σ x.env gE x')
    {Sl : Finset (LIx 𝔸)} {Fl : LIx 𝔸 → W}
    (mem_src : ∀ k, k ≠ .env → k ∈ σ.slots → LIx.src k ∈ Sl)
    (mem_old : ∀ k ∈ x.env.pool.slots, LIx.old k ∈ Sl)
    (hFsrc : ∀ i, Fl (.src i) = (σ.part g₀ i).1) (hFold : ∀ i, Fl (.old i) = (x.env.pool.part gE i).1)
    (rl : 𝔸 → Prop) [DecidablePred rl]
    (k : Slot 𝔸) (hkr : k ≠ .rest) (hk : k ∈ x'.pool.slots) :
    (x'.pool.part gE k).1 = emp ∨
      (RIx.toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl (.lib k) ∈ Sl ∧
        LIx.toR gh.Pc x.priv σ.th.dom
          (RIx.toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl (.lib k)) = .lib k ∧
        (x'.pool.part gE k).1 =
          Fl (RIx.toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl (.lib k))) :=
  proof_heap_cover_lib hLib mem_src mem_old hFsrc hFold rl k hkr hk

/-- **The accounting, at a slot of the pool of the target.** -/
theorem heap_cover_tgt {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {σ' : Cfg 𝔸 S W Fml Y}
    {ρ : FinPerm 𝔸} {gL gE g₀ gx : Part 𝔸 W Fml}
    (hPool : BackPool ρ σ x σ') (hTbl : BackTbl ρ gh.Pc σ x σ')
    (hInv : BackInv sem own G gh D σ x gL gE)
    (hlk : ∀ ℓ, (ρ • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (ρ • ·))
    (hth : ∀ a, (ρ • x.pool).th.val a = (x.pool.th.val a).map (ρ • ·))
    {Sl : Finset (LIx 𝔸)} {Fl : LIx 𝔸 → W}
    (mem_src : ∀ k, k ≠ .env → k ∈ σ.slots → LIx.src k ∈ Sl)
    (mem_rst : ∀ k, k ≠ .env → k ∈ (ρ • x.pool).slots → LIx.rst k ∈ Sl)
    (hFsrc : ∀ i, Fl (.src i) = (σ.part g₀ i).1)
    (hFrst : ∀ i, Fl (.rst i) = ((ρ • x.pool).part gL i).1)
    (rl : 𝔸 → Prop) [DecidablePred rl]
    (hrl : ∀ ℓ, rl ℓ ↔ ∃ e0, x.pool.lk.val ℓ = some e0 ∧ (ℓ ∈ x.priv ∨ e0.2.isHeld = false))
    (k : Slot 𝔸) (hke : k ≠ .env) (hkr : k ≠ .rest) (hk : k ∈ σ'.slots) :
    (σ'.part gx k).1 = emp ∨
      (RIx.toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl (.tgt k) ∈ Sl ∧
        LIx.toR gh.Pc x.priv σ.th.dom
          (RIx.toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl (.tgt k)) = .tgt k ∧
        (σ'.part gx k).1 =
          Fl (RIx.toL gh.Pc x.priv x.env.pool.pool.dom x.pool.th.dom σ.th.dom rl (.tgt k))) :=
  proof_heap_cover_tgt hPool hTbl hInv hlk hth mem_src mem_rst hFsrc hFrst rl hrl k hke hkr hk

/-- **The heap equation.**  `cc` is the product of the parts of the pool of the source without the part of
the lazy environment, and `z'` the whole of the target: the pool of the rest beside the liberal
environment.  The state of the model of `z'` is that of `cc` joined with that of the lazy side, renamed
by the bindings to come.  The pool of the source has no result. -/
theorem back_heap_eq {gh : BkGh 𝔸} {D U : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {pre : List (𝔸 × 𝔸)}
    (hP : Proph pre x) (hPool : BackPool (bdPerm pre) σ x σ')
    (hTbl : BackTbl (bdPerm pre) gh.Pc σ x σ')
    (hLib : BackLib fz U gh.Pc D σ x.env (E.part x.env.env) x')
    (hInv : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env)
      (E.part x.env.env))
    (hout : σ.out = FMap.empty) {g₀ cc z' : Part 𝔸 W Fml}
    (hcc : BigJoin (σ.part g₀) (σ.slots.erase .env) cc)
    (hz' : BigJoin (σ'.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x')) σ'.slots z') :
    Join cc.1 (bdPerm pre • x.prod.1) z'.1 :=
  proof_back_heap_eq hP hPool hTbl hLib hInv hout hcc hz'

end SSA.V35c1ddb8.SC.Pool
