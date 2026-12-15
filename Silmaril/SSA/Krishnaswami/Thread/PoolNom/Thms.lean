module

public import Silmaril.SSA.Krishnaswami.Thread.PoolNom.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolNom

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolNom.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace FMap

variable {𝔸 : Type*} {β : Type*} [MulAction (FinPerm 𝔸) β]

variable {s : Set 𝔸} {m : FMap 𝔸 β} {a : 𝔸} {b : β}

variable [DecidableEq 𝔸]

variable [Infinite 𝔸]

/-- A support of a map has its domain. -/
theorem dom_subset_of_supports {s : Finset 𝔸} (h : Supports (↑s : Set 𝔸) m) : m.dom ⊆ s :=
  proof_dom_subset_of_supports h

/-- A support of a map supports its cells. -/
theorem supports_val {s : Finset 𝔸} (h : Supports (↑s : Set 𝔸) m) (e : m.val a = some b) :
    Supports (↑s : Set 𝔸) b :=
  proof_supports_val h e

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- The cell of a map at a name, from the cell of the permuted map. -/
theorem val_of_smul_val {π : FinPerm 𝔸} {m : FMap 𝔸 β} {a : 𝔸} {b : β}
    (e : (π • m).val a = some b) : m.val (π⁻¹ a) = some (π⁻¹ • b) :=
  proof_val_of_smul_val e

end FMap

/-- The product of the permuted parts, over the permuted set. -/
theorem BigJoin.smul {𝔸 : Type*} {L : Type*} [NomSepAlg 𝔸 L] {ι : Type*} [DecidableEq ι]
    (π : FinPerm 𝔸) {f f' : ι → L} {φ : ι → ι} (hφ : Function.Injective φ)
    (hf : ∀ i, f' (φ i) = π • f i) {s : Finset ι} {x : L} (h : BigJoin f s x) :
    BigJoin f' (s.image φ) (π • x) :=
  BigJoin.proof_smul π hφ hf h

section Opt

variable {𝔸 : Type*} {A : Type*} [Nominal 𝔸 A]

variable [DecidableEq 𝔸] [Infinite 𝔸]

theorem supp_none : supp (𝔸 := 𝔸) (none : Option A) = ∅ :=
  proof_supp_none

theorem supp_some (x : A) : supp (𝔸 := 𝔸) (some x) = supp x :=
  proof_supp_some x

end Opt

namespace Pool

section Tables

variable {𝔸 : Type u} {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]

/-- The id that a node makes, permuted. -/
theorem Lbl.new_smul (π : FinPerm 𝔸) (l : Lbl 𝔸 W Fml) :
    (π • l).new = l.new.map π.toEmbedding :=
  Lbl.proof_new_smul π l

/-- The name that a node makes, permuted. -/
theorem Lbl.made_smul (π : FinPerm 𝔸) (l : Lbl 𝔸 W Fml) :
    (π • l).made = l.made.map π.toEmbedding := by
  cases l <;> simp [Lbl.made]

variable {X : Type u}

/-- The name that a move makes, permuted. -/
theorem MvLbl.made_smul [SMul (FinPerm 𝔸) X] (π : FinPerm 𝔸) (l : MvLbl 𝔸 W Fml X) :
    (π • l).made = l.made.map π.toEmbedding := by
  cases l with
  | node l => exact Lbl.made_smul π l
  | _ => rfl

variable [DecidableEq 𝔸]

theorem Tbl.smul_thIns (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (a : 𝔸)
    (e : Fml × ThrE (Part 𝔸 W Fml)) : π • T.thIns a e = (π • T).thIns (π a) (π • e) :=
  Tbl.proof_smul_thIns π T a e

theorem Tbl.smul_thDel (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (a : 𝔸) :
    π • T.thDel a = (π • T).thDel (π a) :=
  Tbl.proof_smul_thDel π T a

theorem Tbl.smul_lkIns (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (ℓ : 𝔸)
    (e : Fml × LockE (Part 𝔸 W Fml)) : π • T.lkIns ℓ e = (π • T).lkIns (π ℓ) (π • e) :=
  Tbl.proof_smul_lkIns π T ℓ e

theorem Tbl.smul_lkDel (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (ℓ : 𝔸) :
    π • T.lkDel ℓ = (π • T).lkDel (π ℓ) :=
  Tbl.proof_smul_lkDel π T ℓ

end Tables

section Cfg

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

@[simp] theorem Cfg.smul_toTbl (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) :
    (π • σ).toTbl = π • σ.toTbl :=
  Cfg.proof_smul_toTbl π σ

@[simp] theorem Cfg.smul_pool (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) :
    (π • σ).pool = π • σ.pool :=
  Cfg.proof_smul_pool π σ

@[simp] theorem Cfg.smul_tok (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) :
    (π • σ).tok = π • σ.tok :=
  Cfg.proof_smul_tok π σ

@[simp] theorem Cfg.smul_out (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) :
    (π • σ).out = π • σ.out :=
  Cfg.proof_smul_out π σ

@[simp] theorem Cfg.smul_rest (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) :
    (π • σ).rest = π • σ.rest :=
  Cfg.proof_smul_rest π σ

theorem Cfg.smul_mk (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml)
    (pool : FMap 𝔸 (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml)) (tok : FMap 𝔸 Fml)
    (out : FMap 𝔸 (X × Part 𝔸 W Fml)) (rest : Part 𝔸 W Fml) :
    π • (⟨T, pool, tok, out, rest⟩ : Cfg 𝔸 S W Fml X) =
      ⟨π • T, π • pool, π • tok, π • out, π • rest⟩ := rfl

theorem Cfg.smul_withTbl (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (T : Tbl 𝔸 W Fml) :
    π • σ.withTbl T = (π • σ).withTbl (π • T) :=
  Cfg.proof_smul_withTbl π σ T

theorem Cfg.smul_setThr (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (t : 𝔸)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    π • σ.setThr t c p = (π • σ).setThr (π t) (π • c) (π • p) :=
  Cfg.proof_smul_setThr π σ t c p

theorem Cfg.smul_dropThr (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) :
    π • σ.dropThr t = (π • σ).dropThr (π t) :=
  Cfg.proof_smul_dropThr π σ t

theorem Cfg.smul_setTok (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (a : 𝔸) (Q : Fml) :
    π • σ.setTok a Q = (π • σ).setTok (π a) (π • Q) :=
  Cfg.proof_smul_setTok π σ a Q

theorem Cfg.smul_dropTok (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (a : 𝔸) :
    π • σ.dropTok a = (π • σ).dropTok (π a) :=
  Cfg.proof_smul_dropTok π σ a

theorem Cfg.smul_putTok (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (a : 𝔸) (o : Option Fml) :
    π • σ.putTok a o = (π • σ).putTok (π a) (π • o) := by
  cases o with
  | none => exact Cfg.smul_dropTok π σ a
  | some Q => exact Cfg.smul_setTok π σ a Q

/-- The run token of a thread, in a renamed pool. -/
theorem Cfg.smul_tok_val (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) :
    π • σ.tok.val t = (π • σ).tok.val (π t) :=
  Cfg.proof_smul_tok_val π σ t

theorem Cfg.smul_putOut (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) (x : X)
    (p : Part 𝔸 W Fml) : π • σ.putOut t x p = (π • σ).putOut (π t) (π • x) (π • p) :=
  Cfg.proof_smul_putOut π σ t x p

theorem Cfg.smul_dropOut (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) :
    π • σ.dropOut t = (π • σ).dropOut (π t) :=
  Cfg.proof_smul_dropOut π σ t

theorem Cfg.smul_setRest (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (r : Part 𝔸 W Fml) :
    π • σ.setRest r = (π • σ).setRest (π • r) :=
  Cfg.proof_smul_setRest π σ r

/-- The slots of the permuted pool. -/
theorem Cfg.mem_slots_smul {π : FinPerm 𝔸} {σ : Cfg 𝔸 S W Fml X} {i : Slot 𝔸} :
    π • i ∈ (π • σ).slots ↔ i ∈ σ.slots :=
  Cfg.proof_mem_slots_smul

theorem Cfg.slots_smul (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) :
    (π • σ).slots = σ.slots.image (π • ·) :=
  Cfg.proof_slots_smul π σ

variable [Infinite 𝔸]

/-- A permutation of a run token, or of none. -/
theorem smul_optTok (π : FinPerm 𝔸) (t : 𝔸) (o : Option Fml) :
    π • optTok W t o = optTok W (π t) (π • o) := by
  cases o with
  | none => exact NomSepAlg.smul_emp π
  | some Q => exact smul_runTok π t Q

/-- The part at the permuted slot of the permuted pool. -/
theorem Cfg.part_smul (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (g : Part 𝔸 W Fml) (i : Slot 𝔸) :
    (π • σ).part (π • g) (π • i) = π • σ.part g i :=
  Cfg.proof_part_smul π σ g i

/-- The product of the parts of the permuted pool. -/
theorem Cfg.prod_smul (π : FinPerm 𝔸) {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    {s : Finset (Slot 𝔸)} (h : BigJoin (σ.part g) s z) :
    BigJoin ((π • σ).part (π • g)) (s.image (π • ·)) (π • z) :=
  Cfg.proof_prod_smul π h

omit [Infinite 𝔸] in
/-- The entry of a thread at a node, permuted. -/
theorem Cfg.pool_smul_node (π : FinPerm 𝔸) {σ : Cfg 𝔸 S W Fml X} {t : 𝔸}
    {k : (thrSigF 𝔸 Fml S).Kind} {v : (thrSigF 𝔸 Fml S).Arg k}
    {κ : (thrSigF 𝔸 Fml S).Ret k → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨k, v⟩ κ, p)) :
    (π • σ).pool.val (π t)
      = some (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨k, π • v⟩ (fun r => π • κ (π⁻¹ • r)), π • p) :=
  Cfg.proof_pool_smul_node π ht

end Cfg

/-! ## Equivariance -/

section Equivariance

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- What a node does to the table is equivariant. -/
theorem TAct.smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') : TAct sem (π • T) (π • p) (π • l) (π • T') (π • p') :=
  TAct.proof_smul hsem π h

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A node that is not a `fork` or a `stop`, permuted, is not one. -/
theorem Lbl.plain_smul (π : FinPerm 𝔸) {l : Lbl 𝔸 W Fml} (h : l.plain) : (π • l).plain :=
  Lbl.proof_plain_smul π h

/-- What a node of the environment does is equivariant. -/
theorem EAct.smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : EAct sem T p l T' p') : EAct sem (π • T) (π • p) (π • l) (π • T') (π • p') :=
  EAct.proof_smul hsem π h

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- The tokens agree with the permuted table. -/
theorem Tbl.Agree.smul (π : FinPerm 𝔸) {T : Tbl 𝔸 W Fml} {z : Part 𝔸 W Fml} (h : T.Agree z) :
    (π • T).Agree (π • z) :=
  Tbl.Agree.proof_smul π h

/-- A good table, permuted, is good. -/
theorem Tbl.Good.smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {T : Tbl 𝔸 W Fml} (h : T.Good sem) : (π • T).Good sem :=
  Tbl.Good.proof_smul hsem π h

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- A pool that fits, permuted, fits. -/
theorem FitsAt.smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} (h : FitsAt sem σ g z) :
    FitsAt sem (π • σ) (π • g) (π • z) :=
  FitsAt.proof_smul hsem π h

theorem Fits.smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} (h : Fits sem σ g) :
    Fits sem (π • σ) (π • g) := by
  obtain ⟨z, hz⟩ := h
  exact ⟨π • z, hz.smul hsem π⟩

variable {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.cast {σ σ' σ'' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N B' N' : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hB : B = B') (hN : N = N') (hσ : σ' = σ'') :
    Step M sem σ g t B' N' σ'' :=
  Step.proof_cast h hB hN hσ

/-- A step of a thread is equivariant. -/
theorem Step.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') :
    Step M sem (π • σ) (π • g) (π t) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • σ') :=
  Step.proof_smul hE hsem π h

/-- A move of the environment is equivariant. -/
theorem Move.smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') : Move sem (π • σ) (π • g) (π • l) (π • σ') (π • g') :=
  Move.proof_smul hsem π h

end Equivariance

/-! ## The names of a pool -/

section Names

variable {𝔸 : Type u}

theorem supports_map_iff {A L : Type*} [MulAction (FinPerm 𝔸) A] [MulAction (FinPerm 𝔸) L]
    {f : A → L} (hf : Function.Injective f) (he : ∀ (π : FinPerm 𝔸) x, π • f x = f (π • x))
    {s : Set 𝔸} {x : A} : Supports s (f x) ↔ Supports s x :=
  proof_supports_map_iff hf he

theorem supports_pair {A B : Type*} [MulAction (FinPerm 𝔸) A] [MulAction (FinPerm 𝔸) B]
    {s : Set 𝔸} {x : A} {y : B} (hx : Supports s x) (hy : Supports s y) : Supports s (x, y) :=
  proof_supports_pair hx hy

variable [DecidableEq 𝔸] [Infinite 𝔸]

theorem supports_iff_supp {A : Type*} [Nominal 𝔸 A] {s : Finset 𝔸} {x : A} :
    Supports (↑s : Set 𝔸) x ↔ supp x ⊆ s :=
  proof_supports_iff_supp

variable {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- A finite set supports a label exactly if it has its names. -/
theorem Lbl.supports_iff {s : Finset 𝔸} {l : Lbl 𝔸 W Fml} :
    Supports (↑s : Set 𝔸) l ↔ l.names ⊆ s :=
  Lbl.proof_supports_iff

/-- A finite set supports the label of a move exactly if it has its names. -/
theorem MvLbl.supports_iff [Nominal 𝔸 X] {s : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} :
    Supports (↑s : Set 𝔸) l ↔ l.names ⊆ s :=
  MvLbl.proof_supports_iff

/-- The names that the pool gives are names of the label. -/
theorem MvLbl.given_subset_names [Nominal 𝔸 X] (l : MvLbl 𝔸 W Fml X) : l.given ⊆ l.names :=
  MvLbl.proof_given_subset_names l

/-! ### Tables -/

omit [Infinite 𝔸] in
theorem Tbl.supports_iff {s : Set 𝔸} {T : Tbl 𝔸 W Fml} :
    Supports s T ↔ Supports s T.lk ∧ Supports s T.th :=
  Tbl.proof_supports_iff

section TblOps

variable {s : Set 𝔸} {T : Tbl 𝔸 W Fml} {a : 𝔸}

omit [Infinite 𝔸] in
theorem Tbl.supports_thIns {e : Fml × ThrE (Part 𝔸 W Fml)} (h : Supports s T) (ha : a ∈ s)
    (he : Supports s e) : Supports s (T.thIns a e) :=
  Tbl.proof_supports_thIns h ha he

omit [Infinite 𝔸] in
theorem Tbl.supports_thDel (h : Supports s T) (ha : a ∈ s) : Supports s (T.thDel a) :=
  Tbl.proof_supports_thDel h ha

omit [Infinite 𝔸] in
theorem Tbl.supports_lkIns {e : Fml × LockE (Part 𝔸 W Fml)} (h : Supports s T) (ha : a ∈ s)
    (he : Supports s e) : Supports s (T.lkIns a e) :=
  Tbl.proof_supports_lkIns h ha he

omit [Infinite 𝔸] in
theorem Tbl.supports_lkDel (h : Supports s T) (ha : a ∈ s) : Supports s (T.lkDel a) :=
  Tbl.proof_supports_lkDel h ha

end TblOps

/-- A support of a table has the id of a thread of it, the names of its formula, and supports
its state. -/
theorem Tbl.supports_th {s : Finset 𝔸} {T : Tbl 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    {e : ThrE (Part 𝔸 W Fml)} (h : Supports (↑s : Set 𝔸) T) (ht : T.th.val a = some (Q, e)) :
    a ∈ s ∧ supp Q ⊆ s ∧ Supports (↑s : Set 𝔸) e :=
  Tbl.proof_supports_th h ht

/-- A support of a table has a lock of it, the names of its formula, and supports its state. -/
theorem Tbl.supports_lk {s : Finset 𝔸} {T : Tbl 𝔸 W Fml} {ℓ : 𝔸} {R : Fml}
    {e : LockE (Part 𝔸 W Fml)} (h : Supports (↑s : Set 𝔸) T) (ht : T.lk.val ℓ = some (R, e)) :
    ℓ ∈ s ∧ supp R ⊆ s ∧ Supports (↑s : Set 𝔸) e :=
  Tbl.proof_supports_lk h ht

theorem ThrE.supp_of_stopped {s : Finset 𝔸} {p : Part 𝔸 W Fml}
    (h : Supports (↑s : Set 𝔸) (ThrE.stopped p)) : supp p ⊆ s :=
  ThrE.proof_supp_of_stopped h

theorem LockE.supp_of_free {s : Finset 𝔸} {p : Part 𝔸 W Fml}
    (h : Supports (↑s : Set 𝔸) (LockE.free p)) : supp p ⊆ s :=
  LockE.proof_supp_of_free h

theorem ThrE.supports_stopped {s : Finset 𝔸} {p : Part 𝔸 W Fml} (h : supp p ⊆ s) :
    Supports (↑s : Set 𝔸) (ThrE.stopped p) :=
  ThrE.proof_supports_stopped h

theorem LockE.supports_free {s : Finset 𝔸} {p : Part 𝔸 W Fml} (h : supp p ⊆ s) :
    Supports (↑s : Set 𝔸) (LockE.free p) :=
  LockE.proof_supports_free h

/-! ### What a node does to the table -/

/-- The part after a node has the names of the part before and of the label. -/
theorem TAct.supp_part (hW : NomSepAlg.W1 𝔸 W) {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml}
    {l : Lbl 𝔸 W Fml} (h : TAct sem T p l T' p') : supp p' ⊆ supp p ∪ l.names :=
  TAct.proof_supp_part hW h

/-- The names of the label of a node are those of the node itself, of the part, and those that
the table gives. -/
theorem TAct.names_subset (hW : NomSepAlg.W1 𝔸 W) {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml}
    {l : Lbl 𝔸 W Fml} (h : TAct sem T p l T' p') : l.names ⊆ l.head ∪ supp p ∪ l.given :=
  TAct.proof_names_subset hW h

/-- What the table gives at a node are names of the table. -/
theorem TAct.given_subset {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {s : Finset 𝔸} (h : TAct sem T p l T' p') (hT : Supports (↑s : Set 𝔸) T) : l.given ⊆ s :=
  TAct.proof_given_subset h hT

/-- A support of the table that has the names of the label supports the table after the node. -/
theorem TAct.supports_tbl {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {s : Finset 𝔸} (h : TAct sem T p l T' p') (hT : Supports (↑s : Set 𝔸) T)
    (hl : l.names ⊆ s) : Supports (↑s : Set 𝔸) T' :=
  TAct.proof_supports_tbl h hT hl

/-- What the pool gives at a node of the environment is in a support of the table. -/
theorem EAct.given_subset {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {s : Finset 𝔸} (h : EAct sem T p l T' p') (hT : Supports (↑s : Set 𝔸) T) : l.given ⊆ s :=
  EAct.proof_given_subset h hT

/-- A support of the table that has the names of the label supports the table after a node of
the environment. -/
theorem EAct.supports_tbl {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {s : Finset 𝔸} (h : EAct sem T p l T' p') (hT : Supports (↑s : Set 𝔸) T)
    (hl : l.names ⊆ s) : Supports (↑s : Set 𝔸) T' :=
  EAct.proof_supports_tbl h hT hl

/-! ### Pools -/

section CfgNames

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A support of a node supports its argument. -/
theorem _root_.SSA.Tree.supports_node_arg {s : Set 𝔸} {k : S.Kind} {v : S.Arg k}
    {κ : S.Ret k → Tree S.R X} (h : Supports s (Tree.node (R := S.R) ⟨k, v⟩ κ)) :
    Supports s v :=
  _root_.SSA.Tree.proof_supports_node_arg h

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A support of `ret x` supports `x`. -/
theorem _root_.SSA.Tree.supports_of_ret {s : Set 𝔸} {x : X}
    (h : Supports s (Tree.ret x : Tree S.R X)) : Supports s x :=
  _root_.SSA.Tree.proof_supports_of_ret h

theorem mem_of_supports_name {s : Finset 𝔸} {a : 𝔸} (h : Supports (↑s : Set 𝔸) a) : a ∈ s :=
  proof_mem_of_supports_name h

omit [Infinite 𝔸] in
theorem Cfg.supports_iff {s : Set 𝔸} {σ : Cfg 𝔸 S W Fml X} :
    Supports s σ ↔
      Supports s σ.toTbl ∧ Supports s σ.pool ∧ Supports s σ.out ∧ Supports s σ.rest ∧
        Supports s σ.tok :=
  Cfg.proof_supports_iff

section CfgOps

variable {s : Set 𝔸} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸}

omit [Infinite 𝔸] in
theorem Cfg.supports_tbl (h : Supports s σ) : Supports s σ.toTbl :=
  Cfg.proof_supports_tbl h

omit [Infinite 𝔸] in
theorem Cfg.supports_withTbl {T : Tbl 𝔸 W Fml} (h : Supports s σ) (hT : Supports s T) :
    Supports s (σ.withTbl T) :=
  Cfg.proof_supports_withTbl h hT

omit [Infinite 𝔸] in
theorem Cfg.supports_setThr {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : Supports s σ) (ht : t ∈ s) (hc : Supports s c) (hp : Supports s p) :
    Supports s (σ.setThr t c p) :=
  Cfg.proof_supports_setThr h ht hc hp

omit [Infinite 𝔸] in
theorem Cfg.supports_dropThr (h : Supports s σ) (ht : t ∈ s) : Supports s (σ.dropThr t) :=
  Cfg.proof_supports_dropThr h ht

omit [Infinite 𝔸] in
theorem Cfg.supports_setTok {Q : Fml} (h : Supports s σ) (ht : t ∈ s) (hQ : Supports s Q) :
    Supports s (σ.setTok t Q) :=
  Cfg.proof_supports_setTok h ht hQ

omit [Infinite 𝔸] in
theorem Cfg.supports_putTok {o : Option Fml} (h : Supports s σ) (ht : t ∈ s)
    (ho : Supports s o) : Supports s (σ.putTok t o) := fun π hπ => by
  rw [Cfg.smul_putTok, h π hπ, hπ t ht, ho π hπ]

omit [Infinite 𝔸] in
theorem Cfg.supports_dropTok (h : Supports s σ) (ht : t ∈ s) : Supports s (σ.dropTok t) :=
  Cfg.proof_supports_dropTok h ht

omit [Infinite 𝔸] in
theorem Cfg.supports_putOut {x : X} {p : Part 𝔸 W Fml} (h : Supports s σ) (ht : t ∈ s)
    (hx : Supports s x) (hp : Supports s p) : Supports s (σ.putOut t x p) :=
  Cfg.proof_supports_putOut h ht hx hp

omit [Infinite 𝔸] in
theorem Cfg.supports_dropOut (h : Supports s σ) (ht : t ∈ s) : Supports s (σ.dropOut t) :=
  Cfg.proof_supports_dropOut h ht

omit [Infinite 𝔸] in
theorem Cfg.supports_setRest {r : Part 𝔸 W Fml} (h : Supports s σ) (hr : Supports s r) :
    Supports s (σ.setRest r) :=
  Cfg.proof_supports_setRest h hr

end CfgOps

variable {s : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸}

/-- A support of a pool has the id of a thread of it, supports its tree, and has the names of
its part. -/
theorem Cfg.supports_thr {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : Supports (↑s : Set 𝔸) σ) (ht : σ.pool.val t = some (c, p)) :
    t ∈ s ∧ Supports (↑s : Set 𝔸) c ∧ supp p ⊆ s :=
  Cfg.proof_supports_thr h ht

/-- A support of a pool has the id of a result in its outbox, and the names of the result and of
its part. -/
theorem Cfg.supports_out {x : X} {p : Part 𝔸 W Fml}
    (h : Supports (↑s : Set 𝔸) σ) (ht : σ.out.val t = some (x, p)) :
    t ∈ s ∧ supp x ⊆ s ∧ supp p ⊆ s :=
  Cfg.proof_supports_out h ht

theorem Cfg.supp_rest (h : Supports (↑s : Set 𝔸) σ) : supp σ.rest ⊆ s :=
  Cfg.proof_supp_rest h

/-- A support of a pool has the id of a thread with a run token, and the names of the formula of
the token. -/
theorem Cfg.supports_tok {Q : Fml} (h : Supports (↑s : Set 𝔸) σ) (ht : σ.tok.val t = some Q) :
    t ∈ s ∧ supp Q ⊆ s :=
  Cfg.proof_supports_tok h ht

/-- The names of the run token of a thread are in a support of the pool. -/
theorem Cfg.supp_tokPart (h : Supports (↑s : Set 𝔸) σ) : supp (σ.tokPart t) ⊆ s :=
  Cfg.proof_supp_tokPart h

/-- The names of the formula of the run token of a thread are in a support of the pool. -/
theorem Cfg.supp_tok_val (h : Supports (↑s : Set 𝔸) σ) : supp (σ.tok.val t) ⊆ s :=
  Cfg.proof_supp_tok_val h

/-- The ids of a pool are in a support of it. -/
theorem Cfg.ids_subset (h : Supports (↑s : Set 𝔸) σ) : σ.pool.dom ∪ σ.out.dom ⊆ s :=
  Finset.union_subset (FMap.dom_subset_of_supports (Cfg.supports_iff.1 h).2.1)
    (FMap.dom_subset_of_supports (Cfg.supports_iff.1 h).2.2.1)

variable {M : Machine 𝔸 S W}

/-- The pool after a node of a thread: a support of the pool before, with the names of the node
itself and what the table gives, supports it. -/
theorem supports_node_step (hW : NomSepAlg.W1 𝔸 W) {s' : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml} (hss : s ⊆ s') (hσ : Supports (↑s : Set 𝔸) σ)
    (ht : σ.pool.val t = some (c, p)) (hact : TAct sem σ.toTbl p l T' p') (hh : l.head ⊆ s')
    (hg : l.given ⊆ s') (hc' : Supports (↑s' : Set 𝔸) c') :
    Supports (↑s' : Set 𝔸) ((σ.withTbl T').setThr t c' p') :=
  proof_supports_node_step hW hss hσ ht hact hh hg hc'

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The names that a step makes are among those that the thread learns. -/
theorem Step.made_subset {g : Part 𝔸 W Fml} {B N : Finset 𝔸} (h : Step M sem σ g t B N σ') :
    B ⊆ N :=
  Step.proof_made_subset h

/-- **The names of a pool after a step.**  A support of the pool, with the names that the thread
has learnt, supports the pool after the step. -/
theorem Step.supports (hW : NomSepAlg.W1 𝔸 W) {g : Part 𝔸 W Fml} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hσ : Supports (↑s : Set 𝔸) σ) :
    Supports (↑(s ∪ N) : Set 𝔸) σ' :=
  Step.proof_supports hW h hσ

/-- The names that the pool gives in a move are names of the pool. -/
theorem Move.given_subset {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') (hσ : Supports (↑s : Set 𝔸) σ) : l.given ⊆ s :=
  Move.proof_given_subset h hσ

/-- **The names of a pool after a move.**  A support of the pool that has the names of the label
supports the pool after the move. -/
theorem Move.supports {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') (hσ : Supports (↑s : Set 𝔸) σ) (hl : l.names ⊆ s) :
    Supports (↑s : Set 𝔸) σ' :=
  Move.proof_supports h hσ hl

end CfgNames

end Names

end Pool

end SSA
