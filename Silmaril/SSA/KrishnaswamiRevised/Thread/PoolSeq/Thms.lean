module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSeq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolResume.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolEnv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolSeq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSeq.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

/-! ## The runs beside the environment that goes on -/

section Resume

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {F : E.Q → Prop}
  {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}

omit [Nominal 𝔸 Z] in
/-- The state of `E` is the same in the two readings. -/
theorem FRelRev.q_eq {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (h : FRelRev M sem E d u v) :
    v.2.2.2.2 = u.2.2 :=
  FRelRev.proof_q_eq h

omit [Nominal 𝔸 Z] in
/-- A pool that goes on, with no thread: the pool beside the environment that goes on has no thread
and no result, and it is the reading of that pool only. -/
theorem FRelRev.end_inv {D' D₁ : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {q' : E.Q}
    {σ₁ : Cfg 𝔸 S W Fml Z} {x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (h : FRelRev M sem E d (D', σ', q') (D₁, σ₁, x')) (he : σ'.pool.dom = ∅) :
    σ₁.pool.dom = ∅ ∧
      ∀ (D₂ : Finset 𝔸) (u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q),
        BRel sem E d (D₂, σ₁, x') u₂ → u₂.2 = (σ', q') :=
  FRelRev.proof_end_inv h he

end Resume

/-! ## Two pools in the order, beside every environment that goes on -/

section Core

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D : Finset 𝔸}
  {σ₁ σ₁' : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
  {u u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

omit [Nominal 𝔸 Z] in
/-- A run of the pool that goes on after `σ₁`, to a state of `E`, is one of the pool that goes on
after `σ₁'`. -/
theorem seq_reachRev (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hR : FRelRev M sem E d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach u u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ u₂'.2.2 = u'.2.2 :=
  proof_seq_reachRev hW hM hle hR hB hr

omit [Nominal 𝔸 Z] in
/-- A run of the pool that goes on after `σ₁`, which ends with no thread, is one of the pool that
goes on after `σ₁'`. -/
theorem seq_endsRev (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hR : FRelRev M sem E d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {q' : E.Q}
    (hr : (sys M sem E).Reach u (D', σ', q')) (he : σ'.pool.dom = ∅) :
    ∃ D'', (sys M sem E).Reach u₂ (D'', σ', q') :=
  proof_seq_endsRev hW hM hle hR hB hr he

omit [Nominal 𝔸 Z] in
/-- An infinite run of the pool that goes on after `σ₁` is one of the pool that goes on after
`σ₁'`. -/
theorem seq_infsRev (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hR : FRelRev M sem E d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    (hi : (sys M sem E).Inf u) : (sys M sem E).Inf u₂ :=
  proof_seq_infsRev hW hM hle hR hB hi

omit [Nominal 𝔸 Z] in
/-- A divergence of the pool that goes on after `σ₁`, after a run to a state of `E` in `F`, is one of the
pool that goes on after `σ₁'`: when no move of `E` is marked, and `E` has no move from a state in `F`. -/
theorem seq_divRev (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (F : E.Q → Prop)
    (hle : PoolLe M sem (E.resume M sem d F) D σ₁ σ₁' x)
    (hR : FRelRev M sem E d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach u u') (hFu : F u'.2.2)
    (hd : (sys M sem E).Div u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ F u₂'.2.2 ∧ (sys M sem E).Div u₂' :=
  proof_seq_divRev hW hM F hle hR hB hmk hstuck hr hFu hd

end Core

/-! ## (P4), sequencing on the left -/

section Left

variable {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R Z}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}

omit [Nominal 𝔸 Z] in
/-- **The start.**  The pool of the one thread `c ; d` beside `E` is the pool of `c` beside the environment that
goes on, with no thread yet; and so for every `c'`. -/
theorem seq_startRev {E : Env 𝔸 W Fml Y} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (htD : t ∈ D)
    (hF : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q)) :
    ∃ g₁ : Part 𝔸 W Fml,
      BigJoin (((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil).part (E.part q))
        ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil).slots g₁ ∧
      Fits sem (Cfg.one T t c p o) g₁ ∧
      (GoodRev M sem D (Cfg.one T t (Tree.bind c d) p o) (E.part q) →
        FRelRev M sem E d (D, Cfg.one T t (Tree.bind c d) p o, q)
          (D, Cfg.one T t c p o, ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil,
            g₁, q))) ∧
      ∀ c' : Tree (thrSigF 𝔸 Fml S).R Z,
        BRel sem E d (D, Cfg.one T t c' p o,
          ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil, g₁, q))
          (D, Cfg.one T t (Tree.bind c' d) p o, q) :=
  proof_seq_startRev htD hF

/-- **(P4), sequencing on the left: `c ; d ≤ c' ; d`.**  If `c ≤ c'` at `p`, the names known support `d`, and
`c ; d` and `c' ; d` are safe with `p`, for `Sp` at `stop`, then `c ; d ≤ c' ; d` at `p`, for a thread that may stop
with a part of `Sp`. -/
theorem LeRev.bind_left (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (h : LeRev M sem D c c' p)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.bind c d) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.bind c' d) p) :
    LeSRev M sem Sp D (Tree.bind c d) (Tree.bind c' d) p :=
  LeRev.proof_bind_left hW hM hE hI hsem hd hsd h hs hs'

/-- **(P4), sequencing on the left, for `≃`.** -/
theorem EquivRev.bind_left (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (h : EquivRev M sem D c c' p)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.bind c d) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.bind c' d) p) :
    EquivSRev M sem Sp D (Tree.bind c d) (Tree.bind c' d) p :=
  ⟨LeRev.bind_left hW hM hE hI hsem hd hsd h.1 hs hs', LeRev.bind_left hW hM hE hI hsem hd hsd h.2 hs' hs⟩

/-- **(P4), sequencing on the left, with the rule of sequencing.**  Let `c ≤ c'` at `p`, let `c` and `c'` be safe
for `Q`, and let `d z` be safe at each part that they can exit with at the result `z`, for `Sp` at `stop`.
Then `c ; d ≤ c' ; d` at `p`, for a thread that may stop with a part of `Sp`. -/
theorem LeRev.bind_left_of_safeD (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (h : LeRev M sem D c c' p)
    (hc : M.SafeDRev sem Q Sp D c p) (hc' : M.SafeDRev sem Q Sp D c' p)
    (hk : ∀ D' z p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
      (z, p') ∈ Q D' → M.SafeDRev sem (fun _ => Set.univ) Sp D' (d z) p') :
    LeSRev M sem Sp D (Tree.bind c d) (Tree.bind c' d) p :=
  LeRev.bind_left hW hM hE hI hsem hd hsd h (Machine.SafeDRev.bind hd hsd hc hk)
    (Machine.SafeDRev.bind hd hsd hc' hk)

end Left

end Pool

end SSA
