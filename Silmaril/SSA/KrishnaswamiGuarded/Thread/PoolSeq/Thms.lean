module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSeq.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolRename.Thms
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.Thread.PoolSeq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSeq.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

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

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
/-- The state of `E` is the same in the two readings. -/
theorem FRelOf.q_eq {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (h : FRelOf sem E I d u v) :
    v.2.2.2.2 = u.2.2 :=
  FRelOf.proof_q_eq h

omit [Nominal 𝔸 Z] in
/-- The state of `E` is the same in the two readings. -/
theorem FRelRev.q_eq_via_sound {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (h : FRelGood M sem E d u v) :
    v.2.2.2.2 = u.2.2 :=
  FRelOf.q_eq h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
/-- A pool that goes on, with no thread: the pool beside the environment that goes on has no thread
and no result, and it is the reading of that pool only. -/
theorem FRelOf.end_inv {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop}
    {D' D₁ : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {q' : E.Q}
    {σ₁ : Cfg 𝔸 S W Fml Z} {x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (h : FRelOf sem E I d (D', σ', q') (D₁, σ₁, x')) (he : σ'.pool.dom = ∅) :
    σ₁.pool.dom = ∅ ∧
      ∀ (D₂ : Finset 𝔸) (u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q),
        BRel sem E d (D₂, σ₁, x') u₂ → u₂.2 = (σ', q') :=
  FRelOf.proof_end_inv h he

omit [Nominal 𝔸 Z] in
/-- A pool that goes on, with no thread, for a good pool. -/
theorem FRelRev.end_inv_via_sound {D' D₁ : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {q' : E.Q}
    {σ₁ : Cfg 𝔸 S W Fml Z} {x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (h : FRelGood M sem E d (D', σ', q') (D₁, σ₁, x')) (he : σ'.pool.dom = ∅) :
    σ₁.pool.dom = ∅ ∧
      ∀ (D₂ : Finset 𝔸) (u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q),
        BRel sem E d (D₂, σ₁, x') u₂ → u₂.2 = (σ', q') :=
  FRelOf.end_inv h he

end Resume

/-! ## Two pools in the order, beside every environment that goes on -/

section Core

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D : Finset 𝔸}
  {σ₁ σ₁' : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
  {u u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

omit [Nominal 𝔸 Z] in
/-- A run of the pool that goes on after `σ₁`, to a state of `E`, is one of the pool that goes on
after `σ₁'`. -/
theorem seq_reach_via_sound (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hR : FRelOf sem E (Sound M sem E) d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach u u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ u₂'.2.2 = u'.2.2 :=
  proof_seq_reach_via_sound hW hM hle hR hB hr

omit [Nominal 𝔸 Z] in
/-- A run of the pool that goes on after `σ₁`, which ends with no thread, is one of the pool that
goes on after `σ₁'`. -/
theorem seq_ends_via_sound (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hR : FRelOf sem E (Sound M sem E) d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {q' : E.Q}
    (hr : (sys M sem E).Reach u (D', σ', q')) (he : σ'.pool.dom = ∅) :
    ∃ D'', (sys M sem E).Reach u₂ (D'', σ', q') :=
  proof_seq_ends_via_sound hW hM hle hR hB hr he

omit [Nominal 𝔸 Z] in
/-- An infinite run of the pool that goes on after `σ₁` is one of the pool that goes on after
`σ₁'`. -/
theorem seq_infs_via_sound (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hR : FRelOf sem E (Sound M sem E) d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    (hi : (sys M sem E).Inf u) : (sys M sem E).Inf u₂ :=
  proof_seq_infs_via_sound hW hM hle hR hB hi

omit [Nominal 𝔸 Z] in
/-- A divergence of the pool that goes on after `σ₁`, after a run to a state of `E` in `F`, is one of the
pool that goes on after `σ₁'`: when no move of `E` is marked, and `E` has no move from a state in `F`. -/
theorem seq_div_via_sound (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (F : E.Q → Prop)
    (hle : PoolLe M sem (E.resume M sem d F) D σ₁ σ₁' x)
    (hR : FRelOf sem E (Sound M sem E) d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach u u') (hFu : F u'.2.2)
    (hd : (sys M sem E).Div u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ F u₂'.2.2 ∧ (sys M sem E).Div u₂' :=
  proof_seq_div_via_sound hW hM F hle hR hB hmk hstuck hr hFu hd

end Core

/-! ## (P4), sequencing on the left -/

section Left

variable {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R Z}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
/-- **The start.**  The pool of the one thread `c ; d` beside `E` is the pool of `c` beside the environment that
goes on, with no thread yet; and so for every `c'`. -/
theorem seq_start_via_sound {E : Env 𝔸 W Fml Y} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (htD : t ∈ D)
    (hF : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q)) :
    ∃ g₁ : Part 𝔸 W Fml,
      BigJoin (((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil).part (E.part q))
        ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil).slots g₁ ∧
      Fits sem (Cfg.one T t c p o) g₁ ∧
      (∀ I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop, I (D, Cfg.one T t (Tree.bind c d) p o, q) →
        FRelOf sem E I d (D, Cfg.one T t (Tree.bind c d) p o, q)
          (D, Cfg.one T t c p o, ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil,
            g₁, q))) ∧
      ∀ c' : Tree (thrSigF 𝔸 Fml S).R Z,
        BRel sem E d (D, Cfg.one T t c' p o,
          ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil, g₁, q))
          (D, Cfg.one T t (Tree.bind c' d) p o, q) :=
  proof_seq_start_via_sound htD hF

/-- **Sequencing on the left, as an order between pools, with the invariant.**  If `c'` shows what `c`
shows at `p`, and the names known support `d`, `c ; d` and `c' ; d`, the pool of the one thread `c ; d` is
below the pool of `c' ; d`, beside an environment with which no run of the pool of `c ; d` comes to a
fault (`Sound`).  Nothing is asked of `c' ; d` but its names. -/
theorem ShowsLe.bind_left_poolLe (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (h : ShowsLe M sem D c c' p)
    (hsup : Supports (↑D : Set 𝔸) (Tree.bind c d)) (hsup' : Supports (↑D : Set 𝔸) (Tree.bind c' d))
    {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸} {q : E.Q} {t : 𝔸}
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q))
    (hG : Sound M sem E (D₁, Cfg.one T t (Tree.bind c d) p o, q)) :
    PoolLe M sem E D₁ (Cfg.one T t (Tree.bind c d) p o) (Cfg.one T t (Tree.bind c' d) p o) q :=
  ShowsLe.proof_bind_left_poolLe hW hM hE hI hsem hd hsd h hsup hsup' hD hK hF hG

/-- **(P4), sequencing on the left: `c ; d ≤ c' ; d`.**  If `c ≤ c'` at `p`, the names known support `d`, and
`c ; d` and `c' ; d` are safe with `p`, for `Sp` at `stop`, then `c ; d ≤ c' ; d` at `p`, for a thread that may stop
with a part of `Sp`. -/
theorem LeRev.bind_left_via_sound (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (h : LeRev M sem D c c' p)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.bind c d) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.bind c' d) p) :
    LeSRev M sem Sp D (Tree.bind c d) (Tree.bind c' d) p :=
  ⟨hs, hs', showsLeS_iff.2 fun _ _ D₁ q t T o hD hK hSp hF =>
    ShowsLe.bind_left_poolLe hW hM hE hI hsem hd hsd h.shows hs.supports hs'.supports hD hK hF
      (GoodRev.sound (u := (D₁, Cfg.one T t (Tree.bind c d) p o, q)) (good_one_of_safeDRev hs hD hSp hF))⟩

end Left

end Pool

end SSA
