module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyEnd.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolSloppyPush

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyPush.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The push: a link of `≈_T` in front of an infinite run of the pool with exchanges

`push`: a state of the pool with exchanges in which the thread `s` has the tree `c` has an
infinite run; `c` and `c'` are in `≈_T` at the part of `s`.  Then the state in which `s` has the
tree `c'` has an infinite run, with the same budget, knowing more names and with more names for
the threads.

The proof takes the thread `s` in front (`split_until`): the run is a run of the first segment
of `s` beside `E.sloppy`, until `s` is at an end of its first segment.

* If it never is, the run of the segment is infinite, or diverges at a state of `F`
  (`seg_marks_cases`); the segment of `c'` has such a run, by `≈_T` (`seg_inf_link`), and it is a
  run of the pool with exchanges (`merge_sloppy`).
* If it is, the segment of `c'` comes, renamed, to the same pool with `s` at the same exit, or at
  a thread node with a link to that of `c` (`TEq.pool_end_link`); this is a run of the pool with
  exchanges.  The rest of the run of `c`, renamed (`gcatch_inf`), is a run from there
  (`absorb_sim`): the link at the thread node goes in front of the next exchange of `s`
  (`push_junction`).  The names of `s` in the run of `c` that the run of `c'` has not are renamed
  apart, and known from the start (`greserve`), as names of `s` (`kle_sim`).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

/-! ## The invariant and the two relations -/

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- The states `F`, with more names fixed. -/
theorem Env.Marks.mono {G G' : Finset 𝔸} (h : E.Marks F G) (hG : G ⊆ G') : E.Marks F G' :=
  ⟨fun π hπ => h.smul π fun a ha => hπ a (hG ha), h.move, h.mark⟩

/-- The invariant, with more names known, other names for the threads, and another budget. -/
theorem GInv.more {D D' : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {b b' : Option ℕ} {K K' : KMap 𝔸}
    {q : E.Q} (hG : GInv M sem E (D, σ, (b, K, q))) (hD : D ⊆ D')
    (hK : Supports (↑D' : Set 𝔸) K') : GInv M sem E (D', σ, (b', K', q)) :=
  GInv.proof_more hG hD hK

/-- The invariant, with another tree for a thread, safe knowing some of the names known. -/
theorem GInv.setThr {D I : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {x : E.ghost.Q} {s : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hG : GInv M sem E (D, σ, x))
    (hs : σ.pool.val s = some (c, p)) (hc' : M.SafeDRev sem (fun _ => Set.univ) Sp I c' p)
    (hID : I ⊆ D) (hSp : StopOk sem Sp (σ.tok.val s)) :
    GInv M sem E (D, σ.setThr s c' p, x) :=
  GInv.proof_setThr hG hs hc' hID hSp

/-- What the relation of a thread beside `E.sloppy` and the pool with exchanges says. -/
theorem SRel.inv {s : 𝔸} {D₁ : Finset 𝔸} {σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g₁ : Part 𝔸 W Fml} {q : E.Q}
    {b : Option ℕ} {K₂ : KMap 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q}
    (hR : SRel M sem E F s (D₁, σ₁, ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q)) u) :
    ∃ (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (K : KMap 𝔸), u = (D, σ, (b, K, q)) ∧
      Split σ σ₁ σ₂ ∧ GInv M sem E (D, σ, (b, K, q)) ∧ D ⊆ D₁ ∧
      (∀ t, t ≠ s → K₂.get t ⊆ K.get t) ∧
      ∀ c p, σ₁.pool.val s = some (c, p) →
        M.SafeDRev sem (fun _ => Set.univ) (σ₁.stopPost sem s) (K.get s) c p ∧
          supp p ⊆ K.get s :=
  SRel.proof_inv hR

/-! ## The start -/

/-- **The thread `s` in front, at the start.**  The pool is the pool of `s` and the rest side by
side, for any tree of `s`, and the names of the pool of `s` beside `E.sloppy` are known. -/
theorem push_start (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {b : Option ℕ} {K : KMap 𝔸} {q : E.Q} {s : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hFm : E.Marks F D) (hG : GInv M sem E (D, σ, (b, K, q)))
    (hs : σ.pool.val s = some (c, p)) :
    ∃ g₁ : Part 𝔸 W Fml,
      BigJoin ((((σ.dropThr s).dropTok s).withTbl Tbl.nil).part (E.part q))
        (((σ.dropThr s).dropTok s).withTbl Tbl.nil).slots g₁ ∧
      Fits sem (Cfg.one σ.toTbl s c p (σ.tok.val s)) g₁ ∧
      (∀ c', Split (σ.setThr s c' p) (Cfg.one σ.toTbl s c' p (σ.tok.val s))
          (((σ.dropThr s).dropTok s).withTbl Tbl.nil) ∧
        Fits sem (σ.setThr s c' p) (E.part q)) ∧
      Start (E.sloppy M sem F) D σ.toTbl s p (σ.tok.val s)
        ((b, K, ((σ.dropThr s).dropTok s).withTbl Tbl.nil, g₁, q) : (E.sloppy M sem F).Q) ∧
      (((σ.dropThr s).dropTok s).withTbl Tbl.nil).pool.dom ∪
        (((σ.dropThr s).dropTok s).withTbl Tbl.nil).out.dom ⊆ D :=
  proof_push_start hW hM hE hI hsem hFm hG hs

/-! ## The thread never at an end of its first segment -/

/-- **A link, where the thread stays in its first segment.**  An infinite run of the first
segment of a thread beside `E.sloppy`, with its steps as moves, is one of the segment of a tree
in `≈_T` with its tree. -/
theorem seg_inf_link (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D I : Finset 𝔸} {T : Tbl 𝔸 W Fml} {s : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {x : (E.sloppy M sem F).Q} (hFm : E.Marks F D)
    (hl : M.TEqRev sem (fun _ => Set.univ) Sp I c c' p) (hID : I ⊆ D)
    (hS : Start (E.sloppy M sem F) D T s p o x)
    (hfit : Fits sem (Cfg.one T s c p o) ((E.sloppy M sem F).part x))
    (hi : (segMark M sem E F s).Inf (D, Cfg.one T s c p o, x)) :
    (segMark M sem E F s).Inf (D, Cfg.one T s c' p o, x) :=
  proof_seg_inf_link hW hE hI hsem hFm hl hID hS hfit hi

/-! ## The thread at an end of its first segment -/

/-- **The two runs, where they meet.**  The pool `σ` is the pool `σ₁` of the thread `s` and `σ₂`
side by side; `U` supports `σ₂` and the pool of `s` but for its tree and its part.  The pool `σx`
is `π • σ₁`, with a tree `π • c₁'` for `s`, and `π • σ₂` side by side.  The permutation `ρ` fixes
`π U` and the names `Ls`, which support the tree and the part of `s` in `σx`.  Then `ρ π • σ` is
`σx` with the tree `ρ π • c₁` for `s`: the same pool if `c₁'` is `c₁`, and the pool with a link in
front of the next exchange of `s` if the two are in `≈_T`. -/
theorem push_junction (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {s : 𝔸} {D' U Ls G : Finset 𝔸} {σ σ₁ σ₂ σx : Cfg 𝔸 S W Fml X} {g₁ : Part 𝔸 W Fml}
    {b : Option ℕ} {K K₂ K' : KMap 𝔸} {q : E.Q} {c₁ c₁' : Tree (thrSigF 𝔸 Fml S).R X}
    {p₁ : Part 𝔸 W Fml} {π ρ : FinPerm 𝔸}
    (hsp : Split σ σ₁ σ₂) (ht₁ : σ₁.pool.val s = some (c₁, p₁))
    (hKU : Known (E.sloppy M sem F) U (σ₁.hole s p₁.2)
      ((b, K₂, σ₂, g₁, q) : (E.sloppy M sem F).Q))
    (hkle : ∀ t, t ≠ s → K.get t ⊆ K₂.get t)
    (hsafe : M.SafeDRev sem (fun _ => Set.univ) (σ₁.stopPost sem s) (K.get s) c₁ p₁)
    (hspx : Split σx (π • σ₁.setThr s c₁' p₁) (π • σ₂))
    (hcL : Supports (↑Ls : Set 𝔸) (π • c₁')) (hpL : supp (π • p₁) ⊆ Ls)
    (hklex : ∀ t, t ≠ s → (π • K₂).get t ⊆ K'.get t)
    (hπs : π s = s) (hρs : ρ s = s) (hρU : ∀ a ∈ U.map π.toEmbedding, ρ a = a)
    (hρL : ∀ a ∈ Ls, ρ a = a)
    (hnames : (K.get s).map (ρ * π).toEmbedding ⊆ K'.get s)
    (hlink : c₁' = c₁ ∨ (IsThr c₁ ∧ IsThr c₁' ∧
      M.TEqRev sem (fun _ => Set.univ) (σ₁.stopPost sem s) G c₁ c₁' p₁))
    (hsD : s ∈ D') :
    KLe E (D', (ρ * π) • σ, (b, (ρ * π) • K, (ρ * π) • q)) (D', σx, (b, K', π • q)) ∨
      Pend M sem E (D', (ρ * π) • σ, (b, (ρ * π) • K, (ρ * π) • q))
        (D', σx, (b, K', π • q)) :=
  proof_push_junction hE hsem hsp ht₁ hKU hkle hsafe hspx hcL hpL hklex hπs hρs hρU hρL hnames hlink hsD

/-- **The thread at an end of its first segment.**  The run of `c`, with the thread `s` in
front, comes to a state at which `s` is at an end of its first segment, and has an infinite run
from there.  Then the pool with `c'` has an infinite run, knowing more names from the start, as
names of `s`. -/
theorem push_end (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D I : Finset 𝔸} {σ σ₂ : Cfg 𝔸 S W Fml X} {g₁ : Part 𝔸 W Fml} {b : Option ℕ} {K : KMap 𝔸}
    {q : E.Q} {s : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q}
    {v₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.sloppy M sem F).Q}
    (hFm : E.Marks F D) (hG : GInv M sem E (D, σ, (b, K, q))) (hKs : K.get s = D)
    (hl : M.TEqRev sem (fun _ => Set.univ) (σ.stopPost sem s) I c c' p) (hID : I ⊆ D)
    (hS : Start (E.sloppy M sem F) D σ.toTbl s p (σ.tok.val s)
      ((b, K, σ₂, g₁, q) : (E.sloppy M sem F).Q))
    (hfit₁ : Fits sem (Cfg.one σ.toTbl s c p (σ.tok.val s)) g₁)
    (hR : SRel M sem E F s (D, Cfg.one σ.toTbl s c' p (σ.tok.val s),
      ((b, K, σ₂, g₁, q) : (E.sloppy M sem F).Q)) (D, σ.setThr s c' p, (b, K, q)))
    (hr : (segMark M sem E F s).Reach (D, Cfg.one σ.toTbl s c p (σ.tok.val s),
      ((b, K, σ₂, g₁, q) : (E.sloppy M sem F).Q)) v₁)
    (hC : UCore M sem E F s D u₁ v₁) (hend : v₁.2.1.AtEnd s)
    (hi : (gsys M sem E F).Inf u₁) :
    ∃ (D' : Finset 𝔸) (K' : KMap 𝔸), D ⊆ D' ∧ Supports (↑D' : Set 𝔸) K' ∧
      (gsys M sem E F).Inf (D', σ.setThr s c' p, (b, K', q)) :=
  proof_push_end hW hM hE hI hsem hFm hG hKs hl hID hS hfit₁ hR hr hC hend hi

/-! ## The push -/

/-- **The push.**  A state of the pool with exchanges in which the thread `s` has the tree `c`
has an infinite run, and `c` and `c'` are in `≈_T` at the part of `s`, knowing some of the names
known.  Then the state in which `s` has the tree `c'` has an infinite run, with the same budget,
knowing more names and with more names for the threads. -/
theorem push (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D I : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {b : Option ℕ} {K : KMap 𝔸} {q : E.Q} {s : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hFm : E.Marks F D) (hG : GInv M sem E (D, σ, (b, K, q)))
    (hs : σ.pool.val s = some (c, p))
    (hl : M.TEqRev sem (fun _ => Set.univ) (σ.stopPost sem s) I c c' p) (hID : I ⊆ D)
    (hi : (gsys M sem E F).Inf (D, σ, (b, K, q))) :
    ∃ (D' : Finset 𝔸) (K' : KMap 𝔸), D ⊆ D' ∧
      GInv M sem E (D', σ.setThr s c' p, (b, K', q)) ∧
      (gsys M sem E F).Inf (D', σ.setThr s c' p, (b, K', q)) :=
  proof_push hW hM hE hI hsem hFm hG hs hl hID hi

end Pool

end SSA
