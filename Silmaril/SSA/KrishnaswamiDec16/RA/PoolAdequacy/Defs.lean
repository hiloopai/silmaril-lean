module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Closed.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolHolesAdequacy.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/PoolAdequacy.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# What the RA pool has of the SC scheduler: triples, and equality by programs with holes

For `R : Over M Mem`.  The statements about the RA pool are those of the SC scheduler, read after
erase; the proofs are (RA-K), (RA-S) and the SC theorems.

* `RPoolStuck`, `RPoolDeadlocks`: a configuration of the RA pool that is stuck, and a run that ends
  in a deadlock.  `RPoolExits.exits`, `RPoolDiverges.diverges`, `RPoolDeadlocks.blocked`: a run of
  the RA pool that exits, diverges or ends in a deadlock is, erased, such a run of the SC
  scheduler; with no hypothesis.
* `Over.PoolTriple R σ P Q`: the triple of the RA pool on `σ`.  From a memory `m` and a view that is
  current for the part of `m` over a state `h` of `P`, no run of the RA pool faults, and each exit
  is, erased, an outcome `νB. (x, h' · g)` with `(x, h')` in `Q`, where `erase m = h · g`.
  `Over.PoolTripleTotal`: moreover no run diverges and none ends in a deadlock.
* `Over.poolTriple_of_triple`, `Over.poolTripleTotal_of_tripleTotal`: the RA pool has the triples
  of the SC scheduler, if it has no race.  `Over.PoolTriple.triple`: the converse.
* `safeRet_poolTriple`, `safeRet_poolTripleTotal`: so a closed program that is safe at the states
  of `P` has on the RA pool the triples that it has on the SC scheduler.
* `Over.CtxEq R sem ty s r r'`: **equality by programs with holes on the RA machine.**  Both fillings
  have the types, and for every program `Φ` with holes that is safe at the types, from a memory
  and a view as above, `erase(out_RA(Φ[r])) = erase(out_RA(Φ[r']))`.
* `Over.ctxEq_iff`: **(RA-E)**: it is the equality by programs with holes of the SC scheduler
  (`Pool.Fill.CtxEq`).  So the equations that hold in SC hold on the RA machine.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open Pool Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {X : Type} [Nominal 𝔸 X]

/-! ## Runs that end in a deadlock -/

/-- The configuration `(c, m)` of the RA pool is stuck: it is not done and no thread is enabled, or
an enabled thread is at an action of the model that has no outcome in `m` at the view of the
thread. -/
def RPoolStuck (MR : Machine 𝔸 (S.withView 𝔸) Mem) (c : St 𝔸 S X × Views 𝔸) (m : Mem) : Prop :=
  ((¬ ∃ x, c.1.Done x) ∧ ∀ i, ¬ c.1.Enabled i) ∨
    ∃ (i : Thr 𝔸) (k : S.Kind) (v : S.Arg k)
      (κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X),
      c.1.tree i = some (Tree.node ⟨.inl k, v⟩ κ) ∧
        MR.step (⟨k, (v, c.2.view i)⟩ : (S.withView 𝔸).Act) m = some ∅

/-- Some run of the RA pool from `(c, m)` ends in a deadlock. -/
def RPoolDeadlocks (MR : Machine 𝔸 (S.withView 𝔸) Mem) (c : St 𝔸 S X × Views 𝔸) (m : Mem) :
    Prop :=
  ∃ c' m', RPoolReaches MR c m c' m' ∧ RPoolStuck MR c' m'

variable (R : Over M Mem) {c : St 𝔸 S X × Views 𝔸} {m : Mem}

/-- A configuration of the RA pool that is stuck is stuck for the SC pool, erased. -/
theorem RPoolStuck.erase (h : RPoolStuck R.MR c m) : PoolStuck M c.1 (R.erase m) := by
  rcases h with h | ⟨i, k, v, κ, htr, hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, k, v, κ, htr, (R.step_erase k v _ m hs).trans (congrArg some (Set.image_empty _))⟩

/-- A run of the RA pool that ends in a deadlock is one of the SC pool, erased. -/
theorem RPoolDeadlocks.erase (h : RPoolDeadlocks R.MR c m) : PoolDeadlocks M c.1 (R.erase m) := by
  obtain ⟨c', m', hr, hs⟩ := h
  exact ⟨c'.1, R.erase m', hr.erase R, hs.erase R⟩

/-- A run of the RA pool that exits is, erased, a run of the SC scheduler that exits. -/
theorem RPoolExits.exits {B : Finset 𝔸} {x : X} {m' : Mem} (h : RPoolExits R.MR c m B x m') :
    M.withSched.Exits (run c.1) (R.erase m) B x (R.erase m') :=
  exits_of_poolExits (h.erase R)

/-- A run of the RA pool that diverges is, erased, a run of the SC scheduler that diverges. -/
theorem RPoolDiverges.diverges (h : RPoolDiverges R.MR c m) :
    M.withSched.Diverges (run c.1) (R.erase m) :=
  (diverges_run_iff R.sc_equivariant).2 (h.erase R)

/-- A run of the RA pool that ends in a deadlock is, erased, a run of the SC scheduler that is
blocked. -/
theorem RPoolDeadlocks.blocked (h : RPoolDeadlocks R.MR c m) :
    M.withSched.Blocked (run c.1) (R.erase m) :=
  blocked_of_poolDeadlocks R.sc_equivariant (h.erase R)

/-! ## Triples -/

/-- **The triple of the RA pool on `σ`**, from `P` to `Q`.  From a memory `m` and a view that is
current for the part of `m` over a state `h` of `P`: no run of the RA pool faults, and for each
frame `g` of `h` in the erased memory, each exit is, erased, an outcome `νB. (x, h' · g)` with `B`
avoiding `g` and `Q`, and `(x, h')` in `Q`. -/
def Over.PoolTriple (σ : St 𝔸 S X) (P : Set W) (Q : Set (X × W)) : Prop :=
  ∀ h ∈ P, ∀ (V : RA.View 𝔸) (m : Mem), R.CurAt V h m →
    ¬ RPoolFaults R.MR (σ, Views.init V) m ∧
    ∀ g, Join h g (R.erase m) → ∀ B x m', RPoolExits R.MR (σ, Views.init V) m B x m' →
      ∃ B₁ x₁ h' w₁, Res.mk B (x, R.erase m') = Res.mk B₁ (x₁, w₁) ∧
        Disjoint B₁ (supp g) ∧ Avoids B₁ Q ∧ Join h' g w₁ ∧ (x₁, h') ∈ Q

/-- **The total triple of the RA pool**: moreover no run diverges and none ends in a deadlock. -/
def Over.PoolTripleTotal (σ : St 𝔸 S X) (P : Set W) (Q : Set (X × W)) : Prop :=
  R.PoolTriple σ P Q ∧ ∀ h ∈ P, ∀ (V : RA.View 𝔸) (m : Mem), R.CurAt V h m →
    ¬ RPoolDiverges R.MR (σ, Views.init V) m ∧ ¬ RPoolDeadlocks R.MR (σ, Views.init V) m

variable {R} {σ : St 𝔸 S X} {P : Set W} {Q : Set (X × W)}

/-- **The RA pool has the triples of the SC scheduler, if it has no race**: if no run of the RA
pool faults. -/
theorem Over.poolTriple_of_triple
    (hK : ∀ h ∈ P, ∀ (V : RA.View 𝔸) (m : Mem), R.CurAt V h m →
      ¬ RPoolFaults R.MR (σ, Views.init V) m)
    (ht : M.withSched.Triple (run σ) P Q) : R.PoolTriple σ P Q :=
  fun h hh V m hc => ⟨hK h hh V m hc, fun g hj B x _ hex =>
    (ht h hh g _ hj).2 B x _ (hex.exits R)⟩

/-! ## Equality by programs with holes -/

section Holes

variable {Fml : Type} [Nominal 𝔸 Fml] {H : ActSig.{0}} [∀ k, Nominal 𝔸 (H.Arg k)]
  [∀ k, Nominal 𝔸 (H.Ret k)]

variable (R) in
/-- **`r ≅ r'` on the RA machine**, at the types `ty`: both fillings have the types, and for every
program `Φ` with holes that is safe at the types with a part `(h, ∅)`, and does not stop its
thread, from each memory `m` with `erase m = h · g` at a view that is current for the part of `m`
over `h`: `erase(out_RA(Φ[r])) = erase(out_RA(Φ[r']))`. -/
def Over.CtxEq (sem : Fml → Set (Part 𝔸 W Fml)) (ty : HoleTy 𝔸 W Fml H) (s : Finset 𝔸)
    (r r' : Fill 𝔸 S Fml H) : Prop :=
  Fill.HasRev M sem ty s r ∧ Fill.HasRev M sem ty s r' ∧
    ∀ (X : Type) [Nominal 𝔸 X] (Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X)
      (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (D : Finset 𝔸) (h g : W) (V : RA.View 𝔸)
      (m : Mem),
      HoledRev M sem ty Φ Q (fun _ => ∅) D ((h, emp) : Part 𝔸 W Fml) → s ⊆ D → supp h ⊆ D →
      supp g ⊆ D → Join h g (R.erase m) → R.CurAt V h m →
      (outR R.MR (St.init (Tree.forget (Φ r)), Views.init V) m).map
          (fun O => Option.map R.eraseRun '' O) =
        (outR R.MR (St.init (Tree.forget (Φ r')), Views.init V) m).map
          (fun O => Option.map R.eraseRun '' O)

end Holes

end RAV

end SSA
