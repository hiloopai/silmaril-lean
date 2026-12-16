module

public import Silmaril.Proofs.SSA.Refinement.DeterministicPools.Base
public import Silmaril.SSA.ClosedPoolSafety.Segments.Thms

/-!
# Private names of a completed base segment

Independent use of **Neel Krishnaswami**'s segment bridge for *ssa-v2*,
`notes/concurrent/refinement.md` §4.5(ii). The table and observer at
return have a joint support disjoint from the private names of the
return value and the owned state.
-/

public section

namespace SSA.Refinement.DeterministicPools.Proofs

universe u

open Nom Pool
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {s D : Finset A} {p : Part A W F} {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {t : A} {q : E.Q} {T : Tbl A W F} {o : Option F}
  {Sp : Finset A → Set (Part A W F)}
  {c : Tree (thrSigF A F S).R X} {b : Tree S.R X}

variable (hW : NomSepAlg.W1 A W) (hM : Machine.Acts M.PersAct b) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

-- The tree-specific version of Krishnaswami's `AExits.exits_alone`
-- (SC/Thread/PsiDet). Other instructions need not keep the frame.
include hW hM in
private theorem exit_alone {R : SSA.Env A W} {h h' : W} {q r : R.Q} {B N : Finset A} {x : X}
    (nf : ¬ M.Faults b h) (run : M.AExits R D b h q B N x h' r) : M.Exits b h B x h' := by
  induction run with
  | ret => exact .ret _ _
  | move _ _ _ _ _ ih => exact ih hM nf
  | step join st join' _ _ ih =>
    have pers := Machine.persInv_acts (X := X) hW (𝒜 := M.PersAct) (fun _ h => h)
    have next := pers.step_alone ⟨hM, nf⟩ join st join'
    have acts := ClosedPoolSafety.acts_of_reaches hM (Machine.Reaches.step next (.refl ..))
    exact .step next (ih acts (fun hf => nf (Machine.Halts.step next hf)))

/-- The external support can be smaller than the known set at the end. -/
structure Output (M : Machine A S W) (b : Tree S.R X) (h : W)
    (D : Finset A) (T : Tbl A W F) (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q]
    (q : E.Q) (B G : Finset A) (y : X × W) : Prop where
  exit : M.Exits b h B y.1 y.2
  sub : D ⊆ G
  fresh : Disjoint B G
  tbl : Supports (↑G : Set A) T
  state : Supports (↑G : Set A) q
  names : supp y ⊆ D ∪ B

include hW hM hI hsem in
theorem output {K : Finset A} {U : Tbl A W F} {r : E.Q} {x : X} {h : W}
    (start : Start E D T t p o q) (hb : Supports (↑D : Set A) b)
    (fit : Fits sem (Cfg.one T t (Tree.thrF b) p o) (E.part q)) (nf : ¬ M.Faults b p.1)
    (seg : (segSys M sem E t).Reach (D, Cfg.one T t (Tree.thrF b) p o, q)
      (K, Cfg.one U t (Tree.ret x) (h, p.2) o, r)) :
    ∃ B G, Output M b p.1 D U E r B G (x, h) := by
  have known := start.known (Tree.thrF_supports (Fml := F) hb)
  have slot : (Cfg.one T t (Tree.thrF b) p o).pool.val t = some (Tree.thrF b, (p.1, p.2)) :=
    FMap.val_single_self ..
  obtain ⟨_, fit⟩ := fit
  obtain ⟨_, hole, _⟩ := fit.hole slot
  have k := known.seg hsem slot hole
  obtain ⟨B, N, z, e, _⟩ := seg_exits hW known slot hole seg (FMap.val_single_self ..) (Tree.cut_ret x)
  have ext := e.state_supports k.env k.state
  have apart := e.disjoint
  have ku : Supports (↑(D ∪ N) : Set A) U := by
    intro π fix
    exact congrArg (fun u => u.1.toTbl) (ext π fix)
  have kr : Supports (↑(D ∪ N) : Set A) r := fun π fix => congrArg (fun u => u.2.1) (ext π fix)
  obtain ⟨B₁, _, _, _, _, B₂, _, run, ret, heq, _⟩ :=
    e.of_bind hI hW (Tree.cut_thrF b) ⟨k.env, hb, k.part, k.state⟩
  obtain ⟨rfl, eq, rfl⟩ := ret.of_ret
  obtain rfl := Sum.inl.inj eq
  rw [Finset.union_empty] at heq
  subst B₁
  have out := exit_alone hW hM nf run
  refine ⟨B, D ∪ N, out, Finset.subset_union_left, apart, ku, kr, ?_⟩
  simpa only [Finset.union_eq_left.mpr k.part] using out.supp_subset_union hI hb

/-- Put two results in a common presentation. Only finitely many names
need to be avoided now, even if more observer moves follow forever. -/
theorem Output.align {U : Tbl A W F} {r : E.Q} {B G B' G' H : Finset A} {x y : X × W}
    (det : M.OneOut b p.1) (left : Output M b p.1 D T E q B G x)
    (right : Output M b p.1 D U E r B' G' y) (apart : Disjoint H D) :
    ∃ (π ρ : FinPerm A) (z : X × W), (∀ a ∈ G, π a = a) ∧ (∀ a ∈ G', ρ a = a) ∧
      π • x = z ∧ ρ • y = z ∧ Disjoint H (supp z) := by
  have eq : Res.mk B' y = Res.mk B x :=
    (det.of_exit left.exit).2 _ ⟨_, _, _, right.exit, rfl⟩
  obtain ⟨π, fix, fresh⟩ := exists_fresh_perm B G (G' ∪ H) left.fresh
  have fixed : π • Res.mk B x = Res.mk B x := by
    apply Res.supports_mk B x π
    intro a ha
    obtain ⟨hx, hb⟩ := Finset.mem_sdiff.mp ha
    exact fix a (left.sub ((Finset.mem_union.mp (left.names hx)).resolve_right hb))
  rw [← fixed, Res.smul_mk] at eq
  obtain ⟨ρ, he, fix', _⟩ := Res.exists_perm_of_mk_eq eq G' right.fresh
    (fresh.mono_right Finset.subset_union_left)
  refine ⟨π, ρ, π • x, fix, fix', rfl, he, ?_⟩
  rw [← map_supp]
  refine (Finset.disjoint_union_right.mpr ⟨apart, (fresh.mono_right Finset.subset_union_right).symm⟩).mono_right ?_
  rw [← FinPerm.map_eq_of_fixes (fun a ha => fix a (left.sub ha)), ← Finset.map_union]
  exact Finset.map_subset_map.mpr left.names

end SSA.Refinement.DeterministicPools.Proofs
