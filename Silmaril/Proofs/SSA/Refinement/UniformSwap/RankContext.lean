module

public import Silmaril.SSA.Refinement.UniformSwap.RankOpen.Defs
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankRounds
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Thms

/-!
# Composition, frame and forgetting for marked tests

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
The frame argument adapts his `Thread/PoolFrameRun.lean`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Sys.MarkRank Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {sd : Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

namespace Proofs

open Sys.MarkRank.Proofs

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {p g : Part 𝔸 W Fml}
  {a b : Tree (thrSigF 𝔸 Fml S).R Z} {d e : Z → Tree (thrSigF 𝔸 Fml S).R Y}

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
  (hE : M.Equivariant) (hI : M.NoInvent) (hsem : ∀ (π : FinPerm 𝔸) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))

variable {Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {R : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}

theorem mark_symm (m : MarkEq M sem Q Sp D a b p) : MarkEq M sem Q Sp D b a p :=
  ⟨m.safe', m.safe, m.backward, m.forward⟩

theorem mark_refl (m : M.SafeDRev sem Q Sp D a p) : MarkEq M sem Q Sp D a a p := by
  have r : Demands M sem Sp D a a p := fun _ _ _ _ _ _ _ _ _ _ _ _ yes => yes
  exact ⟨m, m, r, r⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem demands_trans {v : Tree (thrSigF 𝔸 Fml S).R Z}
    (m : Demands M sem Sp D a b p) (n : Demands M sem Sp D b v p) : Demands M sem Sp D a v p :=
  fun U sub k E _ T t o q st ok fit yes =>
    n U sub k E T t o q st ok (fits_one_iff.mp fit) (m U sub k E T t o q st ok fit yes)

theorem mark_trans {v : Tree (thrSigF 𝔸 Fml S).R Z}
    (m : MarkEq M sem Q Sp D a b p) (n : MarkEq M sem Q Sp D b v p) : MarkEq M sem Q Sp D a v p :=
  ⟨m.safe, n.safe', demands_trans m.forward n.forward, demands_trans n.backward m.backward⟩

include hW hE hsem in
theorem demands_forget {V} (xs : Supports (↑D : Set 𝔸) a)
    (cmp : Demands M sem Sp V a b p) : Demands M sem Sp D a b p := by
  intro U sub k E act T t o q st ok fit yes
  have kn := st.known (xs.mono (Finset.coe_subset.mpr sub))
  have h : U ⊆ U ∪ V := Finset.subset_union_left
  have l := of_sim (more_sim hW hE hsem st.env _) (moreRel_one kn h) k yes
  have r := cmp _ Finset.subset_union_right k E T t o q (st.mono h) ok fit l
  exact of_sim fewer_sim (x := (U ∪ V, Cfg.one T t b p o, q))
    (y := (U, Cfg.one T t b p o, q)) ⟨h, rfl⟩ k r

include hW hsem in
theorem demands_frame {f r : Part 𝔸 W Fml}
    (m : MarkEq M sem Q (fun _ => ∅) D a b p) (join : Join p f r) :
    Demands M sem (fun _ => ∅) D a b r := by
  intro U sub k E act T t o q st ok fit yes
  obtain ⟨z, wf⟩ := fit
  obtain ⟨gf, side⟩ := wf.join_of_thr (FMap.val_single_self _ _) join
  have names := st.part
  rw [part_W1 hW _ _ _ join] at names
  obtain ⟨ps, fs⟩ := Finset.union_subset_iff.mp names
  have gs : supp gf ⊆ U := by
    rw [part_W1 hW _ _ _ side]
    exact Finset.union_subset (st.env.supp_part (Finset.Subset.refl _) st.state) fs
  have start : Start (E.framed sem t f) U T t p o (q, some gf) :=
    ⟨st.env.framed hW hsem st.id fs, st.id, st.tbl, ps, st.tok,
      supports_pair st.state (fun π fix => congrArg some (supports_iff_supp.mpr gs π fix))⟩
  rw [← Cfg.one_setThr T t a p r o] at wf
  have valid := (fitsAt_thr_iff (FMap.val_single_self _ _) join side).mp wf
  have l := of_sim frame_simRev (FrRelRev.one (SafeRetRev.mono (safe_univ m.safe) sub) join side) k yes
  have b' := m.forward U sub k _ _ _ _ _ start ok ⟨z, valid⟩ l
  exact of_sim (R := fun v u => FrRelRev M sem E t f u v) unframe_simRev
    (FrRelRev.one (SafeRetRev.mono (safe_univ m.safe') sub) join side) k b'

include hW hM hE hI hsem

theorem demands_bind (hq : Monotone Q) (hr : Monotone R) (hs : Monotone Sp)
    (ds : FunSupports (↑D : Set 𝔸) d) (es : FunSupports (↑D : Set 𝔸) e)
    (m : MarkEq M sem Q (fun _ => ∅) D a b p)
    (post : ∀ U x r, D ⊆ U → RetSupp S Fml U x → (x, r) ∈ Q U → MarkEq M sem R Sp U (d x) (e x) r) :
    Demands M sem Sp D (Tree.bind a d) (Tree.bind b e) p := by
  have left := Machine.SafeDRev.bind ds (Finset.Subset.refl D)
    (m.safe.conseq (fun _ => subset_rfl) (fun _ => Set.empty_subset _))
    (fun U x r sub sx mem => (post U x r sub sx mem).safe)
  have middle := Machine.SafeDRev.bind es (Finset.Subset.refl D)
    (m.safe.conseq (fun _ => subset_rfl) (fun _ => Set.empty_subset _))
    (fun U x r sub sx mem => (post U x r sub sx mem).safe')
  have cmp (k : Test.{u}) : PostDemand M sem Sp D Q d e k := by
    intro U sub x r mem sup
    have c := post U x r sub (supports_ret_selfD16 (supports_iff_supp.mpr sup)) mem
    exact ⟨c.safe.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl), c.forward _ (Finset.Subset.refl _) k⟩
  intro U sub k E act T t o q st ok fit yes
  have head := m.safe.weaken sub (fun _ _ l => hq l) (fun _ _ _ => subset_rfl)
  have narrow {w : Tree (thrSigF 𝔸 Fml S).R Y} (h : M.SafeDRev sem R Sp D w p) :
      M.SafeDRev sem (fun _ => Set.univ) Sp U w p :=
    (h.weaken sub (fun _ _ l => hr l) (fun _ _ l => hs l)).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)
  have part := compose_right_stop hW hM hE hI hsem k (within_of_all cmp k)
    (fun _ _ l => hq l) ds sub head (narrow left) (narrow middle) E T t o q st ok fit yes
  let σ := Cfg.one T t (Tree.bind a e) p o
  have ht : σ.pool.val t = some (Tree.bind a e, p) := FMap.val_single_self _ _
  have good := good_one_of_safeDRev (narrow middle) (Finset.Subset.refl U) ok (fits_one_iff.mp fit)
  have changeHead := rank_bind_left hW hM hE hI hsem k (m.forward U sub k) (stopOk_empty _) es sub ht
    (st.known (narrow middle).supports) good.fits
  dsimp only [σ] at changeHead
  rw [Cfg.setThr_oneD16, Cfg.setThr_oneD16] at changeHead
  exact changeHead good part

end Proofs

end SSA.Pool.UniformSwap
