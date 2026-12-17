module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankLocal
public import Silmaril.SSA.Refinement.UniformSwap.RankLaws.Thms

/-!
# Fork-first preserves well-founded observer tests

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
Adapts the forward transition of his `Thread/PoolLawForkFirst.lean` to the maximal-successor argument.
-/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool.UniformSwap.Proofs

open Sys.MarkRank Sys.MarkRank.Proofs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

theorem lead_below {V : Type u} {U : Sys V} {R : V → V → Prop} {x y : V}
    (h : U.Lead U R (fun s t => Sys.MarkRank.Below U s U t)) (pair : R x y) :
    Sys.MarkRank.Below U x U y := by
  intro k
  apply of_handoff (P := fun _ => True) _ _ k (within_of_all (fun _ => trivial) k) pair
  · rintro s t v rel (e | ⟨j, m⟩)
    · exact .inr fun l _ => h.step _ _ _ rel e l
    · obtain ⟨_, _, mv, _, next⟩ := h.move _ _ _ _ rel m
      exact .inl ⟨_, .move mv, next⟩
  · intro s t v rel m
    obtain ⟨_, _, mv, bit, next⟩ := h.move _ _ _ _ rel m
    exact ⟨_, bit rfl ▸ mv, next⟩

omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem fewer_tests {D D' : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (sub : D' ⊆ D) :
    Sys.MarkRank.Below (sys M sem E) (D, σ, q) (sys M sem E) (D', σ, q) :=
  of_sim fewer_sim ⟨sub, rfl⟩

section Law

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zc Zd : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Zc} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem tests_first_runs (branch : LocalDivergence.FiniteBranching M sem X) [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D₀ c pc m O)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D₀
      (Tree.bind c fun _ => Tree.bind d r) p)
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
    {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hD : D' ⊆ D) (hD₀ : D₀ ⊆ D')
    (hK : Known E D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk,
      out, rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hG : GoodRev M sem D
      ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk, out, rest⟩ (E.part q))
    (hstep : (sys M sem E).step
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk, out, rest⟩,
        q) u') :
    ∃ (b : 𝔸) (D₂ : Finset 𝔸) (τ : Cfg 𝔸 S W Fml X), u' = (D₂, τ, q) ∧ D ⊆ D₂ ∧
      LocalTests M sem E b D₂ τ q c (fun _ => stopN κs) ∧
      ∀ (D₁ : Finset 𝔸) (y : Zc) (p' : Part 𝔸 W Fml),
        TRun M sem E b (fun _ => stopN κs) c (D₂, τ, q) y (D₁, τ.setThr b (stopN κs) p', q) →
        ∃ (D₁' : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml X), D₁' ⊆ D₁ ∧
          (sys M sem E).Reach
            (D', ⟨T, FMap.single t (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩, q)
            (D₁', σ₁, q) ∧
          FSRel M sem E t Q κs r 2 (D₁, τ.setThr b (stopN κs) p', q) (D₁, σ₁, q) := by
  have hK' := Known.step hW (s := (D, _, q)) hK hstep
  have hG' := hstep.goodRev hG
  cases hstep with
  | @mk _ _ σ₁ _ s B N z hF hs hdis =>
    obtain rfl : s = t := one_thr_eq hs.mem_pool
    obtain ⟨pc, pp, pp', z₀, b, T', rfl, rfl, -, hpc, hjc, hbp, hbo, hact, hz₀, hbz, rfl⟩ :=
      hs.fork_inv (FMap.val_single_self _ _)
    obtain ⟨hbT, hjb, rfl⟩ := hact.fork_inv
    obtain rfl := hz₀.func hF.prod
    have hbt : b ≠ s := fun e => hbp (by
      rw [e]
      exact FMap.mem_dom_of_eq_some (FMap.val_single_self _ _))
    have htk : tk.val b = none := by
      cases htk : tk.val b with
      | none => rfl
      | some Q' =>
        obtain ⟨r₁, -, hr₁⟩ := hF.prod.take
          (Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some htk))
        rw [Cfg.part_tok_of htk] at hr₁
        exact (hbz (FMap.mem_dom_of_eq_some (runTok_sub ⟨r₁, join_comm hr₁⟩))).elim
    have hM : FJThr b s Q (Tree.bind c fun _ => Tree.bind d r)
        (Tree.bind d fun x => joinN b (r x)) (Tree.bind c fun _ => stopN κs) pp pp' pc p
        (⟨T, FMap.single s (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩ :
          Cfg 𝔸 S W Fml X) _ :=
      FJThr.start (cf := Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) hbt hbT htk
        (FMap.not_mem_dom_iff.1 hbo) hjc hjb
    obtain ⟨lvl, Qc, Sc, m, O, hsafe⟩ := htot pc pp hpc hjc
    have hDτ : D ⊆ D ∪ {b} ∪ supp z₀.1 :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hbD : b ∈ D ∪ {b} ∪ supp z₀.1 :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self b))
    refine ⟨b, _, _, rfl, hDτ, local_tests branch hW hE hI hP hsem trivial hsafe hloc
      (fun _ => stopN κs) ((hD₀.trans hD).trans hDτ) hK' hG' hM.thr_a, fun D₁ y p' hrun => ?_⟩
    obtain ⟨D₁', σ₁, px₁, ps₁, hD₁, hrunσ, -, hM₁, hsafe₁⟩ := hM.trun_down hrun
      (hD.trans hDτ) (hs'.weaken hD₀ (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
    exact ⟨D₁', σ₁, hD₁, hrunσ.srun.reach, FSRel.run (Finset.Subset.refl D₁) (hrun.names hbD)
      hM₁ hd (hsafe₁.weaken hD₁ (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))⟩

theorem rank_fork_first (branch : LocalDivergence.FiniteBranching M sem X) [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun _ => Tree.bind d r) p) :
    MarkEq M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r))
      (Tree.bind c fun _ => Tree.bind d r) p := by
  refine ⟨hs, hs', ?_, ?_⟩
  · intro U sub test E act T t o q st stop fit yes
    have known := st.known (hs.supports.mono (Finset.coe_subset.mpr sub))
    have good := good_one_of_safeDRev hs sub stop fit
    refine lead_below (oneLd_lead ?_)
      (OneLd.mk (Finset.Subset.refl U) (Finset.Subset.refl U) known good) test yes
    intro D₁ D₂ tbl tk out rest q' u' less base kn gd step k pass
    obtain ⟨b, G, τ, rfl, _, localRun, matchRun⟩ :=
      tests_first_runs branch hW hE hI hP hsem hd hloc htot hs' less (sub.trans base) kn gd step
    obtain ⟨V, y, r', run, ok⟩ := localRun k pass
    obtain ⟨_, _, smaller, path, pair⟩ := matchRun V y r' run
    exact pre k path (fewer_tests smaller k (below_of_isim (fs_isim kn.env.fresh) pair k ok))
  · intro U sub test E act T t o q st stop fit yes
    have known := st.known (hs'.supports.mono (Finset.coe_subset.mpr sub))
    have other := st.known (hs.supports.mono (Finset.coe_subset.mpr sub))
    have good := good_one_of_safeDRev hs' sub stop fit
    obtain ⟨_, matchRun⟩ := first_fork_runs hW hE hI hP hsem hd hloc htot hs sub
      other known (GoodRev.sound good) (fits_one_iff.mp fit)
    obtain ⟨_, pc, pp, mem, split, _⟩ := hs.unfold.fork P Q _ rfl
    obtain ⟨_, _, _, _, _, total⟩ := htot pc pp mem split
    obtain ⟨V, y, r', run, pass⟩ := local_tests branch hW hE hI hP hsem trivial
      (Machine.SafeDTotRev.frame total split) hloc _ sub known good (FMap.val_single_self ..) test yes
    obtain ⟨W', _, _, path, pair⟩ := matchRun V y r' run
    have more := known_below hW hE hsem (Known.reach hW run.srun.reach known) W' test pass
    exact pre test path (below_of_isim (bf_isim hW) pair test more)

end Law

end Pool.UniformSwap.Proofs

end SSA
