module

public import Silmaril.SSA.DeterministicDoneBind.Setup.Thms
public import Silmaril.SSA.DeterministicDoneBind.Replay.Thms
public import Silmaril.SSA.DeterministicThrough.Defs

/-! Independent proof for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.14 (H7)
at `eeb02c8ddbaf9f1044e4d16e05d08fde39321044`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.DoneBind.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A Y] [Nominal A Z]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F Y} [MulAction (FinPerm A) E.Q]
  {d : Z → Tree (thrSigF A F S).R Y} {G D K : Finset A}

variable {H : Env A W F Z} {T : Tbl A W F} {t : A} {o : Option F}
  {p r : Part A W F} {q : E.Q} {x : H.Q} {c : Tree (thrSigF A F S).R Z} {z : Z}

private noncomputable def side : Cfg A S W F Y :=
  ⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩

private theorem side_sup : Supports (↑D : Set A) (side : Cfg A S W F Y) := by
  intro π _
  simp [side, Cfg.smul_mk, Tbl.smul_nil, NomSepAlg.smul_emp]

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A Y] in
private theorem side_product (g : Part A W F) :
    BigJoin ((side : Cfg A S W F Y).part g) (side : Cfg A S W F Y).slots g := by
  let b : Cfg A S W F Y := side
  have h : b.slots = insert .rest {.env} := by simp [b, side, Cfg.slots, Tbl.nil]
  change BigJoin (b.part g) b.slots g
  rw [h]
  exact BigJoin.insert (by simp) (BigJoin.singleton _ _) (join_comm (join_emp g))

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A Y]
  [MulAction (FinPerm A) E.Q] in
private theorem join_side {σ : Cfg A S W F Y} (hf : Fits sem σ (E.part q)) :
    JRel sem E (D, σ, q) (D, σ, (side, E.part q, q)) :=
  .mk ⟨rfl, rfl, Mix.empty_right _, Mix.empty_right _, by simp [side],
    fun _ _ => rfl, Mix.empty_right _, join_emp _⟩ (side_product _) hf
    (Finset.Subset.refl _) (by simp [side])

omit [Nominal A Z] in
private theorem split_start (hk : Start E D T t p o q)
    (hv : Sound M sem E (D, Cfg.one T t (Tree.bind c d) p o, q)) :
    FRelOf sem E (Sound M sem E) d (D, Cfg.one T t (Tree.bind c d) p o, q)
      (D, Cfg.one T t c p o, (side, E.part q, q)) :=
  ⟨_, prel_one_bind, join_side hv.here.fits, Finset.Subset.refl _,
    fun _ _ => Finset.subset_union_left, hv, by simp [Cfg.one, hk.id]⟩

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A Y] [Nominal A Z]
  [MulAction (FinPerm A) E.Q] in
private theorem merge_done (ht : t ∈ K) (hf : Fits sem (Cfg.one T t (d z) r o) (E.part q)) :
    BRel sem E d (K, Cfg.oneRet T t z r o, (side, E.part q, q)) (K, Cfg.one T t (d z) r o, q) := by
  let τ : Cfg A S W F Z := Cfg.one T t (Tree.ret z) r o
  have hu := (Unret.refl τ).ret (FMap.val_single_self t (Tree.ret z, r))
    (Finset.notMem_empty t) rfl
  rw [show (τ.dropThr t).putOut t z r = Cfg.oneRet T t z r o from
    Cfg.one_dropThr_putOut T t _ _ _ o z] at hu
  refine ⟨τ, _, ?_, ?_, join_side hf, by simp [Cfg.oneRet, ht]⟩
  · simpa only [Cfg.oneRet, FMap.dom_single, Finset.insert_empty] using hu
  · simpa only [Tree.ret_bind] using (prel_one_bind (T := T) (t := t) (o := o)
      (p := r) (d := d) (c := Tree.ret z))

variable (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))

include hW hP hE hI hsem

-- An interactive end of the bind suffices. The principal return of
-- the prefix need not be the last step in the given schedule.
theorem prefix_exists (hd : FunSupports (↑G : Set A) d)
    (through : DetThruDone M sem D c p) (sub : D ⊆ G) (hk : Start E G T t p o q)
    (hv : Sound M sem E (G, Cfg.one T t (Tree.bind c d) p o, q))
    (he : ∃ σ q', Ends M sem E G (Cfg.one T t (Tree.bind c d) p o) q σ q') :
    ∃ K z r, (sys M sem (Env.quiet A W F Z)).SReach (G, Cfg.one T t c p o, E.part q)
      (K, Cfg.oneRet T t z r o, E.part q) := by
  obtain ⟨σ, q', hempty, L, hr⟩ := he
  obtain ⟨⟨L', τ, y⟩, hy, fy⟩ := (resume_split_sound hW).reach (split_start hk hv) hr
  let R := E.resume M sem d (fun _ => False)
  have st : Start R G T t p o (side, E.part q, q) :=
    hk.resume hW hP hE hI hsem hd (Finset.Subset.refl _) (fun _ _ _ h => h) side_sup (side_product _)
  obtain ⟨g, hg⟩ := hv.here.fits
  obtain ⟨K, z, r, hs⟩ := (through R G _ t T o sub st ⟨g, fitsAt_one_cast hg⟩).1
    ⟨τ, y, (fy.end_inv hempty).1, L', reach_resume_iff.2 hy⟩
  exact ⟨K, z, r, change_observer hs rfl⟩

private theorem show_resume (hd : FunSupports (↑G : Set A) d)
    (through : DetThruDone M sem D c p) (sub : D ⊆ G) (hk : Start E G T t p o q)
    (hf : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q))
    (done : (sys M sem (Env.quiet A W F Z)).SReach (G, Cfg.one T t c p o, E.part q)
      (K, Cfg.oneRet T t z r o, E.part q))
    (B : E.Q → Prop) (hinv : ∀ π : FinPerm A, (∀ a ∈ G, π a = a) → ∀ q, B q → B (π • q)) :
    ShLeB387 M sem (E.resume M sem d B) G
      (G, Cfg.one T t c p o, (side, E.part q, q)) (K, Cfg.oneRet T t z r o, (side, E.part q, q)) := by
  obtain ⟨g, hg⟩ := hf
  have st := hk.resume hW hP hE hI hsem hd (Finset.Subset.refl _) hinv side_sup (side_product _)
  exact (through (E.resume M sem d B) G _ t T o sub st ⟨g, fitsAt_one_cast hg⟩).2
    K z r (change_observer done rfl)

theorem prefix_shows (hd : FunSupports (↑G : Set A) d)
    (through : DetThruDone M sem D c p) (sub : D ⊆ G) (hk : Start E G T t p o q)
    (hv : Sound M sem E (G, Cfg.one T t (Tree.bind c d) p o, q))
    (done : (sys M sem (Env.quiet A W F Z)).SReach (G, Cfg.one T t c p o, E.part q)
      (K, Cfg.oneRet T t z r o, E.part q))
    (fit : Fits sem (Cfg.one T t (d z) r o) (E.part q)) :
    ShLeB387 M sem E G (G, Cfg.one T t (Tree.bind c d) p o, q) (K, Cfg.one T t (d z) r o, q) := by
  have idK := reach_names done.reach hk.id
  have h := show_resume hW hP hE hI hsem hd through sub hk hv.here.fits done
    (fun _ => False) (fun _ _ _ h => h)
  have fr := split_start hk hv
  have br := merge_done idK fit
  refine ⟨?_, infinite_resume hW hP fr br h⟩
  rintro Φ (_ | _) hΦ hf
  · exact finite_resume hW hP fr br h hΦ hf
  obtain ⟨⟨L, σ, y⟩, hy, hφ, hdiv⟩ := hf
  let B : E.Q → Prop := fun s => ∃ π : FinPerm A, (∀ a ∈ G, π a = a) ∧ π • s = y
  have bwd : ∀ π : FinPerm A, (∀ a ∈ G, π a = a) → ∀ s, B (π • s) → B s := by
    rintro π hπ s ⟨ρ, hρ, eq⟩
    exact ⟨ρ * π, fun a ha => by rw [FinPerm.mul_apply, hπ a ha, hρ a ha], by rw [mul_smul, eq]⟩
  have fwd : ∀ π : FinPerm A, (∀ a ∈ G, π a = a) → ∀ s, B s → B (π • s) := by
    intro π hπ s bs
    exact bwd π⁻¹ (fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)) _ (by simpa using bs)
  have by' : B y := ⟨1, fun _ _ => rfl, one_smul _ _⟩
  obtain ⟨b, _, hb⟩ := halt_reach (H := B) hy by'
  have kb : Start (E.halt B) G T t p o (q, b) :=
    ⟨hk.env.halt fwd, hk.id, hk.tbl, hk.part, hk.tok, fun π hπ => Prod.ext (hk.state π hπ) rfl⟩
  let C : (E.halt B).Q → Prop := fun s => s.2 = true ∧ B s.1
  have hC := show_resume hW hP hE hI hsem hd through sub kb hv.here.fits done C
    (fun π hπ _ a => ⟨a.1, fwd π hπ _ a.2⟩)
  obtain ⟨⟨L', τ, x, flag⟩, hx, ⟨_, π, hπ, heq⟩, hxdiv⟩ :=
    divergent_resume (E := E.halt B) hW hP C (fun π hπ _ a => ⟨a.1, bwd π hπ _ a.2⟩)
      (split_start kb (hv.halt b)) (merge_done (E := E.halt B) (q := (q, b)) idK fit) hC
      (fun _ _ _ _ _ hm => Bool.noConfusion hm.2.1)
      (fun _ h _ _ _ _ _ hm => Bool.noConfusion (h.1.symm.trans hm.1))
      hb ⟨rfl, by'⟩ (halt_div true (hdiv rfl))
  obtain ⟨_, hx', rfl⟩ := (halt_sim B).reach (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hx
  refine ⟨(L', τ, x), hx', ⟨π, hπ, ?_⟩, fun _ =>
    (halt_sim B).div (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hxdiv⟩
  change π • x = y at heq
  change Φ (π • τ, π • x)
  rw [heq]
  exact hΦ.2 rfl σ _ y hφ

end SSA.Pool.DoneBind.Proofs
