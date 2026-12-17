module

public import Silmaril.SSA.KrishnaswamiUnifLeft.Thread.PoolUnifLeft.Defs
public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Thms
public import Silmaril.SSA.KrishnaswamiSysSeq.Run.SysSeq.Thms
public import Silmaril.SSA.KrishnaswamiRenameRun.Run.SysRename.Thms

/-!
# Infinite marked moves after a loop thread leaves the pool

[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2* at
`1eb1e67f1527e94652b69e5cc936b85c4a3e0011`, `lean/SSA/SC/Thread/PoolUnifLeft.lean`.
See the [guide to (F0)](../../../../../docs/ssa/ssa-v2/krishnaswami-unif-left.md) for scope and provenance.
-/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Sys

variable {St : Type*} {S : Sys St} {P : St → Prop}

theorem Reach.proof_into_of_inf {s₀ u w : St} (hP : ∀ v, S.Reach s₀ v → S.Inf v → P v)
    (hu : S.Reach s₀ u) (hr : S.Reach u w) (hw : S.Inf w) : (S.into P).Reach u w := by
  induction hr with
  | refl => exact Reach.refl _
  | @tail w₁ w₂ h₁ ht ih =>
    have hi₁ : S.Inf w₁ := Inf.of_reach (Relation.ReflTransGen.single ht) hw
    have hP₂ : P w₂ := hP w₂ ((hu.trans h₁).tail ht) hw
    refine (ih hi₁).tail ?_
    rcases ht with hs | ⟨b, hm⟩
    · exact Or.inl ⟨hs, hP₂⟩
    · exact Or.inr ⟨b, hm, hP₂⟩

theorem Inf.proof_into_of {s₀ : St} (hP : ∀ v, S.Reach s₀ v → S.Inf v → P v) (h : S.Inf s₀) :
    (S.into P).Inf s₀ := by
  refine ⟨fun u => S.Reach s₀ u ∧ S.Inf u, ⟨Reach.refl _, h⟩, ?_⟩
  rintro u ⟨hu, hi⟩
  obtain ⟨s₁, s₂, hr, hm, hi₂⟩ := hi.unfold
  have hi₁ : S.Inf s₁ := Inf.of_move hm hi₂
  have hr₂ : S.Reach s₀ s₂ := (hu.trans hr).trans (Reach.move hm)
  exact ⟨s₁, s₂, Reach.proof_into_of_inf hP hu hr hi₁, ⟨hm, hP s₂ hr₂ hi₂⟩, hr₂, hi₂⟩

end Sys

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}

theorem proof_leftOnly_of_inv [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
    (E₀ : SSA.Pool.Env 𝔸 W Fml (Y ⊕ A))
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × E₀.Q → Prop}
    (hstep : ∀ u u', I u → (sys M sem E₀).step u u' → I u')
    (hmove : ∀ u acc u', I u → (sys M sem E₀).move u acc u' → I u')
    (hout : ∀ u, I u → ∀ s a r, u.2.1.out.val s ≠ some (Sum.inr a, r)) :
    Sys.Sim (sys M sem E₀) (sys M sem E₀.leftOnly) (fun u v => I u ∧ u = v) where
  step := by
    rintro u _ u' ⟨hI, rfl⟩ hs
    exact ⟨u', hs, hstep u u' hI hs, rfl⟩
  move := by
    rintro u _ acc u' ⟨hI, rfl⟩ hm
    have hI' := hmove u acc u' hI hm
    have ho := hout u hI
    cases hm with
    | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
      refine ⟨acc, _, EMove.mk (part := E₀.leftOnly.part) hF ⟨hmE, fun s a r o e => ?_⟩ hmv hfit hd,
        id, hI', rfl⟩
      subst e
      cases hmv with
      | cont ho' _ _ => exact absurd ho' (ho s a r)
  bot := by
    rintro u _ ⟨-, rfl⟩ hb
    exact hb

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}

theorem proof_leftOnly_resume [Nominal 𝔸 Y] (E : SSA.Pool.Env 𝔸 W Fml Y) {k k' : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}
    (F : E.Q → Prop) (hk : ∀ y, k (Sum.inl y) = k' (Sum.inl y)) :
    Sys.Sim (sys M sem (E.resume M sem k F).leftOnly) (sys M sem (E.resume M sem k' F))
      (fun u v => u = v) where
  step := by
    rintro u _ u' rfl hs
    exact ⟨u', hs, rfl⟩
  move := by
    rintro u _ acc u' rfl hm
    cases hm with
    | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
      obtain ⟨hmE, hl⟩ := hmE
      refine ⟨acc, _, EMove.mk (part := (E.resume M sem k' F).part) hF ?_ hmv hfit hd, id, rfl⟩
      rcases hmE with ⟨hR, hacc⟩ | hB
      · refine Or.inl ⟨?_, hacc⟩
        cases hR with
        | thr hl₀ hb => exact RsThr.thr hl₀ hb
        | @resume σ₂ g₁ g₁' q₀ s z₀ r o h1 h2 h3 =>
          cases z₀ with
          | inl y =>
            rw [hk y] at h3 ⊢
            exact RsThr.resume h1 h2 h3
          | inr a => exact absurd rfl (hl s a r o)
      · exact Or.inr hB
  bot := by
    rintro u _ rfl hb
    exact hb

end SC.Pool

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

theorem proof_loop_prefix_left (hW : NomSepAlg.W1 𝔸 W) {E : SSA.Pool.Env 𝔸 W Fml Y}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {D : Finset 𝔸}
    {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {a : A}
    {r : Part 𝔸 W Fml} {σc : Cfg 𝔸 S W Fml Y} {qc : E.Q} {t : 𝔸}
    (hthr : σ₁.pool.val t = some (Tree.ret (Sum.inr a), r))
    (hleft : FRelOf sem E (Sound M sem E) (Tree.go c) (D, σc, qc) (D, σ₁, x))
    (F : E.Q → Prop)
    (hval : Valid M sem (E.resume M sem (Tree.go c) F) leftPost (fun _ => ∅) t
      (D, σ₁.setThr t (Tree.dagger (Tree.lift c) a) r, x))
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach (D, σc, qc) u₁) :
    ∃ (n : ℕ) (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q),
      (sys M sem (E.resume M sem (Tree.go c) F).leftOnly).Reach
        (D, σ₁.setThr t (Tree.rounds c n a) r, x) (D₁, τ₁, x₁) ∧
      FRelOf sem E (Sound M sem E) (Tree.go c) u₁ (D₁, τ₁, x₁) := by
  have hw : Tree.bind (Tree.dagger (Tree.lift c) a) (Tree.go c) =
      Tree.bind (Tree.ret (Sum.inr a)) (Tree.go c) :=
    (Tree.dagger_lift_cont c a).trans (Tree.go_inr c a).symm
  have hRP : FRelOf sem E (Sound M sem E) (Tree.go c) (D, σc, qc)
      (D, σ₁.setThr t (Tree.dagger (Tree.lift c) a) r, x) :=
    hleft.setPool (fun ρ hρ => hρ.cont_setThr hthr hw)
      (by rw [Cfg.ids_setThr hthr]; exact hleft.ids)
  obtain ⟨⟨D₁, σi, x₁⟩, hv₁, hR₁⟩ := (resume_split_sound hW).reach hRP hr
  have hr₁ : (sys M sem (E.resume M sem (Tree.go c) F)).Reach
      (D, σ₁.setThr t (Tree.dagger (Tree.lift c) a) r, x) (D₁, σi, x₁) :=
    reach_resume_iff.2 hv₁
  -- it has no result on the right: its runs are runs beside the environment that takes none
  obtain ⟨_, hw₁, -, rfl⟩ := (proof_leftOnly_of_inv (M := M) (sem := sem)
    (E.resume M sem (Tree.go c) F)
    (I := fun u => Valid M sem (E.resume M sem (Tree.go c) F) leftPost (fun _ => ∅) t u)
    (fun u u' h hs => h.tr (Or.inl hs))
    (fun u acc u' h hm => h.tr (Or.inr ⟨acc, hm⟩))
    (fun u h s a' r' ho => by
      obtain ⟨-, y, hy⟩ := h.here.2.out s _ _ ho
      cases hy)).reach ⟨hval, rfl⟩ hr₁
  -- the pool before the loop
  have hσ₀ : PRel (Bnd (Tree.dagger (Tree.lift c))) InlRel
      ((Cfg.inl σ₁).setThr t (Tree.ret (Sum.inr a)) r)
      (σ₁.setThr t (Tree.dagger (Tree.lift c) a) r) :=
    (prel_inl _ σ₁).setThr t
      (show Bnd _ (Tree.ret (Sum.inr a)) _ from
        (Tree.ret_bind (Sum.inr a) (Sum.elim Tree.ret (Tree.dagger (Tree.lift c)))).symm) r
  obtain ⟨n, hn⟩ := cut_reach (c := Tree.lift c) (E := (E.resume M sem (Tree.go c) F).leftOnly)
    (fun x' : A => (Tree.ret (Sum.inr x') : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))) hw₁ _ hσ₀
  have hτ : PRel (CutGE (Tree.lift c)
      (fun x' : A => (Tree.ret (Sum.inr x') : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))) n) InlRel
      ((Cfg.inl σ₁).setThr t (Tree.ret (Sum.inr a)) r) (σ₁.setThr t (Tree.rounds c n a) r) :=
    ((prel_inl (Tree.cutOff (Tree.lift c)
      (fun x' : A => (Tree.ret (Sum.inr x') : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))) n) σ₁).mono
      (fun a₀ y h => ⟨n, le_rfl, h⟩) fun _ _ h => h).setThr t
      ⟨n, le_rfl, ((Tree.ret_bind (Sum.inr a) _).trans (Tree.cutOff_lift c n a)).symm⟩ r
  obtain ⟨τ₁, σ₀₁, hrτ, hB₁, hC₁⟩ := hn _ hτ
  refine ⟨n, D₁, τ₁, x₁, hrτ, hR₁.setPool (fun ρ hρ => PRel.cont_of_shadow hB₁ hC₁ hρ) ?_⟩
  have h1 : τ₁.pool.dom = σi.pool.dom := hC₁.pool.dom_eq.trans hB₁.pool.dom_eq.symm
  have h2 : τ₁.out.dom = σi.out.dom := hC₁.out.dom_eq.trans hB₁.out.dom_eq.symm
  rw [h1, h2]
  exact hR₁.ids

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
theorem Cfg.proof_one_tok [Nominal 𝔸 Y] (T : Tbl 𝔸 W Fml) (t : 𝔸) (w : Tree (thrSigF 𝔸 Fml S).R Y)
    (p : Part 𝔸 W Fml) (o : Option Fml) : (Cfg.one T t w p o).tok.val t = o :=
  tokOne_val_self t o

section OneLoop

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {d : A → Tree (thrSigF 𝔸 Fml S).R Y}

theorem proof_infs_cutOff_of_left (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂) (hcs : FunSupports (↑sd : Set 𝔸) c)
    (_hds : FunSupports (↑sd : Set 𝔸) d)
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml}
    {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml} {q : E.Q} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
    (hK : Start E D T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) u)
    (ht : t ∉ u.2.1.pool.dom) (hi : (sys M sem E).Inf u) :
    ∃ n : ℕ, Infs M sem E D (Cfg.one T t (Tree.cutOff c d n a) p o) q := by
  -- the pool, the thread and the part beside it
  have hthr0 : (Cfg.one T t (Tree.dagger c a) p o : Cfg 𝔸 S W Fml Y).pool.val t =
      some (Tree.dagger c a, p) := FMap.val_single_self _ _
  have htok : (Cfg.one T t (Tree.dagger c a) p o : Cfg 𝔸 S W Fml Y).tok.val t = o :=
    Cfg.proof_one_tok T t _ p o
  have htbl : (Cfg.one T t (Tree.dagger c a) p o : Cfg 𝔸 S W Fml Y).toTbl = T := rfl
  have hids : (Cfg.one T t (Tree.dagger c a) p o : Cfg 𝔸 S W Fml Y).pool.dom ∪
      (Cfg.one T t (Tree.dagger c a) p o : Cfg 𝔸 S W Fml Y).out.dom ⊆ D :=
    Cfg.one_idsD16 T hK.id _ _ _
  obtain ⟨g₁, hside⟩ := split_sideD16 hthr0 hF
  -- the loop is valid on runs, and the pool is sound
  have hvd : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) p :=
    ValidRuns.dagger hW hM hE hI hsem (Post := fun _ => Set.univ) (fun _ _ _ => subset_rfl) hcs hc
      hsd ha hm
  have hSound : Sound M sem E (D, Cfg.one T t (Tree.dagger c a) p o, q) :=
    (hvd.valid hW (Finset.Subset.refl D) hK (stopOk_empty o) hF).sound
  -- the reading forth at the start, with `t` at a result on the right
  have hleft : FRelOf sem E (Sound M sem E) (Tree.go c) (D, Cfg.one T t (Tree.dagger c a) p o, q)
      (D, Cfg.one T t (Tree.ret (Sum.inr a)) p o,
        ((Cfg.one T t (Tree.dagger c a) p o).sansD16 t, g₁, q)) := by
    have h := split_frel_of (I := Sound M sem E) (d := Tree.go c) hthr0 hF hside hids
      (Tree.ret (Sum.inr a)) (by rw [Tree.go_inr, Cfg.setThr_self hthr0]; exact hSound)
    rwa [Tree.go_inr, Cfg.setThr_self hthr0, htok, htbl] at h
  -- the environment that goes on with the loop, at the start
  let F : E.Q → Prop := fun _ => False
  have hσ₂ : Supports (↑D : Set 𝔸) ((Cfg.one T t (Tree.dagger c a) p o).sansD16 t) :=
    Cfg.supports_withTbl (Cfg.supports_dropTok
      (Cfg.supports_dropThr (hK.known hvd.sup).pool (Finset.mem_coe.2 hK.id))
      (Finset.mem_coe.2 hK.id)) Tbl.supports_nil
  have hStart : Start (E.resume M sem (Tree.go c) F) D T t p o
      ((Cfg.one T t (Tree.dagger c a) p o).sansD16 t, g₁, q) :=
    Start.resume hW hM hE hI hsem hcs.resume hsd (fun _ _ _ h => h) hK hσ₂ hside
  have hfit₁ : ∀ w : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A), Fits sem (Cfg.one T t w p o) g₁ := by
    intro w
    have h := split_fitsD16 hthr0 hF hside w
    rwa [htok, htbl] at h
  -- the loop that returns on the left is valid beside it
  have hval : Valid M sem (E.resume M sem (Tree.go c) F) leftPost (fun _ => ∅) t
      (D, Cfg.one T t (Tree.dagger (Tree.lift c) a) p o,
        ((Cfg.one T t (Tree.dagger c a) p o).sansD16 t, g₁, q)) :=
    (validRuns_dagger_lift hW hM hE hI hsem hvd).valid hW (Finset.Subset.refl D) hStart
      (stopOk_empty _) (hfit₁ _)
  -- the prefix: a run of the one thread with `n` rounds
  obtain ⟨n, D₁, τ₁, x₁, hrL, hR₁⟩ := proof_loop_prefix_left (M := M) hW
    (σ₁ := Cfg.one T t (Tree.ret (Sum.inr a)) p o)
    (x := ((Cfg.one T t (Tree.dagger c a) p o).sansD16 t, g₁, q)) (FMap.val_single_self _ _) hleft F
    (by rw [Cfg.setThr_oneD16]; exact hval) hr
  rw [Cfg.setThr_oneD16] at hrL
  obtain ⟨_, hrG, rfl⟩ := (proof_leftOnly_resume (M := M) (sem := sem) E (k := Tree.go c)
    (k' := Tree.go c) F fun _ => rfl).reach rfl hrL
  obtain ⟨_, hrK, rfl⟩ := (proof_leftOnly_resume (M := M) (sem := sem) E (k := Tree.go c)
    (k' := Sum.elim Tree.ret d) F fun _ => rfl).reach rfl hrL
  -- the rounds are valid beside the environment that goes on, at the end of the prefix
  have hvR := ((ValidRuns.rounds hW hM hE hI hsem hJ hcs hc n hsd ha hm).valid hW
    (Finset.Subset.refl D) hStart (stopOk_empty _) (hfit₁ _)).reach hrG
  -- `t` is gone there
  have hGone : Gone t (D₁, τ₁, x₁) := by
    obtain ⟨ρ₁, hP, hJR, hsub, -, -, -⟩ := hR₁
    refine ⟨hsub (reach_names hr hK.id), ?_, ?_⟩
    · cases hτt : τ₁.pool.val t with
      | none => rfl
      | some e =>
        exfalso
        obtain ⟨c₀, hc₀, -⟩ := hP.thr (c := e.1) (p := e.2) hτt
        cases hJR with
        | mk hsp _ _ _ _ => exact ht (FMap.mem_dom_of_eq_some (hsp.pool.left hc₀))
    · exact FMap.not_mem_dom_iff.1 (by rw [hP.out_empty]; exact Finset.notMem_empty t)
  have hNo := hvR.noOut hGone
  -- the rest of the run, beside the environment that goes on with `d`
  have hiG : (sys M sem (E.resume M sem (Tree.go c) F)).Inf (D₁, τ₁, x₁) :=
    inf_resume_iff.2 (Sys3.inf_apart_false_iff.2 ((resume_split_sound hW).inf hR₁ hi))
  have hiL := (proof_leftOnly_of_inv (M := M) (sem := sem) (E.resume M sem (Tree.go c) F)
    (I := NoOut M sem (E.resume M sem (Tree.go c) F))
    (fun u u' h hs w hw => h w (Relation.ReflTransGen.head (Or.inl hs) hw))
    (fun u acc u' h hm w hw => h w (Relation.ReflTransGen.head (Or.inr ⟨acc, hm⟩) hw))
    (fun u h s a' r' ho => by
      rw [h u (Sys.Reach.refl u) s] at ho
      cases ho)).inf ⟨hNo, rfl⟩ hiG
  have hiK := (proof_leftOnly_resume (M := M) (sem := sem) E (k := Tree.go c)
    (k' := Sum.elim Tree.ret d) F fun _ => rfl).inf rfl hiL
  have hiW := Sys3.inf_apart_false_iff.1 (inf_resume_iff.1 (Sys.Inf.of_reach hrK hiK))
  -- read back: the pool of the loop cut off
  have hB := split_brelD16 (d := Sum.elim Tree.ret d) hthr0 hF hside (Finset.Subset.refl D) hids
    (Tree.rounds c n a)
  rw [htok, htbl, Cfg.setThr_oneD16] at hB
  exact ⟨n, (resume_merge hW hM).inf hB hiW⟩

theorem proof_infs_dagger_split (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂) (hcs : FunSupports (↑sd : Set 𝔸) c)
    (hds : FunSupports (↑sd : Set 𝔸) d)
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml}
    {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml} {q : E.Q} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
    (hK : Start E D T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hi : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    (∃ n : ℕ, Infs M sem E D (Cfg.one T t (Tree.cutOff c d n a) p o) q) ∨
      ((sys M sem E).into fun u => t ∈ u.2.1.pool.dom).Inf
        (D, Cfg.one T t (Tree.dagger c a) p o, q) := by
  by_cases hex : ∃ u, (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) u ∧
      t ∉ u.2.1.pool.dom ∧ (sys M sem E).Inf u
  · obtain ⟨u, hr, ht, hiu⟩ := hex
    exact Or.inl (proof_infs_cutOff_of_left hW hM hE hI hsem hJ hcs hds hc hsd ha hm hK hF hr ht hiu)
  · refine Or.inr (Sys.Inf.proof_into_of (fun v hr hiv => ?_) hi)
    by_contra ht
    exact hex ⟨v, hr, ht, hiv⟩

end OneLoop

section Unif

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_unif_dagger_supports (H : UnifHypR M sem J J' sd c c' τ) :
    FunSupports (↑sd : Set 𝔸) (fun x => Tree.dagger c' (τ x)) := fun π hπ x => by
  rw [H.hcs'.dagger π hπ (τ x), H.hτs π hπ x]

theorem LeRet.proof_unif_infs_of_left (H : UnifHypR M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D D₁ : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    {q : E.Q} (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hr : (sys M sem E).Reach (D₁, Cfg.one T t (Tree.dagger c a) p o, q) u)
    (ht : t ∉ u.2.1.pool.dom) (hi : (sys M sem E).Inf u) :
    Infs M sem E D₁ (Cfg.one T t (Tree.dagger c' (τ a)) p o) q := by
  obtain ⟨n, hn⟩ := proof_infs_cutOff_of_left H.hW H.hM H.hE H.hI H.hsem H.hJ H.hcs
    (proof_unif_dagger_supports H) H.hc (hsd.trans hD) (ha.mono (Finset.coe_subset.2 hD))
    (H.hJ D D₁ hD hm) hK hF hr ht hi
  exact (LeRet.unif_cutOff_runs H hle n hsd ha hm).shows.infs E D₁ q t T o hD hK (stopOk_empty o)
    (fits_one_iff.1 hF) hn

theorem LeRet.proof_unif_infs_split (H : UnifHypR M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D D₁ : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    {q : E.Q} (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hi : Infs M sem E D₁ (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D₁ (Cfg.one T t (Tree.dagger c' (τ a)) p o) q ∨
      ((sys M sem E).into fun u => t ∈ u.2.1.pool.dom).Inf
        (D₁, Cfg.one T t (Tree.dagger c a) p o, q) := by
  rcases proof_infs_dagger_split H.hW H.hM H.hE H.hI H.hsem H.hJ H.hcs (proof_unif_dagger_supports H) H.hc
    (hsd.trans hD) (ha.mono (Finset.coe_subset.2 hD)) (H.hJ D D₁ hD hm) hK hF hi with
    ⟨n, hn⟩ | h
  · exact Or.inl ((LeRet.unif_cutOff_runs H hle n hsd ha hm).shows.infs E D₁ q t T o hD hK
      (stopOk_empty o) (fits_one_iff.1 hF) hn)
  · exact Or.inr h

end Unif

end SC.Pool

end SSA
