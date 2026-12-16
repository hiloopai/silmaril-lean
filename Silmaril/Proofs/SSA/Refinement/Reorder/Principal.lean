module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkPast.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Thms

/-! Move an initially known live principal’s token to the observer.
The first slot calculation follows Silmaril’s StopTransfer proof. The rest of
the proof uses Neel Krishnaswami’s framed observer. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Reorder.Proofs

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable {σ τ : Cfg 𝔸 S W Fml X} {g gf z : Part 𝔸 W Fml} {t i : 𝔸} {φ : Fml}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem absorb (h : FitsAt sem σ g z) (ht : σ.tok.val t = some φ) :
    ∃ g₁, Join g (runTok W t φ) g₁ ∧ FitsAt sem (σ.dropTok t) g₁ z := by
  have he := Cfg.env_mem_slots (σ := σ)
  have hi := Cfg.tok_mem_slots.mpr (FMap.mem_dom_of_eq_some ht)
  obtain ⟨b, _, hb, hj, _, hk⟩ := h.prod.take2 he hi (by simp)
  rw [Cfg.part_tok_of ht] at hj
  obtain ⟨g₁, hp, hq⟩ := join_assoc' hk hj
  refine ⟨g₁, hp, ?_, h.agree, h.good, h.out⟩
  rw [Cfg.slots_dropTok, Cfg.part_env _ g, Cfg.part_dropTok]
  exact BigJoin.del2 emp he (by simp) hb hq

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem drops (σ : Cfg 𝔸 S W Fml X) (i t : 𝔸) :
    (σ.dropTok i).dropTok t = (σ.dropTok t).dropTok i := by
  have eq : (σ.tok.erase i).erase t = (σ.tok.erase t).erase i := by
    apply FMap.ext_val
    funext a
    by_cases h : a = i <;> by_cases k : a = t <;> simp_all
  exact congrArg (fun tk => { σ with tok := tk }) eq

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
private theorem drop_step {B N} (st : Step M sem σ g i B N τ) (h : FitsAt sem σ g z)
    (fit : FitsAt sem (σ.dropTok t) gf z) (ht : t ∈ τ.pool.dom) (hb : t ∉ B) :
    Step M sem (σ.dropTok t) gf i B N (τ.dropTok t) := by
  cases st with
  | base val side hj act hj' =>
    obtain ⟨_, rest, j⟩ := Cfg.take_thr h.prod val
    obtain rfl := rest.func side
    obtain rfl := join_func hj j
    obtain ⟨_, he, he'⟩ := Cfg.take_thr fit.prod val
    obtain rfl := join_cancel (join_comm he') (join_comm hj)
    exact Step.base (σ := σ.dropTok t) val he hj act hj'
  | @fork _ Q _ _ _ _ _ _ a _ val pr part hj hp ho act prod ha =>
    obtain rfl := prod.func h.prod
    have ne : a ≠ t := fun eq => hb (eq ▸ Finset.mem_singleton_self _)
    have eq : ∀ ρ : Cfg 𝔸 S W Fml X, (ρ.setTok a Q).dropTok t = (ρ.dropTok t).setTok a Q :=
      fun ρ => congrArg (fun tk => { ρ with tok := tk }) (fmap_erase_insert_comm ρ.tok ne Q)
    rw [eq]
    exact Step.fork (σ := σ.dropTok t) val pr part hj hp ho act fit.prod ha
  | stop val tok tab part =>
    have ne : i ≠ t := (Finset.mem_erase.mp ht).1.symm
    rw [drops]
    exact Step.stop (σ := σ.dropTok t) val ((FMap.val_erase_of_ne _ ne).trans tok) tab part
  | stopRest val tok part tab hj =>
    have ne : i ≠ t := (Finset.mem_erase.mp ht).1.symm
    rw [drops]
    exact Step.stopRest (σ := σ.dropTok t) val ((FMap.val_erase_of_ne _ ne).trans tok) part tab hj
  | ret val => exact Step.ret (σ := σ.dropTok t) val
  | join val act => exact Step.join (σ := σ.dropTok t) val act
  | detach val act => exact Step.detach (σ := σ.dropTok t) val act
  | newlock val act => exact Step.newlock (σ := σ.dropTok t) val act
  | acquire val act => exact Step.acquire (σ := σ.dropTok t) val act
  | release val act => exact Step.release (σ := σ.dropTok t) val act
  | destroy val act => exact Step.destroy (σ := σ.dropTok t) val act

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem drop_move {g' l} (h : Move sem σ g l τ g') (hf : FitsAt sem σ g z)
    (ht : t ∈ σ.pool.dom) :
    (∀ y r o, l ≠ .cont t y r o) ∧ Move sem (σ.dropTok t) g l (τ.dropTok t) g' := by
  cases h with
  | quiet eq => exact ⟨by simp, .quiet eq⟩
  | node act hd => exact ⟨by simp, Move.node (σ := σ.dropTok t) act hd⟩
  | @cont _ i x p p' out part j =>
    have ne : i ≠ t := fun eq => Finset.disjoint_left.mp hf.out ht (eq ▸ FMap.mem_dom_of_eq_some out)
    have same : (σ.dropTok t).tok.val i = σ.tok.val i := FMap.val_erase_of_ne _ ne
    refine ⟨fun _ _ _ eq => ne (MvLbl.cont.inj eq).1, ?_⟩
    rw [drops, ← same]
    exact Move.cont (σ := σ.dropTok t) out (by simpa only [Cfg.tokPart, same] using part) j

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
private theorem drop_run {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (path : (sys M sem E).Reach u v) (id : t ∈ u.1) (tok : u.2.1.tok.val t = some φ)
    (frame : Join (E.part u.2.2) (runTok W t φ) gf) (live : t ∈ v.2.1.pool.dom) :
    ∃ gf', Join (E.part v.2.2) (runTok W t φ) gf' ∧
      (sys M sem (E.framed sem t (runTok W t φ))).Reach
        (u.1, u.2.1.dropTok t, u.2.2, some gf) (v.1, v.2.1.dropTok t, v.2.2, some gf') := by
  induction path with
  | refl => exact ⟨_, frame, .refl _⟩
  | tail run tr ih =>
    rcases tr with st | ⟨acc, mv⟩
    · cases st with
      | mk hf step fresh =>
        have hb := Finset.disjoint_right.mp fresh (Finset.mem_union_left _ (reach_names run id))
        have old := (Finset.mem_union.mp (step.pool_dom live)).resolve_right hb
        obtain ⟨gf', j, pre⟩ := ih old
        obtain ⟨_, k, fit⟩ := absorb hf ((live_token id run old).trans tok)
        obtain rfl := join_func k j
        exact ⟨_, j, pre.tail (.inl (.mk fit (drop_step step hf fit live hb) fresh))⟩
    · cases mv with
      | mk hf env move fit fresh =>
        have old := move.pool_eq ▸ live
        have tok' := (live_token id run old).trans tok
        obtain ⟨gf', j, pre⟩ := ih old
        obtain ⟨_, k, left⟩ := absorb hf tok'
        obtain rfl := join_func k j
        obtain ⟨z', fit⟩ := fit
        obtain ⟨gf'', k', right⟩ := absorb fit ((move.tok_of hf.out old).trans tok')
        obtain ⟨nc, mv'⟩ := drop_move move hf old
        exact ⟨gf'', k', pre.tail (.inr ⟨acc, .mk left (.keep env k' nc move.ok)
          (mv'.frame j k') ⟨_, right⟩ fresh⟩)⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem drop_one (T : Tbl 𝔸 W Fml) (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (o : Option Fml) :
    (Cfg.one T t c p o).dropTok t = Cfg.one T t c p none := by
  have eq : (tokOne t o).erase t = tokOne t none := by
    apply FMap.ext_val
    funext a
    by_cases h : a = t
    · subst a
      rw [FMap.val_erase_self, tokOne_val_self]
    · rw [FMap.val_erase_of_ne _ h, tokOne_val_of_ne h, tokOne_val_of_ne h]
  exact congrArg (fun tk => { Cfg.one T t c p o with tok := tk }) eq

theorem principal (hw : NomSepAlg.W1 𝔸 W)
    (hs : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (dom : Domain M sem (fun _ => ∅) D c p) : Stops M sem (fun _ => ∅) D c p := by
  intro E _ B q t T o sub start ok fit K τ q' run κ r node
  have nf := free_iff_no_lFault.mp (dom.free E B q t T o sub start ok fit) _ run
  obtain ⟨φ, token, _⟩ := not_thrFault_stop (fun h => nf ⟨t, _, _, node, h⟩)
  have live := FMap.mem_dom_of_eq_some node
  have initial := (live_token start.id run live).symm.trans token
  have tok : o = some φ := (tokOne_val_self t o).symm.trans initial
  obtain ⟨z, hz⟩ := fit
  obtain ⟨gf, frame, hz'⟩ := absorb hz initial
  obtain ⟨gf', _, path⟩ := drop_run run start.id initial frame live
  rw [drop_one] at hz' path
  have suppTok : supp (runTok W t φ) ⊆ B := by
    rw [supp_runTok]
    exact Finset.insert_subset start.id (start.tok φ tok)
  have suppG : supp gf ⊆ B := by
    rw [part_W1 (Fml := Fml) hw _ _ _ frame]
    exact Finset.union_subset (start.env.supp_part (Finset.Subset.refl _) start.state) suppTok
  have st : Start (E.framed sem t (runTok W t φ)) B T t p none (q, some gf) :=
    ⟨start.env.framed hw hs start.id suppTok, start.id, start.tbl, start.part, by simp,
      supports_pair start.state fun π fix => congrArg some (supports_iff_supp.mpr suppG π fix)⟩
  have no := free_iff_no_lFault.mp (dom.free _ _ _ _ _ _ sub st (stopOk_empty _) ⟨_, hz'⟩) _ path
  obtain ⟨_, impossible, _⟩ := not_thrFault_stop (fun bad => no ⟨t, _, _, node, bad⟩)
  have bad := (FMap.val_erase_self τ.tok t).symm.trans impossible
  cases bad

end SSA.Refinement.Reorder.Proofs
