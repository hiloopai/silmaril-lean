module

public import Silmaril.SSA.RunCong.Iter.Defs
import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFrame.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.15 row 2,
`212a869c4e9041f8e76f2ae708ad5dfabe25f039`. See `NOTICES/KrishnaswamiSSA`.
Silmaril, 2026-12-17. Strengthen the common-prefix argument of
SC `PoolGuess` and replace `Kept.gone` with a fact about actual runs.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

namespace Iter.Proofs

section Agreement

variable {St : Type*} {U V : Sys St} {Tk : St → Bool → St → Prop}

/-- Keep both readings of the prefix preceding the first exceptional move.
The source reading is needed to apply a postcondition on runs. -/
private def common (U V : Sys St) : Sys St :=
  { U with move := fun u b v => U.move u b v ∧ V.move u b v }

private theorem common_agree (h : Sys.AgreeM U V Tk) : Sys.AgreeM U (common U V) Tk :=
  ⟨fun _ _ hs => hs, fun _ _ _ hm => (h.move _ _ _ hm).imp_left (And.intro hm), fun _ hb => hb⟩

private theorem common_right (h : Sys.AgreeM U V Tk) : Sys.Sim (common U V) V Eq where
  step := by rintro u _ v rfl hs; exact ⟨v, h.step _ _ hs, rfl⟩
  move := by rintro u _ b v rfl hm; exact ⟨b, v, hm.2, id, rfl⟩
  bot := by rintro u _ rfl hb; exact h.bot _ hb

private theorem common_reach (h : Sys.AgreeM U V Tk) {s s' : St}
    (hr : (common U V).Reach s s') : U.Reach s s' ∧ V.Reach s s' := by
  obtain ⟨_, hv, rfl⟩ := (common_right h).reach rfl hr
  refine ⟨?_, hv⟩
  clear hv
  induction hr with
  | refl => exact Sys.Reach.refl _
  | tail _ ht ih =>
    rcases ht with hs | ⟨_, hm, _⟩
    · exact ih.trans (Sys.Reach.step hs)
    · exact ih.trans (Sys.Reach.move hm)

theorem reach_both (h : Sys.AgreeM U V Tk) {s s' : St} (hr : U.Reach s s') :
    V.Reach s s' ∨ ∃ w b v, (U.Reach s w ∧ V.Reach s w) ∧ U.move w b v ∧ Tk w b v ∧
      U.Reach v s' := by
  rcases (common_agree h).reach hr with hv | ⟨w, b, v, hw, rest⟩
  · exact .inl (common_reach h hv).2
  · exact .inr ⟨w, b, v, common_reach h hw, rest⟩

theorem inf_both (h : Sys.AgreeM U V Tk) {s : St} (hi : U.Inf s) :
    V.Inf s ∨ ∃ w b v, (U.Reach s w ∧ V.Reach s w) ∧ U.move w b v ∧ Tk w b v ∧ U.Inf v := by
  rcases (common_agree h).inf hi with hv | ⟨w, b, v, hw, rest⟩
  · exact .inl ((common_right h).inf rfl hv)
  · exact .inr ⟨w, b, v, common_reach h hw, rest⟩

end Agreement

section Gone

variable {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W Fml X} {t : 𝔸}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- An absent id that is known stays absent from both the pool and the outbox. -/
private theorem absent_always (hid : t ∈ v.1) (hp : v.2.1.pool.val t = none)
    (ho : v.2.1.out.val t = none) :
    (sys M sem E).Always (fun u => u.2.1.out.val t = none) v := by
  refine Sys.always_of_inv (I := fun u => t ∈ u.1 ∧ u.2.1.pool.val t = none ∧ u.2.1.out.val t = none)
    ?_ (fun _ h => h.2.2) ⟨hid, hp, ho⟩
  rintro u u' ⟨ht, hpool, hout⟩ (hs | ⟨_, hm⟩)
  · cases hs with
    | @mk D σ σ' q s B N z hf step hd =>
      have hne : t ≠ s := fun e => FMap.not_mem_dom_iff.mpr hpool (e ▸ step.mem_pool)
      have htB : t ∉ B := fun he => Finset.disjoint_left.mp hd he (Finset.mem_union_left _ ht)
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ ht),
        (step.pool_val_other hne htB).trans hpool, (step.out_val_other hne).trans hout⟩
  · cases hm with
    | mk _ _ move _ _ =>
      obtain ⟨ep, sub⟩ := move.ids
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ ht), ep ▸ hpool,
        FMap.not_mem_dom_iff.mp (fun e => FMap.not_mem_dom_iff.mpr hout (sub e))⟩

/-- Once the principal leaves, run validity prevents any remaining child
from producing a result on any continuation of this run. -/
theorem no_results {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hv : Valid M sem E Post Sp t v) (hid : t ∈ v.1) (hp : v.2.1.pool.val t = none)
    (ho : v.2.1.out.val t = none) :
    (sys M sem E).Always (fun u => ∀ s, u.2.1.out.val s = none) v := by
  intro w hw s
  cases he : w.2.1.out.val s with
  | none => rfl
  | some e =>
    obtain ⟨x, r⟩ := e
    obtain ⟨rfl, _⟩ := (hv.okAt hw).out s x r he
    rw [absent_always hid hp ho w hw] at he
    cases he

end Gone

variable {E : Env 𝔸 W Fml Y} {F : E.Q → Prop}

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem loops_agree : Sys.AgreeM
    (sys M sem (E.loop M sem c F)) (sys M sem (E.loop M sem c' F))
    (Take E (fun z _ u => u = Tree.go c z) (fun x => F x.2.2)) where
  step _ _ hs := hs
  bot _ hb := hb
  move u b v hm := by
    have h := guess_agree (M := M) (sem := sem) (E := E)
      (Rs := fun z _ u => u = Tree.go c z) (d := Tree.go c') (fun _ _ _ he => he) F (fun x => F x.2.2)
    refine h.move u b v ?_
    cases hm with
    | mk hf hm mv hf' hd =>
      exact .mk hf ⟨resume_guess hm.1 (fun _ _ _ _ _ => rfl), hm.2⟩ mv hf' hd

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem loops_after_take : Sys.Sim
    (sys M sem (E.loop M sem c F)) (sys M sem (E.loop M sem c' F))
    (fun u v => v = u ∧ (sys M sem (E.loop M sem c F)).Always (fun w => ∀ s, w.2.1.out.val s = none) u) :=
  (loops_agree (M := M) (sem := sem) (E := E) (F := F) (c := c) (c' := c')).sim_of_inv
    (I := (sys M sem (E.loop M sem c F)).Always (fun w => ∀ s, w.2.1.out.val s = none))
    (fun _ _ h hs => h.step hs) (fun _ _ _ h hm => h.move hm)
    (fun _ _ _ h ⟨s, _, _, _, _, ho, _⟩ => by rw [h.here s] at ho; cases ho)

end Iter.Proofs

end SSA.Pool
