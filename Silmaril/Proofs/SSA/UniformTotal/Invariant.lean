module

public import Silmaril.SSA.UniformTotal.Defs
public import Silmaril.SSA.UniformTotal.Exit.Thms
public import Silmaril.SSA.UniformTotal.Levels.Thms
public import Silmaril.SSA.RunCong.Frame.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Conc.RoRuns.Thms

/-! Independent Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §§3.4–4 at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.TotalBounds.Proofs

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable {Post : PostL T l} {s D : Finset A} {c b : T.Tr (I.lab l)} {x : I.lab l}
  {q f qf : LPart A W T.Fml} {P J F : Set (LPart A W T.Fml)}

/-- A read-only bound at an unchanged holding with the required exit assertion. -/
theorem bound_return (h : LeRet I.Mt T.sem D c (Tree.ret x) q.1) (hx : q ∈ Post x) :
    Bounds Post D c (Tree.ret x) q := by
  refine ⟨h, fun m O ha => Machine.safeDTot_retRev h.valid'.sup ⟨?_, fun _ => rfl⟩⟩
  rwa [ha.set_self]

/-- Read-only refinement of a total tree gives a return with the original
post if the exit assertion ignores the lockset. -/
theorem recover (hw : NomSepAlg.W1 A W) (start : HasStart I.sig (I.lab l) T.sem D q.1)
    (ro : RoR I.Mt T.sem D c q.1) (bound : Bounds Post D c b q)
    (free : ∀ x, NoLockset (T := T) (Post x)) :
    ∃ x, LeRet I.Mt T.sem D c (Tree.ret x) q.1 ∧ q ∈ Post x := by
  obtain ⟨m, O, ha⟩ := SSA.Ref.exists_allows q.2
  have total := bound.2 m O ha
  obtain ⟨x, hx⟩ := ro_return start ro bound.1 total
  obtain ⟨L, mem, _⟩ := return_mem hw start hx bound.1 total
  have again := free x (q.1, q.2.set L) O mem
  change (q.1, (q.2.set L).set O) ∈ Post x at again
  rw [Obs.set_set, ha.set_self] at again
  exact ⟨x, hx, again⟩

/-- With a compatible entry, projection preserves the original lockset
whenever the matched return has the original physical part. -/
theorem recover_held (hw : NomSepAlg.W1 A W) (semFree : ∀ f v, v ∈ T.sem f → NoHeld v)
    (start : HasStart I.sig (I.lab l) T.sem D q.1)
    (ro : RoR I.Mt T.sem D c q.1) (bound : Bounds Post D c b q)
    (entry : q.2 = Obs.none ∨ ∃ m O, q.2.Allows m O ∧ HeldInv T.lvl q.1 O) :
    ∃ x, LeRet I.Mt T.sem D c (Tree.ret x) q.1 ∧ q ∈ Post x := by
  rcases entry with no | ⟨m, O, ha, hi⟩
  · have total := bound.2 0 ∅ (Or.inl no)
    obtain ⟨x, hx⟩ := ro_return start ro bound.1 total
    obtain ⟨L, mem, _⟩ := return_mem hw start hx bound.1 total
    rw [no, Obs.set_none, ← no] at mem
    exact ⟨x, hx, mem⟩
  · have total := track semFree (bound.2 m O ha) hi
    obtain ⟨x, hx⟩ := ro_return start ro bound.1 total
    obtain ⟨L, ⟨mem, _⟩, hi', same⟩ := return_mem hw start hx bound.1 total
    have eq := same_lockset hi' hi same
    rw [eq, ha.set_self] at mem
    exact ⟨x, hx, mem⟩

/-- Extend the same return bound from the smallest reservation to every
compatible frame and supporting reservation. -/
theorem frame_return (hw : NomSepAlg.W1 A W) (hx : LeRet I.Mt T.sem (s ∪ supp q.1) c (Tree.ret x) q.1)
    (mem : q ∈ Post x) (inv : q ∈ J) (frame : f ∈ F) (join : Join q f qf)
    (names : s ⊆ D) (known : supp qf.1 ⊆ D) :
    Bounds (T := T) (fun z => star (Post z ∩ J) F) D c (Tree.ret x) qf := by
  rw [part_W1 hw _ _ _ join.1, Finset.union_subset_iff] at known
  exact bound_return (LeRet.frame_runs hw T.sem_smul (hx.mono (Finset.union_subset names known.1)) join.1)
    ⟨q, f, ⟨mem, inv⟩, frame, join⟩

/-- If the recovered return can be chosen independently of the holding,
it gives one uniform witness after strengthening. -/
theorem uniform_return (hw : NomSepAlg.W1 A W)
    (common : ∀ q ∈ P ∩ J, LeRet I.Mt T.sem (s ∪ supp q.1) c (Tree.ret x) q.1 ∧ q ∈ Post x) :
    Uniform (T := T) (fun z => star (Post z ∩ J) F) s c (star (P ∩ J) F) := by
  refine ⟨Tree.ret x, ?_⟩
  rintro qf ⟨q, f, hq, hf, j⟩ D ds dq
  obtain ⟨hx, mem⟩ := common q hq
  exact frame_return hw hx mem hq.2 hf j ds dq

/-- A lockset-independent exit suffices. The invariant and frame may read the lockset. -/
theorem pointwise_roInv (hw : NomSepAlg.W1 A W) (base : Pointwise Post s c P)
    (free : ∀ x, NoLockset (T := T) (Post x))
    (ro : ∀ q ∈ P ∩ J, RoR I.Mt T.sem (s ∪ supp q.1) c q.1)
    (fit : ∀ q ∈ P ∩ J, HasStart I.sig (I.lab l) T.sem (s ∪ supp q.1) q.1) :
    Pointwise (T := T) (fun x => star (Post x ∩ J) F) s c (star (P ∩ J) F) := by
  rintro qf ⟨q, f, hq, hf, j⟩
  obtain ⟨b, hb⟩ := base q hq.1
  obtain ⟨x, hx, exit⟩ := recover hw (fit q hq) (ro q hq)
    (hb _ Finset.subset_union_left Finset.subset_union_right) free
  exact ⟨Tree.ret x, fun _ ds dq => frame_return hw hx exit hq.2 hf j ds dq⟩

/-- With compatible tokens, even the exit may read the lockset.
In the standard heap model use `thr_noHeld` for `semFree`. -/
theorem pointwise_roInv_held (hw : NomSepAlg.W1 A W) (semFree : ∀ f v, v ∈ T.sem f → NoHeld v)
    (base : Pointwise Post s c P)
    (entry : ∀ q ∈ P ∩ J, q.2 = Obs.none ∨ ∃ m O, q.2.Allows m O ∧ HeldInv T.lvl q.1 O)
    (ro : ∀ q ∈ P ∩ J, RoR I.Mt T.sem (s ∪ supp q.1) c q.1)
    (fit : ∀ q ∈ P ∩ J, HasStart I.sig (I.lab l) T.sem (s ∪ supp q.1) q.1) :
    Pointwise (T := T) (fun x => star (Post x ∩ J) F) s c (star (P ∩ J) F) := by
  rintro qf ⟨q, f, hq, hf, j⟩
  obtain ⟨b, hb⟩ := base q hq.1
  obtain ⟨x, hx, exit⟩ := recover_held hw semFree (fit q hq) (ro q hq)
    (hb _ Finset.subset_union_left Finset.subset_union_right) (entry q hq)
  exact ⟨Tree.ret x, fun _ ds dq => frame_return hw hx exit hq.2 hf j ds dq⟩

end SSA.Pool.TotalBounds.Proofs
