module

public import Silmaril.Proofs.SSA.BasePreservation.ObservedHeaps.Force
public import Silmaril.Proofs.SSA.BasePreservation.ObservedHeaps.Trial
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms

/-! Read and free one offered word. A real return to the empty heap
precludes both a hidden frame and a read-only invariant. -/

public section
namespace SSA.BasePreservation.ObservedHeaps.Proofs
open Ref Nom SSA.Std SepAlg BaseStructure Standard Escape Coarse
open Weakening (ptr load val_ptr)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {R : Rule → Prop}
local notation "Md" => model N

private theorem realStep (f : SEOp) (v : Tm sig .pure Γ (sig.esrc f))
    (t : RTm Md (sig.etrg f :: Γ) (.arr Data) .reg) (γ : (Md).env Γ)
    {b : (Md).ty (sig.etrg f)} {w u : Heap N}
    (eq : (mach N).step ⟨f, (Md).val v γ⟩ w = some {Res.mk ∅ (b, u)}) :
    (Md).M.Step ((RTm.op f v t).den γ) w ∅ (t.den (γ, b)) u := by
  refine ⟨⟨.inl f, _⟩, fun x => t.den (γ, x), _, b, ?_, eq, rfl, Finset.empty_subset _,
    ⟨_, (RTm.op f v t).supports_den γ, Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _, rfl⟩
  rw [RTm.den, Tree.node_eq_bind]; rfl

private theorem clears (γ : (Md).env Γ) (a : N) (v : Val N) :
    (Md).M.Exits ((load (𝔸 := N) (.z : Var (Addr :: Γ) Addr)).den (γ, a)) (Heap.single a v) ∅ v emp := by
  let j : RTm Md (.unit :: Data :: Addr :: Γ) (.arr Data) .reg := .app .stoup (.var (.s .z))
  let t := RTm.op (I := model N) .free (.var (.s .z)) j
  let w := Heap.single a v
  have read := realStep .read (.var .z) t (γ, a) (b := v) (w := w) (u := w) (by
    rw [Model.val_var]
    change (mach N).step ⟨.read, a⟩ w = _
    rw [Std.step_read a w, show w.val a = some v from single_val_self a v]; rfl)
  have free := realStep .free (.var (.s .z)) j ((γ, a), v) (b := ()) (w := w) (u := emp) (by
    rw [Model.val_var]
    change (mach N).step ⟨.free, a⟩ w = _
    rw [Std.step_free a w, ite_eq_left (by simp [w]),
      show w.erase a = emp from Std.erase_single a v]; rfl)
  have ret : (Md).M.Exits (j.den (((γ, a), v), ())) emp ∅ v emp := by
    simp only [j, RTm.den, Model.val_var, Model.var]
    exact .ret _ _
  simpa only [Finset.empty_union] using! Machine.Exits.step read (.step free ret)

private theorem probe (γ : (Md).env Γ) (a k : N) (x : Val N)
    (offerX : Heap.single k x ∈ (offer N Γ).sat (((γ, a), k), k)) :
    Probe R (.observe Addr (offer N Γ) (load .z)) ((γ, a), k) (Heap.single k (.name a)) x := by
  let δ : (Md).env (Addr :: Addr :: Γ) := ((γ, a), k)
  let w := Heap.single k (.name a)
  let c := RTm.observe Addr (offer N Γ) (load .z)
  have hw : w ∈ (offer N Γ).sat (δ, k) := (offer_iff γ a k k _).mpr ⟨rfl, .inl ⟨a, rfl⟩⟩
  have step : (Md).M.Step (c.den δ) w ∅ ((load (𝔸 := N) .z).den (δ, k)) w := by
    refine ⟨⟨.inr (.observe Addr), (offer N Γ).fam δ⟩, fun b => (load (𝔸 := N) .z).den (δ, b),
      {Res.mk ∅ (k, w)}, k, ?_, ?_, rfl, Finset.empty_subset _,
      ⟨_, c.supports_den δ, Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _, rfl⟩
    · unfold c; rw [RTm.den, Tree.node_eq_bind]; rfl
    · change orFault (observeSet ((offer N Γ).fam δ) w) = some _
      rw [observeSet_eq (functional δ) (join_comm (join_emp _)) hw Heap.w1, orFault_singleton]; rfl
  refine .observe ⟨.name a, ?_⟩ ?_
  · simpa only [Finset.empty_union] using! Machine.Exits.step step (clears δ k (.name a))
  intro b p f hp j
  obtain ⟨e, h⟩ := (offer_iff γ a k b p).mp hp
  subst b
  refine ⟨?_, _, offerX, clears δ k x⟩
  have h' : ∃ v, p = Heap.single k v := h.elim (fun ⟨_, h⟩ => ⟨_, h⟩) (fun h => ⟨_, h.2⟩)
  obtain ⟨v, rfl⟩ := h'
  exact (of_join_single (join_comm j)).2.2.2.trans (erase_single k (.name a))

private theorem reply (γ : (Md).env Γ) (x : Val N)
    (bad : ∀ a : N, ∀ D : Finset N, ∃ k, (R .opFresh → k ∉ D) ∧
      Heap.single k x ∈ (offer N Γ).sat (((γ, a), k), k)) :
    Probe R (program N Γ) γ emp x := by
  refine .new fun a => ?_
  choose k hk hx using bad a
  refine .allocate k (fun h D => hk D h) (fun D => ?_)
  simp only [val_ptr, Model.var]
  exact probe γ a (k D) x (hx D)

variable {Δ : Ctx sig} {E : EffAlg (model N)} {L : LTyR (model N) Δ (.arr Data)}
  {P : Assn (model N) Δ} {δ : (model N).env Δ} {m : Mode} {ε : E.E Δ}

theorem pointer (σ : Subst Γ Δ) (d : Der (specs N) E (.reg m L ((program N Γ).subst σ) P ε))
    (hp : emp ∈ P.sat δ) (b : N) : emp ∈ L.at δ (Val.name b) := by
  apply necessary (toOn d) hp
  refine Probe.move (reply ((Md).substEnv σ δ) (.name b) ?_) σ δ rfl
  intro a D
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset D
  exact ⟨k, fun _ => hk, (offer_iff _ _ _ _ _).mpr ⟨rfl, .inl ⟨b, rfl⟩⟩⟩

theorem number (σ : Subst Γ Δ) (no : ¬ R .opFresh)
    (d : On (specs N) E R (.reg m L ((program N Γ).subst σ) P ε))
    (hp : emp ∈ P.sat δ) : emp ∈ L.at δ (Val.num 0) := by
  apply necessary d hp
  refine Probe.move (reply ((Md).substEnv σ δ) (.num 0) ?_) σ δ rfl
  exact fun a _ => ⟨a, fun h => (no h).elim, (offer_iff _ _ _ _ _).mpr ⟨rfl, .inr ⟨rfl, rfl⟩⟩⟩

open scoped ProdAlg

theorem no_direct {m : Mode} {ε : Fx} (x : N) {U : Assn (model N) [Addr]} (h : emp ∈ U.sat ((), x)) :
    ¬ Proven (.reg m (.arr Data (freshExit ((Weakening.result N).substS (Subst.ofRen Ren.wk).lift.lift)) .one)
      (program N []).wk U ε) := by
  intro d
  rw [wk_eq_subst] at d
  have k := pointer _ d h x
  obtain ⟨y, hy, hv⟩ := (freshExit_iff (Γ := [Addr]) (A := Data) ((), x) (.name x) emp).mp k
  change emp ∈ (Weakening.result N).sat
    ((Md).substEnv (Subst.ofRen (Ren.wk (A := Addr))).lift.lift ((((), x), y), .name x)) at hv
  rw [Model.substEnv_lift, Model.substEnv_lift] at hv
  obtain rfl := Val.name.inj ((Weakening.result_iff _ _ _).mp hv).1
  apply hy
  rw [supp_prod, supp_name]
  exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

theorem needs_fresh : ¬ On (specs N) (HeapTypicality.effects N) (fun r => r ≠ .opFresh)
    (ProtectedNames.trial (ObservedHeaps.code N)) := by
  intro d
  obtain ⟨x⟩ := Infinite.nonempty N
  let U := ((ObservedHeaps.code N).P.wk (A := Addr)).and .fresh
  have h : emp ∈ U.sat ((), x) := by
    refine ⟨rfl, ?_⟩
    change Disjoint (supp (𝔸 := N) x) (supp (𝔸 := N) (() : (Md).env []))
    rw [Weakening.empty_support]; exact Finset.disjoint_empty_right _
  change On (specs N) (HeapTypicality.effects N) _
    (.reg .tot (LTyR.arr Data (freshExit (Weakening.result N)) .one).wk
      (program N []).wk U Fx.nbOnly) at d
  rw [wk_eq_subst] at d
  have k := number _ (R := fun r => r ≠ .opFresh) (fun e => e rfl) d h
  rw [LTyR.at_wk] at k
  obtain ⟨y, _, hv⟩ := (freshExit_iff (Γ := []) (A := Data) () (.num 0) emp).mp k
  cases ((Weakening.result_iff y _ _).mp hv).1

end SSA.BasePreservation.ObservedHeaps.Proofs
