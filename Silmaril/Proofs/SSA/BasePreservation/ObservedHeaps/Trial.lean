module

public import Silmaril.SSA.BasePreservation.ObservedHeaps.Defs
import Silmaril.Proofs.SSA.BasePreservation.Coarse.Programs

/-! The guarded pointer cell. In the trial, fresh allocation rules out the
numeric footprint. In the safety calculation either kind of word works. -/

public section
namespace SSA.BasePreservation.ObservedHeaps.Proofs
open Ref Nom SSA.Std SepAlg BaseStructure Standard Escape Coarse HeapTypicality.Observed
open Weakening (ptr load val_ptr)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
local notation "I" => model N
local notation "E" => HeapTypicality.effects N

theorem offer_iff (γ : (I).env Γ) (a k b : N) (w : Heap N) :
    w ∈ (offer N Γ).sat (((γ, a), k), b) ↔
      b = k ∧ ((∃ z, w = Heap.single b (.name z)) ∨ k = a ∧ w = Heap.single b (.num 0)) := by
  simp only [offer, Assn.and, Assn.or, Set.mem_inter_iff, Set.mem_union, points_at, Assn.eqTop, Assn.eq, Assn.pure,
    Set.mem_ofPred_eq, pt, Model.val_var, Model.var, val_numT]

theorem functional (γ : (I).env (Addr :: Addr :: Γ)) : ((offer N Γ).fam γ).Functional :=
  fun _ _ _ _ _ _ _ _ _ h k => h.1.trans k.1.symm

theorem path : HeapTypicality.Observed.Path Data 5 2 (program N Γ) :=
  .new (.op .alloc _ (.observe _ functional (.op .read _ (.op .free _ (.jump (n := 0) (d := 0) _)))))

private theorem safe_load (γ : (I).env Γ) (a : N) (v : Val N) :
    Heap.single a v ∈ safe (load (𝔸 := N) (.z : Var (Addr :: Γ) Addr)) (γ, a) := by
  refine ⟨v, (), _, emp, ?_, ?_, join_emp _⟩
  · change Heap.single a v = Heap.single ((I).val (Γ := Addr :: Γ) (.var .z) (γ, a)) v
    simp only [Model.val_var, Model.var]
  · rintro b _ p ⟨_, hp⟩ w j
    rw [join_func j (join_emp p)]
    refine ⟨(), (), p, emp, ⟨v, ?_⟩, fun _ _ _ _ _ _ => trivial, join_emp _⟩
    simpa only [Model.val_var, Model.var] using hp

theorem safe_empty (γ : (I).env Γ) : emp ∈ safe (program N Γ) γ := by
  intro a _
  refine ⟨(), (), emp, emp, rfl, ?_, join_emp _⟩
  rintro k _ w hw u j
  have e : w = Heap.single k (.name a) := by
    change w = Heap.single k ((I).val (ptr .z) (γ, a)) at hw
    simpa only [val_ptr, Model.var] using hw
  refine ⟨k, w, emp, (offer_iff γ a k k w).mpr ⟨rfl, .inl ⟨a, e⟩⟩, j, ?_⟩
  intro p hp q i
  rw [join_func i (join_emp p)]
  rcases ((offer_iff γ a k k p).mp hp).2 with ⟨z, rfl⟩ | ⟨_, rfl⟩
  all_goals exact safe_load _ _ _

local macro "regular" : term => `(by unfold Regular; decide)

private noncomputable abbrev L (N : Type) [DecidableEq N] [Infinite N] :=
  LTyR.arr Data (freshExit (Weakening.result N)) .one

private theorem closed :
    On (specs N) E Regular (.reg .tot (L N) (program N []) .emp Fx.nbOnly) := by
  let F : Assn I [Addr, Addr] := Assn.emp.and .fresh
  let e : Tm sig .pure [Addr, Addr] Addr := .var .z
  let T := ((offer N []).subst e).star F
  let X : Assn I [Data, Addr, Addr, Addr] :=
    (freshExit (Weakening.result N)).map (fun δ => (δ.1.1.1.1, δ.2)) (fun _ _ => rfl)
  have h : On (specs N) E Regular (.reg .tot (.arr Data X .one) (load .z) (T.wk.and (Assn.eqTop e)) Fx.detNb) := by
    refine Coarse.Proofs.read_cell .z ?_
    rintro ⟨⟨⟨γ, a⟩, k⟩, b⟩ w ⟨⟨p, _, hp, ⟨rfl, hk⟩, j⟩, hb⟩
    change b = (I).val e ((γ, a), k) at hb
    change p ∈ (offer N []).sat (((γ, a), k), (I).val e ((γ, a), k)) at hp
    rw [← hb] at hp
    change Disjoint (supp (𝔸 := N) k) (supp (γ, a)) at hk
    rw [supp_name, Finset.disjoint_singleton_left, supp_prod, supp_name] at hk
    rcases ((offer_iff γ a k b p).mp hp).2 with ⟨y, ep⟩ | ⟨rfl, _⟩
    · refine ⟨.name y, (join_func j (join_emp _)).trans ep, (freshExit_iff γ _ _).mpr ⟨y, ?_, ?_⟩⟩
      · rw [Weakening.empty_support]; exact Finset.notMem_empty _
      · exact (Weakening.result_iff _ _ _).mpr ⟨rfl, rfl⟩
    · exact (hk (Finset.mem_union_right _ (Finset.mem_singleton_self _))).elim
  let φ := Fx.one.both Fx.detNb
  have obs : On (specs N) E Regular (.reg .tot (L N).wk.wk (.observe Addr (offer N []) (load .z)) T φ) :=
    .observe (𝓔 := E) (ε := Fx.detNb) regular e functional h
  refine .subEffectReg (𝓔 := E) (ε := Fx.detNb.both (Fx.detNb.both φ)) regular ?_
    ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial, trivial, trivial⟩⟩
  refine .new (𝓔 := E) (ε := Fx.detNb.both φ) regular (.conseq regular
    (.opFresh (Sg := specs N) (𝓔 := E) (f := .alloc) (ε := φ) (F := .emp) regular (ptr .z) .unit rfl
      (.conseq regular obs ?_)) (fun _ w hw => ⟨w, emp, hw.1, rfl, join_emp w⟩))
  rintro ⟨⟨γ, a⟩, k⟩ w ⟨⟨p, _, hp, rfl, j⟩, hk⟩
  refine ⟨p, emp, ?_, ⟨rfl, hk⟩, j⟩
  change p ∈ (offer N []).sat (((γ, a), k), (I).val e ((γ, a), k))
  simp only [e, Model.val_var, Model.var]
  refine (offer_iff γ a k k p).mpr ⟨rfl, .inl ⟨a, ?_⟩⟩
  change p = Heap.single k ((I).val (ptr .z) (γ, a)) at hp
  simpa only [val_ptr, Model.var] using hp

theorem trial : Proven (ProtectedNames.trial (ObservedHeaps.code N)) :=
  ProtectedNames.trial_iff.mpr (covered_of_noReplace
    (typing_noReplace (fun h => h.2.1 rfl) (fun h => h.2.2 rfl) closed trivial) |>.weaken Addr)

end SSA.BasePreservation.ObservedHeaps.Proofs
