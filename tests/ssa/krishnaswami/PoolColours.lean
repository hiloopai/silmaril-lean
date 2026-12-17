module

public import Silmaril.SSA.KrishnaswamiPoolColours.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Term.Thms
import Silmaril.SSA.Krishnaswami.Conc.Thread.Thms
import Silmaril.SSA.Krishnaswami.Conc.Subst.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms
import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFork.Thms
import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNode.Thms

/-!
A client of Neel Krishnaswami's SC loop colours at e274cab7.
A child born in round one is still live when its parent enters round two.
See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace SSA.Std.PoolColoursClient

open Nom SepAlg Pool
open SC.Pool (Colours Rounds Rd)
open scoped ProdAlg
noncomputable section

abbrev M := (modelD16 ℕ).Mt
abbrev sem := (thrD16 ℕ).sem
abbrev Resource := Part ℕ (Heap ℕ) (Fml ℕ)
local instance : SepAlg Resource := NomSepAlg.toSepAlg ℕ

abbrev State := PUnit.{1} ⊕ PUnit.{1}
abbrev first : State := .inl .unit
abbrev last : State := .inr .unit
abbrev Code (X : Type) := Tree (thrSigF ℕ (Fml ℕ) (modelD16 ℕ).sig).R X
def φ : Fml ℕ := ⟨.emp, 0⟩
abbrev handle := hdl (Heap ℕ) 1 φ

def launch {X : Type} (r : X) : Code X :=
  Tree.node ⟨.inr .fork, (φ, φ)⟩ (Sum.elim (fun _ => Tree.ret r) fun _ => Tree.stopT)

def body : State → Code (PUnit ⊕ State)
  | .inl _ => launch (.inr last)
  | .inr _ => .ret (.inl .unit)

def mid (_ : Finset ℕ) : Set ((PUnit ⊕ State) × Resource) :=
  {r | r.1 = .inr last ∨ r.1 = .inl .unit}

abbrev E := Pool.Env.still PUnit (emp : Resource)
abbrev D : Finset ℕ := {0}
abbrev σ := Cfg.one Tbl.nil 0 (Tree.dagger body first) (emp : Resource) none
abbrev raised :=
  ((((σ.setThr 1 Tree.stopT emp).withTbl (σ.toTbl.thIns 1 (φ, .running))).setThr
    0 (Tree.ret .unit) handle).setTok 1 φ)
abbrev initial := (D, σ, PUnit.unit.{1})
abbrev forked := (D ∪ {1} ∪ supp (emp : Heap ℕ), raised, PUnit.unit.{1})
abbrev done := (forked.1, (raised.dropThr 0).putOut 0 .unit handle, PUnit.unit.{1})
abbrev readings := Rounds M sem E body (fun _ => True) mid (fun _ => ∅) 0 none D
abbrev Entry := Rd ℕ (modelD16 ℕ).sig (Heap ℕ) (Fml ℕ) PUnit State E.Q

private theorem result : Tree.dagger body first = launch .unit := by
  erw [Tree.dagger_fix, body, launch, Tree.bind_node, launch]
  refine congrArg _ (funext ?_)
  rintro (i | _)
  · erw [Sum.elim_inl, Tree.ret_bind, Sum.elim_inr, Tree.dagger_fix, body,
      Tree.ret_bind, Sum.elim_inl]
  · erw [Sum.elim_inr, Tree.stopT_bind]
    rfl

private theorem launch_fixed {X : Type} [Nominal ℕ X] {π : FinPerm ℕ} {r : X} (hr : π • r = r) :
    π • launch r = launch r := by
  erw [launch, Tree.smul_node_mk]
  refine congrArg _ (funext ?_)
  rintro (i | _)
  · change π • Tree.ret r = Tree.ret r
    rw [Tree.smul_ret, hr]
  · exact Tree.smul_stopT π

private theorem supported : FunSupports (↑D : Set ℕ) body := by
  rintro π _ (x | y)
  · exact launch_fixed rfl
  · rw [body, Tree.smul_ret]; rfl

private theorem unit_sem : emp ∈ sem φ := Body.mem_sem_emp.mpr rfl

private theorem stop : StopOk sem (fun _ => ∅) none := fun _ => rfl

private theorem valid_launch {X : Type} [Nominal ℕ X] {Q : Finset ℕ → Set (X × Resource)}
    (r : X) (hr : ∀ π : FinPerm ℕ, π • r = r) (post : ∀ V p, (r, p) ∈ Q V) :
    ValidRuns M sem Q (fun _ => ∅) D (launch r) emp := by
  have pers := Ref.ModelD16.mt_persAct (I := modelD16 ℕ) localActD16 Heap.w1
  refine ValidRuns.fork Heap.w1 pers mt_equivariantD16 mt_noInventD16 (thrD16 ℕ).sem_smul
    (fun π _ => launch_fixed (hr π)) (precise φ) ⟨emp, emp, unit_sem, join_emp emp⟩ ?_ ?_
  · intro i _ pc _ mc _
    erw [Sum.elim_inr, Tree.stopT_eq]
    exact ValidRuns.stop (fun _ _ _ => Set.Subset.rfl) (Tree.stopT_eq ▸ Tree.supports_stopT _) mc
  · intro i _ pc pp p _ _ _
    exact ValidRuns.ret (by intro π _; rw [Tree.smul_ret, hr]) (fun V _ => post V p)

private theorem start : Start E D Tbl.nil 0 emp none .unit :=
  start_still (by simp [supp_emp]) (by simp [D]) (by simp [supp_emp])

private theorem fit : FitsAt sem σ emp emp := fitsAt_one (join_emp emp)

private theorem sound : Sound M sem E initial := by
  have hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger body first) emp := by
    rw [result]
    exact valid_launch PUnit.unit (fun _ => rfl) (fun _ _ => trivial)
  exact (hv.valid Heap.w1 (Finset.Subset.refl D) start (fun _ => rfl) ⟨_, fit⟩).sound

private theorem spawn : Step M sem σ emp 0 {1} {1} raised := by
  have head : σ.pool.val 0 = some (launch .unit, emp) := by
    rw [← result]
    exact FMap.val_single_self ..
  refine Step.fork head (precise φ) unit_sem (join_emp emp) ?_ ?_
    (.fork _ _ (FMap.val_empty 1) (join_comm (join_emp _))) fit.prod ?_
  · simp [σ, Cfg.one]
  · exact Finset.notMem_empty _
  · exact Finset.notMem_empty _

private theorem fresh : Disjoint {1} (D ∪ supp (emp : Heap ℕ)) := by simp [D, supp_emp]

theorem forkStep : (sys M sem E).step initial forked :=
  EStep.mk (part := E.part) (q := PUnit.unit) fit spawn fresh

private theorem child : 1 ∈ raised.pool.dom := by
  simp [raised, Cfg.setTok, Cfg.setThr, Cfg.withTbl]

/-- The new child and the parent at feedback are live in the first reading. -/
theorem afterFork :
    ∃ e : Entry, readings forked [e] ∧ Colours 0 forked [e] ∧ e.1.x = first ∧
      e.2.2.1.pool.val 0 = some (Tree.ret (Sum.inr last), handle) ∧ 1 ∈ e.2.2.1.pool.dom := by
  have pers := Ref.ModelD16.mt_persAct (I := modelD16 ℕ) localActD16 Heap.w1
  have hv : ValidRuns M sem mid (fun _ => ∅) D (body first) emp :=
    valid_launch (Sum.inr last) (fun _ => rfl) (fun _ _ => Or.inl rfl)
  obtain ⟨a, hr, hc, hx, _, _, _, hs, _⟩ := Colours.init (F := fun _ => True)
    Heap.w1 pers mt_equivariantD16 mt_noInventD16 (thrD16 ℕ).sem_smul supported
    (fun _ _ _ h => h) stop (Finset.Subset.refl D) start sound hv
  have head : a.2.2.1.pool.val 0 = some (launch (Sum.inr last), emp) := by
    rw [hs]
    exact FMap.val_single_self ..
  obtain ⟨L, hr', hc', pair⟩ := Colours.step Heap.w1 hr hc fit spawn fresh (by
    intro b hb r p h
    have eq : a = b := by simpa using hb
    subst b
    exact Tree.ret_ne_node _ _ _ (congrArg Prod.fst (Option.some.inj (h.symm.trans head))))
  cases pair with
  | @cons _ e _ _ h tail =>
    cases tail
    obtain ⟨σ', he, _, _, st⟩ := h.2.1 (FMap.mem_dom_of_eq_some head)
    obtain ⟨_, _, p, _, _, _, _, _, _, _, _, _, _, _, _, _, target⟩ := st.fork_inv head
    have root : e.2.2.1.pool.val 0 = some (Tree.ret (Sum.inr last), p) := by
      rw [he, target]
      exact FMap.val_insert_self ..
    have data := ((hr'.rounds e List.mem_cons_self).ret hr'.known root).1
    have parent : raised.pool.val 0 = some (Tree.ret .unit, handle) := FMap.val_insert_self ..
    have same : p = handle := congrArg Prod.snd (Option.some.inj (data.symm.trans parent))
    obtain ⟨b, hb, hchild⟩ | ⟨bad, _⟩ := hc'.cover 1 child
    · obtain rfl := List.mem_singleton.mp hb
      exact ⟨_, hr', hc', h.1 ▸ hx, same ▸ root, hchild⟩
    · cases bad

private theorem next (d : Finset ℕ) (x : State) (p : Resource) (h : (Sum.inr x, p) ∈ mid d) :
    ValidRuns M sem mid (fun _ => ∅) d (body x) p := by
  rcases h with h | h
  · obtain rfl := Sum.inr.inj h
    exact ValidRuns.ret (by intro π _; rw [Tree.smul_ret]; rfl) (fun _ _ => Or.inr rfl)
  · cases h

/-- At feedback the child keeps its colour. The parent and its handle enter the last round. -/
theorem splitColours :
    ∃ a b : Entry, readings forked [a, b] ∧ Colours 0 forked [a, b] ∧
      a.1.x = first ∧ b.1.x = last ∧ b.1.p = handle ∧
      1 ∈ a.2.2.1.pool.dom ∧ 0 ∉ a.2.2.1.pool.dom ∧ 1 ∉ b.2.2.1.pool.dom ∧
      b.2.2.1.pool.val 0 = some (Tree.ret (Sum.inl .unit), handle) := by
  obtain ⟨e, hr, hc, hx, hs, hi⟩ := afterFork
  have pers := Ref.ModelD16.mt_persAct (I := modelD16 ℕ) localActD16 Heap.w1
  obtain ⟨g, g', _, _, hr', hc'⟩ := Colours.snoc (L := []) Heap.w1 pers
    mt_equivariantD16 mt_noInventD16 (thrD16 ℕ).sem_smul supported
    (fun _ _ _ h => h) stop (fun d x p _ _ h => next d x p h) hr hc hs
  refine ⟨_, _, hr', hc', hx, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simpa [Cfg.dropThr, Cfg.dropTok] using hi
  · simp [Cfg.dropThr, Cfg.dropTok]
  · simp [Cfg.one]
  · exact FMap.val_single_self ..

/-- At exit only the child needs a colour. The root is still live in the whole pool. -/
theorem finished :
    ∃ a b : Entry, readings forked [a, b] ∧ Colours 0 forked [a, b] ∧
      a.1.x = first ∧ b.1.x = last ∧ 1 ∈ a.2.2.1.pool.dom ∧
      0 ∉ a.2.2.1.pool.dom ∧ 0 ∉ b.2.2.1.pool.dom ∧
      raised.pool.val 0 = some (Tree.ret .unit, handle) := by
  obtain ⟨a, b, hr, hc, hx, hy, _, hi, ht, _, hs⟩ := splitColours
  obtain ⟨_, _, _, ret, hr', hc'⟩ := Colours.fin (L := [a]) hr hc hs
  exact ⟨_, _, hr', hc', hx, hy, hi, ht, by simp [Cfg.dropThr, Cfg.dropTok], ret⟩

/-- Publication is a whole-pool step. Both readings keep their starts and live threads. -/
theorem published :
    (sys M sem E).step forked done ∧ done.2.1.out.val 0 = some (.unit, handle) ∧
    ∃ a b a' b' : Entry, readings forked [a, b] ∧ Colours 0 forked [a, b] ∧
      readings done [a', b'] ∧ Colours 0 done [a', b'] ∧
      a.1.x = first ∧ b.1.x = last ∧ a'.1 = a.1 ∧ b'.1 = b.1 ∧
      a'.2.2.1.pool = a.2.2.1.pool ∧ b'.2.2.1.pool = b.2.2.1.pool ∧
      1 ∈ a'.2.2.1.pool.dom := by
  obtain ⟨a, b, hr, hc, hx, hy, hi, ha, hb, ret⟩ := finished
  obtain ⟨z, hz⟩ := spawn.fits ⟨_, fit⟩
  have same : forked.1 ∪ ∅ ∪ supp z.1 = forked.1 := by
    rw [Finset.union_empty, Finset.union_eq_left.mpr (hr.known.supp_whole hz)]
  have st : Step M sem raised emp 0 ∅ ∅ done.2.1 := Step.ret ret
  have step := EStep.mk (D := forked.1) (part := E.part) (q := PUnit.unit) hz st
    (Finset.disjoint_empty_left _)
  rw [same] at step
  refine ⟨step, by simp [Cfg.putOut], ?_⟩
  obtain ⟨L, hr', hc', pair⟩ := Colours.step Heap.w1 hr hc hz st (Finset.disjoint_empty_left _) (by
    intro e he _ _ h
    have eq : b = e := by simpa using he
    subst e
    exact hb (FMap.mem_dom_of_eq_some h))
  rw [same] at hr' hc'
  cases pair with
  | @cons _ a' _ _ h₁ tail =>
    cases tail with
    | @cons _ b' _ _ h₂ empty =>
      cases empty
      obtain ⟨_, _, _, _, he, _, hp, _⟩ := h₁.2.2 ha
      obtain ⟨_, _, _, _, he', _, hp', _⟩ := h₂.2.2 hb
      have sameA : a'.2.2.1.pool = a.2.2.1.pool := by rw [he, hp]
      exact ⟨a, b, a', b', hr, hc, hr', hc', hx, hy, h₁.1, h₂.1,
        sameA, by rw [he', hp'], sameA.symm ▸ hi⟩

end
end SSA.Std.PoolColoursClient

#print axioms SSA.Std.PoolColoursClient.forkStep
#print axioms SSA.Std.PoolColoursClient.published
