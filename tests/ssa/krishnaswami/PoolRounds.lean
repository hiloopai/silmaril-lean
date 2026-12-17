module

public import Silmaril.SSA.KrishnaswamiPoolRounds.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms

/-!
A Silmaril client of Neel Krishnaswami's SC pool readings at 488dd80e.
The first round returns feedback, the second exits, and a real pool
transition publishes the result. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace SSA.Std.PoolRoundsClient

open Nom SepAlg Pool
open SC.Pool (RoundAt Rounds)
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

def body : State → Code (PUnit ⊕ State)
  | .inl _ => .ret (.inr last)
  | .inr _ => .ret (.inl .unit)

def mid (_ : Finset ℕ) : Set ((PUnit ⊕ State) × Resource) :=
  {r | (r.1 = .inr last ∨ r.1 = .inl .unit) ∧ r.2 = emp}

abbrev E := Pool.Env.still PUnit (emp : Resource)
abbrev D : Finset ℕ := {0}
abbrev σ := Cfg.one Tbl.nil 0 (Tree.dagger body first) (emp : Resource) none
abbrev initial := (D, σ, PUnit.unit.{1})
abbrev done := (D, (σ.dropThr 0).putOut 0 .unit emp, PUnit.unit.{1})
abbrev readings := Rounds M sem E body (fun _ => True) mid (fun _ => ∅) 0 none D

private theorem result : Tree.dagger body first = Tree.ret .unit := by
  rw [Tree.dagger_fix, body, Tree.ret_bind, Sum.elim_inr, Tree.dagger_fix, body,
    Tree.ret_bind, Sum.elim_inl]

private theorem supported : FunSupports (↑D : Set ℕ) body := by
  rintro π _ (x | y) <;> rw [body, Tree.smul_ret] <;> rfl

private theorem valid (d : Finset ℕ) (x : State) :
    ValidRuns M sem mid (fun _ => ∅) d (body x) emp := by
  cases x <;> refine ValidRuns.ret (by intro π _; rw [Tree.smul_ret]; rfl) ?_
  · exact fun _ _ => ⟨.inl rfl, rfl⟩
  · exact fun _ _ => ⟨.inr rfl, rfl⟩

private theorem start : Start E D Tbl.nil 0 emp none .unit :=
  start_still (by simp [supp_emp]) (by simp [D]) (by simp [supp_emp])

private theorem fit : FitsAt sem σ emp emp := fitsAt_one (join_emp emp)

private theorem sound : Sound M sem E initial := by
  have hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger body first) emp := by
    rw [result]
    exact ValidRuns.ret (by intro π _; rw [Tree.smul_ret]) (fun _ _ => trivial)
  exact (hv.valid Heap.w1 (Finset.Subset.refl D) start (fun _ => rfl) ⟨_, fit⟩).sound

/-- Feedback starts a second round at the same pool state, with the returned part. -/
theorem feedback :
    ∃ a b, readings initial [a] ∧ readings initial [a, b] ∧
      a.1.x = first ∧ b.1.x = last ∧ b.1.p = emp ∧ b.1.D = D := by
  have pers := Ref.ModelD16.mt_persAct (I := modelD16 ℕ) localActD16 Heap.w1
  have stop : StopOk sem (fun _ => ∅) none := fun _ => rfl
  obtain ⟨e, h, _⟩ := Rounds.init (F := fun _ => True) Heap.w1 pers mt_equivariantD16
    mt_noInventD16 (thrD16 ℕ).sem_smul supported (fun _ _ _ h => h) stop
    (Finset.Subset.refl D) start sound (valid D first)
  -- Choose the initial reading explicitly so its live root is known to be at feedback.
  have root : σ.pool.val 0 = some (Tree.dagger body first, emp) := FMap.val_single_self ..
  obtain ⟨g, hr⟩ := RoundAt.init (F := fun _ => True) Heap.w1 pers mt_equivariantD16
    mt_noInventD16 (thrD16 ℕ).sem_smul supported (fun _ _ _ h => h)
    (Finset.Subset.refl D) h.known sound root (valid D first) stop
  let a := (SC.Pool.RStart.mk D σ.toTbl first (emp : Resource) (σ.tok.val 0)
    (σ.sansD16 0, g, PUnit.unit),
    (D, Cfg.one σ.toTbl 0 (body first) emp (σ.tok.val 0), (σ.sansD16 0, g, PUnit.unit)))
  have one : readings initial [a] := ⟨h.base, h.known, h.sound, h.tid, h.tok, by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact hr⟩
  obtain ⟨b, both, hx, hp, hd⟩ := Rounds.snoc Heap.w1 pers mt_equivariantD16 mt_noInventD16
    (thrD16 ℕ).sem_smul supported (fun _ _ _ h => h) stop
    (fun d x p _ _ he => by rw [show p = emp from he.2]; exact valid d x)
    one List.mem_cons_self (x' := last) (p' := emp) (FMap.val_single_self ..)
  exact ⟨a, b, one, both, rfl, hx, hp, hd⟩

theorem publish : (sys M sem E).tr initial done := by
  have root : σ.pool.val 0 = some (Tree.ret .unit, emp) := by
    rw [← result]
    exact FMap.val_single_self ..
  have h := EStep.mk (M := M) (sem := sem) (part := E.part) (D := D) (q := PUnit.unit) fit (Step.ret root)
    (Finset.disjoint_empty_left _)
  left
  rw [show (emp : Resource).1 = (emp : Heap ℕ) from rfl, supp_emp, Finset.union_empty,
      Finset.union_empty] at h
  exact h

/-- Both ordered starts persist when the root leaves the live pool and returns unit. -/
theorem publishedReadings :
    ∃ a b L, readings initial [a, b] ∧ a.1.x = first ∧ b.1.x = last ∧
      readings done L ∧ L.map Prod.fst = [a.1, b.1] ∧ done.2.1.out.val 0 = some (.unit, emp) := by
  obtain ⟨a, b, _, both, hx, hy, _⟩ := feedback
  obtain ⟨L, names, h⟩ := both.reach Heap.w1 (Relation.ReflTransGen.single publish)
  exact ⟨a, b, L, both, hx, hy, h, names, by simp [Cfg.putOut]⟩

end
end SSA.Std.PoolRoundsClient

#print axioms SSA.Std.PoolRoundsClient.publishedReadings
