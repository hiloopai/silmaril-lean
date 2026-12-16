module

public import Silmaril.SSA.ThreadLaws.Defs
import Silmaril.Proofs.SSA.ThreadLaws.ChildJoin
import Silmaril.Proofs.SSA.ThreadLaws.Scope
import Silmaril.Proofs.SSA.ThreadLaws.Nested
import Silmaril.SSA.Krishnaswami.Conc.Thread.Thms

/-! A new example separating scoped returns from Neel Krishnaswami's path condition
on the two-sided safety domain of the fork-join law. -/

public section

namespace Silmaril.Proofs.SSA.ThreadLaws.ReservedName

open _root_.SSA Nom SepAlg Silmaril.SSA.ThreadLaws
open Silmaril.SSA.ThreadLaws.Nested (T emptyF raw)
open Silmaril.SSA.ThreadLaws.ReservedName
open scoped Pointwise ProdAlg

private noncomputable abbrev M := (Std.model ℤ).Mt
local notation "Share" => Part ℤ (Heap ℤ) T.Fml
local instance : SepAlg (Part ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Part ℤ (Heap ℤ) T.Fml)).toSepAlg

theorem stops : Tree.ChildStops body := by
  unfold Silmaril.SSA.ThreadLaws.ReservedName.body guarded
  refine Tree.childStops_fork (fun a => ?_) Pool.ThreadLaws.noRet_stopT
  simp only [Sum.elim_inl]
  split
  · exact fun p x hx => (Pool.ThreadLaws.noRet_stopT p x hx).elim
  · exact Tree.childStops_node (by intro h; cases h) fun _ => Tree.childStops_ret ()

theorem not_scoped : ¬ Scoped body := by
  intro h
  have hf := Pool.ThreadLaws.scoped_form h
  generalize eq : body = c at hf
  unfold Silmaril.SSA.ThreadLaws.ReservedName.body guarded at eq
  cases hf with
  | bot => exact Tree.bot_ne_node _ _ eq.symm
  | ret x => exact Tree.ret_ne_node _ _ _ eq.symm
  | node hn _ _ => exact hn (congrArg (·.kind) (Tree.node_act_inj eq.symm))
  | fork P Q _ hp =>
    cases Tree.node_act_inj eq
    have he := congrFun (Tree.node_inj eq) (.inl 0)
    simp only [Sum.elim_inl, ↓reduceIte] at he
    exact Pool.ThreadLaws.stop_not_scoped (he.symm ▸ hp 0)

private theorem subst_body (k : T.Tr Unit) : Tree.bind body (fun _ => k) = guarded k := by
  unfold Silmaril.SSA.ThreadLaws.ReservedName.body guarded
  erw [Tree.bind_node]
  congr 1
  funext x
  cases x with
  | inl a =>
    simp only [Sum.elim_inl]
    split
    · exact Tree.stopT_bind _
    · simp only [Ref.joinT, Tree.bind_node, Tree.ret_bind]
  | inr _ => exact Tree.stopT_bind _

private theorem perm_guarded (π : FinPerm ℤ) (h : π 0 = 0) (k : T.Tr Unit) :
    π • guarded k = guarded (π • k) := by
  unfold guarded
  erw [Tree.smul_node_mk (S := thrSigF ℤ T.Fml (Std.model ℤ).sig)]
  congr 1
  funext x
  cases x with
  | inl a =>
    change π • (if π⁻¹ a = 0 then Tree.stopT else Ref.joinT T (π⁻¹ a) k) =
      if a = 0 then Tree.stopT else Ref.joinT T a (π • k)
    have he : π⁻¹ a = 0 ↔ a = 0 := by
      constructor
      · intro eq
        rw [← h, ← eq]
        simp
      · intro eq
        subst a
        nth_rw 1 [← h]
        simp
    simp only [he]
    split
    · exact Tree.smul_stopT π
    · rw [Nested.perm_join]; simp
  | inr _ => exact Tree.smul_stopT π

private theorem perm_ret (π : FinPerm ℤ) : π • (Tree.ret () : T.Tr Unit) = Tree.ret () := by
  rw [Tree.smul_ret]

variable {D : Finset ℤ} {Q : Finset ℤ → Set (Unit × Share)} {Sp : Finset ℤ → Set Share}

private theorem safe_stop (D : Finset ℤ) :
    M.SafeD T.sem (fun _ => ∅) (fun _ => T.sem emptyF) D (Tree.stopT : T.Tr Unit) emp := by
  have hs := Tree.supports_stopT (𝔸 := ℤ) (S := (Std.model ℤ).sig) (Fml := T.Fml) (X := Unit) D
  rw [Tree.stopT_eq] at hs ⊢
  exact Machine.safeD_stop hs rfl

private theorem safe_guarded (hD : 0 ∈ D) {k : T.Tr Unit}
    (hk : ∀ π : FinPerm ℤ, π • k = k) (hs : ∀ D, M.SafeD T.sem Q Sp D k emp) :
    M.SafeD T.sem Q Sp D (guarded k) emp := by
  have suppK : Supports (↑D : Set ℤ) (guarded k) := fun π hπ => by rw [perm_guarded π (hπ 0 hD), hk]
  refine Machine.safeD_fork suppK (Std.precise emptyF) (show emp ∈ T.sem emptyF from rfl)
    (join_emp emp) ?_
  intro a ha
  have hn : a ≠ 0 := fun he => ha (he.symm ▸ hD)
  refine ⟨safe_stop _, fun p hj => ?_⟩
  change M.SafeD T.sem Q Sp _ (if a = 0 then Tree.stopT else Ref.joinT T a k) p
  rw [ite_eq_right hn]
  refine Machine.safeD_join ?_ hj (fun pq hm p' hj' => ?_)
  · intro π hπ
    change π • Ref.joinT T a k = Ref.joinT T a k
    rw [Nested.perm_join, hk, hπ a (Finset.mem_insert_self _ _)]
  · have he : pq = emp := hm
    rw [he] at hj'
    rw [join_func hj' (join_emp emp)]
    exact hs _

private theorem safe_ret (D : Finset ℤ) (p : Share) :
    Pool.SafeRet M T.sem D (Tree.ret () : T.Tr Unit) p :=
  Machine.safeD_ret (fun π _ => perm_ret π) (Set.mem_univ _)

theorem safe_serial (hD : 0 ∈ D) : Pool.SafeRet (Std.model ℤ).Mt T.sem D serial emp := by
  rw [serial, subst_body]
  exact safe_guarded hD perm_ret fun D => safe_ret D emp

theorem safe_parallel (hD : 0 ∈ D) : Pool.SafeRet (Std.model ℤ).Mt T.sem D parallel emp := by
  change Pool.SafeRet M T.sem D (raw (Tree.ret ()) (Tree.bind body fun _ => Tree.stopT)) emp
  rw [subst_body]
  have hs : Supports (↑D : Set ℤ) (raw (Tree.ret ()) (guarded Tree.stopT)) := fun π hπ => by
    rw [Nested.perm_raw, perm_ret, perm_guarded π (hπ 0 hD), Tree.smul_stopT]
  refine Machine.safeD_fork hs (Std.precise emptyF) (show emp ∈ T.sem emptyF from rfl)
    (join_emp emp) ?_
  intro a _
  refine ⟨safe_guarded (Finset.mem_insert_of_mem hD) Tree.smul_stopT safe_stop,
    fun _ hj => Machine.safeD_join ?_ hj (fun _ _ _ _ => safe_ret _ _)⟩
  intro π hπ
  change π • Ref.joinT T a (Tree.ret ()) = Ref.joinT T a (Tree.ret ())
  rw [Nested.perm_join, perm_ret, hπ a (Finset.mem_insert_self _ _)]

end Silmaril.Proofs.SSA.ThreadLaws.ReservedName
