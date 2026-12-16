module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.RecordTests.Run
import Silmaril.Proofs.SSA.BaseInsertion.Signature.RecordTests.Equation
import Silmaril.SSA.AssertionCompleteness.Targets.Defs
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Machine

/-!
# The two different outcomes on every heap

New proofs on Neel Krishnaswami's nominal heap machine. Neither side
faults or exits. On the right fresh addresses let both claims succeed.
-/

public section
noncomputable section

namespace SSA.BaseInsertion.Signature.RecordTests.Proofs

open Ref Nom SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}

private abbrev freshClaim : RTm (model N) Γ finish .reg := .new claim

private theorem direct_den (γ : (model N).env Γ) (a : N) :
    (phase .direct).den (γ, a) = freshClaim.den γ := by
  rw [phase_den]
  have h : (external (draw .direct)).den (γ, a) = (model N).new := by
    change Tree.bind _ (fun b => Tree.ret ((model N).val (Γ := loc :: loc :: Γ) (.var .z) ((γ, a), b))) = _
    simp only [Model.val, Model.var, Tree.bind_ret]
  rw [h]
  change _ = Tree.bind (model N).new (fun x => claim.den (γ, x))
  congr 1
  funext x
  change _ = Tree.bind _ Tree.ret
  rw [Tree.bind_ret]

private theorem available : (resource (N := N) (Γ := Γ)).AvailNu := by
  intro γ w a _ ha
  refine ⟨(), _, ⟨a, ?_, rfl⟩, _, Heap.join_single (fun h => ha (Heap.dom_subset_supp w h)) _⟩
  rw [Signature.Proofs.val_ptr]
  rfl

private theorem total :
    ValidReg .tot (.arr .unit .top .one) (freshClaim (Γ := Γ) (N := N)) .emp
      (Fx.detNb.both (Fx.none.both Fx.one)) := by
  refine Signature.Proofs.sound (j := .reg .tot (.arr .unit .top .one) freshClaim .emp
    (Fx.detNb.both (Fx.none.both Fx.one))) ?_
  exact .newInhaleTotal (𝓔 := effects N) (ε := Fx.one) available
    (.conseq (.app .stoup .unit (Fx.one_le _)) (fun _ _ _ => trivial))

private theorem go (γ : (model N).env Γ) {d : (model N).T ((model N).lab l)}
    (hs : Supports (↑(supp (𝔸 := N) γ) : Set N) d)
    (hd : ∀ w, (model N).M.Diverges d w) (w : Heap N) :
    (model N).M.Diverges ((freshClaim.den γ).bind (fun _ => d)) w := by
  have h := total γ
  have hj := join_comm (join_emp w)
  obtain ⟨nd, nb⟩ := h.1.2 emp rfl w w hj
  obtain ⟨_, _, _, hx⟩ := Machine.exists_exit (Machine.withGhost_noInvent Signature.Proofs.noInvent Heap.w1)
    (freshClaim.supports_den γ) (h.1.1 emp rfl w w hj).1 nb nd
  obtain ⟨B, x, u, he, _, hb⟩ := hx.exists_rep_disjoint
    (Machine.withGhost_equivariant Signature.Proofs.equivariant) (supp γ)
  exact Machine.Diverges.bind_right (fun π hπ _ => hs π hπ) he hb (hd u)

theorem direct_runs (γ : (model N).env Γ) (a : N) (x : (model N).lab k) (w : Heap N) :
    (model N).M.Diverges ((external (test (l := l) .direct)).den (γ, a) x) w := by
  rw [test_den, direct_den]
  have hs : Supports (↑(supp (𝔸 := N) γ) : Set N) (⊥ : (model N).T ((model N).lab l)) :=
    fun π _ => Tree.smul_bot π
  refine go γ ?_ (go γ hs (fun _ => Machine.diverges_bot _)) w
  rw [← Set.union_self (↑(supp (𝔸 := N) γ) : Set N)]
  exact Tree.supports_bind (freshClaim.supports_den γ) (fun π hπ _ => hs π hπ)

open Silmaril.SSA.AssertionCompleteness.Pointers (unrestricted)

private theorem accepts (γ : (model N).env Γ) (x : (model N).lab k) (w : Heap N) :
    w ∈ (unrestricted (model N) Γ k).at γ x := by
  induction k with
  | arr => trivial
  | top => exact x.elim
  | prod i j hi hj => cases x with
    | inl x => exact hi x
    | inr x => exact hj x

private theorem safe (s : Source) (γ : (model N).env Γ) (a : N) (x : (model N).lab k) (w : Heap N) :
    let c := (external (test (l := l) s)).den (γ, a) x
    ¬ (model N).M.Faults c w ∧ ∀ B y v, ¬ (model N).M.Exits c w B y v := by
  let M := unrestricted (model N) (loc :: Γ) k
  let L := (unrestricted (model N) (loc :: Γ) l).and .bot
  have d := Signature.Proofs.sound (external_type s L M)
  have h := (d (γ, a) x).triple
  rw [LTyR.at_set] at h
  obtain ⟨hf, hx⟩ := h w (accepts (Γ := loc :: Γ) (γ, a) x w) emp w (join_emp _)
  refine ⟨hf, fun B y v he => ?_⟩
  obtain ⟨_, b, p, _, _, _, _, _, hp⟩ := hx B y v he
  change p ∈ L.at (γ, a) b at hp
  unfold L at hp
  rw [LTyR.at_and] at hp
  exact hp.2

theorem opaque_out (γ : (model N).env Γ) (a : N) (ha : a ∉ supp γ)
    (x : (model N).lab k) (w : Heap N) :
    (model N).M.out ((external (test (l := l) .opaque)).den (γ, a) x) w = some ∅ := by
  obtain ⟨hf, hx⟩ := safe (l := l) .opaque γ a x w
  rw [Machine.out, ite_eq_right hf]
  congr 1
  ext o
  simp [hx, opaque_stops (l := l) γ a ha x w]

theorem direct_out (γ : (model N).env Γ) (a : N) (x : (model N).lab k) (w : Heap N) :
    (model N).M.out ((external (test (l := l) .direct)).den (γ, a) x) w = some {none} := by
  obtain ⟨hf, hx⟩ := safe (l := l) .direct γ a x w
  rw [Machine.out, ite_eq_right hf]
  congr 1
  ext o
  simp [hx, direct_runs (l := l) γ a x w]

end SSA.BaseInsertion.Signature.RecordTests.Proofs
