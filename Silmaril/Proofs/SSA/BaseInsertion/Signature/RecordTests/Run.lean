module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.RecordTests.Aimed
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Machine
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Redirect

/-!
# Two claims on a fixed whole heap

Analyze possible divergence using Krishnaswami's composition of nominal
runs. Bound representatives can avoid the external parameter and frame.
-/

@[expose] public section
noncomputable section

namespace SSA.BaseInsertion.Signature.RecordTests.Proofs

open Ref Nom SepAlg
open Signature.Proofs (val_ptr)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}

abbrev phase (s : Source) : RTm (model N) (loc :: Γ) finish .reg :=
  external (.slet (.lam claim) (draw s))

private theorem suspend (r : RTm (model N) Γ finish .reg) :
    external (.lam r.wk : RTm (model N) Γ finish (.lab finish)) = .lam (external r).wk := by
  change RTm.lam (redirect (.s .z) (r.wk.ren Ren.wk.lift)) = _
  rw [← BaseStructure.subst_ofRen, ← Subst.lift_ofRen, BaseStructure.subst_wk,
    BaseStructure.subst_ofRen, Signature.Proofs.redirect_wk]
  rfl

private theorem call_den (γ : (model N).env Γ) (a : N) (x : (model N).lab k) :
    (external (call k)).den (γ, a) x = Tree.ret () := by
  induction k with
  | arr => rfl
  | prod i j hi hj => cases x with
    | inl x => exact hi x
    | inr x => exact hj x
  | top => exact x.elim

private theorem loop_den (γ : (model N).env Γ) (a : N) :
    (external (.fix .stoup (.snd .stoup) : RTm (model N) Γ l (.lab finish))).den (γ, a) () = ⊥ := by
  change Tree.bind (Tree.dagger (fun x : PUnit => Tree.ret (.inr x : (model N).lab l ⊕ PUnit)) ()) Tree.ret = _
  rw [Tree.bind_ret]
  by_contra h
  obtain ⟨z, _, stop, _⟩ := Tree.dagger_ne_bot h
  exact stop z rfl

theorem test_den (s : Source) (γ : (model N).env Γ) (a : N) (x : (model N).lab k) :
    (external (test (l := l) s)).den (γ, a) x =
      ((phase s).den (γ, a)).bind (fun _ => ((phase s).den (γ, a)).bind (fun _ => ⊥)) := by
  change Tree.bind (Tree.bind (Tree.bind ((external (call k)).den (γ, a) x)
    ((external (mark s)).den (γ, a))) ((external (mark s)).den (γ, a)))
    ((external (.fix .stoup (.snd .stoup) : RTm (model N) Γ l (.lab finish))).den (γ, a)) = _
  have h : (external (mark s)).den (γ, a) = fun _ => (phase s).den (γ, a) := by
    unfold mark
    rw [suspend]
    funext b
    exact RTm.den_wk _ _ b
  rw [call_den, Tree.ret_bind, h, Tree.bind_assoc]
  have e : (external (.fix .stoup (.snd .stoup) : RTm (model N) Γ l (.lab finish))).den (γ, a) =
      fun _ => ⊥ := funext fun _ => loop_den γ a
  rw [e]

abbrev resource : Assn (model N) (.unit :: loc :: Γ) := (pointed N (ptr .z)).wk

private theorem claim_den (γ : (model N).env Γ) (a : N) :
    claim.den (γ, a) = (model N).inhale .unit (resource.fam (γ, a)) := by
  change Tree.bind _ Tree.ret = _
  rw [Tree.bind_ret]

theorem phase_den (s : Source) (γ : (model N).env Γ) (a : N) :
    (phase s).den (γ, a) = Tree.bind ((external (draw s)).den (γ, a))
      (fun b => (model N).inhale .unit (resource.fam (γ, b))) := by
  let t : RTm (model N) Γ finish (.lab (.arr loc)) := .lam claim
  change Tree.bind _ ((t.wk (A := loc)).den (γ, a)) = _
  rw [RTm.den_wk]
  exact congrArg _ (funext fun b => claim_den γ b)

private theorem through_claim (γ : (model N).env Γ) (a : N) (ha : a ∉ supp γ)
    (w : Heap N) {z : (model N).T ((model N).lab l)}
    (hd : (model N).M.Diverges (((phase .opaque).den (γ, a)).bind (fun _ => z)) w) :
    ∃ u, a ∉ w.dom ∧ a ∈ u.dom ∧ (model N).M.Diverges z u := by
  have he : (model N).M.Equivariant := Machine.withGhost_equivariant Signature.Proofs.equivariant
  rw [phase_den, Tree.bind_assoc] at hd
  have hw := aimed γ a ha w
  rcases Machine.Diverges.of_bind he ((external (draw .opaque)).supports_den (γ, a)) hd
    (supp w ∪ supp (γ, a)) with hd | ⟨B, x, u, hx, hb, hd⟩
  · exact (hw.1 hd).elim
  obtain ⟨ex, eu⟩ := hw.2 B x u hx hb
  subst x; subst u
  let Q := resource (Γ := Γ) (N := N)
  rcases Machine.Diverges.of_bind he (supports_inhale Q (γ, a)) hd (supp w ∪ supp (Q.fam (γ, a))) with
    h | ⟨C, y, v, hv, hc, h⟩
  · exact (Machine.not_diverges_op h).elim
  obtain ⟨O, ho, hy, hs, _⟩ := Machine.exits_op_iff.mp hv
  change some (inhaleSet (Q.fam (γ, a)) w) = some O at ho
  obtain rfl := Option.some.inj ho
  obtain ⟨p, ⟨b, eq, rfl⟩, j, _⟩ := inhaleSet_mk Heap.w1 hy hs hc
  have e : b = a := Val.name.inj (eq.symm.trans (val_ptr .z (γ, a)))
  subst b
  have hm := Std.mem_dom_single a (.num 0)
  refine ⟨v, fun h => Finset.disjoint_left.mp j.1 h hm, ?_, h⟩
  rw [Heap.join_dom j]
  exact Finset.mem_union_right _ hm

theorem opaque_stops (γ : (model N).env Γ) (a : N) (ha : a ∉ supp γ)
    (x : (model N).lab k) (w : Heap N) :
    ¬ (model N).M.Diverges ((external (test (l := l) .opaque)).den (γ, a) x) w := by
  rw [test_den]
  intro h
  obtain ⟨u, _, ha', hd⟩ := through_claim γ a ha w h
  obtain ⟨_, hn, _⟩ := through_claim γ a ha u hd
  exact hn ha'

end SSA.BaseInsertion.Signature.RecordTests.Proofs
