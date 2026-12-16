module

public import Silmaril.SSA.SeparationComparison.HeapLaws.Defs

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, parallel §§9.3, 9.6.
See `NOTICES/KrishnaswamiSSA` for the source attribution and revision. -/

public section
namespace SSA.SeparationComparison.HeapLaws.Proofs
open Nom Machine RA Silmaril.SSA.RARawTriples Silmaril.SSA.RAMovingFrame

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {τ x : A} {h : WStore A (Val A)} {U : View A} {H : Hist A (Val A)}

-- Every observable exit of a refinement of return has exactly the returned
-- value and initial store, even when the implementation binds names.
theorem unchanged {z r : X} {B : Finset A} {k : WStore A (Val A)}
    {c : Tree (raSig A (Val A)).R X}
    (ref : (raW A (Val A)).RefAt c (Tree.ret z) h)
    (run : (raW A (Val A)).Exits c h B r k) : r = z ∧ k = h := by
  have inc := (ref.resolve_left (raW A (Val A)).not_faults_ret).2.1
  obtain ⟨_, _, _, e, eq⟩ := inc _ ⟨_, _, _, run, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := (raW A (Val A)).exits_ret_iff.mp e
  exact Prod.mk.inj (Res.mk_empty_eq eq.symm)

-- On owned cells, some write must advance the view and publish at a positive time.
theorem written (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (v : Val A) (z : X) :
    ∃ k : WStore A (Val A), (raW A (Val A)).Exits (storeThen τ x v (Tree.ret z)) h ∅ z k ∧
      k ≠ h ∧ ∃ K t, k.val.val x = some (.hist K) ∧ 0 < t ∧ K.msg t ≠ none := by
  let a : (raSig A (Val A)).Act := ⟨.write, (τ, x, v)⟩
  have ok : (raMachine A (Val A)).step a h.val ≠ none :=
    write_ne_none_iff.mpr ⟨U, H, key, hist⟩
  have someOut : ∃ b k, Out τ x (writeF x v) h.val b k := relStep_ne_none.mp ok
  obtain ⟨b, w, out⟩ := id someOut
  have st : (raMachine A (Val A)).Step (storeThen τ x v (Tree.ret z)) h.val ∅ (Tree.ret z) w :=
    Step.node_fin (Tree.finSupp_node_const a (Tree.finSupp_ret z))
      (relStep_some someOut) ⟨b, w, out, rfl⟩
  obtain ⟨k, same, step⟩ := st.sub ra_keeps
  obtain ⟨ne, _, _, _, _, a₁, a₂, ⟨V, M, t, rfl, rfl, lt, _, rfl, rfl⟩, rfl⟩ := out
  cases key.symm.trans a₁
  cases hist.symm.trans a₂
  refine ⟨k, Exits.step_empty step (.ret ..), ?_, H.add t (v, U.set x t), t, ?_, by omega, by simp⟩
  · intro eq
    rw [eq] at same
    have e := congrArg (fun w : Store A (Val A) => w.val τ) same
    rw [key, Store.put_val_self] at e
    have := congrArg (fun V : View A => V.ts x) (Cell.view.inj (Option.some.inj e))
    simp at this
    omega
  · rw [same, Store.put_val_ne _ _ ne.symm, Store.put_val_self]

theorem write_same (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (v : Val A) :
    ¬ (raW A (Val A)).RefAt (lower τ (write x v)) (Tree.ret Tick.tick) h := by
  have w : lower τ (write x v) = storeThen τ x v (Tree.ret Tick.tick) := Tree.mapSig_op _ _ _
  rw [w]
  intro ref
  obtain ⟨k, r, ne, _⟩ := written key hist v Tick.tick
  exact ne (unchanged ref r).2

-- Elimination already fails for Unit. Erasing Tick would preserve a valid refinement.
theorem write_write (cur : AtLast h.val τ x) (b v : Val A) :
    ¬ (raW A (Val A)).RefAt (lower τ (write x v))
      (lower τ ((write x b).bind fun _ => write x v)) h := by
  intro ref
  have w (v : Val A) : lower τ (write x v) = storeThen τ x v (Tree.ret Tick.tick) :=
    Tree.mapSig_op _ _ _
  have both : lower τ ((write x b).bind fun _ => write x v) =
      storeThen τ x b (storeThen τ x v (Tree.ret Tick.tick)) := by
    rw [show lower τ _ = (lower τ (write x b)).bind (fun _ => lower τ (write x v))
      from Tree.mapSig_bind _ _ _ _, w, w, storeThen, Tree.bind_node]
    simp only [Tree.ret_bind]
    rfl
  rw [both, w] at ref
  obtain ⟨s, hs⟩ := Tree.finSupp_node_const (𝔸 := A) (⟨.write, (τ, x, v)⟩ : (raSig A (Val A)).Act)
    (Tree.finSupp_ret Tick.tick)
  have r := RefAt.bind_left raW_equivariant raW_noInvent hs
    (d := fun _ => Tree.ret ()) (sd := ∅) (fun π _ _ => Tree.smul_ret π ()) ref
  apply eliminate_not_exact cur b v
  simpa only [storeThen, Tree.bind_node, Tree.ret_bind] using r

theorem write_free (cur : AtLast h.val τ x) (b : Val A) :
    ¬ (raW A (Val A)).RefAt (lower τ (free x))
      (lower τ ((write x b).bind fun _ => free x)) h := by
  have f : lower τ (free x) = lower τ (write x (.num 0)) := by
    simp only [free, write, lower, Tree.mapSig_op]
    rfl
  have r := write_write cur b (.num 0)
  simp only [lower, Tree.mapSig_bind] at r ⊢
  unfold lower at f
  rwa [f]

end SSA.SeparationComparison.HeapLaws.Proofs
