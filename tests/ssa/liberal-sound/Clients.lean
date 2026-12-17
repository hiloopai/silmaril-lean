module

import Silmaril.SSA.KrishnaswamiLiberalSound.Thms
import Silmaril.SSA.GuardedLiberalJoin.Detach.Thms

/-! Independent comparison with Neel Krishnaswami's `LibJoinF` at e4af7af9.
The author proofs do not import this guard or the clients. See NOTICES/KrishnaswamiSSA. -/

universe u
namespace SSA.Ve4af7af9.SC.Pool.Clients
open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

open SSA.GuardedLiberalJoin
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {G : Finset 𝔸} {π : FinPerm 𝔸} {v : Source S E} {u : Target S E} {m : Cfg 𝔸 S W Fml X}

/-- The fitting product is unique. Testing all products in `Guarded` gives
exactly the author's test on fitting wholes. No naming law is needed. -/
theorem visible_iff :
    LibJoinF M sem E G π v u m ↔ Guarded M sem E G (Visible sem v.2.2.priv) π v u m := by
  constructor
  · intro f
    refine ⟨f.base, (apart_iff f.base.base).mpr ⟨f.tokApart.2.symm, f.tokApart.1⟩, ?_⟩
    intro z a Q prod pub o
    obtain ⟨w, hw⟩ := f.base.base.fitM
    obtain rfl := prod.func hw.prod
    exact f.loose _ hw _ _ o.2 pub o.1
  · intro h
    have ids := (apart_iff h.rel.base).mp h.apart
    exact ⟨h.rel, fun _ hw _ _ token pub he => h.orphan hw.prod pub ⟨he, token⟩,
      ids.2, ids.1.symm⟩

/-- Empty-only formulas are visible even if the syntax mentions a private key. -/
theorem of_freshOrEmpty (ht : TokNamed sem)
    (h : Guarded M sem E G (FreshOrEmpty sem (v.2.2.priv ∪ v.2.2.free)) π v u m) :
    LibJoinF M sem E G π v u m := by
  apply visible_iff.mpr
  refine ⟨h.rel, h.apart, fun prod pub key => ?_⟩
  rcases h.orphan prod pub key with hf | he
  · exact fresh_visible ht (hf.mono_right Finset.subset_union_left)
  · exact visible_empty he

end SSA.Ve4af7af9.SC.Pool.Clients

namespace SSA.GuardedLiberalJoin.Detach.Clients

open Pool Nom SepAlg
open LiberalJoinCounterexample (M D resourceAlg)
open Ve4af7af9.SC.Pool (LibJoinF libJoinF_move)
open scoped ProdAlg Pointwise
attribute [local instance] resourceAlg

/-- The author's guard survives the marked detach that defeats literal freshness.
With the false marking the target cannot match this mark with a pool step. -/
theorem marked_detach :
    ∃ π u m, (sys M interp env).move (target true) true u ∧
      LibJoinF M interp env ∅ π (after {0} true) u m ∧
      ¬ Guarded M interp env ∅ (Fresh {0}) π (after {0} true) u m := by
  have rel : LibJoinF M interp env ∅ 1 (before {0} true) (target true) (cfg true) :=
    Ve4af7af9.SC.Pool.Clients.visible_iff.mpr (initial (by simp [D]) (by decide) true _)
  have mv := inherited_move (M := M) (fun _ => False) (detaches_move (P := {0}) (by decide))
  obtain ⟨π, u, m, step | move, h⟩ := libJoinF_move Heap.w1
    (Ref.ModelD16.mt_equivariant Std.equivariantD16) (Ref.ModelD16.mt_noInvent Std.noInventD16 Heap.w1)
    (Ref.ModelD16.mt_persAct Std.localActD16 Heap.w1) (Ref.ModelD16.mt_localAct Std.localActD16 Heap.w1)
    interp_smul tokNamed named _ rel mv
  · exact (step.1 rfl).elim
  · exact ⟨π, u, m, move, h, not_fresh true π u m⟩

end SSA.GuardedLiberalJoin.Detach.Clients
