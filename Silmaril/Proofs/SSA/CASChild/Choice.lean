module

public import Silmaril.Proofs.SSA.CASChild.Context

@[expose] public section
namespace SSA.CASChild.Proofs

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

variable {i : Thr A} {σ : CASChild.Pool A X} {v : Views A} {m : Mem A}
  {K : Y → Flip.Program A X} {out : Val A → Y} {D : Finset A}

omit [Infinite A] in
private theorem binds_of_capture
    (hk : ∀ π : FinPerm A, (∀ a ∈ D, π a = a) → ∀ y, π • K y = K (π • y)) : Binds K := by
  rintro t ⟨F, sup⟩
  refine ⟨D ∪ F, fun π fix => ?_⟩
  rw [Tree.smul_bind, sup π (fun a ha => fix a (Finset.mem_union_right _ ha))]
  have eqv := hk π (fun a ha => fix a (Finset.mem_union_left _ ha))
  simp only [eqv, smul_inv_smul]

theorem replay (he : ∀ (π : FinPerm A) x, π • out x = out (π • x))
    (hk : ∀ π : FinPerm A, (∀ a ∈ D, π a = a) → ∀ y, π • K y = K (π • y))
    (tr : σ.tree i = some (Tree.bind (Flip.program out) K)) (b : Bit) (F : Finset A) :
    ∃ B w, Disjoint B F ∧ CASContinuation.ViewsEq B w v ∧
      Machine.Chain Step ((σ, v), m) B ((σ.setTree i (K (out (toNum b))), w), m) := by
  obtain ⟨B, ⟨τ, w⟩, go, fr, _, eq, vw⟩ := (cas he).replay (d := (σ, v)) b (binds_of_capture hk) tr m F
  change τ = σ.setTree i (K (out (toNum b))) at eq
  exact ⟨B, w, fr, vw, eq ▸ go⟩

theorem choice (he : ∀ (π : FinPerm A) x, π • out x = out (π • x))
    (hk : ∀ π : FinPerm A, (∀ a ∈ D, π a = a) → ∀ y, π • K y = K (π • y))
    (hi : i ∈ σ.threads) :
    let c := (σ.setTree i (Tree.bind (Flip.program out) K), v)
    let d := (σ.setTree i (Tree.bind (toss (fun b => out (toNum b))) K), v)
    ¬ RPoolFaults (Atomic.mach A) c m → ¬ RPoolFaults (Atomic.mach A) d m → Same c m d m := by
  intro c d l r
  have support := binds_of_capture hk
  have a := cas he
  have b := primitive a.fixed
  have h := Placed.put σ v hi (support _ a.supported) (support _ b.supported)
  exact ⟨l, r, at_choice a b support h r, at_choice b a support h.symm l⟩

open Designated.Ref
open CASTypedContext (physical)
variable {P : Pure A} {j l : P.sig.LTy} {r u : CTm P.threads [] .nil j .reg} {V : RA.View A}

private theorem context_same {f : Bit → P.interp.lab j} (a : Prefix f (physicalTree P r))
    (b : Prefix f (physicalTree P u)) (C : CASContinuation.Context P j l)
    (left : ¬ RPoolFaults (Atomic.mach A) (physical P (C.plug r) V) m)
    (right : ¬ RPoolFaults (Atomic.mach A) (physical P (C.plug u) V) m) :
    Same (physical P (C.plug r) V) m (physical P (C.plug u) V) m :=
  ⟨left, right, context_le a b C V m right, context_le b a C V m left⟩

theorem number_safe {l : (standard A).sig.LTy} (C : CASContinuation.Context (standard A) (.arr (.base .val)) l)
    (left : ¬ RPoolFaults (Atomic.mach A) (physical _ (C.plug number) V) m)
    (right : ¬ RPoolFaults (Atomic.mach A) (physical _ (C.plug pick) V) m) :
    Same (physical _ (C.plug number) V) m (physical _ (C.plug pick) V) m := by
  have a := cas (out := id (α := Val A)) (fun _ _ => rfl)
  refine context_same (f := toNum) ?_ ?_ C left right
  · erw [tree_of_embed (T := standard A) number_den]; exact a
  · erw [tree_of_embed (T := standard A) pick_den]; exact primitive a.fixed

theorem flipCas_safe {l : (tested A).sig.LTy} (C : CASContinuation.Context (tested A) (.arr (.sum .unit .unit)) l)
    (left : ¬ RPoolFaults (Atomic.mach A) (physical _ (C.plug flipCas) V) m)
    (right : ¬ RPoolFaults (Atomic.mach A) (physical _ (C.plug (CASChoice.primitive (tested A))) V) m) :
    Same (physical _ (C.plug flipCas) V) m (physical _ (C.plug (CASChoice.primitive (tested A))) V) m := by
  have a := cas (out := isOne) (fun π x => ((tested A).equiv none π x).symm)
  have eq : (fun b => isOne (toNum (A := A) b)) = id := by funext b; cases b <;> rfl
  rw [eq] at a
  refine context_same (f := id) ?_ ?_ C left right
  · erw [tree_of_embed (T := tested A) flipCas_den]; exact a
  · erw [tree_of_embed (T := tested A) (primitive_den _)]; exact primitive a.fixed

end
end SSA.CASChild.Proofs
