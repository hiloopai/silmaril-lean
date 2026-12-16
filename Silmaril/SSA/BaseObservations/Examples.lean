module

import Silmaril.SSA.BaseObservations.Thms

/-! Public clients for Neel Krishnaswami's λ_lab. See NOTICES/KrishnaswamiSSA. -/

open SSA SSA.BaseObservations Nom SepAlg
open scoped Pointwise

example {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] {S : Sig}
    {I : Ref.Model A S W} {Γ : Ctx S} {l : S.LTy} {p : S.CTy}
    (t : Ref.RTm I Γ l p) (h : Shape.Uses t (Ren.id Γ)) :
    ∃ u : LTm S Γ l p, Conservativity.Sequential.erase t = some u :=
  Shape.erase_exists t h

example (w : Heap ℕ) :
    (heapMachine ℕ).step ⟨HKind.alloc, .name 4⟩ w =
      some (inhaleSet (Names.cells true (.name 4)) w) :=
  (Names.allocation_iff _ _ w).mpr (Or.inl rfl)

example : (heapMachine ℕ).step ⟨HKind.alloc, .name 4⟩ Heap.empty ≠
    some (inhaleSet (Names.cells false (.name 4)) Heap.empty) :=
  Names.pointer_exception _

-- A new public address could belong to a frame. A private one can be renamed.
example (l : ℕ) (B : Finset ℕ) :
    (∀ g w, Join (emp : Heap ℕ) g w →
      LocalOutcomes.Fits {some (Res.mk B (l, Heap.single l (.num 0)))} g) ↔ l ∈ B := by
  rw [← Local.outcome_iff]
  change Silmaril.SSA.HeapLocal.Outcome false (Local.result ℕ ℕ) emp
    (Silmaril.SSA.HeapLocal.Out.ok B (l, Heap.single l (.num 0))) ↔ _
  rw [Silmaril.SSA.HeapLocal.success_iff]
  change {l} \ B ⊆ (∅ : Finset ℕ) ↔ _
  simp

private abbrev Loc (_ : Unit) := ℕ

example (z : ℕ) :
    ((heapMachine ℕ).withGhost Loc).Triple (inhaleT (El := Loc) (heapSig ℕ) () (names ℕ _))
      Set.univ {v | v.1 ≠ z} := by
  obtain ⟨h, e, _⟩ := wand_strict (W := Heap ℕ) z
  apply (inhale_iff _ _ Heap.w1 (D := {z}) (by simpa using h)).mpr
  exact e.ge

example (F R : Fam ℕ ℕ (Heap ℕ)) (hd : F.Determinate) (hr : (outputs R).Subsingleton)
    (c : Tree (ghostSig ℕ (heapSig ℕ) Loc (Heap ℕ)).R ℕ)
    (ht : ((heapMachine ℕ).withGhost Loc).TripleTotal c {h | ∃ x, h ∈ F.sat x} (outputs R))
    (hn : ((heapMachine ℕ).withGhost Loc).Nb ∅ c {h | ∃ x, h ∈ F.sat x}) :
    ((heapMachine ℕ).withGhost Loc).Agree c
      ((exhaleT (El := Loc) (heapSig ℕ) () F).bind (fun _ => inhaleT (heapSig ℕ) () R))
      {h | ∃ x, h ∈ F.sat x} :=
  replace_zero (El := Loc) (s := ()) (t := ()) (heapMachine ℕ) F R
    (Machine.withGhost_equivariant heap_equivariant)
    (Machine.withGhost_noInvent heap_noInvent Heap.w1) Heap.w1 hd hr ht hn

open ExecutionComparison.Choice Countdown

example (l : ℕ) :
    ¬ M.Triple (observeT (El := el) (heapSig ℕ) .bit (Names.frameChoice l)) {emp}
      {v | v.1 = .inl ()} := by
  obtain ⟨h, _, k⟩ := Names.frame_witness true l
  exact fun t => k ((observe_framed _ _ Heap.w1 (D := ∅) (by simpa using h)).mp t rfl)

example (w : W) :
    M.out (Tree.dagger repeatBody ()) w ≠ M.out ((choose ()).bind (Tree.dagger drain)) w := by
  obtain ⟨_, _, h, k⟩ := progress_needed w
  rw [h, k]
  simp

example : WellFounded (Back emp) ∧
    ¬ ∃ f : Phase → ℕ, ∀ y x, Back emp y x → f y < f x :=
  ⟨wellFounded_back _, no_natural_variant _⟩

open SSA.BaseObservations.Vector Ref in
example {Γ : Ctx Std.sig} {A : Std.sig.Ty} {l : Std.sig.LTy} {L : LTyR (Std.model ℕ) Γ l}
    {P F : Assn (Std.model ℕ) Γ}
    {Q : Assn (Std.model ℕ) (A :: FreshRefill.context (Std.model ℕ) 2 Γ)}
    {c : RTm (Std.model ℕ) Γ (.arr A) .reg} {r : RTm (Std.model ℕ) (A :: Γ) l .reg}
    (hp : ∀ γ, (P.sat γ).Subsingleton) (hq : ∀ δ, (Q.ex.sat δ).Subsingleton)
    (hf : ∀ δ, (Q.fam δ).Functional) (ht : ValidReg .tot (.arr A (hidden 2 Q) .one) c P Fx.detNb)
    (hr : TypReg L.wk r ((hidden 2 Q).star F.wk)) :
    EqReg L (.slet (.lam r) c) (.slet (.lam r) (statement 2 P Q)) (P.star F) :=
  replace_then Std.equivariant Std.noInvent Heap.w1 hp
    (fun δ => (outputs_unique_iff _).mpr ⟨hq δ, hf δ⟩) ht trivial hr
