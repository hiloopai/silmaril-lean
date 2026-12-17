module
import Silmaril.SSA.LabelCuts.Thms

/- A location witness is the key of an owned cell. The entry argument
may be any other address. Both operands at the cut mention the key. -/

noncomputable section
open SSA SSA.Ref SSA.Std SSA.Nom SSA.BasePreservation.Escape SSA.LabelCuts

private abbrev I := model ℕ
private abbrev U : sig.LTy := .arr .unit
private abbrev done {Γ : Ctx sig} : RTm I Γ U .reg := .app .stoup .unit
private abbrev jump (A : sig.Ty) : RTm I [] U (.lab (.arr A)) := .lam done
private abbrev fresh : RTm I [] U (.lab U) := .lam (.new done)
private abbrev mid (A : sig.Ty) (R : Assn I [Addr]) : RTm I [Addr] U (.lab (.arr A)) :=
  .lam (.observe .unit R.wk.wk done)

private abbrev keyedCell (n : ℕ) : Assn I [Addr] := pt (.var .z) (.pop (SPOp.num n) .unit)
private abbrev interface (n : ℕ) := LTyR.arr .unit ((keyedCell 0).or (keyedCell n)).wk Fx.one
private abbrev input := LTyR.arr Addr (keyedCell 0).wk Fx.none
private abbrev exits : LTyR I [] U := .arr .unit .top .one

private theorem go {Γ : Ctx sig} (Q : Assn I (.unit :: Γ)) :
    Proven (.reg .part (.arr .unit Q .one) done (Q.subst .unit) Fx.one) :=
  .app .stoup .unit (Fx.le_refl _)

private theorem cut {A : sig.Ty} {Q P R : Assn I [Addr]} {φ : Fx}
    (pre : P.Entails R) (post : R.Entails Q) :
    Proven (.eqLab (.arr .unit Q.wk .one) (mid A R) (jump A).wk (.arr A P.wk φ)) := by
  let E := LTyR.arr .unit Q.wk Fx.one
  let O : Assn I [.unit, A, Addr] := R.wk.wk
  have a : Proven (.reg .part (E.wk (A := A)) done P.wk Fx.one) :=
    (go (Q.wk.wk (A := .unit))).conseq (fun γ _ x => post γ.1 (pre γ.1 x))
  have b : Proven (.reg .part E.wk.wk done
      (((O.subst .unit).star .emp).wk.and (Assn.eqTop .unit)) Fx.one) := by
    refine (go (Q.wk.wk.wk (A := .unit))).conseq ?_
    rintro γ w ⟨⟨p, _, hp, rfl, j⟩, _⟩
    rw [SepAlg.join_func j (SepAlg.join_emp _)]
    exact post γ.1.1 hp
  have functional : ∀ γ, (O.fam γ).Functional := fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have src := Der.observe (Sg := specs ℕ) (𝓔 := HeapTypicality.effects ℕ)
    (P := O) (F := .emp) (ε := Fx.one) .unit functional b
  exact .congLam (.observeLaw (P := O) .unit done functional
    (fun γ w hw => ⟨w, _, pre γ.1 hw, trivial, SepAlg.join_emp w⟩)
    (src.conseq (fun γ w hw => ⟨w, _, pre γ.1 hw, rfl, SepAlg.join_emp w⟩)) a)

private theorem discard (n : ℕ) :
    Proven (.eqLab exits.wk fresh.wk (jump .unit).wk (interface n)) := by
  have a {Γ : Ctx sig} (P : Assn I Γ) :
      Proven (.reg .part (.arr .unit .top .one) done P Fx.one) :=
    (go .top).conseq (fun _ _ _ => trivial)
  exact .congLam (.newDiscard done (.new (𝓔 := HeapTypicality.effects ℕ) (ε := Fx.one) (a _)) (a _))

private theorem chain : Chain .bind Proven exits.wk input fresh.wk (jump Addr).wk
    (jump .unit).wk (jump Addr).wk := by
  let R := ptAny (𝔸 := ℕ) (.var (.z : Var [Addr] Addr))
  have recv (n : ℕ) : Proven (.eqLab exits.wk (mid .unit R) (jump .unit).wk (interface n)) :=
    cut (Q := .top) (by
      rintro γ w (h | h)
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩) (fun _ _ _ => trivial)
  have send (n : ℕ) : Proven (.eqLab (interface n) (mid Addr (keyedCell 0)) (jump Addr).wk input) :=
    cut (fun _ _ h => h) (fun _ _ h => .inl h)
  exact .trans (.link ((discard 1).transLab (recv 1).symmLab) (send 1).symmLab)
    (.link (recv 2) (send 2))

-- The two interfaces allow 0 or 1, and 0 or 2. Only 0 is reached.
example : Proven (.eqLab exits (.slet fresh (jump Addr)) (.slet (jump .unit) (jump Addr)) input.ex) :=
  chain.ex trivial trivial (fun _ z _ _ => (supp_punit (𝔸 := ℕ) z) ▸ Finset.empty_subset _)

-- The cell key is independent of the address discarded by the transfer.
example (key arg : ℕ) : Heap.single key (.num 0) ∈ input.at ((), key) arg := by
  change Heap.single key (.num 0) ∈ (keyedCell 0).sat ((), key)
  simp only [keyedCell, pt, Set.mem_ofPred_eq, Model.val]
  rfl
