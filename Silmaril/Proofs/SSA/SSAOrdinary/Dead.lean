module

public import Silmaril.SSA.SSAOrdinary.Dead.Defs

/-! Recovering global name compatibility from the scope rule. -/

public section

namespace SSA.Ord.Iface.DeadProofs

variable {S : Sig} {Γ L : Ctx S} {P : Iface S Γ L} {bnd' : P.Node → Ctx S}
  {θ : ∀ n, Ren (bnd' n) (P.bnd n)}
  {D : P.KLab (fun _ => True) → Option (P.KLab (fun _ => True))}

theorem use_preimage (hd : P.Derives (fun _ => True) D) (h : P.RetainsBelow θ D)
    (n : P.Node) ⦃A : S.Ty⦄ (x : Var (P.use n) A) :
    ∃ g, GVar.map θ g = P.useName n x := by
  obtain ⟨i, rfl⟩ : ∃ i : Option (P.KLab (fun _ => True)), i.map Subtype.val = n := by
    cases n with
    | none => exact ⟨none, rfl⟩
    | some b => exact ⟨some ⟨b, trivial⟩, rfl⟩
  cases he : P.useName _ x with
  | inp z => exact ⟨.inp z, rfl⟩
  | param z => exact ⟨.param z, rfl⟩
  | bnd m y =>
    have hb : ⟨A, GVar.bnd m y⟩ ∈ P.flow.bound m := .inl ⟨y, rfl⟩
    have hu : ⟨A, GVar.bnd m y⟩ ∈ (P.flowOn (fun _ => True)).use i := ⟨x, he⟩
    rcases (derives_iff.mp hd).scope i hu with hi | ⟨p, hp, hv⟩
    · exact (P.flow.inp_disj hi hb).elim
    · have hm : m = p.map Subtype.val := P.flow.bound_disj hb hv
      subst m
      obtain ⟨z, hz⟩ := h p i hp x y he
      exact ⟨.bnd _ z, congrArg (GVar.bnd _) hz⟩

theorem thin_below (G : Prog P) (d : P.Der (fun _ => True) D Γ P.inpName L P.exitName none)
    (hr : Flow.Rooted D) (h : P.RetainsBelow θ D)
    (blocks : ∀ n, Blk S (ent n ++ P.use n) (bnd' n) (P.jmp n))
    (dead : ∀ n, Blk.Dead (Ren.id _) (θ n) (G.blk n) (blocks n)) :
    ∃ ν : ∀ n ⦃A : S.Ty⦄, Var (P.use n) A → GVar Γ P.N bnd' A,
      (∀ n ⦃A : S.Ty⦄ (x : Var (P.use n) A), (ν n x).map θ = P.useName n x) ∧
      let Q := P.thin bnd' ν
      ∃ e : Q.Der (fun _ => True) D Γ Q.inpName L Q.exitName none,
        Rgn.Eqv (d.reg G) (e.reg ⟨blocks⟩) := by
  have hd : P.Derives (fun _ => True) D := ⟨hr, ⟨d⟩⟩
  let ν : ∀ n ⦃A : S.Ty⦄, Var (P.use n) A → GVar Γ P.N bnd' A :=
    fun n _ x => (use_preimage hd h n x).choose
  have hn : ∀ n ⦃A : S.Ty⦄ (x : Var (P.use n) A), (ν n x).map θ = P.useName n x :=
    fun n _ x => (use_preimage hd h n x).choose_spec
  let G' : Prog (P.thin bnd' ν) := ⟨blocks⟩
  obtain ⟨e⟩ := (hd.thin (G := G) (G' := G') hn dead).2
  exact ⟨ν, hn, e, Der.reg_thin hn dead hr d e⟩

end SSA.Ord.Iface.DeadProofs
