module

public import Silmaril.Proofs.SSA.SSAClosurePaths.Write
public import Silmaril.Proofs.SSA.SSAClosurePaths.Graph

/-! Every captured frame reads registers of strict ancestors of each of its destinations. -/

@[expose] public section

namespace SSA.Closure.Paths.Proofs

open SSA.Ord Registers

variable {M : Schema} {I : Runtime M} {Γ L K : Ctx M.sig} {Q : Iface M.sig Γ L}
    {keep : Lab Q.N → Prop} {D : Q.KLab keep → Option (Q.KLab keep)}
    {ν : ∀ ⦃A⦄, Var K A → Q.LabName A} {m n : Option (Q.KLab keep)}

def SavedBefore (n : Option (Q.KLab keep)) : {K : Ctx M.sig} →
    {ν : ∀ ⦃A⦄, Var K A → Q.LabName A} → Graph.Bank I Q keep D K ν → Prop
  | _, _, .exits => True
  | _, _, .save (μ := μ) old _ _ _ _ _ => Older D n μ ∧ SavedBefore n old

def Saved (s : File I Q) : {K : Ctx M.sig} →
    {ν : ∀ ⦃A⦄, Var K A → Q.LabName A} → Graph.Bank I Q keep D K ν → Prop
  | _, _, .exits => True
  | _, _, .save (μ := μ) old C ch hk _ δ => Saved s old ∧ Reads s μ δ ∧
      ∀ ⦃A⦄ (i : Var C A), let b := some ⟨⟨A, ch i⟩, hk i⟩
        Older D b μ ∧ SavedBefore b old

variable {s : File I Q} {t : Graph.Bank I Q keep D K ν}

theorem SavedBefore.trans (h : SavedBefore m t) (e : Flow.SAnc D m n) : SavedBefore n t := by
  induction t with
  | exits => trivial
  | save _ _ _ _ _ _ ih => exact ⟨h.1.trans e, ih h.2⟩

theorem Saved.write (h : Saved s t) (r : Flow.Rooted D) (o : SavedBefore n t)
    (v : Frame I Q (n.map Subtype.val)) : Saved (s.write _ v) t := by
  induction t with
  | exits => trivial
  | save _ _ _ _ _ _ ih => exact ⟨ih h.1 o.2, h.2.1.write r o.1 v, h.2.2⟩

inductive Link : Graph.PC I Q keep D → PC I Q → Prop where
  | enter {Δ μ K ν n} (d : Q.Der keep D Δ μ K ν n) (a : Arg I Q (n.map Subtype.val))
      {δ : I.ctx Δ} {t : Graph.Bank I Q keep D K ν} {s : File I Q} :
      Older D n μ → Reads s μ δ → SavedBefore n t → Saved s t →
      Link (.enter d (push _ a δ) t) ⟨_, a, s⟩

inductive Linked : Target I L ⊕ Graph.PC I Q keep D → Option (Target I L) ⊕ PC I Q → Prop where
  | ret (z : Target I L) : Linked (.inl z) (.inl (some z))
  | jump {p q} (h : Link p q) : Linked (.inr p) (.inr q)

theorem lookup_transfer (h : Saved s t) (z : Target I K) :
    Linked (t.lookup z) (transfer s ν z) := by
  induction t with
  | exits => cases z; exact .ret _
  | save old C ch hk sub δ ih =>
    obtain ⟨i, v⟩ := z
    cases i using Var.appCases C
    · rename_i j
      erw [Graph.Bank.lookup, cat_l, transfer, Iface.labName, Var.appCases_appL]
      obtain ⟨hm, hs⟩ := h.2.2 j
      exact .jump (.enter (sub j) v hm h.2.1 ⟨hm, hs⟩ h)
    · rename_i j
      erw [Graph.Bank.lookup, cat_r, transfer, Iface.labName, Var.appCases_appR]
      exact ih h.1 (.mk j v)

end SSA.Closure.Paths.Proofs
