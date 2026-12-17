module

public import Silmaril.SSA.RoundNames.Flow.Defs

public section
namespace SSA.Pool.RoundNames.Proofs
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

theorem deposited_subset (l : MvLbl 𝔸 W Fml X) : deposited l ⊆ l.names := by
  cases l with
  | quiet | cont => exact Finset.empty_subset _
  | node l =>
    cases l <;> simp [deposited, MvLbl.names, Lbl.names]
    exact Finset.subset_union_right.trans (Finset.subset_insert _ _)

variable {w : 𝔸} {T T' : Tbl 𝔸 W Fml}

private theorem ins_thread {a e} (old : ¬ Stored w T)
    (new : ∀ Q p, e = (Q, .stopped p) → w ∉ supp p) : ¬ Stored w (T.thIns a e) := by
  rintro (⟨b, Q, p, atB, has⟩ | h)
  · by_cases same : b = a
    · subst b
      exact new Q p (by simpa [Tbl.thIns] using atB) has
    · exact old (.inl ⟨b, Q, p, by simpa [Tbl.thIns, same] using atB, has⟩)
  · exact old (.inr h)

private theorem ins_lock {a e} (old : ¬ Stored w T)
    (new : ∀ R p, e = (R, .free p) → w ∉ supp p) : ¬ Stored w (T.lkIns a e) := by
  rintro (h | ⟨b, R, p, atB, has⟩)
  · exact old (.inl h)
  · by_cases same : b = a
    · subst b
      exact new R p (by simpa [Tbl.lkIns] using atB) has
    · exact old (.inr ⟨b, R, p, by simpa [Tbl.lkIns, same] using atB, has⟩)

private theorem del_thread {a} (old : ¬ Stored w T) : ¬ Stored w (T.thDel a) := by
  rintro (⟨b, Q, p, atB, has⟩ | h)
  · by_cases same : b = a
    · simp [Tbl.thDel, same] at atB
    · exact old (.inl ⟨b, Q, p, by simpa [Tbl.thDel, same] using atB, has⟩)
  · exact old (.inr h)

private theorem del_lock {a} (old : ¬ Stored w T) : ¬ Stored w (T.lkDel a) := by
  rintro (h | ⟨b, R, p, atB, has⟩)
  · exact old (.inl h)
  · by_cases same : b = a
    · simp [Tbl.lkDel, same] at atB
    · exact old (.inr ⟨b, R, p, by simpa [Tbl.lkDel, same] using atB, has⟩)

/-- Receiving a name requires a pre-existing payload. Creating such a
payload requires a deposit. Neither direction constrains the keys. -/
theorem exchange_flow {l : MvLbl 𝔸 W Fml X} (h : Exchange sem T l T') (old : ¬ Stored w T) :
    w ∉ l.given ∧ (w ∉ deposited l → ¬ Stored w T') := by
  cases h with
  | quiet | gone => exact ⟨Finset.notMem_empty _, fun _ => old⟩
  | node act =>
    cases act with
    | fork => exact ⟨Finset.notMem_empty _, fun _ => ins_thread old (by simp)⟩
    | detach => exact ⟨Finset.notMem_empty _, fun _ => del_thread old⟩
    | stop => exact ⟨Finset.notMem_empty _, fun hd => ins_thread old (by simpa [deposited] using hd)⟩
    | newlock | release =>
      exact ⟨Finset.notMem_empty _, fun hd => ins_lock old (by simpa [deposited] using hd)⟩
    | join a Q p _ atA _ =>
      exact ⟨fun hw => old (.inl ⟨a, Q, p, atA, hw⟩), fun _ => del_thread old⟩
    | acquire a cl r _ _ atA _ _ =>
      exact ⟨fun hw => old (.inr ⟨a, cl.fml, r, atA, hw⟩), fun _ => ins_lock old (by simp)⟩
    | destroy a R r _ atA _ =>
      exact ⟨fun hw => old (.inr ⟨a, R, r, atA, hw⟩), fun _ => del_lock old⟩

omit [Nominal 𝔸 X] in
theorem exchange_of_eAct {l g g'} (act : EAct sem T g l T' g') :
    Exchange (X := X) sem T (.node l) T' := by
  cases act with
  | fork _ _ h _ | stop _ _ _ _ _ h | node _ h => exact .node h
  | gone _ _ _ _ h _ => exact .gone h

end SSA.Pool.RoundNames.Proofs
