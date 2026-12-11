module
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Source.Thms

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
open Silmaril.Logic.Lem.Surface Lexer Parser Parser.Certificate

variable {g : Array Production} {ts : Array Token} {syms : List String}
  {w : Witness} {i j k : Nat} {vs : List Value}

theorem sound (hr : replay ts w syms i = some (vs,j)) : Builds grammar ts syms i vs j := by
  induction w generalizing syms i vs j with
  | nil =>
    cases syms <;> simp [replay] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact .nil
  | shift rest ih =>
    cases syms with
    | nil => simp [replay] at hr
    | cons sym syms =>
      simp only [replay, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨t, ht, h⟩ := hr
      split at h
      · contradiction
      · rename_i hs
        simp only [pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨xs,b⟩,hx,rfl,rfl⟩ := h
        exact .shift ht (Decidable.byContradiction hs) (ih hx)
  | reduce n kids rest ihKids ihRest =>
    cases syms with
    | nil => simp [replay] at hr
    | cons sym syms =>
      simp only [replay, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨lhs,rhs⟩,hp,h⟩ := hr
      split at h
      · contradiction
      · rename_i hs
        have : lhs = sym := Decidable.byContradiction hs
        subst lhs
        simp only [pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨args,m⟩,ha,v,hv,⟨xs,b⟩,hx,rfl,rfl⟩ := h
        exact .reduce hp (ihKids ha) hv (ihRest hx)

theorem complete (h : Builds grammar ts syms i vs j) : ∃ w, replay ts w syms i = some (vs,j) := by
  induction h with
  | nil => exact ⟨.nil, rfl⟩
  | shift ht hs _ ih =>
    obtain ⟨rest,hr⟩ := ih
    exact ⟨.shift rest, by simp [replay,ht,hs,hr]⟩
  | @reduce n _ _ _ _ _ _ _ _ _ hp _ hv _ ihKids ihRest =>
    obtain ⟨kids,hk⟩ := ihKids
    obtain ⟨rest,hr⟩ := ihRest
    exact ⟨.reduce n kids rest, by simp [replay,hp,hk,hv,hr]⟩

theorem generates_append {ys : List String} (hx : Generates g ts syms i j)
    (hy : Generates g ts ys j k) : Generates g ts (syms ++ ys) i k := by
  induction hx with
  | nil => exact hy
  | token ht hs _ ih => exact .token ht hs (ih hy)
  | expand hp _ ih => exact .expand hp (List.append_assoc .. ▸ ih hy)

theorem generates (h : Builds g ts syms i vs j) : Generates g ts syms i j := by
  induction h with
  | nil => exact .nil
  | shift ht hs _ ih => exact .token ht hs ih
  | reduce hp _ _ _ ihKids ihRest => exact .expand hp (generates_append ihKids ihRest)

theorem bounds (h : Generates g ts syms i j) (hi : i ≤ ts.size) : i ≤ j ∧ j ≤ ts.size := by
  induction h with
  | nil => exact ⟨Nat.le_refl _, hi⟩
  | token ht _ _ ih =>
    have hlt := (Array.getElem?_eq_some_iff.mp ht).choose
    obtain ⟨lo,up⟩ := ih (by omega)
    omega
  | expand _ _ ih => exact ih hi

variable {ds : List Decl} {f : File} {filename source : String}

theorem reconstruct_iff : reconstruct ts w = some ds ↔
    replay ts w ["file"] 0 = some ([.decls ds],ts.size) := by
  unfold reconstruct
  constructor
  · split
    · split <;> simp_all
    · simp
  · intro h
    rw [h]
    simp

theorem check_iff : check w f = true ↔ ∃ ts : Array Token,
    ScanSyntax {file := f.filename} .adjacent f.source.toList (.ok ts.toList) ∧
    replay ts w ["file"] 0 = some ([.decls f.decls],ts.size) := by
  constructor
  · intro h
    unfold check at h
    split at h
    · rename_i ts ht
      exact ⟨ts, tokenize_iff.mp ht, reconstruct_iff.mp (of_decide_eq_true h)⟩
    · contradiction
  · rintro ⟨ts, ht, hw⟩
    have hs : tokenize f.filename f.source = .ok ts := tokenize_iff.mpr ht
    simp [check, hs, reconstruct_iff.mpr hw]

theorem check_exists : (∃ w, check w f = true) ↔ ∃ ts : Array Token,
    ScanSyntax {file := f.filename} .adjacent f.source.toList (.ok ts.toList) ∧
    Builds grammar ts ["file"] 0 [.decls f.decls] ts.size := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨ts,ht,hv⟩ := check_iff.mp h
    exact ⟨ts,ht,sound hv⟩
  · rintro ⟨ts,ht,hv⟩
    obtain ⟨w,hw⟩ := complete hv
    exact ⟨w, check_iff.mpr ⟨ts,ht,hw⟩⟩

theorem mutation (hc : check w f = true) : check w {f with decls := ds} = true ↔ ds = f.decls := by
  unfold check at hc ⊢
  split at hc
  · rename_i ts ht
    simp [ht, of_decide_eq_true hc, eq_comm]
  · contradiction

theorem parse_iff : parse filename source w = some f ↔
    parseFileNamed filename source = .ok f ∧ check w f = true := by
  unfold parse
  cases parseFileNamed filename source <;> simp
  grind

theorem parse_exists : (∃ w, parse filename source w = some f) ↔
    f.filename = filename ∧ f.source = source ∧ f.decls ≠ [] ∧
      ∃ ts : Array Token, ScanSyntax {file := filename} .adjacent source.toList (.ok ts.toList) ∧
        Series Eq (ProgramItem ts) 0 f.decls (ts.size-1) ∧
        Builds grammar ts ["file"] 0 [.decls f.decls] ts.size := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨hp,hc⟩ := parse_iff.mp h
    obtain ⟨rfl,rfl,hne,ts,ht,hi⟩ := parseFileNamed_source_iff.mp hp
    obtain ⟨us,hu,hb⟩ := check_exists.mp ⟨w,hc⟩
    have : ts = us := Array.toList_inj.mp (Except.ok.inj (ht.unique hu))
    subst us
    exact ⟨rfl,rfl,hne,ts,ht,hi,hb⟩
  · rintro ⟨rfl,rfl,hne,ts,ht,hi,hb⟩
    obtain ⟨w,hc⟩ := check_exists.mpr ⟨ts,ht,hb⟩
    exact ⟨w, parse_iff.mpr ⟨parseFileNamed_source_iff.mpr ⟨rfl,rfl,hne,ts,ht,hi⟩, hc⟩⟩

end Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
