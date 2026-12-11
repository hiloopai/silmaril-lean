module

public import Silmaril.Logic.Lem.Indreln.Source.Linear.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Thms
import Silmaril.Logic.Lem.Indreln.Generation.Thms

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Proofs
open Core Generation

variable {E : Environment} {w : Elaboration.World} {s : Elaboration.Scope}
  {rs : List Surface.Relation} {rules : List Surface.Rule} {ps ls : List String}
  {m : Nat} {σ : Signature ps.length m} {c : Context w ps σ} {Γ : Ctx ps.length ls.length}

private theorem count_free (names : List String) (e : Surface.ExprNode)
    (free : ∀ x, Refers x e → x ∉ names) : callCount names e = 0 := by
  fun_induction callCount names e with
  | case1 p h => exact (free _ (.ident rfl) h).elim
  | case3 _ _ _ ih => exact ih (fun x h => free x (.fn h))
  | case4 _ _ ih => exact ih (fun x h => free x (.paren h))
  | case5 _ _ ih => exact ih (fun x h => free x (.block h))
  | case6 _ _ _ _ _ _ l r =>
    rw [l (fun x h => free x (.binop (.fn (.arg h)))), r (fun x h => free x (.binop (.arg h)))]
  | case2 | case7 | case8 => rfl

private theorem count_spine {names e x xs} (h : Spine e x xs) (hx : x ∈ names) :
    callCount names e = 1 := by
  induction h with
  | ident => simp [callCount, hx]
  | app _ ih | paren _ ih | block _ ih => exact ih hx

private theorem count_premise {e p} (h : PremiseLinks c ls Γ e p) :
    (calls p).length = callCount (List.ofFn c.names) e := by
  induction h with
  | test ht => exact (count_free _ _ fun _ ref => ht.1.excludes ref).symm
  | call hs ha => exact (count_spine hs (List.mem_ofFn.mpr ⟨_, ha.1.symm⟩)).symm
  | both ho _ _ _ l r => simp [calls, callCount, ho, l, r]
  | paren _ ih | block _ ih => exact ih

theorem count_rule {types r v} (h : RuleLinks c types r v) :
    (calls v.premise).length = callCount (List.ofFn c.names) r.premise.val := by
  cases h with
  | mk _ _ _ hp _ => exact count_premise hp

variable (b : Linked E w s rs rules) {T : TypeModel} (M : Model w.frag) (δ : TyEnv b.ps.length)

private theorem produces_sound {children x} (h : b.Produces M δ children x)
    (hchildren : ∀ y ∈ children, y.holds (b.block.denotes M δ)) :
    x.holds (b.block.denotes M δ) := by
  obtain ⟨k, ρ, hg, rfl, rfl⟩ := h
  apply b.block.closed_denotes M δ _ (List.mem_ofFn.mpr ⟨k, rfl⟩) ρ
  apply ((rule_iff M δ (b.clauses k) ρ _).mp ⟨hg, ?_⟩).2
  intro j
  exact hchildren _ (List.mem_map.mpr ⟨_, List.get_mem _ j, rfl⟩)

theorem linear_iff (hl : Linear rs rules) (i : Fin rs.length) (xs : Args T b.sig δ i) :
    xs ∈ b.block.denotes M δ i ↔ b.Reachable M δ ⟨i, xs⟩ := by
  let X : Relations T b.sig δ := fun j => {x | b.Reachable M δ ⟨j, x⟩}
  have closed (k) : (b.clauses k).closed M δ X := by
    intro ρ hp
    let r := b.clauses k
    have hc := (b.links k).restricted.2.2.2.2
    obtain ⟨hg, hchild⟩ := (rule_iff M δ r ρ X).mpr ⟨hc, hp⟩
    let children := (calls r.premise).map (fun a => a.fact M δ ρ)
    have count : children.length ≤ 1 := by
      rw [List.length_map, count_rule (b.links k)]
      exact hl k
    have produces : b.Produces M δ children (r.head.fact M δ ρ) := ⟨k, ρ, hg, rfl, rfl⟩
    have prior (x) (hx : x ∈ children) : b.Reachable M δ x := by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      exact hchild j
    change b.Reachable M δ (r.head.fact M δ ρ)
    cases hlist : children with
    | nil => exact ⟨_, hlist ▸ produces, .refl⟩
    | cons a as =>
      have hnil : as = [] := by simpa [hlist] using count
      subst as
      obtain ⟨seed, hs, path⟩ := prior a (by simp [hlist])
      exact ⟨seed, hs, path.tail (hlist ▸ produces)⟩
  have sound (x) (h : b.Reachable M δ x) : x.holds (b.block.denotes M δ) := by
    obtain ⟨y, hy, path⟩ := h
    induction path with
    | refl => exact produces_sound b M δ hy (by simp)
    | tail _ h ih => exact produces_sound b M δ h (by simpa using ih)
  exact ⟨fun h => b.induction M δ closed i h, sound ⟨i, xs⟩⟩

end Silmaril.Logic.Lem.Indreln.Source.Proofs
