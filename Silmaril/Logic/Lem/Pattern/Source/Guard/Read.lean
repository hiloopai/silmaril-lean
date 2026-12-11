module

public import Silmaril.Logic.Lem.Pattern.Source.Guard.Thms

/-! # Read local lets at certified inputs, retaining the full initializer -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source.Guard
open Core Linker Reconstruction.Expression Elaboration
variable {w : World} {obs : @Observations w.types} {ps ls : List String}
  {Γ : Ctx ps.length ls.length} {l : Locals ps.length} {a r : Ty ps.length}
  (R : @Resolver w.types obs _ w.runtime ps.length)
  (L : @Includes w.types _ _ w.runtime (@Lists.model w.types))
  (go : Pattern.Expression.Lower w.frag ps.length)

def local? (ns : Namespace) (b : Surface.Binding Surface.Expr) (rhs : Surface.Expr) (t : Term w.frag Γ r) :
    Option (Read.Proposal w (code R L) strict ⟨ls,Γ,.letIn b rhs,r⟩ t) :=
  letI := w.types
  letI := obs
  do
    let v := Pattern.Expression.localBinding R b
    let rows := [(v.1,rhs)]
    let ⟨l,s⟩ := locals ls Γ
    let hint := rowDomain R rows (constructorDomain? R ns ls)
    let some ⟨a,u⟩ := (go l v.2 none).toOption <|>
      hint.bind (fun a => (go l v.2 (some a)).toOption) <|> Matrix.boundInput? R v.1 (s.inward t) | none
    let some A := arms? R l a rows | none
    let some bs := A.candidates? go r <|> A.recovered? (s.inward t) (fun v => some v) | none
    let qs := Fin.cons (α := fun _ => Site ps) (atScope l v.2 a) (A.sites r)
    let xs : ∀ i, (qs i).Code w.frag := Fin.cases ((scope l).property.outward u) bs
    let tag : Form R ⟨ls,Γ,.letIn b rhs,r⟩ qs := .input s (.letIn ..) A
    let ready : Option (PLift (strict tag xs)) :=
      if full : covered (A.clauses bs) = true then
        some ⟨fun δ ρ => A.of_covered bs full δ ρ _⟩
      else (select? R v.2 u (A.clauses bs)).map fun out => ⟨by
        intro δ ρ
        obtain ⟨i,σ,_,hit,_⟩ := A.first bs (out.property δ ρ)
        exact ⟨i,σ,(eval_outward δ ρ u).symm ▸ hit.1⟩⟩
    let some ok := ready | none
    let some ⟨eq⟩ := Read.same? w (code R L tag xs) t | none
    return ⟨_,qs,tag,xs,eq,ok.down⟩

/-- All other nodes use the original proposer. No extra permission for
partial matches, functions or parameters is introduced. -/
def propose (ns : Namespace) : Read.Proposer w (code R L) strict :=
  fun q t =>
    if localNode : isLet q.node then
      match q, t with
      | ⟨_,_,.letIn b rhs,_⟩, t => local? R L go ns b rhs t
      | _, _ => none
    else (Source.propose R L go q t).map fun p =>
      ⟨p.count,p.sites,p.tag,p.children,by simpa only [code, ite_eq_right localNode] using p.emits,p.ready⟩

end Silmaril.Logic.Lem.Pattern.Source.Guard
