import Naktam.Reduction

namespace Naktam
open Term

abbrev Ctx := Nat → Option Term

def empty : Ctx := fun _ => none

def push (Γ : Ctx) (a : Term) : Ctx
  | 0 => some (shift a)
  | i+1 => (Γ i).map shift

def product (s r : Level) : Level :=
  if s == .kind && r != .prop then .kind else r

def Admits (m : Mode) (s : Level) := m = .evidence → s = .prop

/-- The internal classifier may label a judgment, never a domain or
    annotation. Only Prop-valued elimination admits arbitrary formed carriers;
    computational transport also accepts Type itself for casts. -/
inductive HasType : Ctx → Term → Term → Prop where
  | localVar : Γ i = some a → HasType Γ (.var i) a
  | prop : HasType Γ (.sort .prop) (.sort .type)
  | type : HasType Γ (.sort .type) (.sort .kind)
  | nat : HasType Γ .nat (.sort .type)
  | lit : HasType Γ (.lit n) .nat
  | pi : HasType Γ a (.sort s) → Admits m s → HasType (push Γ a) b (.sort r) →
      HasType Γ (.pi m a b) (.sort (product s r))
  | lam : HasType Γ a (.sort s) → Admits m s → HasType (push Γ a) b (.sort r) →
      HasType (push Γ a) t b → HasType Γ (.lam t) (.pi m a b)
  | app : HasType (push Γ a) b (.sort s) → HasType Γ f (.pi m a b) → HasType Γ x a →
      HasType Γ (.app f x) (instantiate b x)
  | ann : HasType Γ a (.sort s) → HasType Γ t a → HasType Γ (.ann t a) a
  | eq : HasType Γ a (.sort s) → HasType Γ x a → HasType Γ y a →
      HasType Γ (.eq a x y) (.sort .prop)
  | refl : HasType Γ a (.sort s) → HasType Γ x a → HasType Γ y a → Converts x y →
      HasType Γ .refl (.eq a x y)
  | transport : HasType Γ a (.sort r) → ((s = .prop ∨ r = .type) ∨ a = .sort .type) → s ≠ .kind →
      HasType Γ x a → HasType Γ y a → HasType Γ p (.pi .explicit a (.sort s)) →
      HasType Γ e (.eq a x y) → HasType Γ v (.app p x) →
      HasType Γ (.transport s a x y p e v) (.app p y)
  | reduce : HasType Γ t a → Red a b → HasType Γ t b
  | conv : HasType Γ t a → HasType Γ b (.sort s) → Converts a b → HasType Γ t b

inductive WellFormed : Ctx → Nat → Prop where
  | nil : WellFormed empty 0
  | bind : WellFormed Γ n → HasType Γ a (.sort s) → WellFormed (push Γ a) (n+1)

def Bounded (Γ : Ctx) (n : Nat) := ∀ i a, Γ i = some a → i < n ∧ Scoped n a

theorem Bounded.push {Γ : Ctx} (hg : Bounded Γ n) (ha : Scoped n a) :
    Bounded (Naktam.push Γ a) (n+1) := by
  intro i b h
  cases i with
  | zero =>
    simp [Naktam.push] at h; subst b
    exact ⟨Nat.zero_lt_succ _, ha.rename _ (fun _ => Nat.succ_lt_succ)⟩
  | succ i =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    have p := hg i u hu
    exact ⟨Nat.succ_lt_succ p.1, p.2.rename _ (fun _ => Nat.succ_lt_succ)⟩

theorem HasType.scoped (ht : HasType Γ t a) (hg : Bounded Γ n) : Scoped n t ∧ Scoped n a := by
  induction ht generalizing n <;> try simp only [Scoped, true_and, and_true]
  case localVar h => exact hg _ _ h
  case pi ia ib => exact ⟨(ia hg).1, (ib (hg.push (ia hg).1)).1⟩
  case lam ia ib it =>
    have p := hg.push (ia hg).1
    exact ⟨(it p).1, (ia hg).1, (ib p).1⟩
  case app i j => exact ⟨⟨(i hg).1, (j hg).1⟩, Scoped.instantiate (i hg).2.2 (j hg).1⟩
  case ann i j => exact ⟨⟨(j hg).1, (i hg).1⟩, (i hg).1⟩
  case eq i j k | refl i j k => exact ⟨(i hg).1, (j hg).1, (k hg).1⟩
  case transport i j k l m o =>
    exact ⟨⟨(i hg).1, (j hg).1, (k hg).1, (l hg).1, (m hg).1, (o hg).1⟩, (l hg).1, (k hg).1⟩
  case reduce h i => exact ⟨(i hg).1, h.scoped (i hg).2⟩
  case conv i j => exact ⟨(i hg).1, (j hg).1⟩

theorem WellFormed.bounded (h : WellFormed Γ n) : Bounded Γ n := by
  induction h with
  | nil => intro i a ha; contradiction
  | bind _ ha ih => exact ih.push (ha.scoped ih).1

end Naktam
