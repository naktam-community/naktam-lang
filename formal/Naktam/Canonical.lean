import Naktam.Syntax

namespace Naktam.Canonical

/-- Logical opcodes of `naktam_core::term::Op`, after resolving the closed
    signature. The sort argument of #subst is the fourth stack operand. -/
inductive Op where
  | var (i : Nat) | sort (s : Level) | nat | lit (n : Nat) | refl
  | lam | pi (m : Mode) | app | ann | eq | transport
  deriving DecidableEq

def encode : Term → List Op
  | .var i => [.var i]
  | .sort s => [.sort s]
  | .nat => [.nat]
  | .lit n => [.lit n]
  | .refl => [.refl]
  | .lam b => encode b ++ [.lam]
  | .pi m a b => encode a ++ encode b ++ [.pi m]
  | .app f x => encode f ++ encode x ++ [.app]
  | .ann x a => encode x ++ encode a ++ [.ann]
  | .eq a x y => encode a ++ encode x ++ encode y ++ [.eq]
  | .transport r a x y p e v => encode a ++ encode x ++ encode y ++ [.sort r] ++
      encode p ++ encode e ++ encode v ++ [.transport]

def step (stack : List Term) (op : Op) : Option (List Term) :=
  match op, stack with
  | .var i, s => some (.var i :: s)
  | .sort r, s => some (.sort r :: s)
  | .nat, s => some (.nat :: s)
  | .lit n, s => some (.lit n :: s)
  | .refl, s => some (.refl :: s)
  | .lam, b :: s => some (.lam b :: s)
  | .pi m, b :: a :: s => some (.pi m a b :: s)
  | .app, x :: f :: s => some (.app f x :: s)
  | .ann, a :: x :: s => some (.ann x a :: s)
  | .eq, y :: x :: a :: s => some (.eq a x y :: s)
  | .transport, v :: e :: p :: .sort r :: y :: x :: a :: s =>
    some (.transport r a x y p e v :: s)
  | _, _ => none

def decode (ops : List Op) : Option Term := do
  let [t] ← ops.foldlM step [] | none
  return t

theorem stack (t : Term) (s : List Term) : (encode t).foldlM step s = some (t :: s) := by
  induction t generalizing s <;>
    simp_all only [encode, List.foldlM_append, List.foldlM_cons, List.foldlM_nil,
      step, Option.bind_eq_bind, Option.pure_def, Option.bind]

@[simp] theorem roundtrip (t : Term) : decode (encode t) = some t := by
  simp [decode, stack]

theorem faithful (h : encode a = encode b) : a = b := by
  simpa using congrArg decode h

end Naktam.Canonical

namespace Naktam.Canonical

/-- Logical reading of the argument sequence of a flat application. The
    order and multiplicity of elements matter; physical sharing does not. -/
def spine (f : Term) (args : List Term) := args.foldl Term.app f

theorem spine_append (f : Term) (xs ys : List Term) :
    spine f (xs ++ ys) = spine (spine f xs) ys := by
  simp [spine, List.foldl_append]

theorem spine_sub (σ : Term.Sub) (f : Term) (xs : List Term) :
    (spine f xs).sub σ = spine (f.sub σ) (xs.map (Term.sub σ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

theorem spine_decode (f : Term) (xs ys : List Term) :
    decode (encode (spine f (xs ++ ys))) = some (spine (spine f xs) ys) := by
  rw [roundtrip, spine_append]

end Naktam.Canonical

namespace Naktam.Canonical

/-- Syntactic support test: the substitution acts as the identity at each
    variable occurrence. Products lift it only in their range. -/
def fixed (σ : Term.Sub) : Term → Prop
  | .var i => σ i = .var i
  | .pi _ a b => fixed σ a ∧ fixed (Term.lift σ) b
  | .lam b => fixed (Term.lift σ) b
  | .app f x | .ann f x => fixed σ f ∧ fixed σ x
  | .eq a x y => fixed σ a ∧ fixed σ x ∧ fixed σ y
  | .transport _ a x y p e v => fixed σ a ∧ fixed σ x ∧ fixed σ y ∧
      fixed σ p ∧ fixed σ e ∧ fixed σ v
  | _ => True

theorem sub_fixed (t : Term) (σ : Term.Sub) (h : fixed σ t) : t.sub σ = t := by
  induction t generalizing σ <;> simp_all only [fixed, Term.sub]

theorem spine_fixed (f : Term) (xs : List Term) (σ : Term.Sub)
    (ok : ∀ x ∈ xs, fixed σ x) : (spine f xs).sub σ = spine (f.sub σ) xs := by
  rw [spine_sub, List.map_congr_left (g := id) (fun x hx => sub_fixed x σ (ok x hx)), List.map_id]

end Naktam.Canonical
