import Naktam.Substitution

namespace Naktam
open Term

/-- Call-by-name observations of the pure core. In particular, substitution
    has no runtime case analysis on its proof or motive. -/
inductive Eval : Term → Term → Prop where
  | lit : Eval (.lit n) (.lit n)
  | lam : Eval (.lam b) (.lam b)
  | app : Eval f (.lam b) → Eval (instantiate b x) v → Eval (.app f x) v
  | ann : Eval t v → Eval (.ann t a) v
  | transport : Eval w v → Eval (.transport s a x y p e w) v

def erase : Term → Term
  | .var i => .var i
  | .lit n => .lit n
  | .lam b => .lam (erase b)
  | .app f x => .app (erase f) (erase x)
  | .ann t _ => erase t
  | .transport _ _ _ _ _ _ w => erase w
  | _ => .refl

theorem erase_rename (t : Term) (ρ : Ren) : erase (t.rename ρ) = (erase t).rename ρ := by
  induction t generalizing ρ <;> simp_all [erase, rename]

theorem erase_sub (t : Term) (σ : Sub) : erase (t.sub σ) = (erase t).sub (erase ∘ σ) := by
  have liftErase (δ : Sub) : erase ∘ lift δ = lift (erase ∘ δ) := by
    funext i
    cases i with
    | zero => rfl
    | succ => exact erase_rename _ _
  induction t generalizing σ <;> simp_all [erase, sub]

theorem erase_instantiate (b x : Term) :
    erase (instantiate b x) = instantiate (erase b) (erase x) := by
  rw [instantiate, erase_sub]; congr 1
  funext i; cases i <;> rfl

theorem Eval.erase (h : Eval t v) : Eval (Naktam.erase t) (Naktam.erase v) := by
  induction h with
  | lit => exact .lit
  | lam => exact .lam
  | app _ _ i j => rw [erase_instantiate] at j; exact .app i j
  | ann _ i | transport _ i => exact i

theorem Eval.deterministic (h : Eval t v) (p : Eval t w) : v = w := by
  induction h generalizing w <;> cases p <;> try rfl
  case app i j _ q r => cases i q; exact j r
  all_goals apply_assumption; assumption

private def Head : Term → Prop
  | .ann .. | .transport .. => False
  | _ => True

private theorem expose (t : Term) :
    ∃ u, Head u ∧ erase t = erase u ∧ ∀ w, Eval u w → Eval t w := by
  induction t
  case ann i _ =>
    obtain ⟨u,h,e,k⟩ := i
    exact ⟨u,h,e,fun w p => .ann (k w p)⟩
  case transport i =>
    obtain ⟨u,h,e,k⟩ := i
    exact ⟨u,h,e,fun w p => .transport (k w p)⟩
  all_goals refine ⟨_, ?_, rfl, fun _ p => p⟩; trivial

private theorem result (h : Eval t w) : (∃ b, w = .lam b) ∨ (∃ n, w = .lit n) := by
  induction h <;> first | assumption | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,rfl⟩

/-- Invert the simulation so that erasure cannot invent a result either. -/
theorem reflect_eval (h : Eval u v) (e : erase t = u) : ∃ w, Eval t w ∧ erase w = v := by
  induction h generalizing t <;> obtain ⟨head, bare, eqn, k⟩ := expose t <;>
    rw [eqn] at e <;> cases head <;> simp [Head, erase] at bare e
  case lit.lit => exact ⟨_, k _ .lit, congrArg Term.lit e⟩
  case lam.lam => exact ⟨_, k _ .lam, congrArg Term.lam e⟩
  case app.app i j f x =>
    obtain ⟨w,hw,ew⟩ := i e.1
    rcases result hw with ⟨b,rfl⟩ | ⟨_,rfl⟩
    · obtain ⟨_,p,q⟩ := j (t := instantiate b x) (by rw [erase_instantiate, Term.lam.inj ew, e.2])
      exact ⟨_,k _ (.app hw p),q⟩
    · contradiction

theorem erase_observation : Eval (erase t) (.lit n) ↔ Eval t (.lit n) := by
  constructor
  · intro h
    obtain ⟨w,hw,e⟩ := reflect_eval h rfl
    rcases result hw with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · contradiction
    · cases Term.lit.inj e; exact hw
  · exact fun p => p.erase

/-- Executable export removes only substitution. Annotations, types and
    ordinary applications survive, unlike in the full erasure above. -/
def stripTransport : Term → Term
  | .transport _ _ _ _ _ _ v => stripTransport v
  | .lam b => .lam (stripTransport b)
  | .pi m a b => .pi m (stripTransport a) (stripTransport b)
  | .app f x => .app (stripTransport f) (stripTransport x)
  | .ann x a => .ann (stripTransport x) (stripTransport a)
  | .eq a x y => .eq (stripTransport a) (stripTransport x) (stripTransport y)
  | t => t

theorem erase_stripTransport (t : Term) : erase (stripTransport t) = erase t := by
  induction t <;> simp_all [stripTransport, erase]

theorem stripTransport_observation : Eval (stripTransport t) (.lit n) ↔ Eval t (.lit n) := by
  rw [← erase_observation, erase_stripTransport, erase_observation]

namespace Payload

/-- A layout with k erased arguments, followed by the payload binder. -/
def projection : Nat → Term
  | 0 => .lam (.var 0)
  | k+1 => .lam (projection k)

private theorem stable (k : Nat) (σ : Sub) : (projection k).sub σ = projection k := by
  induction k generalizing σ with
  | zero => rfl
  | succ k ih => simp only [projection, sub, ih]

private theorem ready (k : Nat) : Eval (projection k) (projection k) := by
  cases k <;> exact .lam

private theorem consume (args : List Term) (remaining : Nat)
    (h : Eval (erase f) (projection (remaining + args.length))) :
    Eval (erase (args.foldl app f)) (projection remaining) := by
  induction args generalizing f with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.length_cons, Nat.add_succ, projection] at h
    apply ih
    rw [erase]
    apply Eval.app h
    unfold instantiate
    rw [stable]
    exact ready _

/-- Each partial application consumes one prefix slot, without any
    evaluation premise for the supplied arguments. -/
theorem partial_apply (args : List Term) (remaining : Nat)
    (h : erase f = projection (remaining + args.length)) :
    Eval (erase (args.foldl app f)) (projection remaining) :=
  consume args remaining (by rw [h]; exact ready _)

theorem observation (args : List Term) (h : erase f = projection args.length) :
    Eval (.app (args.foldl app f) t) (.lit n) ↔ Eval t (.lit n) := by
  have p := partial_apply (f := f) args 0 (by simpa using h)
  change Eval _ (.lam (.var 0)) at p
  rw [← erase_observation, erase, ← erase_observation (t := t)]
  constructor
  · intro e
    cases e with
    | app g q => cases p.deterministic g; exact q
  · intro e; exact .app p e

end Payload

namespace Host

/-- Keep only explicit operands of an assumed host telescope. This is not
    an erasure rule for arbitrary implicit lambdas. -/
def arguments (args : List (Mode × α)) : List α :=
  args.filterMap fun (m, x) => if m == .explicit then some x else none

/-- Retaining a partial call and supplying the rest later selects exactly
    the same operands, in order, as a saturated call. -/
theorem partial_apply (xs ys : List (Mode × α)) :
    arguments (xs ++ ys) = arguments xs ++ arguments ys := by
  simp [arguments]

theorem operand_count (xs : List (Mode × α)) :
    (arguments xs).length = xs.countP (fun p => p.1 == .explicit) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨m, v⟩ := x
    cases m <;> simp [arguments] at ih ⊢ <;> exact ih

end Host

namespace Handler

/-- Count occurrences even in types and witnesses. Only the range of a
    product shifts the index of the argument under consideration. -/
def absent (i : Nat) : Term → Bool
  | .var j => j != i
  | .lam b => absent (i+1) b
  | .pi _ a b => absent i a && absent (i+1) b
  | .app f x | .ann f x => absent i f && absent i x
  | .eq a x y => absent i a && absent i x && absent i y
  | .transport _ a x y p e v => absent i a && absent i x && absent i y &&
      absent i p && absent i e && absent i v
  | _ => true

def discards : Nat → Term → Bool
  | 0, .lam b => absent 0 b
  | n+1, .lam b => discards n b
  | _, _ => false

private theorem independent (t : Term) (h : absent i t) (σ δ : Sub)
    (same : ∀ j, j ≠ i → σ j = δ j) : t.sub σ = t.sub δ := by
  have under {i : Nat} {σ δ : Sub} (p : ∀ j, j ≠ i → σ j = δ j) :
      ∀ j, j ≠ i+1 → lift σ j = lift δ j := by
    intro j ne
    cases j with
    | zero => rfl
    | succ j => simp only [lift, p j (fun e => ne (congrArg Nat.succ e))]
  induction t generalizing i σ δ <;> simp only [absent, Bool.and_eq_true, sub] at h ⊢
  case var => exact same _ (by simpa using h)
  case lam ih => rw [ih h _ _ (under same)]
  case pi ia ib => rw [ia h.1 _ _ same, ib h.2 _ _ (under same)]
  case app a b | ann a b => rw [a h.1 _ _ same, b h.2 _ _ same]
  case eq a b c => rw [a h.1.1 _ _ same, b h.1.2 _ _ same, c h.2 _ _ same]
  case transport a b c d e f =>
    obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := h
    rw [a ha _ _ same, b hb _ _ same, c hc _ _ same, d hd _ _ same, e he _ _ same, f hf _ _ same]

/-- The skipped hypothesis can follow constructor fields. The closure may
    capture any environment, including earlier recursive results. -/
theorem partial_apply (args : List Term) (σ : Sub) (h : discards args.length f)
    (ev : Eval g (f.sub σ)) : ∃ b, Eval (args.foldl app g) (.lam b) ∧
      ∀ x y, instantiate b x = instantiate b y := by
  induction args generalizing f g σ with
  | nil =>
    cases f <;> simp [discards] at h
    case lam b =>
      refine ⟨_, ev, ?_⟩
      intro x y
      simp only [instantiate, sub_sub]
      apply independent b h
      intro j ne
      cases j with
      | zero => contradiction
      | succ j => exact (instantiate_shift (σ j) x).trans (instantiate_shift (σ j) y).symm
  | cons x xs ih =>
    cases f <;> simp [discards] at h
    case lam b =>
      apply ih (sub (single x) ∘ lift σ) h
      rw [← sub_sub]
      apply Eval.app ev
      cases xs <;> cases b <;> simp [discards] at h <;> exact .lam

theorem observation (args : List Term) (σ : Sub) (h : discards args.length f)
    (ev : Eval g (f.sub σ)) :
    Eval (.app (args.foldl app g) x) v ↔ Eval (.app (args.foldl app g) y) v := by
  obtain ⟨b, p, same⟩ := partial_apply args σ h ev
  constructor <;> intro e <;> cases e with
  | app q r => cases p.deterministic q; exact .app p (by rw [same]; exact r)

end Handler

end Naktam
