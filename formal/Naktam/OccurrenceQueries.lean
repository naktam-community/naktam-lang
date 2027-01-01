namespace Naktam.OccurrenceQueries

/-- The syntactic part of a draft that matters to these queries. A branch
    combines two children. A product is a branch with a binder on the right;
    lists and case bodies are repeated branches. Certificates are inert. -/
inductive Tree where
  | inert
  | localId (id : Nat)
  | hole
  | bind (id : Nat) (body : Tree)
  | branch (left right : Tree)

def free (i : Nat) : Tree → Prop
  | .localId j => i = j
  | .bind j b => i ≠ j ∧ free i b
  | .branch a b => free i a ∨ free i b
  | _ => False

def hasMeta : Tree → Prop
  | .hole => True
  | .bind _ b => hasMeta b
  | .branch a b => hasMeta a ∨ hasMeta b
  | _ => False

/-- One arbitrary local bucket, or the distinct hole flag. -/
def marked (tag : Nat → Nat) (key : Option Nat) : Tree → Prop
  | .localId i => key = some (tag i)
  | .hole => key = none
  | .bind _ b => marked tag key b
  | .branch a b => marked tag key a ∨ marked tag key b
  | .inert => False

theorem necessary (tag : Nat → Nat) (i : Nat) (t : Tree) :
    free i t → marked tag (some (tag i)) t := by
  induction t with
  | inert | hole => exact False.elim
  | localId j => intro h; exact congrArg (fun n => some (tag n)) h
  | bind _ _ ih => exact fun h => ih h.2
  | branch _ _ l r => exact Or.imp l r

/-- A negative filter must leave the exact test in the positive branch. -/
theorem filter (tag : Nat → Nat) (i : Nat) (head args : Tree) :
    (free i head ∨ (marked tag (some (tag i)) args ∧ free i args)) ↔
      free i (.branch head args) := by
  exact or_congr Iff.rfl ⟨And.right, fun h => ⟨necessary tag i args h, h⟩⟩

theorem metaFlag (tag : Nat → Nat) (args : Tree) :
    marked tag none args ↔ hasMeta args := by
  induction args <;> simp_all [marked, hasMeta]

end Naktam.OccurrenceQueries
