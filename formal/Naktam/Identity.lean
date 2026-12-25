namespace Naktam.Identity

/-- Model the manifest, not the representation of a Nix path. -/
inductive Artifact (Direct Producer Label : Type) where
  | direct (source : Direct)
  | selected (producer : Producer) (label : Label)

inductive Kind where
  | artifact
  | producer

variable {D P L : Type}

def Fiber (D P L : Type) : Kind → Type
  | .artifact => Artifact D P L
  | .producer => P

abbrev Legacy (D P L : Type) := Sum (Artifact D P L) P
abbrev Handle (D P L : Type) := Sigma (Fiber D P L)

def encode : Legacy D P L → Handle D P L
  | .inl a => ⟨.artifact, a⟩
  | .inr p => ⟨.producer, p⟩

def decode : Handle D P L → Legacy D P L
  | ⟨.artifact, a⟩ => .inl a
  | ⟨.producer, p⟩ => .inr p

theorem decode_encode (x : Legacy D P L) : decode (encode x) = x := by
  cases x <;> rfl

theorem encode_decode (x : Handle D P L) : encode (decode x) = x := by
  obtain ⟨k, v⟩ := x
  cases k <;> rfl

def output (p : Fiber D P L .producer) (l : L) : Fiber D P L .artifact :=
  Artifact.selected p l

theorem selection (p q : P) (l m : L) :
    output (D := D) (P := P) p l = output (D := D) (P := P) q m ↔ p = q ∧ l = m := by
  constructor
  · intro h; exact Artifact.selected.inj h
  · rintro ⟨rfl, rfl⟩; rfl

theorem distinct (p : P) (a : Artifact D P L) :
    (encode (.inl a) : Handle D P L) ≠ encode (.inr p) := by
  intro h
  have impossible : (Sum.inl a : Legacy D P L) = .inr p := congrArg decode h
  cases impossible

end Naktam.Identity
