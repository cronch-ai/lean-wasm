-- A program for a weaker statement than ProgramChallenge's.
def obligation : { f : Nat → Nat // ∀ n, n ≤ f n } :=
  ⟨fun n => n, fun n => Nat.le_refl n⟩
