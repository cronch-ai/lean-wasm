-- A program for ProgramChallenge's statement, with its proof.
def obligation : { f : Nat → Nat // ∀ n, n < f n } :=
  ⟨fun n => n + 1, fun n => Nat.lt_succ_self n⟩
