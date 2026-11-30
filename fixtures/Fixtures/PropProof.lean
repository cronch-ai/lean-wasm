-- A proof of PropChallenge's statement, as a definition.
def obligation : ∀ (a b : Nat), a + b = b + a :=
  Nat.add_comm
