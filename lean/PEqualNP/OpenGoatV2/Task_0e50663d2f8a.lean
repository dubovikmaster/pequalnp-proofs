import Mathlib
import PEqualNP.Defs.UniformTemplate

theorem OG.S4050b73aa166c3744b2da56fb7001d4e : ∀ (n r m : Nat) (rules : List PEqualNP.UniformTemplate.Rule) (k : Nat) (s : List Nat), PEqualNP.UniformTemplate.iter n r m rules (k + 1) s = PEqualNP.UniformTemplate.round n r m rules (PEqualNP.UniformTemplate.iter n r m rules k s) := by
  intro n r m rules k s
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
      change
        PEqualNP.UniformTemplate.iter n r m rules (k + 1)
          (PEqualNP.UniformTemplate.round n r m rules s) =
          PEqualNP.UniformTemplate.round n r m rules
            (PEqualNP.UniformTemplate.iter n r m rules k
              (PEqualNP.UniformTemplate.round n r m rules s))
      exact ih _
