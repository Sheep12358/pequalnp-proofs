import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99147 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (220399300768636927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (17938022037812453376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [17, 12]⟩], 18⟩, ?_, ?_, ?_, 14, 18, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp
  · decide
  · intro k g hk a ha
    have hlt : k < 13 := by
      have h := (List.getElem?_eq_some_iff.mp hk).1
      simpa using h
    interval_cases k <;> simp at hk <;> subst hk <;> simp at ha <;> omega
  · decide
  · decide
  · decide +kernel
  · decide +kernel
