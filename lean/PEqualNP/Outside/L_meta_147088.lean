import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147088 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689330050029780992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [1]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
