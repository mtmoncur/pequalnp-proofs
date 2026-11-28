import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_54978 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114484 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [5, 8]⟩,
    ⟨.not, [9]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [0, 2]⟩,
    ⟨.or, [12, 13]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [11, 15]⟩], 16⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
