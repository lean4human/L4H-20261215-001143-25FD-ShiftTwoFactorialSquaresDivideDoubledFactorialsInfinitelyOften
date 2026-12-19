import Target
import Erdos727.Final

theorem wishpool_solution : wishpool_target_prop := by
  have h := Erdos727.erdos727_k2
  unfold Erdos727.formalConjecturesStatement_k2 at h
  refine Set.Infinite.mono ?_ h
  intro n hn
  refine ⟨?_, hn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exfalso
    revert hn
    decide
  · exact hpos
