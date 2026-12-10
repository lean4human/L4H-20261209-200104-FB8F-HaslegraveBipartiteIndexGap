-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap

theorem wishpool_solution : wishpool_target_prop := by
  intro bound
  obtain ⟨V, inst, G, _, hbip, hgap⟩ :=
    D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap.exists_bipartite_tree_gap_gt bound
  exact ⟨V, inst, G, hbip, hgap⟩
