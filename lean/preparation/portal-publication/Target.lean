import Mathlib

/-- The distinct sums of endpoint labels over the edges. -/
noncomputable def HaslegraveQ51.edgeSums {V : Type*} [Fintype V]
    (G : SimpleGraph V) (f : V → ℤ) : Finset ℤ := by
  classical
  exact (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).image
    (fun p => f p.1 + f p.2)

/-- The distinct absolute differences of endpoint labels over the edges. -/
noncomputable def HaslegraveQ51.edgeDiffs {V : Type*} [Fintype V]
    (G : SimpleGraph V) (f : V → ℤ) : Finset ℕ := by
  classical
  exact (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).image
    (fun p => (f p.2 - f p.1).natAbs)

private theorem HaslegraveQ51.existsLabelCount {V : Type*} [Fintype V]
    (count : (V → ℤ) → ℕ) :
    ∃ k : ℕ, ∃ f : V → ℤ, Function.Injective f ∧ count f = k := by
  let e := Fintype.equivFin V
  let f : V → ℤ := fun v => (e v).val
  refine ⟨count f, f, ?_, rfl⟩
  intro u v huv
  change ((e u).val : ℤ) = ((e v).val : ℤ) at huv
  exact e.injective (Fin.ext (Int.ofNat_inj.mp huv))

/-- The minimum number of distinct edge sums over injective integer labellings. -/
noncomputable def HaslegraveQ51.sumIndex {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (HaslegraveQ51.existsLabelCount (fun f => (HaslegraveQ51.edgeSums G f).card))

/-- The minimum number of distinct absolute edge differences over injective integer labellings. -/
noncomputable def HaslegraveQ51.diffIndex {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (HaslegraveQ51.existsLabelCount (fun f => (HaslegraveQ51.edgeDiffs G f).card))

/-- Haslegrave's Question 5.1 in arXiv:2104.06959v3. -/
def wishpool_target_prop : Prop :=
  ∀ bound : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    G.IsBipartite ∧ bound < HaslegraveQ51.diffIndex G - (HaslegraveQ51.sumIndex G + 1) / 2
