import Target

open scoped Matrix

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private def oneEdge : SimpleGraph (Fin 3) where
  Adj i j := (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨by intro i j h; tauto⟩
  loopless := ⟨by intro i h; fin_cases i <;> simp_all⟩

private def total (M : Mat) : ℝ := ∑ i, ∑ j, M i j
private def edgeZero (M : Mat) : Prop := ∀ i j, oneEdge.Adj i j → M i j = 0
private def symmetricMat (M : Mat) : Prop := ∀ i j, M i j = M j i

private noncomputable def folded : Mat := !![2/3, 1/3, 1/3; 1/3, 1/3, 0; 1/3, 0, 1/3]

private theorem hermitian_of_symm {M : Mat} (h : symmetricMat M) : M.IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose_apply] using h j i

private theorem psd_symm {M : Mat} (h : M.PosSemidef) : symmetricMat M := by
  intro i j
  have h' := congrFun (congrFun h.1.eq j) i
  simpa [Matrix.conjTranspose_apply] using h'

private theorem quad {M : Mat} (h : symmetricMat M) (v : Fin 3 → ℝ) :
    star v ⬝ᵥ (M *ᵥ v) =
      M 0 0 * (v 0)^2 + M 1 1 * (v 1)^2 + M 2 2 * (v 2)^2 +
      2 * M 0 1 * v 0 * v 1 + 2 * M 0 2 * v 0 * v 2 + 2 * M 1 2 * v 1 * v 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, star_trivial,
    h 1 0, h 2 0, h 2 1]
  ring

private theorem trace_three (M : Mat) : M.trace = M 0 0 + M 1 1 + M 2 2 := by
  simp [Matrix.trace, Fin.sum_univ_three]

private theorem total_three {M : Mat} (h : symmetricMat M) :
    total M = M.trace + 2 * (M 0 1 + M 0 2 + M 1 2) := by
  simp only [total, Fin.sum_univ_three, trace_three, h 1 0, h 2 0, h 2 1]
  ring

private theorem edge_12 : oneEdge.Adj 1 2 := Or.inl ⟨rfl, rfl⟩

private theorem folded_pos : folded.PosSemidef := by
  have hs : symmetricMat folded := by intro i j; fin_cases i <;> fin_cases j <;> rfl
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hermitian_of_symm hs) ?_
  intro v
  rw [quad hs]
  norm_num [folded]
  nlinarith only [sq_nonneg (v 0 + v 1), sq_nonneg (v 0 + v 2)]

private theorem folded_le : (1 - folded).PosSemidef := by
  have hs : symmetricMat (1 - folded) := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [folded, Matrix.one_apply, Matrix.sub_apply]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hermitian_of_symm hs) ?_
  intro v
  rw [quad hs]
  norm_num [folded, Matrix.one_apply, Matrix.sub_apply]
  nlinarith only [sq_nonneg (v 0 - v 1 - v 2), sq_nonneg (v 1 - v 2)]

private theorem folded_zero : edgeZero folded := by
  intro i j h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

private theorem folded_trace : folded.trace = 4/3 := by
  norm_num [trace_three, folded]

private theorem folded_total : total folded = 8/3 := by
  rw [total_three (psd_symm folded_pos), folded_trace]
  norm_num [folded]

private theorem basic_upper {M : Mat} (hp : M.PosSemidef) (hz : edgeZero M) :
    total M ≤ 2 * M.trace := by
  have hs := psd_symm hp
  have hq := hp.dotProduct_mulVec_nonneg (![1, -1, -1] : Fin 3 → ℝ)
  rw [quad hs] at hq
  norm_num [hz _ _ edge_12] at hq
  rw [total_three hs, hz _ _ edge_12, trace_three]
  linarith only [hq]

private theorem product_upper {X Y : Mat} (ha : (X + (4/3 - 1 : ℝ) • Y).PosSemidef)
    (hb : (X - Y).PosSemidef) (hz : edgeZero X) (hd : ∀ i, Y i i = 0)
    (ht : (4/3 : ℝ) * X.trace = 1) :
    (4/3 : ℝ) * total X + (4/3 : ℝ) * (4/3 - 1) * total Y ≤ 7/3 := by
  let A := X + (4/3 - 1 : ℝ) • Y
  let B := X - Y
  have diag (i : Fin 3) : A i i = X i i ∧ B i i = X i i := by
    simp [A,B,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,hd]
  have off : A 1 2 = -(1/3) * B 1 2 := by
    simp only [A,B,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hz _ _ edge_12]
    ring
  have hbq := hb.dotProduct_mulVec_nonneg (![0,1,1] : Fin 3 → ℝ)
  change 0 ≤ star (![0,1,1] : Fin 3 → ℝ) ⬝ᵥ (B *ᵥ ![0,1,1]) at hbq
  rw [quad (psd_symm (show B.PosSemidef from hb))] at hbq
  norm_num at hbq
  have hs : A 1 1 + A 2 2 + 2 * A 1 2 ≤ (4/3) * (A 1 1 + A 2 2) := by
    linarith only [hbq, off, (diag 1).1, (diag 2).1, (diag 1).2, (diag 2).2]
  have haq := ha.dotProduct_mulVec_nonneg (![(4/3 : ℝ),-1,-1] : Fin 3 → ℝ)
  change 0 ≤ star (![(4/3 : ℝ),-1,-1] : Fin 3 → ℝ) ⬝ᵥ (A *ᵥ ![(4/3 : ℝ),-1,-1]) at haq
  rw [quad (psd_symm (show A.PosSemidef from ha))] at haq
  norm_num at haq
  have atr : A.trace = 3/4 := by
    rw [trace_three] at ht ⊢
    linarith only [ht, (diag 0).1, (diag 1).1, (diag 2).1]
  have aBound : total A ≤ 7/4 := by
    rw [total_three (psd_symm (show A.PosSemidef from ha)), trace_three]
    rw [trace_three] at atr
    linarith only [haq, hs, atr]
  have score : (4/3 : ℝ) * total X + (4/3 : ℝ) * (4/3 - 1) * total Y =
      (4/3 : ℝ) * total A := by
    simp only [total, A, Finset.sum_add_distrib, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_three]
    ring
  rw [score]
  linarith only [aBound]

private def baseScores : Set ℝ := {t | ∃ X : Mat,
  X.PosSemidef ∧ edgeZero X ∧ X.trace = 1 ∧ t = total X}

private def foldScores : Set ℝ := {t | ∃ X : Mat,
  X.PosSemidef ∧ (1 - X).PosSemidef ∧ edgeZero X ∧ X.trace = 4/3 ∧ t = total X}

private def productScores : Set ℝ := {t | ∃ X Y : Mat,
  symmetricMat X ∧ symmetricMat Y ∧ (X-Y).PosSemidef ∧ (X + (4/3 - 1 : ℝ) • Y).PosSemidef ∧
  edgeZero X ∧ (∀ i, Y i i = 0) ∧ (4/3 : ℝ) * X.trace = 1 ∧
  t = (4/3 : ℝ) * total X + (4/3 : ℝ) * (4/3 - 1) * total Y}

private theorem first_value : sSup baseScores = 2 := by
  have ub : ∀ x ∈ baseScores, x ≤ 2 := by
    rintro _ ⟨X,hp,hz,ht,rfl⟩
    simpa [ht] using basic_upper hp hz
  have mem : (2 : ℝ) ∈ baseScores := by
    refine ⟨(3/4 : ℝ) • folded, folded_pos.smul (by norm_num), ?_, ?_, ?_⟩
    · intro i j h
      simp [Matrix.smul_apply, folded_zero _ _ h]
    · rw [Matrix.trace_smul, folded_trace]
      norm_num
    · simp only [total, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      change (2 : ℝ) = (3/4 : ℝ) * total folded
      rw [folded_total]
      norm_num
  exact le_antisymm (csSup_le ⟨2,mem⟩ ub) (le_csSup ⟨2,ub⟩ mem)

private theorem folded_value : sSup foldScores = 8/3 := by
  have ub : ∀ x ∈ foldScores, x ≤ 8/3 := by
    rintro _ ⟨X,hp,_,hz,ht,rfl⟩
    have b := basic_upper hp hz
    rw [ht] at b
    linarith only [b]
  have mem : (8/3 : ℝ) ∈ foldScores :=
    ⟨folded,folded_pos,folded_le,folded_zero,folded_trace,folded_total.symm⟩
  exact le_antisymm (csSup_le ⟨_,mem⟩ ub) (le_csSup ⟨_,ub⟩ mem)

private theorem product_value_bound : sSup productScores ≤ 7/3 := by
  let X : Mat := Matrix.diagonal (fun _ => 1/4)
  have xp : X.PosSemidef := Matrix.PosSemidef.diagonal (by intro i; norm_num)
  have ne : productScores.Nonempty := by
    refine ⟨(4/3 : ℝ) * total X + (4/3 : ℝ) * (4/3 - 1) * total (0 : Mat),
      X,0,psd_symm xp,by intro i j; rfl,?_,?_,?_,?_,?_,rfl⟩
    · simpa using xp
    · simpa using xp
    · intro i j h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [X, Matrix.diagonal_apply]
    · intro i
      rfl
    · norm_num [X,Matrix.trace,Fin.sum_univ_three]
  refine csSup_le ne ?_
  rintro _ ⟨X,Y,_,_,hb,ha,hz,hd,ht,rfl⟩
  exact product_upper ha hb hz hd ht

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have implication := h 3 oneEdge (4/3) (by norm_num) (by norm_num)
  change sSup foldScores = (4/3 : ℝ) * sSup baseScores →
    sSup productScores = sSup foldScores at implication
  have eq : sSup foldScores = (4/3 : ℝ) * sSup baseScores := by
    rw [folded_value, first_value]
    norm_num
  have contradiction := implication eq
  have bound := product_value_bound
  rw [contradiction, folded_value] at bound
  norm_num at bound
