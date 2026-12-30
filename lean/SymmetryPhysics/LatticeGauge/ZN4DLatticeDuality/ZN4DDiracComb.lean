/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality.ZN4DVillainModel
import SymmetryPhysics.LatticeGauge.U1Deconfinement.VillainSemigroup

/-!
# `N`-Fold Haar Scaling & `ℤ_N` Dirac-Comb Approximate Identities on Compact `U(1)` Tori

Analytic bridge lifting `U(1)` torus integrals and Ginibre inequalities to discrete `(ZMod N)^ι`
gauge ensembles for every `N ≥ 1`:

1. **`N`-Fold Haar Scaling (`integral_u1Haar_nsmul`, `integral_u1Torus_nsmul`):**
   `∫ θ, G (N • θ) ∂(μU1Torus ι) = ∫ φ, G φ ∂(μU1Torus ι)` for every continuous `G` and `N ≥ 1`.
2. **Discrete Averaging Descent (`znAvg_descends`, `integral_mul_comp_nsmul`):**
   Averaging over `(ZMod N)^ι` translates descends along `θ ↦ N • θ` to a continuous function
   `barF` on `U1Torus ι` satisfying `∫ F(θ) K(N • θ) = ∫ barF(φ) K(φ)`.
3. **Polynomial (`IsPosCos`) & Exponential (`IsGinibreWeight`) `ℤ_N` Dirac Combs:**
   - `tendsto_approxComb_u1Torus` for `∏_i (1 + cos(N θ_i))^M`,
   - `tendsto_expCosId_u1Torus` and `tendsto_expCosComb_u1Torus` for `∏_i exp(M cos(N θ_i))`.
-/

namespace SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality

open scoped Real ENNReal BigOperators
open MeasureTheory Filter
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1Deconfinement

noncomputable section

/-! ### 1. `N`-Fold Haar Scaling & Discrete Averaging Descent on `U1Torus ι` -/

section NFoldHaar

lemma nsmul_znToU1_eq_zero (N : ℕ) [NeZero N] (a : ZMod N) : N • znToU1 N a = 0 := by
  rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

lemma nsmul_eq_nsmul_iff_exists_znToU1 (N : ℕ) [NeZero N] (u v : U1) :
    N • u = N • v ↔ ∃ a : ZMod N, v = u + znToU1 N a := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  constructor
  · intro hEq
    induction u using QuotientAddGroup.induction_on with | H φ =>
    induction v using QuotientAddGroup.induction_on with | H ψ =>
    have hDiff : N • (((ψ - φ : ℝ) : U1)) = 0 := by
      have h1 : N • ((ψ : U1) - (φ : U1)) = 0 := by rw [smul_sub, hEq, sub_self]
      simpa only [← QuotientAddGroup.mk_sub] using h1
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq_zero_iff] at hDiff
    rcases hDiff with ⟨k, hk⟩
    dsimp only at hk; rw [zsmul_eq_mul] at hk
    refine ⟨(k : ZMod N), ?_⟩
    have hmk : znToU1 N (k : ZMod N) = (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : U1)) :=
      znToU1_intCast N k
    rw [hmk, ← QuotientAddGroup.mk_add]
    congr 1; apply eq_of_sub_eq_zero
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    have : (N : ℝ) * (ψ - (φ + 2 * Real.pi * (k : ℝ) / (N : ℝ))) = 0 := by
      have : (N : ℝ) * (ψ - φ) = (k : ℝ) * (2 * Real.pi) := hk.symm
      field_simp [hNne]; linarith
    exact (mul_eq_zero.mp this).resolve_left hNne
  · rintro ⟨a, rfl⟩
    rw [smul_add, nsmul_znToU1_eq_zero, add_zero]

lemma nsmul_surjective_u1 (N : ℕ) [NeZero N] : Function.Surjective (fun u : U1 => N • u) := by
  intro v
  induction v using QuotientAddGroup.induction_on with | H φ =>
  refine ⟨((φ / (N : ℝ) : ℝ) : U1), ?_⟩
  dsimp only
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  congr 1; field_simp [hNne]

/-- Exact 1D Haar invariance under `u ↦ N • u` on `U1` (`N ≥ 1`). -/
lemma integral_u1Haar_nsmul (N : ℕ) [NeZero N] (g : U1 → ℝ) (hg : Continuous g) :
    ∫ u : U1, g (N • u) ∂u1HaarMeasure = ∫ u : U1, g u ∂u1HaarMeasure := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [integral_u1Haar_eq_interval, integral_u1Haar_eq_interval, smul_eq_mul, smul_eq_mul]
  congr 1
  have hEq : (fun φ : ℝ => g (N • (φ : U1))) = fun φ => g ((((N : ℝ) * φ : ℝ) : U1)) :=
    funext fun φ => by rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  rw [hEq]
  have hComp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi)
    (c := (N : ℝ)) (f := fun s : ℝ => g (s : U1)) hNne
  simp only [mul_zero, smul_eq_mul] at hComp
  rw [hComp]
  have hContR : Continuous (fun s : ℝ => g (s : U1)) := hg.comp continuous_quotient_mk'
  have hIter : ∀ k : ℕ, ∫ x in (0 : ℝ)..((k : ℝ) * (2 * Real.pi)), g (x : U1) =
      (k : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi), g (x : U1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have hSplit := (intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := (k : ℝ) * (2 * Real.pi)) (c := ((k + 1 : ℕ) : ℝ) * (2 * Real.pi))
        (hContR.intervalIntegrable (μ := volume) _ _) (hContR.intervalIntegrable (μ := volume) _ _)).symm
      rw [hSplit, ih]
      have hShift : ∫ x in ((k : ℝ) * (2 * Real.pi))..(((k + 1 : ℕ) : ℝ) * (2 * Real.pi)), g (x : U1) =
          ∫ x in (0 : ℝ)..(2 * Real.pi), g (x : U1) := by
        have h := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 2 * Real.pi)
          (d := (k : ℝ) * (2 * Real.pi)) (f := fun s : ℝ => g (s : U1))
        rw [zero_add, show 2 * Real.pi + (k : ℝ) * (2 * Real.pi) = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by
          push_cast; ring] at h
        rw [← h]
        refine intervalIntegral.integral_congr fun x _ => congrArg g ?_
        have hPer : (((x + (k : ℝ) * (2 * Real.pi) : ℝ) : U1)) = (x : U1) := by
          rw [QuotientAddGroup.eq_iff_sub_mem]
          refine ⟨(k : ℤ), ?_⟩
          change (k : ℤ) • (2 * Real.pi) = x + (k : ℝ) * (2 * Real.pi) - x
          rw [zsmul_eq_mul]; push_cast; ring
        exact hPer
      rw [hShift]; push_cast; ring
  rw [hIter N]; field_simp [hNne]

/-- Multi-dimensional Haar invariance under `θ ↦ N • θ` on `U1Torus ι` (`N ≥ 1`). -/
theorem integral_u1Torus_nsmul {ι : Type u} [Fintype ι] (N : ℕ) [NeZero N]
    (G : U1Torus ι → ℝ) (hG : Continuous G) :
    ∫ θ : U1Torus ι, G (N • θ) ∂(μU1Torus ι) = ∫ φ : U1Torus ι, G φ ∂(μU1Torus ι) := by
  classical
  have hCard : ∀ n : ℕ, ∀ (α : Type u) [Fintype α], Fintype.card α = n →
      ∀ (H : U1Torus α → ℝ), Continuous H →
        ∫ θ : U1Torus α, H (N • θ) ∂(μU1Torus α) = ∫ φ : U1Torus α, H φ ∂(μU1Torus α) := by
    intro n; induction n with
    | zero =>
      intro α _ h0 H _
      have hE : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
      have hEq0 : ∀ θ : U1Torus α, N • θ = θ := fun θ => funext fun i => (hE.false i).elim
      simp_rw [hEq0]
    | succ n ih =>
      intro α _ hCardα H hH
      obtain ⟨i₀⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
      let p : α → Prop := fun i => i = i₀
      let α1 := { i : α // p i }
      let α2 := { i : α // ¬ p i }
      let : Unique α1 := ⟨⟨⟨i₀, rfl⟩⟩, fun ⟨i, hi⟩ => Subtype.ext hi⟩
      have hCard2 : Fintype.card α2 = n := by
        have h := Fintype.card_subtype_compl p
        have h1 : Fintype.card α1 = 1 := Fintype.card_unique
        change Fintype.card α2 = Fintype.card α - Fintype.card α1 at h; omega
      let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α => U1) p
      have hmpSymm := (measurePreserving_piEquivPiSubtypeProd (fun _ : α => u1HaarMeasure) p).symm
      let eqv1 : U1Torus α1 ≃ᵐ U1 := MeasurableEquiv.piUnique (fun _ : α1 => U1)
      have hmp1Symm := (measurePreserving_piUnique (fun _ : α1 => u1HaarMeasure)).symm
      let mk : U1 × U1Torus α2 → U1Torus α := fun z => eqv.symm (eqv1.symm z.1, z.2)
      have hContMk : Continuous mk := by
        refine continuous_pi fun i => ?_
        by_cases hi : p i
        · simp only [mk, eqv, eqv1, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos hi,
            MeasurableEquiv.piUnique_symm_apply]; exact continuous_fst
        · simp only [mk, eqv, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg hi]
          exact (continuous_apply (⟨i, hi⟩ : α2)).comp continuous_snd
      have hMkN : ∀ (a : U1) (u : U1Torus α2), N • mk (a, u) = mk (N • a, N • u) := fun a u => funext fun i => by
        by_cases hi : p i <;> simp [mk, eqv, eqv1, hi]
      have hStep : ∀ (K : U1Torus α → ℝ), Continuous K →
          ∫ x : U1Torus α, K x ∂(μU1Torus α) =
            ∫ a : U1, (∫ u : U1Torus α2, K (mk (a, u)) ∂(μU1Torus α2)) ∂u1HaarMeasure := fun K hK => by
        change ∫ x : U1Torus α, K x ∂(Measure.pi fun _ : α => u1HaarMeasure) = _
        rw [← hmpSymm.integral_comp' (g := K),
          integral_prod (f := fun z => K (eqv.symm z))
            (hmpSymm.integrable_comp_of_integrable (hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))]
        have hEq1 := (hmp1Symm.integral_comp' (g := fun f => ∫ u : U1Torus α2, K (eqv.symm (f, u)) ∂(μU1Torus α2))).symm
        dsimp only [μU1Torus, mk] at hEq1 ⊢
        convert hEq1 using 2; congr 1; exact Subsingleton.elim _ _
      rw [hStep (fun θ => H (N • θ)) (hH.comp (continuous_id.nsmul N)), hStep H hH]
      simp_rw [hMkN]
      have hIn : ∀ a : U1,
          ∫ u : U1Torus α2, H (mk (N • a, N • u)) ∂(μU1Torus α2) =
            ∫ u : U1Torus α2, H (mk (N • a, u)) ∂(μU1Torus α2) := fun a =>
        ih α2 hCard2 (fun u => H (mk (N • a, u))) (hH.comp (hContMk.comp (continuous_const.prodMk continuous_id)))
      simp_rw [hIn]
      exact integral_u1Haar_nsmul N (fun a => ∫ u : U1Torus α2, H (mk (a, u)) ∂(μU1Torus α2))
        (continuous_integral_compact (μU1Torus α2) (fun a u => H (mk (a, u))) (hH.comp hContMk))
  exact hCard (Fintype.card ι) ι rfl G hG

/-- Right-translation invariance of the product Haar measure `μU1Torus ι`. -/
lemma integral_u1Torus_add_right {ι : Type*} [Fintype ι] (f : U1Torus ι → ℝ) (c : U1Torus ι) :
    ∫ θ : U1Torus ι, f (θ + c) ∂(μU1Torus ι) = ∫ θ : U1Torus ι, f θ ∂(μU1Torus ι) := by
  let e : U1Torus ι ≃ᵐ U1Torus ι := MeasurableEquiv.piCongrRight fun i => MeasurableEquiv.addRight (c i)
  have hmp : MeasurePreserving e (μU1Torus ι) (μU1Torus ι) := by
    unfold μU1Torus
    exact MeasureTheory.measurePreserving_pi (fun _ : ι => u1HaarMeasure) (fun _ : ι => u1HaarMeasure)
      fun i => MeasureTheory.measurePreserving_add_right u1HaarMeasure (c i)
  have h := hmp.integral_comp' (g := f)
  have hEq : ∀ θ : U1Torus ι, e θ = θ + c := fun θ => funext fun i => rfl
  simpa only [hEq] using h

/-- Discrete `(ZMod N)^ι`-averaged version of `F : U1Torus ι → ℝ`. -/
def znAvg {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) [NeZero N] (F : U1Torus ι → ℝ)
    (θ : U1Torus ι) : ℝ :=
  ((N : ℝ)⁻¹) ^ Fintype.card ι * ∑ a : ι → ZMod N, F (θ + fun i => znToU1 N (a i))

lemma continuous_znAvg {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) [NeZero N]
    {F : U1Torus ι → ℝ} (hF : Continuous F) : Continuous (znAvg N F) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => hF.comp (continuous_id.add continuous_const))

/-- Descent of `znAvg N F` along `θ ↦ N • θ` to a continuous function `barF` on `U1Torus ι`. -/
lemma znAvg_descends {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) [NeZero N]
    {F : U1Torus ι → ℝ} (hF : Continuous F) :
    ∃ barF : U1Torus ι → ℝ, Continuous barF ∧
      (∀ θ : U1Torus ι, barF (N • θ) = znAvg N F θ) ∧
      barF 0 = ((N : ℝ)⁻¹) ^ Fintype.card ι * ∑ a : ι → ZMod N, F (fun i => znToU1 N (a i)) := by
  have hSurj : Function.Surjective (fun θ : U1Torus ι => N • θ) := fun φ => by
    choose g hg using fun i => nsmul_surjective_u1 N (φ i)
    exact ⟨g, funext hg⟩
  have hInv : ∀ (θ : U1Torus ι) (b : ι → ZMod N),
      znAvg N F (θ + fun i => znToU1 N (b i)) = znAvg N F θ := fun θ b => by
    unfold znAvg; congr 1
    refine Fintype.sum_equiv (Equiv.addLeft b) _ _ fun a => congrArg F (funext fun i => ?_)
    change θ i + znToU1 N (b i) + znToU1 N (a i) = θ i + znToU1 N (b i + a i)
    rw [map_add]; abel
  let barF : U1Torus ι → ℝ := fun φ => znAvg N F (Classical.choose (hSurj φ))
  have hPull : ∀ θ : U1Torus ι, barF (N • θ) = znAvg N F θ := fun θ => by
    dsimp only [barF]
    set θ' := Classical.choose (hSurj (N • θ))
    have hN : N • θ' = N • θ := Classical.choose_spec (hSurj (N • θ))
    choose b hb using fun i => (nsmul_eq_nsmul_iff_exists_znToU1 N (θ i) (θ' i)).mp (congrFun hN i).symm
    have hEq : θ' = θ + fun i => znToU1 N (b i) := funext hb
    rw [hEq, hInv]
  have hContBar : Continuous barF := by
    rw [continuous_iff_isClosed]; intro s hs
    have hPre : barF ⁻¹' s = (fun θ : U1Torus ι => N • θ) '' (znAvg N F ⁻¹' s) := by
      ext φ; constructor
      · intro hφ; obtain ⟨θ, rfl⟩ := hSurj φ
        refine ⟨θ, ?_, rfl⟩
        change znAvg N F θ ∈ s; rwa [← hPull θ]
      · rintro ⟨θ, hθ, rfl⟩; change barF (N • θ) ∈ s; rwa [hPull θ]
    rw [hPre]
    exact ((hs.preimage (continuous_znAvg N hF)).isCompact.image (continuous_id.nsmul N)).isClosed
  refine ⟨barF, hContBar, hPull, ?_⟩
  have h0 := hPull 0; rw [smul_zero] at h0; rw [h0]; unfold znAvg; simp

/-- **Exact `N`-Fold Integral Descent Identity:** for any continuous `F, K : U1Torus ι → ℝ`,
`∫ θ, F θ * K (N • θ) = ∫ φ, barF φ * K φ`. -/
lemma integral_mul_comp_nsmul {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) [NeZero N]
    {F K : U1Torus ι → ℝ} (hF : Continuous F) (hK : Continuous K)
    {barF : U1Torus ι → ℝ} (hBar : Continuous barF) (hPull : ∀ θ, barF (N • θ) = znAvg N F θ) :
    ∫ θ : U1Torus ι, F θ * K (N • θ) ∂(μU1Torus ι) =
      ∫ φ : U1Torus ι, barF φ * K φ ∂(μU1Torus ι) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hShift : ∀ a : ι → ZMod N,
      ∫ θ : U1Torus ι, F (θ + fun i => znToU1 N (a i)) * K (N • θ) ∂(μU1Torus ι) =
        ∫ θ : U1Torus ι, F θ * K (N • θ) ∂(μU1Torus ι) := fun a => by
    have hKinv : ∀ θ : U1Torus ι, K (N • (θ + fun i => znToU1 N (a i))) = K (N • θ) := fun θ =>
      congrArg K (funext fun i => by simp only [Pi.smul_apply, Pi.add_apply, smul_add, nsmul_znToU1_eq_zero, add_zero])
    have hEq : (fun θ : U1Torus ι => F (θ + fun i => znToU1 N (a i)) * K (N • θ)) =
        fun θ => F (θ + fun i => znToU1 N (a i)) * K (N • (θ + fun i => znToU1 N (a i))) :=
      funext fun θ => by rw [hKinv θ]
    rw [hEq]
    exact integral_u1Torus_add_right (fun θ : U1Torus ι => F θ * K (N • θ)) (fun i => znToU1 N (a i))
  have hAvgInt : ∫ θ : U1Torus ι, znAvg N F θ * K (N • θ) ∂(μU1Torus ι) =
      ∫ θ : U1Torus ι, F θ * K (N • θ) ∂(μU1Torus ι) := by
    have hPt : ∀ θ : U1Torus ι, znAvg N F θ * K (N • θ) =
        ((N : ℝ)⁻¹) ^ Fintype.card ι * ∑ a : ι → ZMod N, (F (θ + fun i => znToU1 N (a i)) * K (N • θ)) :=
      fun θ => by unfold znAvg; rw [mul_assoc, Finset.sum_mul]
    simp_rw [hPt]
    rw [integral_const_mul, integral_finsetSum
      (f := fun (a : ι → ZMod N) (θ : U1Torus ι) => F (θ + fun i => znToU1 N (a i)) * K (N • θ)) _ fun a _ =>
      ((hF.comp (continuous_id.add continuous_const)).mul (hK.comp (continuous_id.nsmul N))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    simp_rw [hShift, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul,
      Nat.cast_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hNpos.ne', one_pow, one_mul]
  rw [← hAvgInt]
  have hEqBar : (fun θ : U1Torus ι => znAvg N F θ * K (N • θ)) = fun θ => barF (N • θ) * K (N • θ) :=
    funext fun θ => by rw [hPull θ]
  rw [hEqBar]
  exact integral_u1Torus_nsmul N (fun φ => barF φ * K φ) (hBar.mul hK)

end NFoldHaar

/-! ### 2. Polynomial (`IsPosCos`) & Exponential (`IsGinibreWeight`) `ℤ_N` Dirac Combs -/

section DiracCombs

/-- **Polynomial `ℤ_N` Dirac Comb (`IsPosCos`):**
`(∫ F(θ) ∏_i (1 + cos(N θ_i))^M) / (∫ ∏_i (1 + cos(N θ_i))^M) → N^{-|ι|} ∑_{a : ι → ZMod N} F(znToU1 a)`. -/
theorem tendsto_approxComb_u1Torus {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) [NeZero N]
    (F : U1Torus ι → ℝ) (hF : Continuous F) :
    Tendsto (fun M : ℕ =>
      (∫ θ : U1Torus ι, F θ * (∏ i : ι, approxKernel1 M (N • θ i)) ∂(μU1Torus ι)) /
      (∫ θ : U1Torus ι, (∏ i : ι, approxKernel1 M (N • θ i)) ∂(μU1Torus ι)))
      atTop (nhds (((N : ℝ)⁻¹) ^ Fintype.card ι * ∑ a : ι → ZMod N, F (fun i => znToU1 N (a i)))) := by
  obtain ⟨barF, hBar, hPull, hBar0⟩ := znAvg_descends N hF
  rw [← hBar0]
  refine (tendsto_approxId_u1Torus barF hBar).congr fun M => ?_
  let K : U1Torus ι → ℝ := fun φ => ∏ i : ι, approxKernel1 M (φ i)
  have hContK : Continuous K := continuous_finsetProd _ fun i _ => (continuous_approxKernel1 M).comp (continuous_apply i)
  have hNum := integral_mul_comp_nsmul N hF hContK hBar hPull
  have hDen := integral_u1Torus_nsmul N K hContK
  dsimp only [K] at hNum hDen; simp only [Pi.smul_apply] at hNum hDen
  rw [hNum, hDen]

/-- Exponential ferromagnetic cosine kernel `exp(M cos u)` on `U1` (strictly positive & `IsGinibreWeight`). -/
def expCosKernel1 (M : ℕ) (u : U1) : ℝ := Real.exp ((M : ℝ) * u1Cos u)

lemma expCosKernel1_pos (M : ℕ) (u : U1) : 0 < expCosKernel1 M u := Real.exp_pos _

@[fun_prop] lemma continuous_expCosKernel1 (M : ℕ) : Continuous (expCosKernel1 M) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_u1Cos)

lemma integral_expCosKernel1_pos (M : ℕ) : 0 < ∫ u : U1, expCosKernel1 M u ∂u1HaarMeasure := by
  have hLo : Real.exp (-(M : ℝ)) ≤ ∫ u : U1, expCosKernel1 M u ∂u1HaarMeasure := by
    rw [show Real.exp (-(M : ℝ)) = ∫ _u : U1, Real.exp (-(M : ℝ)) ∂u1HaarMeasure by simp]
    exact integral_mono (integrable_const _)
      ((continuous_expCosKernel1 M).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun u => Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (abs_u1Cos_le_one u)).1])
  exact lt_of_lt_of_le (Real.exp_pos _) hLo

private lemma expCosKernel1_ratio_tendsto_zero {η : ℝ} (hη0 : 0 < η) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ (M : ℕ) (u : U1), u1Cos u ≤ 1 - 2 * η →
        expCosKernel1 M u / (∫ v : U1, expCosKernel1 M v ∂u1HaarMeasure) ≤ C * r ^ M := by
  let U : Set U1 := { v : U1 | 1 - η < u1Cos v }
  have hOpen : IsOpen U := isOpen_lt continuous_const continuous_u1Cos
  have hMeasPos : 0 < (u1HaarMeasure U).toReal :=
    ENNReal.toReal_pos (hOpen.measure_pos u1HaarMeasure ⟨0, by simp [U, u1Cos_zero]; linarith⟩).ne' (measure_ne_top _ _)
  refine ⟨(u1HaarMeasure U).toReal⁻¹, Real.exp (-η), by positivity, (Real.exp_pos _).le,
    Real.exp_lt_one_iff.mpr (by linarith), fun M u hu => ?_⟩
  have hZge : (u1HaarMeasure U).toReal * Real.exp ((M : ℝ) * (1 - η)) ≤
      ∫ v : U1, expCosKernel1 M v ∂u1HaarMeasure := by
    have hLe := integral_mono ((integrable_const (μ := u1HaarMeasure) (Real.exp ((M : ℝ) * (1 - η)))).indicator hOpen.measurableSet)
      ((continuous_expCosKernel1 M).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun v => by
        by_cases hv : v ∈ U
        · rw [Set.indicator_of_mem hv]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hv) (Nat.cast_nonneg M))
        · rw [Set.indicator_of_notMem hv]; exact (expCosKernel1_pos M v).le
    rwa [integral_indicator_const _ hOpen.measurableSet, smul_eq_mul, Measure.real_def] at hLe
  have hNumLe : expCosKernel1 M u ≤ Real.exp ((M : ℝ) * (1 - 2 * η)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg M))
  have hDenPos : 0 < (u1HaarMeasure U).toReal * Real.exp ((M : ℝ) * (1 - η)) := mul_pos hMeasPos (Real.exp_pos _)
  calc expCosKernel1 M u / (∫ v : U1, expCosKernel1 M v ∂u1HaarMeasure)
      ≤ Real.exp ((M : ℝ) * (1 - 2 * η)) / ((u1HaarMeasure U).toReal * Real.exp ((M : ℝ) * (1 - η))) :=
        div_le_div₀ (Real.exp_pos _).le hNumLe hDenPos hZge
    _ = (u1HaarMeasure U).toReal⁻¹ * (Real.exp ((M : ℝ) * (1 - 2 * η)) / Real.exp ((M : ℝ) * (1 - η))) := by ring
    _ = (u1HaarMeasure U).toReal⁻¹ * (Real.exp (-η)) ^ M := by
        rw [← Real.exp_sub, ← Real.exp_nat_mul]; congr 2; ring

/-- **Exponential Torus Approximate Identity** for `∏_i exp(M cos φ_i)` on `U1Torus ι`. -/
theorem tendsto_expCosId_u1Torus {ι : Type*} [Fintype ι] (F : U1Torus ι → ℝ) (hF : Continuous F) :
    Tendsto (fun M : ℕ =>
      (∫ φ : U1Torus ι, F φ * (∏ i : ι, expCosKernel1 M (φ i)) ∂(μU1Torus ι)) /
      (∫ φ : U1Torus ι, (∏ i : ι, expCosKernel1 M (φ i)) ∂(μU1Torus ι)))
      atTop (nhds (F 0)) := by
  classical
  have hDenEq : ∀ M : ℕ, (∫ φ : U1Torus ι, (∏ i : ι, expCosKernel1 M (φ i)) ∂(μU1Torus ι)) =
      (∫ u : U1, expCosKernel1 M u ∂u1HaarMeasure) ^ Fintype.card ι := fun M => by
    unfold μU1Torus; rw [integral_fintype_prod_eq_prod]; simp
  have hDenPos : ∀ M : ℕ, 0 < ∫ φ : U1Torus ι, (∏ i : ι, expCosKernel1 M (φ i)) ∂(μU1Torus ι) := fun M => by
    rw [hDenEq M]; exact pow_pos (integral_expCosKernel1_pos M) _
  by_cases hEmpty : IsEmpty ι
  · have hEq : ∀ M : ℕ, (∫ φ : U1Torus ι, F φ * (∏ i : ι, expCosKernel1 M (φ i)) ∂(μU1Torus ι)) /
        (∫ φ : U1Torus ι, (∏ i : ι, expCosKernel1 M (φ i)) ∂(μU1Torus ι)) = F 0 := fun M => by
      have h0 : ∀ φ : U1Torus ι, φ = 0 := fun φ => funext fun i => (hEmpty.false i).elim
      simp_rw [show ∀ φ : U1Torus ι, F φ = F 0 from fun φ => congrArg F (h0 φ)]
      rw [integral_const_mul, mul_div_cancel_right₀ _ (hDenPos M).ne']
    simp_rw [hEq]; exact tendsto_const_nhds
  · have hCardPos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hEmpty)
    rw [Metric.tendsto_atTop]; intro ε hε
    let V : Set (U1Torus ι) := { φ : U1Torus ι | |F φ - F 0| < ε / 2 }
    have hOpenV : IsOpen V := isOpen_lt (continuous_abs.comp (hF.sub continuous_const)) continuous_const
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hF.sub continuous_const).continuousOn
    have hBnn : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Set.mem_univ _))
    have hDiffEq : ∀ M : ℕ, (∫ φ, F φ * (∏ i, expCosKernel1 M (φ i)) ∂(μU1Torus ι)) /
          (∫ φ, (∏ i, expCosKernel1 M (φ i)) ∂(μU1Torus ι)) - F 0 =
        (∫ φ, (F φ - F 0) * (∏ i, expCosKernel1 M (φ i)) ∂(μU1Torus ι)) /
          (∫ φ, (∏ i, expCosKernel1 M (φ i)) ∂(μU1Torus ι)) := fun M => by
      have hKCont : Continuous (fun φ : U1Torus ι => ∏ i, expCosKernel1 M (φ i)) :=
        continuous_finsetProd _ fun i _ => (continuous_expCosKernel1 M).comp (continuous_apply i)
      have hIF : Integrable (fun φ : U1Torus ι => F φ * (∏ i, expCosKernel1 M (φ i))) (μU1Torus ι) :=
        (hF.mul hKCont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hIC : Integrable (fun φ : U1Torus ι => (∏ i, expCosKernel1 M (φ i)) * F 0) (μU1Torus ι) :=
        (hKCont.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [div_sub' (hDenPos M).ne', ← integral_mul_const, ← integral_sub hIF hIC]
      congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun φ => by ring)
    by_cases hVcEmpty : Vᶜ = ∅
    · refine ⟨0, fun M _ => ?_⟩
      have hAll : ∀ φ : U1Torus ι, |F φ - F 0| ≤ ε / 2 := fun φ =>
        le_of_lt (by by_contra hNot; exact Set.eq_empty_iff_forall_notMem.mp hVcEmpty φ hNot)
      rw [Real.dist_eq, hDiffEq M, abs_div, abs_of_pos (hDenPos M), div_lt_iff₀ (hDenPos M)]
      have hKCont : Continuous (fun φ : U1Torus ι => ∏ i, expCosKernel1 M (φ i)) :=
        continuous_finsetProd _ fun i _ => (continuous_expCosKernel1 M).comp (continuous_apply i)
      have hLe : |∫ φ, (F φ - F 0) * (∏ i, expCosKernel1 M (φ i)) ∂(μU1Torus ι)| ≤
          (ε / 2) * ∫ φ, (∏ i, expCosKernel1 M (φ i)) ∂(μU1Torus ι) := by
        calc _ = ‖∫ φ, (F φ - F 0) * (∏ i, expCosKernel1 M (φ i)) ∂(μU1Torus ι)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ φ, ‖(F φ - F 0) * (∏ i, expCosKernel1 M (φ i))‖ ∂(μU1Torus ι) := norm_integral_le_integral_norm _
          _ ≤ ∫ φ, (ε / 2) * (∏ i, expCosKernel1 M (φ i)) ∂(μU1Torus ι) := integral_mono
              (((hF.sub continuous_const).mul hKCont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).norm
              ((continuous_const.mul hKCont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              fun φ => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => (expCosKernel1_pos M (φ i)).le)]
                exact mul_le_mul_of_nonneg_right (hAll φ) (Finset.prod_nonneg fun i _ => (expCosKernel1_pos M (φ i)).le)
          _ = (ε / 2) * ∫ φ, (∏ i, expCosKernel1 M (φ i)) ∂(μU1Torus ι) := integral_const_mul _ _
      nlinarith [hDenPos M]
    · have hVcNe : Vᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hVcEmpty
      let Φ : U1Torus ι → ℝ := fun φ => ∑ i : ι, (1 - u1Cos (φ i))
      have hContΦ : Continuous Φ := continuous_finsetSum _ fun i _ => continuous_const.sub (continuous_u1Cos.comp (continuous_apply i))
      obtain ⟨φ₀, hφ₀Vc, hMinΦ⟩ := (hOpenV.isClosed_compl.isCompact).exists_isMinOn hVcNe hContΦ.continuousOn
      have hΦpos : 0 < Φ φ₀ := by
        have hnn : ∀ i : ι, 0 ≤ 1 - u1Cos (φ₀ i) := fun i => by linarith [(abs_le.mp (abs_u1Cos_le_one (φ₀ i))).2]
        refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hnn i) fun h0 => hφ₀Vc ?_
        have hEq0 : φ₀ = 0 := funext fun i => (u1Cos_eq_one_iff (φ₀ i)).mp (by
          have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).mp h0.symm i (Finset.mem_univ i); linarith)
        rw [hEq0]; simp [V]; linarith
      let η : ℝ := Φ φ₀ / (2 * (Fintype.card ι : ℝ))
      have hη0 : 0 < η := div_pos hΦpos (by positivity)
      obtain ⟨C, r, hCnn, hr0, hr1, hTail⟩ := expCosKernel1_ratio_tendsto_zero hη0
      have hGeom : Tendsto (fun M : ℕ => B * (Fintype.card ι : ℝ) * C * r ^ M) atTop (nhds 0) := by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (B * (Fintype.card ι : ℝ) * C)
      obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hGeom (ε / 2) (by linarith)
      refine ⟨M₀, fun M hM => ?_⟩
      have hBoundM : B * (Fintype.card ι : ℝ) * C * r ^ M < ε / 2 := by
        have h := hM₀ M hM; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h; exact h
      rw [Real.dist_eq, hDiffEq M, abs_div, abs_of_pos (hDenPos M)]
      let Z1 : ℝ := ∫ u : U1, expCosKernel1 M u ∂u1HaarMeasure
      have hZ1pos : 0 < Z1 := integral_expCosKernel1_pos M
      let pM : U1 → ℝ := fun u => expCosKernel1 M u / Z1
      have hpMnn : ∀ u, 0 ≤ pM u := fun u => div_nonneg (expCosKernel1_pos M u).le hZ1pos.le
      have hpMint : ∫ u : U1, pM u ∂u1HaarMeasure = 1 := by dsimp only [pM]; rw [integral_div, div_self hZ1pos.ne']
      have hPtLe : ∀ φ : U1Torus ι,
          |(F φ - F 0) * (∏ i, pM (φ i))| ≤
            (ε / 2) * (∏ i, pM (φ i)) + B * ∑ j : ι, (C * r ^ M) * (∏ i ∈ Finset.univ.erase j, pM (φ i)) := fun φ => by
        rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => hpMnn (φ i))]
        by_cases hφ : φ ∈ V
        · have h1 := mul_le_mul_of_nonneg_right (le_of_lt hφ) (Finset.prod_nonneg (s := Finset.univ) fun i _ => hpMnn (φ i))
          have h2 : 0 ≤ B * ∑ j : ι, (C * r ^ M) * (∏ i ∈ Finset.univ.erase j, pM (φ i)) :=
            mul_nonneg hBnn (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hpMnn (φ i)))
          linarith
        · have hΦge : Φ φ₀ ≤ Φ φ := hMinΦ hφ
          obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ι, u1Cos (φ j₀) ≤ 1 - 2 * η := by
            have : Nonempty ι := not_isEmpty_iff.mp hEmpty
            by_contra hAll; push Not at hAll
            have hSumLt : Φ φ < (Fintype.card ι : ℝ) * (2 * η) := by
              calc Φ φ = ∑ i : ι, (1 - u1Cos (φ i)) := rfl
                _ < ∑ _i : ι, (2 * η) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by linarith [hAll i]
                _ = (Fintype.card ι : ℝ) * (2 * η) := by simp
            have hEqΦ : (Fintype.card ι : ℝ) * (2 * η) = Φ φ₀ := by dsimp only [η]; field_simp [(Nat.cast_pos.mpr hCardPos).ne']
            linarith
          have hProdLe : (∏ i : ι, pM (φ i)) ≤ (C * r ^ M) * (∏ i ∈ Finset.univ.erase j₀, pM (φ i)) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun i => pM (φ i)) (Finset.mem_univ j₀)]
            exact mul_le_mul_of_nonneg_right (hTail M (φ j₀) hj₀) (Finset.prod_nonneg fun i _ => hpMnn (φ i))
          have hSingleLe := Finset.single_le_sum (f := fun j => (C * r ^ M) * (∏ i ∈ Finset.univ.erase j, pM (φ i)))
            (fun j _ => mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hpMnn (φ i))) (Finset.mem_univ j₀)
          have h1 := mul_le_mul (by simpa [Real.norm_eq_abs] using hB φ (Set.mem_univ _))
            (hProdLe.trans hSingleLe) (Finset.prod_nonneg fun i _ => hpMnn (φ i)) hBnn
          have h2 : 0 ≤ (ε / 2) * (∏ i, pM (φ i)) := mul_nonneg (by linarith) (Finset.prod_nonneg fun i _ => hpMnn (φ i))
          linarith
      have hDivEq : |∫ φ, (F φ - F 0) * (∏ i, expCosKernel1 M (φ i)) ∂(μU1Torus ι)| /
            (∫ φ, (∏ i, expCosKernel1 M (φ i)) ∂(μU1Torus ι)) =
          |∫ φ, (F φ - F 0) * (∏ i, pM (φ i)) ∂(μU1Torus ι)| := by
        rw [hDenEq M, show (∫ φ, (F φ - F 0) * (∏ i, pM (φ i)) ∂(μU1Torus ι)) =
            (∫ φ, (F φ - F 0) * (∏ i, expCosKernel1 M (φ i)) ∂(μU1Torus ι)) / Z1 ^ Fintype.card ι from by
          rw [← integral_div]; refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
          dsimp only [pM]; rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]; ring,
          abs_div, abs_of_pos (pow_pos hZ1pos _)]
      rw [hDivEq]
      have hIntProd1 : ∫ φ : U1Torus ι, (∏ i, pM (φ i)) ∂(μU1Torus ι) = 1 := by
        unfold μU1Torus; rw [integral_fintype_prod_eq_prod]; simp [hpMint]
      have hIntErase : ∀ j : ι, ∫ φ : U1Torus ι, (∏ i ∈ Finset.univ.erase j, pM (φ i)) ∂(μU1Torus ι) = 1 := fun j => by
        have hEq : (fun φ : U1Torus ι => ∏ i ∈ Finset.univ.erase j, pM (φ i)) =
            fun φ => ∏ i : ι, (if i = j then 1 else pM (φ i)) := funext fun φ => by
          rw [← Finset.mul_prod_erase Finset.univ (fun i => if i = j then 1 else pM (φ i)) (Finset.mem_univ j),
            if_pos rfl, one_mul]
          exact Finset.prod_congr rfl fun i hi => (if_neg (Finset.ne_of_mem_erase hi)).symm
        rw [hEq]; unfold μU1Torus
        rw [integral_fintype_prod_eq_prod (f := fun i u => if i = j then 1 else pM u)]
        exact Finset.prod_eq_one fun i _ => by by_cases hij : i = j <;> simp [hij, hpMint]
      have hContPM : Continuous pM := (continuous_expCosKernel1 M).div_const Z1
      have hI1 : Integrable (fun φ : U1Torus ι => (ε / 2) * (∏ i, pM (φ i))) (μU1Torus ι) :=
        (continuous_const.mul (continuous_finsetProd _ fun i _ => hContPM.comp (continuous_apply i))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hI2 : Integrable (fun φ : U1Torus ι => B * ∑ j : ι, (C * r ^ M) * (∏ i ∈ Finset.univ.erase j, pM (φ i))) (μU1Torus ι) :=
        (continuous_const.mul (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_finsetProd _ fun i _ => hContPM.comp (continuous_apply i)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc |∫ φ, (F φ - F 0) * (∏ i, pM (φ i)) ∂(μU1Torus ι)|
          = ‖∫ φ, (F φ - F 0) * (∏ i, pM (φ i)) ∂(μU1Torus ι)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ φ, ‖(F φ - F 0) * (∏ i, pM (φ i))‖ ∂(μU1Torus ι) := norm_integral_le_integral_norm _
        _ ≤ ∫ φ, ((ε / 2) * (∏ i, pM (φ i)) + B * ∑ j : ι, (C * r ^ M) * (∏ i ∈ Finset.univ.erase j, pM (φ i))) ∂(μU1Torus ι) :=
            integral_mono (((hF.sub continuous_const).mul (continuous_finsetProd _ fun i _ => hContPM.comp (continuous_apply i))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).norm (hI1.add hI2) fun φ => by rw [Real.norm_eq_abs]; exact hPtLe φ
        _ = ε / 2 + B * (Fintype.card ι : ℝ) * C * r ^ M := by
            rw [integral_add hI1 hI2, integral_const_mul, hIntProd1, mul_one, integral_const_mul,
              integral_finsetSum (f := fun j (φ : U1Torus ι) => (C * r ^ M) * (∏ i ∈ Finset.univ.erase j, pM (φ i))) _
                fun j _ => (continuous_const.mul (continuous_finsetProd _ fun i _ => hContPM.comp (continuous_apply i))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
            simp_rw [integral_const_mul, hIntErase, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
        _ < ε := by linarith

/-- **Exponential `ℤ_N` Dirac Comb (`IsGinibreWeight`):**
`(∫ F(θ) ∏_i exp(M cos(N θ_i))) / (∫ ∏_i exp(M cos(N θ_i))) → N^{-|ι|} ∑_{a : ι → ZMod N} F(znToU1 a)`. -/
theorem tendsto_expCosComb_u1Torus {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) [NeZero N]
    (F : U1Torus ι → ℝ) (hF : Continuous F) :
    Tendsto (fun M : ℕ =>
      (∫ θ : U1Torus ι, F θ * (∏ i : ι, expCosKernel1 M (N • θ i)) ∂(μU1Torus ι)) /
      (∫ θ : U1Torus ι, (∏ i : ι, expCosKernel1 M (N • θ i)) ∂(μU1Torus ι)))
      atTop (nhds (((N : ℝ)⁻¹) ^ Fintype.card ι * ∑ a : ι → ZMod N, F (fun i => znToU1 N (a i)))) := by
  obtain ⟨barF, hBar, hPull, hBar0⟩ := znAvg_descends N hF
  rw [← hBar0]
  refine (tendsto_expCosId_u1Torus barF hBar).congr fun M => ?_
  let K : U1Torus ι → ℝ := fun φ => ∏ i : ι, expCosKernel1 M (φ i)
  have hContK : Continuous K := continuous_finsetProd _ fun i _ => (continuous_expCosKernel1 M).comp (continuous_apply i)
  have hNum := integral_mul_comp_nsmul N hF hContK hBar hPull
  have hDen := integral_u1Torus_nsmul N K hContK
  dsimp only [K] at hNum hDen; simp only [Pi.smul_apply] at hNum hDen
  rw [hNum, hDen]

end DiracCombs

end
end SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality
