/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismReembedAndBowl
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.ThetaSpinToGeometric1D

/-!
# Interval Path Lifting for `Spin(k)` and Simple Connectedness of Spheres

Provides the topological lifting and sphere-homotopy ingredients used to classify normal `Spin`
structures on an embedded circle:

1. **Interval path lifting (`exists_path_lift_spinPrincipal`, `exists_path_lift_spinToSO`):**
   uniform Lebesgue subdivision of `unitInterval` lifts continuous paths through `SpinPrincipal`
   and `SpinGroup k → SO(k)` via local sections and constant fiber transitions.
2. **Simple connectedness of `S(E)` for `3 ≤ finrank ℝ E` (`sphere_homotopic_rel_endpoints`):**
   piecewise-linear chord homotopy rel endpoints, avoiding finitely many 2-planes over `ℝ`, and
   stereographic projection from the avoided point.
3. **Antipodal-equivariant rotation (`sphere_antipodal_rotate`):** continuous 1-parameter family
   of odd linear isometries on `S(E)` (`2 ≤ finrank ℝ E`) rotating any unit vector `a` to any `b`.
-/

noncomputable section

open Matrix Set Metric Topology Function Filter
open scoped RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Interval Path Lifting via Local Sections -/

section IntervalPathLift

private lemma continuousOn_iUnion_closed {α β ι : Type*} [Finite ι] [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {S : ι → Set α} (hS : ∀ i, IsClosed (S i)) (hf : ∀ i, ContinuousOn f (S i)) :
    ContinuousOn f (⋃ i, S i) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨⋃ i, (S i ∩ f ⁻¹' C), isClosed_iUnion_of_finite fun i => ?_, ?_⟩
  · obtain ⟨T, hT, hEq⟩ := continuousOn_iff_isClosed.mp (hf i) C hC
    rw [Set.inter_comm, hEq, Set.inter_comm]; exact (hS i).inter hT
  · ext y; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage]
    exact ⟨fun ⟨hC, i, hi⟩ => ⟨⟨i, hi, hC⟩, i, hi⟩, fun ⟨⟨i, hi, hC⟩, _⟩ => ⟨hC, i, hi⟩⟩

private lemma continuousOn_union_closed {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {A B : Set α} (hA : IsClosed A) (hB : IsClosed B)
    (hfA : ContinuousOn f A) (hfB : ContinuousOn f B) : ContinuousOn f (A ∪ B) := by
  rw [show A ∪ B = ⋃ b : Bool, if b then A else B by ext x; simp [or_comm]]
  exact continuousOn_iUnion_closed (fun b => by cases b <;> assumption) (fun b => by cases b <;> assumption)

/-- Generic path-lifting lemma on `unitInterval`: given local sections of `π : E → B` and a group
`G` acting continuously on `E` preserving `π` and transitively on fibers, any continuous path
`f : C(unitInterval, B)` lifts to a continuous path `p : C(unitInterval, E)`. -/
private lemma exists_interval_path_lift {B E G : Type*} [TopologicalSpace B] [TopologicalSpace E]
    [Group G] [MulAction G E] (hact : ∀ g : G, Continuous (fun e : E => g • e))
    (π : E → B) (hπ_smul : ∀ (g : G) (e : E), π (g • e) = π e)
    (hπ_trans : ∀ e₁ e₂ : E, π e₁ = π e₂ → ∃ g : G, g • e₁ = e₂)
    (hsec : ∀ b : B, ∃ (U : Set B) (σ : B → E), IsOpen U ∧ b ∈ U ∧ ContinuousOn σ U ∧ ∀ y ∈ U, π (σ y) = y)
    (f : C(unitInterval, B)) :
    ∃ p : C(unitInterval, E), ∀ t : unitInterval, π (p t) = f t := by
  have hcov : ∀ t : unitInterval, ∃ (U : Set B) (σ : B → E), IsOpen U ∧ f t ∈ U ∧ ContinuousOn σ U ∧ ∀ y ∈ U, π (σ y) = y :=
    fun t => hsec (f t)
  choose U_of σ_of hU_open hU_mem hσ_cont hσ_sec using hcov
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := unitInterval))
    (fun t => (hU_open t).preimage f.continuous)
    (fun t _ => Set.mem_iUnion.mpr ⟨t, hU_mem t⟩)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := M + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hinv_lt : (1 : ℝ) / N < δ := by
    have h1 : (1 : ℝ) / δ < N := lt_trans hM (by exact_mod_cast Nat.lt_succ_self M)
    exact (div_lt_iff₀ hN_pos).mpr ((div_lt_iff₀ hδ_pos).mp h1 |>.trans_eq (mul_comm _ _))
  have hseg : ∀ i : Fin N, ∃ σ : unitInterval → E,
      ContinuousOn σ {t : unitInterval | (i.1 : ℝ) / N ≤ t.1 ∧ t.1 ≤ ((i.1 + 1 : ℕ) : ℝ) / N} ∧
      ∀ t : unitInterval, (i.1 : ℝ) / N ≤ t.1 → t.1 ≤ ((i.1 + 1 : ℕ) : ℝ) / N → π (σ t) = f t := fun i => by
    let t₀ : unitInterval := ⟨(i.1 : ℝ) / N, by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast le_of_lt i.2)⟩
    obtain ⟨c, hc⟩ := hleb t₀ (mem_univ _)
    have hsub : {t : unitInterval | (i.1 : ℝ) / N ≤ t.1 ∧ t.1 ≤ ((i.1 + 1 : ℕ) : ℝ) / N} ⊆ f ⁻¹' U_of c := by
      intro t ht; apply hc; change |t.1 - (i.1 : ℝ) / N| < δ
      rw [abs_of_nonneg (by linarith [ht.1])]
      have hstep : ((i.1 + 1 : ℕ) : ℝ) / N - (i.1 : ℝ) / N = 1 / N := by push_cast; ring
      linarith [ht.2]
    exact ⟨σ_of c ∘ f, (hσ_cont c).comp f.continuous.continuousOn hsub, fun t h1 h2 => hσ_sec c (f t) (hsub ⟨h1, h2⟩)⟩
  choose seg hseg_cont hseg_sec using hseg
  have hbuild : ∀ k : ℕ, k ≤ N → ∃ p : unitInterval → E,
      ContinuousOn p {t : unitInterval | t.1 ≤ (k : ℝ) / N} ∧
      ∀ t : unitInterval, t.1 ≤ (k : ℝ) / N → π (p t) = f t := by
    intro k hk; induction k with
    | zero =>
      refine ⟨seg ⟨0, by omega⟩, (hseg_cont ⟨0, by omega⟩).mono fun t ht => ?_, fun t ht => hseg_sec ⟨0, by omega⟩ t ?_ ?_⟩
      · have ht' : t.1 ≤ 0 := by simpa using ht
        exact ⟨by simpa using t.2.1, by simp; linarith [inv_nonneg.mpr hN_pos.le, ht']⟩
      · simpa using t.2.1
      · have ht' : t.1 ≤ 0 := by simpa using ht
        simp; linarith [inv_nonneg.mpr hN_pos.le, ht']
    | succ k ih =>
      obtain ⟨p₀, hp₀_cont, hp₀_sec⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin N := ⟨k, hk⟩
      let tk : unitInterval := ⟨(k : ℝ) / N, by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hk)⟩
      have hπeq : π (seg idx tk) = π (p₀ tk) :=
        (hseg_sec idx tk le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN_pos.le)).trans (hp₀_sec tk le_rfl).symm
      obtain ⟨g, hg⟩ := hπ_trans (seg idx tk) (p₀ tk) hπeq
      let p : unitInterval → E := fun t => if t.1 ≤ (k : ℝ) / N then p₀ t else g • seg idx t
      let A : Set unitInterval := {t | t.1 ≤ (k : ℝ) / N}
      let B : Set unitInterval := {t | (k : ℝ) / N ≤ t.1 ∧ t.1 ≤ ((k + 1 : ℕ) : ℝ) / N}
      have hA_cl : IsClosed A := isClosed_le continuous_subtype_val continuous_const
      have hB_cl : IsClosed B := (isClosed_le continuous_const continuous_subtype_val).inter (isClosed_le continuous_subtype_val continuous_const)
      have hB_eq : Set.EqOn p (fun t => g • seg idx t) B := fun t ht => by
        dsimp only [p]; split_ifs with hle
        · have htk : t = tk := Subtype.ext (le_antisymm hle ht.1); rw [htk, hg]
        · rfl
      have hsub : {t : unitInterval | t.1 ≤ ((k + 1 : ℕ) : ℝ) / N} ⊆ A ∪ B := fun t ht =>
        if hle : t.1 ≤ (k : ℝ) / N then Or.inl hle else Or.inr ⟨le_of_not_ge hle, ht⟩
      have hp_AB : ContinuousOn p (A ∪ B) :=
        continuousOn_union_closed hA_cl hB_cl (hp₀_cont.congr fun t ht => if_pos ht)
          (((hact g).comp_continuousOn (hseg_cont idx)).congr hB_eq)
      refine ⟨p, hp_AB.mono hsub, fun t ht => ?_⟩
      dsimp only [p]; split_ifs with hle
      · exact hp₀_sec t hle
      · rw [hπ_smul]; exact hseg_sec idx t (le_of_not_ge hle) ht
  obtain ⟨p, hp_cont, hp_sec⟩ := hbuild N le_rfl
  have huniv : {t : unitInterval | t.1 ≤ (N : ℝ) / N} = Set.univ :=
    Set.eq_univ_of_forall fun t => by rw [div_self hN_pos.ne']; exact t.2.2
  rw [huniv, continuousOn_univ] at hp_cont
  exact ⟨⟨p, hp_cont⟩, fun t => hp_sec t (by rw [div_self hN_pos.ne']; exact t.2.2)⟩

lemma exists_path_lift_spinPrincipal (k N m : ℕ) (γ : C(unitInterval, (spinStructure k N m).B)) :
    ∃ p : C(unitInterval, SpinPrincipal k N m), ∀ t : unitInterval, Quotient.mk _ (p t) = γ t := by
  let ρ := (soToOrthogonal k).comp (spinToSO k)
  have hρ : Continuous ρ := (continuous_soToOrthogonal k).comp (continuous_spinToSO k)
  let _ : ContinuousSMul (SpinGroup k) (SpinPrincipal k N m) := continuousSMul_principalTotal hρ
  exact exists_interval_path_lift (G := SpinGroup k) (fun g => continuous_const_smul g)
    (Quotient.mk (MulAction.orbitRel (SpinGroup k) (SpinPrincipal k N m)))
    (fun g p => Quotient.sound ⟨g, rfl⟩)
    (fun p₁ p₂ h => by obtain ⟨g, hg⟩ := Quotient.exact h; exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩)
    (fun b => by
      obtain ⟨p₀, rfl⟩ := Quotient.exists_rep b
      obtain ⟨U, σ, hUo, hb, hσc, _, hσs⟩ := exists_local_section_spinPrincipal k N m p₀
      exact ⟨U, σ, hUo, hb, hσc, hσs⟩) γ

lemma exists_path_lift_spinToSO (k : ℕ) (A : C(unitInterval, Matrix.specialOrthogonalGroup (Fin k) ℝ)) :
    ∃ h : C(unitInterval, SpinGroup k), ∀ t : unitInterval, spinToSO k (h t) = A t := by
  let kerG := {g : SpinGroup k // spinToSO k g = 1}
  let _ : Group kerG := (spinToSO k).ker.toGroup
  let _ : MulAction kerG (SpinGroup k) :=
    { smul := fun g x => g.1 * x, one_smul := one_mul, mul_smul := fun g₁ g₂ x => mul_assoc g₁.1 g₂.1 x }
  exact exists_interval_path_lift (G := kerG) (fun g => continuous_const.mul continuous_id)
    (spinToSO k) (fun g x => by change spinToSO k (g.1 * x) = spinToSO k x; rw [map_mul, g.2, one_mul])
    (fun x₁ x₂ h => ⟨⟨x₂ * x₁⁻¹, by rw [map_mul, map_inv, h, mul_inv_cancel]⟩, by change x₂ * x₁⁻¹ * x₁ = x₂; simp⟩)
    (fun B => by
      obtain ⟨g₀, rfl⟩ := surjective_spinToSO k B
      obtain ⟨U, σ, hUo, hb, hσc, _, hσs⟩ := exists_local_section_spinToSO k g₀
      exact ⟨U, σ, hUo, hb, hσc, hσs⟩) A

end IntervalPathLift

/-! ### 2. Simple Connectedness and Antipodal Rotation of Spheres `S(E)` (`3 ≤ finrank ℝ E`) -/

section SphereSimplyConnected

/-- A finite union of proper subspaces of a real vector space never covers the whole space. -/
private lemma exists_unit_avoid_submodules {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hD : 3 ≤ Module.finrank ℝ E)
    {ι : Type*} (F : Finset ι) (S : ι → Submodule ℝ E) (hprop : ∀ i ∈ F, S i ≠ ⊤) :
    ∃ p : Metric.sphere (0 : E) 1, ∀ i ∈ F, p.1 ∉ S i := by
  have hex : ∀ G : Finset ι, (∀ i ∈ G, S i ≠ ⊤) → ∃ x : E, x ≠ 0 ∧ ∀ i ∈ G, x ∉ S i := by
    intro G; induction G using Finset.induction_on with
    | empty =>
      intro _
      have hne : (⊤ : Submodule ℝ E) ≠ ⊥ := fun h => by
        have h0 := congrArg (fun V : Submodule ℝ E => Module.finrank ℝ V) h
        rw [finrank_top, finrank_bot] at h0; omega
      obtain ⟨x, _, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨x, hx0, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert a G' ha ih =>
      intro hG
      obtain ⟨x, hx0, hxG'⟩ := ih fun i hi => hG i (Finset.mem_insert_of_mem hi)
      by_cases hxa : x ∈ S a
      · obtain ⟨y, hya⟩ : ∃ y : E, y ∉ S a := by
          by_contra hall
          exact hG a (Finset.mem_insert_self _ _) (eq_top_iff.mpr fun z _ => by by_contra hz; exact hall ⟨z, hz⟩)
        have hbad : ∀ i ∈ G', ∃ t_i : ℝ, ∀ t : ℝ, x + t • y ∈ S i → t = t_i := fun i hi => by
          by_cases hex_t : ∃ t : ℝ, x + t • y ∈ S i
          · obtain ⟨t₁, ht₁⟩ := hex_t
            refine ⟨t₁, fun t₂ ht₂ => ?_⟩
            by_contra hne
            have hdiff : (t₂ - t₁) • y ∈ S i := by
              have h := (S i).sub_mem ht₂ ht₁; simpa [sub_smul, add_sub_add_left_eq_sub] using h
            have hyi : y ∈ S i := by
              have h := (S i).smul_mem (t₂ - t₁)⁻¹ hdiff
              rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at h
            exact hxG' i hi (by simpa using (S i).sub_mem ht₁ ((S i).smul_mem t₁ hyi))
          · exact ⟨0, fun t ht => (hex_t ⟨t, ht⟩).elim⟩
        choose bad hbad_spec using hbad
        let badSet : Finset ℝ := insert 0 (G'.attach.image fun j => bad j.1 j.2)
        obtain ⟨t, _, ht_not⟩ := Set.infinite_univ.exists_notMem_finset badSet
        have ht0 : t ≠ 0 := fun h => ht_not (h ▸ Finset.mem_insert_self _ _)
        have hmem_a : x + t • y ∉ S a := fun hm => by
          have hty : t • y ∈ S a := by simpa using (S a).sub_mem hm hxa
          have hy : y ∈ S a := by
            have h := (S a).smul_mem t⁻¹ hty; rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at h
          exact hya hy
        refine ⟨x + t • y, fun h0 => hmem_a (h0 ▸ (S a).zero_mem), fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hmem_a
        · intro hmi
          exact ht_not (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i, hi'⟩, Finset.mem_attach _ _, (hbad_spec i hi' t hmi).symm⟩))
      · exact ⟨x, hx0, fun i hi => (Finset.mem_insert.mp hi).elim (fun h => h ▸ hxa) (hxG' i)⟩
  obtain ⟨x, hx0, hxS⟩ := hex F hprop
  refine ⟨⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩, fun i hi hm => ?_⟩
  have hx' : x ∈ S i := by
    have h := (S i).smul_mem ‖x‖ hm; rwa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul] at h
  exact hxS i hi hx'

/-- Any continuous path on the unit sphere `S(E)` is homotopic rel endpoints to a piecewise-linear
normalized chord path whose image lies in a finite union of 2-dimensional subspaces. -/
private lemma sphere_homotopic_pl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : C(unitInterval, Metric.sphere (0 : E) 1)) :
    ∃ (N : ℕ) (vPL : C(unitInterval, Metric.sphere (0 : E) 1)) (H : C(unitInterval × unitInterval, Metric.sphere (0 : E) 1))
      (W : Fin N → Submodule ℝ E),
      (∀ t, H (0, t) = v t) ∧ (∀ t, H (1, t) = vPL t) ∧ (∀ u, H (u, 0) = v 0) ∧ (∀ u, H (u, 1) = v 1) ∧
      (∀ i, ∃ a b : E, W i = Submodule.span ℝ ({a, b} : Set E)) ∧ (∀ t, ∃ i : Fin N, (vPL t).1 ∈ W i) := by
  have hunif : UniformContinuous (fun t : unitInterval => (v t).1) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp v.continuous)
  rw [Metric.uniformContinuous_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif 1 zero_lt_one
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := M + 1; have hN_pos : (0 : ℝ) < N := by positivity
  have hinv_lt : (1 : ℝ) / N < δ :=
    (div_lt_iff₀ hN_pos).mpr ((div_lt_iff₀ hδ_pos).mp (lt_trans hM (by exact_mod_cast Nat.lt_succ_self M)) |>.trans_eq (mul_comm _ _))
  let pt : Fin (N + 1) → unitInterval := fun j =>
    ⟨(j.1 : ℝ) / N, by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ j.2)⟩
  let chordSeg : Fin N → ℝ → E := fun i t =>
    let s := (N : ℝ) * t - (i.1 : ℝ)
    (1 - s) • (v (pt i.castSucc)).1 + s • (v (pt i.succ)).1
  let segIdx : unitInterval → Fin N := fun t =>
    ⟨min (Nat.floor ((N : ℝ) * t.1)) (N - 1),
      Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.succ_pos M) zero_lt_one)⟩
  let chord : unitInterval → E := fun t => chordSeg (segIdx t) t.1
  have hchord_eq : ∀ (i : Fin N) (t : unitInterval), (i.1 : ℝ) / N ≤ t.1 → t.1 ≤ ((i.1 + 1 : ℕ) : ℝ) / N →
      chord t = chordSeg i t.1 := fun i t h1 h2 => by
    have hlo : (i.1 : ℝ) ≤ (N : ℝ) * t.1 := (div_le_iff₀ hN_pos).mp h1 |>.trans_eq (mul_comm _ _)
    have hhi : (N : ℝ) * t.1 ≤ (i.1 + 1 : ℕ) := by have := (le_div_iff₀ hN_pos).mp h2; rw [mul_comm] at this; exact this
    by_cases hlt : (N : ℝ) * t.1 < (i.1 + 1 : ℕ)
    · have hfl : Nat.floor ((N : ℝ) * t.1) = i.1 :=
        (Nat.floor_eq_iff (mul_nonneg hN_pos.le t.2.1)).mpr ⟨hlo, by exact_mod_cast hlt⟩
      have hidx : segIdx t = i := Fin.ext (by dsimp only [segIdx]; rw [hfl, min_eq_left (by omega)])
      dsimp only [chord]; rw [hidx]
    · have heq : (N : ℝ) * t.1 = (i.1 + 1 : ℕ) := le_antisymm hhi (not_lt.mp hlt)
      have hfl : Nat.floor ((N : ℝ) * t.1) = i.1 + 1 := by rw [heq]; exact Nat.floor_natCast _
      by_cases hlast : i.1 + 1 = N
      · have hidx : segIdx t = i := Fin.ext (by dsimp only [segIdx]; rw [hfl, min_eq_right (by omega)]; omega)
        dsimp only [chord]; rw [hidx]
      · have hidx : segIdx t = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp only [segIdx]; rw [hfl, min_eq_left (by omega)])
        dsimp only [chord]; rw [hidx]; dsimp only [chordSeg]
        rw [show (N : ℝ) * t.1 - (i.1 : ℝ) = 1 by rw [heq]; push_cast; ring,
          show (N : ℝ) * t.1 - ((i.1 + 1 : ℕ) : ℝ) = 0 by rw [heq, sub_self]]
        simp [pt]
  have hseg_idx : ∀ t : unitInterval,
      ((segIdx t).1 : ℝ) / N ≤ t.1 ∧ t.1 ≤ (((segIdx t).1 + 1 : ℕ) : ℝ) / N := fun t => by
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hN_pos, mul_comm]
      have h1 : (segIdx t).1 ≤ Nat.floor ((N : ℝ) * t.1) := min_le_left _ _
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (mul_nonneg hN_pos.le t.2.1))
    · rw [le_div_iff₀ hN_pos, mul_comm]
      by_cases hlt : Nat.floor ((N : ℝ) * t.1) ≤ N - 1
      · have h1 : (segIdx t).1 = Nat.floor ((N : ℝ) * t.1) := min_eq_left hlt
        rw [h1]; push_cast; exact le_of_lt (by simpa [N] using Nat.lt_floor_add_one ((N : ℝ) * t.1))
      · have h1 : (segIdx t).1 = N - 1 := min_eq_right (le_of_not_ge hlt)
        rw [h1, show (N - 1 + 1 : ℕ) = N by omega]; nlinarith [t.2.2]
  have hchord_cont : Continuous chord := by
    let S_i : Fin N → Set unitInterval := fun i => {t | (i.1 : ℝ) / N ≤ t.1 ∧ t.1 ≤ ((i.1 + 1 : ℕ) : ℝ) / N}
    rw [← continuousOn_univ, show (Set.univ : Set unitInterval) = ⋃ i : Fin N, S_i i from
      (Set.eq_univ_of_forall fun t => Set.mem_iUnion.mpr ⟨segIdx t, hseg_idx t⟩).symm]
    refine continuousOn_iUnion_closed (fun i => (isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)) fun i => ?_
    have hcs : Continuous (fun t : unitInterval => chordSeg i t.1) :=
      ((continuous_const.sub ((continuous_const.mul continuous_subtype_val).sub continuous_const)).smul continuous_const).add
        (((continuous_const.mul continuous_subtype_val).sub continuous_const).smul continuous_const)
    exact hcs.continuousOn.congr fun t ht => hchord_eq i t ht.1 ht.2
  have hchord_dist : ∀ t : unitInterval, ‖chord t - (v t).1‖ < 1 := fun t => by
    let i : Fin N := segIdx t
    have ⟨ht1, ht2⟩ := hseg_idx t; rw [hchord_eq i t ht1 ht2]
    set s := (N : ℝ) * t.1 - (i.1 : ℝ)
    have hs0 : 0 ≤ s := by have := (div_le_iff₀ hN_pos).mp ht1; dsimp only [s]; nlinarith
    have hs1 : s ≤ 1 := by
      have h := (le_div_iff₀ hN_pos).mp ht2
      have hN_cast : (N : ℝ) = (M : ℝ) + 1 := by exact_mod_cast rfl
      push_cast at h; dsimp only [s, i]; rw [hN_cast] at h ⊢; linarith
    have hd1 : ‖(v (pt i.castSucc)).1 - (v t).1‖ < 1 := by
      simpa [dist_eq_norm] using hδ (show dist (pt i.castSucc) t < δ by
        change |(i.1 : ℝ) / N - t.1| < δ; rw [abs_of_nonpos (by linarith)]
        have hstep : ((i.1 + 1 : ℕ) : ℝ) / N - (i.1 : ℝ) / N = 1 / N := by push_cast; ring
        linarith)
    have hd2 : ‖(v (pt i.succ)).1 - (v t).1‖ < 1 := by
      simpa [dist_eq_norm] using hδ (show dist (pt i.succ) t < δ by
        change |((i.1 + 1 : ℕ) : ℝ) / N - t.1| < δ; rw [abs_of_nonneg (by linarith)]
        have hstep : ((i.1 + 1 : ℕ) : ℝ) / N - (i.1 : ℝ) / N = 1 / N := by push_cast; ring
        linarith)
    rw [show chordSeg i t.1 - (v t).1 = (1 - s) • ((v (pt i.castSucc)).1 - (v t).1) + s • ((v (pt i.succ)).1 - (v t).1) by
      dsimp only [chordSeg]; rw [smul_sub, smul_sub]; module]
    calc ‖(1 - s) • ((v (pt i.castSucc)).1 - (v t).1) + s • ((v (pt i.succ)).1 - (v t).1)‖
        ≤ (1 - s) * ‖(v (pt i.castSucc)).1 - (v t).1‖ + s * ‖(v (pt i.succ)).1 - (v t).1‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0])
      _ < (1 - s) * 1 + s * 1 := by
          by_cases hsz : s = 0
          · rw [hsz]; linarith
          · have h1 := mul_le_mul_of_nonneg_left hd1.le (by linarith : 0 ≤ 1 - s)
            have h2 := mul_lt_mul_of_pos_left hd2 (lt_of_le_of_ne hs0 (Ne.symm hsz)); linarith
      _ = 1 := by ring
  let rawH : unitInterval × unitInterval → E := fun q => (1 - q.1.1) • (v q.2).1 + q.1.1 • chord q.2
  have hrawH_ne : ∀ q : unitInterval × unitInterval, rawH q ≠ 0 := fun ⟨u, t⟩ h0 => by
    have hnorm := congrArg norm (show rawH (u, t) - (v t).1 = u.1 • (chord t - (v t).1) by dsimp only [rawH]; rw [smul_sub]; module)
    rw [h0, zero_sub, norm_neg, norm_eq_of_mem_sphere (v t), norm_smul, Real.norm_of_nonneg u.2.1] at hnorm
    linarith [mul_le_mul_of_nonneg_right u.2.2 (norm_nonneg (chord t - (v t).1)), hchord_dist t]
  have hrawH_cont : Continuous rawH :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (v.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul (hchord_cont.comp continuous_snd))
  let H : C(unitInterval × unitInterval, Metric.sphere (0 : E) 1) :=
    ⟨fun q => ⟨‖rawH q‖⁻¹ • rawH q, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hrawH_ne q))]⟩,
      (((continuous_norm.comp hrawH_cont).inv₀ fun q => norm_ne_zero_iff.mpr (hrawH_ne q)).smul hrawH_cont).subtype_mk
        fun q => by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hrawH_ne q))]⟩
  let vPL : C(unitInterval, Metric.sphere (0 : E) 1) :=
    ⟨fun t => H (1, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hch0 : chord 0 = (v 0).1 := by rw [hchord_eq ⟨0, by omega⟩ 0 (by simp) (by positivity)]; simp [chordSeg, pt]
  have hch1 : chord 1 = (v 1).1 := by
    have h1coe : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [hchord_eq ⟨N - 1, by omega⟩ 1 (by rw [h1coe, div_le_iff₀ hN_pos, one_mul]; exact_mod_cast Nat.sub_le N 1)
      (by rw [h1coe, show (N - 1 + 1 : ℕ) = N by omega, div_self hN_pos.ne'])]
    dsimp only [chordSeg]
    have hs : (N : ℝ) * ((1 : unitInterval) : ℝ) - ((N - 1 : ℕ) : ℝ) = 1 := by
      rw [h1coe]
      have : (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ N)).symm
      linarith
    have hpt1 : pt (⟨N - 1, by omega⟩ : Fin N).succ = 1 :=
      Subtype.ext (by change (((N - 1 + 1 : ℕ) : ℝ) / N) = 1; rw [show N - 1 + 1 = N by omega, div_self hN_pos.ne'])
    rw [hs, hpt1]; simp
  refine ⟨N, vPL, H, fun i => Submodule.span ℝ ({(v (pt i.castSucc)).1, (v (pt i.succ)).1} : Set E),
    fun t => Subtype.ext <| by
      change ‖rawH (0, t)‖⁻¹ • rawH (0, t) = (v t).1
      rw [show rawH (0, t) = (v t).1 by simp [rawH], norm_eq_of_mem_sphere (v t), inv_one, one_smul],
    fun _ => rfl,
    fun u => Subtype.ext <| by
      change ‖rawH (u, 0)‖⁻¹ • rawH (u, 0) = (v 0).1
      rw [show rawH (u, 0) = (v 0).1 by dsimp only [rawH]; rw [hch0]; module, norm_eq_of_mem_sphere (v 0), inv_one, one_smul],
    fun u => Subtype.ext <| by
      change ‖rawH (u, 1)‖⁻¹ • rawH (u, 1) = (v 1).1
      rw [show rawH (u, 1) = (v 1).1 by dsimp only [rawH]; rw [hch1]; module, norm_eq_of_mem_sphere (v 1), inv_one, one_smul],
    fun i => ⟨(v (pt i.castSucc)).1, (v (pt i.succ)).1, rfl⟩,
    fun t => by
      let i : Fin N := segIdx t
      refine ⟨i, Submodule.smul_mem _ _ ?_⟩
      rw [show rawH (1, t) = chord t by simp [rawH], hchord_eq i t (hseg_idx t).1 (hseg_idx t).2]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩

/-- Any two paths with the same endpoints on the unit sphere `S(E)` (`3 ≤ finrank ℝ E`) are
continuously homotopic rel endpoints (via PL approximation + stereographic projection). -/
lemma sphere_homotopic_rel_endpoints {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hD : 3 ≤ Module.finrank ℝ E)
    (v₁ v₂ : C(unitInterval, Metric.sphere (0 : E) 1)) (h0 : v₁ 0 = v₂ 0) (h1 : v₁ 1 = v₂ 1) :
    ∃ H : C(unitInterval × unitInterval, Metric.sphere (0 : E) 1),
      (∀ t, H (0, t) = v₁ t) ∧ (∀ t, H (1, t) = v₂ t) ∧ (∀ u, H (u, 0) = v₁ 0) ∧ (∀ u, H (u, 1) = v₁ 1) := by
  obtain ⟨N₁, v₁PL, H₁, W₁, hH₁0, hH₁1, hH₁L, hH₁R, hW₁_span, hv₁_mem⟩ := sphere_homotopic_pl v₁
  obtain ⟨N₂, v₂PL, H₂, W₂, hH₂0, hH₂1, hH₂L, hH₂R, hW₂_span, hv₂_mem⟩ := sphere_homotopic_pl v₂
  let W : Fin N₁ ⊕ Fin N₂ → Submodule ℝ E := Sum.elim W₁ W₂
  have hW_prop : ∀ j ∈ (Finset.univ : Finset (Fin N₁ ⊕ Fin N₂)), W j ≠ ⊤ := fun j _ htop => by
    have hle : Module.finrank ℝ (W j) ≤ 2 := by
      have hsp : ∃ a b : E, W j = Submodule.span ℝ ({a, b} : Set E) := by cases j with | inl i => exact hW₁_span i | inr i => exact hW₂_span i
      rcases hsp with ⟨a, b, hEq⟩; rw [hEq]
      calc Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set E))
          ≤ (({a, b} : Set E).toFinset).card := finrank_span_le_card _
        _ ≤ 2 := by simpa using Finset.card_le_two (a := a) (b := b)
    rw [htop, finrank_top] at hle; omega
  obtain ⟨p, hp_avoid⟩ := exists_unit_avoid_submodules hD Finset.univ W hW_prop
  have hp_ne₁ : ∀ t, v₁PL t ≠ p := fun t h => by obtain ⟨i, hi⟩ := hv₁_mem t; exact hp_avoid (Sum.inl i) (Finset.mem_univ _) (h ▸ hi)
  have hp_ne₂ : ∀ t, v₂PL t ≠ p := fun t h => by obtain ⟨i, hi⟩ := hv₂_mem t; exact hp_avoid (Sum.inr i) (Finset.mem_univ _) (h ▸ hi)
  have hinner_lt : ∀ x : Metric.sphere (0 : E) 1, x ≠ p → ⟪x.1, p.1⟫ < 1 := fun x hne => by
    have hsq : 0 < ‖x.1 - p.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hne (Subtype.ext h)))
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere p] at hsq; linarith
  let σ : Metric.sphere (0 : E) 1 → E := fun x => (1 - ⟪x.1, p.1⟫)⁻¹ • (x.1 - ⟪x.1, p.1⟫ • p.1)
  have hσ_orth : ∀ x : Metric.sphere (0 : E) 1, ⟪σ x, p.1⟫ = 0 := fun x => by
    dsimp only [σ]; rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p]; ring
  let σInvRaw : E → E := fun w => (‖w‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • w + (‖w‖ ^ 2 - 1) • p.1)
  have hσInv_norm : ∀ w : E, ⟪w, p.1⟫ = 0 → ‖σInvRaw w‖ = 1 := fun w hw => by
    have hpos : 0 < ‖w‖ ^ 2 + 1 := by positivity
    have hsq : ‖(2 : ℝ) • w + (‖w‖ ^ 2 - 1) • p.1‖ ^ 2 = (‖w‖ ^ 2 + 1) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs,
        norm_eq_of_mem_sphere p, mul_one, sq_abs, real_inner_smul_left, real_inner_smul_right, hw]; ring
    have hnorm : ‖(2 : ℝ) • w + (‖w‖ ^ 2 - 1) • p.1‖ = ‖w‖ ^ 2 + 1 := by nlinarith [norm_nonneg ((2 : ℝ) • w + (‖w‖ ^ 2 - 1) • p.1)]
    dsimp only [σInvRaw]; rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, hnorm, inv_mul_cancel₀ hpos.ne']
  have hσ_inv : ∀ x : Metric.sphere (0 : E) 1, x ≠ p → σInvRaw (σ x) = x.1 := fun x hne => by
    set a := ⟪x.1, p.1⟫; have ha1 : 0 < 1 - a := sub_pos.mpr (hinner_lt x hne); set y := x.1 - a • p.1
    have hy_sq : ‖y‖ ^ 2 = 1 - a ^ 2 := by
      dsimp only [y]; rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_smul, Real.norm_eq_abs,
        norm_eq_of_mem_sphere p, mul_one, real_inner_smul_right, sq_abs]; ring
    have hw_sq : ‖σ x‖ ^ 2 = (1 + a) / (1 - a) := by
      change ‖(1 - a)⁻¹ • y‖ ^ 2 = _; rw [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg ha1.le, hy_sq]; field_simp [ha1.ne']; ring
    dsimp only [σInvRaw]; rw [show ‖σ x‖ ^ 2 + 1 = 2 / (1 - a) by rw [hw_sq]; field_simp [ha1.ne']; ring,
      show ‖σ x‖ ^ 2 - 1 = 2 * a / (1 - a) by rw [hw_sq]; field_simp [ha1.ne']; ring]
    change (2 / (1 - a))⁻¹ • ((2 : ℝ) • ((1 - a)⁻¹ • y) + (2 * a / (1 - a)) • p.1) = x.1
    rw [smul_add, smul_smul, smul_smul, smul_smul, show (2 / (1 - a))⁻¹ * 2 * (1 - a)⁻¹ = 1 by field_simp [ha1.ne'],
      show (2 / (1 - a))⁻¹ * (2 * a / (1 - a)) = a by field_simp [ha1.ne'], one_smul]; dsimp only [y]; abel
  let wMid : unitInterval × unitInterval → E := fun q => (1 - q.1.1) • σ (v₁PL q.2) + q.1.1 • σ (v₂PL q.2)
  have hwMid_orth : ∀ q, ⟪wMid q, p.1⟫ = 0 := fun q => by
    change ⟪(1 - q.1.1) • σ (v₁PL q.2) + q.1.1 • σ (v₂PL q.2), p.1⟫ = 0
    rw [inner_add_left, real_inner_smul_left (σ (v₁PL q.2)), real_inner_smul_left (σ (v₂PL q.2)),
      hσ_orth (v₁PL q.2), hσ_orth (v₂PL q.2)]; ring
  have hσ_cont : ∀ (u : C(unitInterval, Metric.sphere (0 : E) 1)), (∀ t, u t ≠ p) → Continuous (fun t => σ (u t)) := fun u hu =>
    ((continuous_const.sub ((continuous_subtype_val.comp u.continuous).inner continuous_const)).inv₀ fun t =>
      sub_ne_zero.mpr (hinner_lt _ (hu t)).ne').smul
      ((continuous_subtype_val.comp u.continuous).sub (((continuous_subtype_val.comp u.continuous).inner continuous_const).smul continuous_const))
  have hwMid_cont : Continuous wMid :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul ((hσ_cont v₁PL hp_ne₁).comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul ((hσ_cont v₂PL hp_ne₂).comp continuous_snd))
  have hσInv_cont : Continuous σInvRaw :=
    (((continuous_norm.pow 2).add continuous_const).inv₀ fun w => ne_of_gt (by positivity : (0 : ℝ) < ‖w‖ ^ 2 + 1)).smul
      ((continuous_const.smul continuous_id).add (((continuous_norm.pow 2).sub continuous_const).smul continuous_const))
  let Hmid : C(unitInterval × unitInterval, Metric.sphere (0 : E) 1) :=
    ⟨fun q => ⟨σInvRaw (wMid q), mem_sphere_zero_iff_norm.mpr (hσInv_norm (wMid q) (hwMid_orth q))⟩,
      (hσInv_cont.comp hwMid_cont).subtype_mk _⟩
  let piece1 : unitInterval × unitInterval → Metric.sphere (0 : E) 1 := fun q => H₁ (clampUnit (3 * q.1.1), q.2)
  let piece2 : unitInterval × unitInterval → Metric.sphere (0 : E) 1 := fun q => Hmid (clampUnit (3 * q.1.1 - 1), q.2)
  let piece3 : unitInterval × unitInterval → Metric.sphere (0 : E) 1 := fun q => H₂ (clampUnit (3 - 3 * q.1.1), q.2)
  let Hfun : unitInterval × unitInterval → Metric.sphere (0 : E) 1 := fun q =>
    if q.1.1 ≤ 1 / 3 then piece1 q else if q.1.1 ≤ 2 / 3 then piece2 q else piece3 q
  have hM0 : ∀ t, Hmid (0, t) = v₁PL t := fun t => Subtype.ext (by simpa [Hmid, wMid] using hσ_inv (v₁PL t) (hp_ne₁ t))
  have hM1 : ∀ t, Hmid (1, t) = v₂PL t := fun t => Subtype.ext (by simpa [Hmid, wMid] using hσ_inv (v₂PL t) (hp_ne₂ t))
  have hML : ∀ u, Hmid (u, 0) = v₁ 0 := fun u => Subtype.ext <| by
    have hv10 : v₁PL 0 = v₁ 0 := (hH₁1 0).symm.trans (hH₁L 1)
    have hv20 : v₂PL 0 = v₁ 0 := (hH₂1 0).symm.trans ((hH₂L 1).trans h0.symm)
    change σInvRaw (wMid (u, 0)) = (v₁ 0).1
    rw [show wMid (u, 0) = σ (v₁PL 0) by dsimp only [wMid]; rw [hv10, hv20]; module, hσ_inv (v₁PL 0) (hp_ne₁ 0), hv10]
  have hMR : ∀ u, Hmid (u, 1) = v₁ 1 := fun u => Subtype.ext <| by
    have hv11 : v₁PL 1 = v₁ 1 := (hH₁1 1).symm.trans (hH₁R 1)
    have hv21 : v₂PL 1 = v₁ 1 := (hH₂1 1).symm.trans ((hH₂R 1).trans h1.symm)
    change σInvRaw (wMid (u, 1)) = (v₁ 1).1
    rw [show wMid (u, 1) = σ (v₁PL 1) by dsimp only [wMid]; rw [hv11, hv21]; module, hσ_inv (v₁PL 1) (hp_ne₁ 1), hv11]
  have hp1_c : Continuous piece1 := H₁.continuous.comp ((continuous_clampUnit.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)
  have hp2_c : Continuous piece2 := Hmid.continuous.comp ((continuous_clampUnit.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk continuous_snd)
  have hp3_c : Continuous piece3 := H₂.continuous.comp ((continuous_clampUnit.comp (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).prodMk continuous_snd)
  have hH_cont : Continuous Hfun := by
    let A₁ : Set (unitInterval × unitInterval) := {q | q.1.1 ≤ 1 / 3}
    let A₂ : Set (unitInterval × unitInterval) := {q | 1 / 3 ≤ q.1.1 ∧ q.1.1 ≤ 2 / 3}
    let A₃ : Set (unitInterval × unitInterval) := {q | 2 / 3 ≤ q.1.1}
    have hcl1 : IsClosed A₁ := isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
    have hcl2 : IsClosed A₂ := (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)
    have hcl3 : IsClosed A₃ := isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
    have hun : (Set.univ : Set (unitInterval × unitInterval)) = A₁ ∪ (A₂ ∪ A₃) := (Set.eq_univ_of_forall fun q : unitInterval × unitInterval =>
      if h1 : q.1.1 ≤ 1 / 3 then Or.inl h1
      else if h2 : q.1.1 ≤ 2 / 3 then Or.inr (Or.inl ⟨le_of_not_ge h1, h2⟩)
      else Or.inr (Or.inr (le_of_not_ge h2))).symm
    rw [← continuousOn_univ, hun]
    refine continuousOn_union_closed hcl1 (hcl2.union hcl3) (hp1_c.continuousOn.congr fun q hq => if_pos hq)
      (continuousOn_union_closed hcl2 hcl3 (hp2_c.continuousOn.congr fun ⟨u, t⟩ hq => by
        dsimp only [Hfun]; split_ifs with h1 h2
        · change H₁ (clampUnit (3 * u.1), t) = Hmid (clampUnit (3 * u.1 - 1), t)
          rw [le_antisymm h1 hq.1, clampUnit_of_one_le (by norm_num), clampUnit_of_nonpos (by norm_num), hH₁1, hM0]
        · rfl
        · exact absurd hq.2 h2) (hp3_c.continuousOn.congr fun ⟨u, t⟩ hq => by
        dsimp only [Hfun]; split_ifs with h1 h2
        · exfalso; have hq' : (2 / 3 : ℝ) ≤ u.1 := hq; linarith
        · change Hmid (clampUnit (3 * u.1 - 1), t) = H₂ (clampUnit (3 - 3 * u.1), t)
          rw [le_antisymm h2 hq, clampUnit_of_one_le (by norm_num), clampUnit_of_one_le (by norm_num), hM1, hH₂1]
        · rfl))
  refine ⟨⟨Hfun, hH_cont⟩, fun t => by
      change (if (0 : ℝ) ≤ 1 / 3 then H₁ (clampUnit (3 * 0), t) else _) = v₁ t
      rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 3), clampUnit_of_nonpos (by norm_num), hH₁0],
    fun t => by
      change (if (1 : ℝ) ≤ 1 / 3 then piece1 (1, t) else if (1 : ℝ) ≤ 2 / 3 then piece2 (1, t) else H₂ (clampUnit (3 - 3 * 1), t)) = v₂ t
      rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 3), if_neg (by norm_num : ¬ (1 : ℝ) ≤ 2 / 3),
        clampUnit_of_nonpos (by norm_num), hH₂0],
    fun u => by
      change Hfun (u, 0) = v₁ 0; dsimp only [Hfun, piece1, piece2, piece3]
      split_ifs
      · exact hH₁L _
      · exact hML _
      · exact (hH₂L _).trans h0.symm,
    fun u => by
      change Hfun (u, 1) = v₁ 1; dsimp only [Hfun, piece1, piece2, piece3]
      split_ifs
      · exact hH₁R _
      · exact hMR _
      · exact (hH₂R _).trans h1.symm⟩

/-- Continuous 1-parameter family of odd (linear-isometry) maps on `S(E)` (`2 ≤ finrank ℝ E`)
rotating a prescribed unit vector `a` to any target unit vector `b`. -/
lemma sphere_antipodal_rotate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hD : 2 ≤ Module.finrank ℝ E)
    (a b : Metric.sphere (0 : E) 1) :
    ∃ Q : C(unitInterval × Metric.sphere (0 : E) 1, Metric.sphere (0 : E) 1),
      (∀ x, Q (0, x) = x) ∧ Q (1, a) = b ∧ ∀ u x, Q (u, -x) = -Q (u, x) := by
  have hex_c : ∃ (c : E) (θ : ℝ), ‖c‖ = 1 ∧ ⟪a.1, c⟫ = 0 ∧ b.1 = Real.cos θ • a.1 + Real.sin θ • c := by
    by_cases hpar : b.1 - ⟪b.1, a.1⟫ • a.1 = 0
    · have hne : (Submodule.span ℝ ({a.1} : Set E))ᗮ ≠ ⊥ := fun hbot => by
        have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({a.1} : Set E))
        rw [hbot, finrank_bot, add_zero] at hsum
        have ha0 : a.1 ≠ 0 := fun h => by have := norm_eq_of_mem_sphere a; rw [h, norm_zero] at this; norm_num at this
        have hle : Module.finrank ℝ (Submodule.span ℝ ({a.1} : Set E)) = 1 := finrank_span_singleton ha0
        omega
      obtain ⟨w, hw_mem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      let c := ‖w‖⁻¹ • w
      have hc_norm : ‖c‖ = 1 := by simp [c, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
      have hc_orth : ⟪a.1, c⟫ = 0 := by
        rw [real_inner_smul_right, hw_mem a.1 (Submodule.subset_span rfl), mul_zero]
      have hb_eq : b.1 = ⟪b.1, a.1⟫ • a.1 := sub_eq_zero.mp hpar
      have habs : |⟪b.1, a.1⟫| = 1 := by
        have h := congrArg norm hb_eq; rw [norm_eq_of_mem_sphere b, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere a, mul_one] at h; exact h.symm
      rcases abs_eq zero_le_one |>.mp habs with h1 | hm1
      · exact ⟨c, 0, hc_norm, hc_orth, by rw [hb_eq, h1]; simp⟩
      · exact ⟨c, Real.pi, hc_norm, hc_orth, by rw [hb_eq, hm1]; simp⟩
    · set y := b.1 - ⟪b.1, a.1⟫ • a.1; let c := ‖y‖⁻¹ • y
      have hc_norm : ‖c‖ = 1 := by simp [c, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hpar)]
      have hc_orth : ⟪a.1, c⟫ = 0 := by
        dsimp only [c, y]; rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere a, real_inner_comm a.1 b.1]; ring
      have hsq : ⟪b.1, a.1⟫ ^ 2 + ‖y‖ ^ 2 = 1 := by
        dsimp only [y]; rw [norm_sub_sq_real, norm_eq_of_mem_sphere b, norm_smul, Real.norm_eq_abs,
          norm_eq_of_mem_sphere a, mul_one, real_inner_smul_right, sq_abs]; ring
      have hba_le : |⟪b.1, a.1⟫| ≤ 1 := by
        simpa [norm_eq_of_mem_sphere a, norm_eq_of_mem_sphere b] using abs_real_inner_le_norm b.1 a.1
      let θ := Real.arccos ⟪b.1, a.1⟫
      have hcos : Real.cos θ = ⟪b.1, a.1⟫ := Real.cos_arccos (abs_le.mp hba_le).1 (abs_le.mp hba_le).2
      have hsin : Real.sin θ = ‖y‖ := by
        rw [Real.sin_arccos, show 1 - ⟪b.1, a.1⟫ ^ 2 = ‖y‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg y)]
      refine ⟨c, θ, hc_norm, hc_orth, ?_⟩
      rw [hcos, hsin]; dsimp only [c]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hpar), one_smul]; dsimp only [y]; abel
  obtain ⟨c, θ, hc_norm, hc_orth, hb_eq⟩ := hex_c
  let rotVec : ℝ → E → E := fun φ x =>
    x + (Real.cos φ - 1) • (⟪x, a.1⟫ • a.1 + ⟪x, c⟫ • c) + Real.sin φ • (⟪x, a.1⟫ • c - ⟪x, c⟫ • a.1)
  have hrot_norm : ∀ φ x, ‖rotVec φ x‖ = ‖x‖ := fun φ x => by
    have hsq : ‖rotVec φ x‖ ^ 2 = ‖x‖ ^ 2 := by
      have ha1 : ⟪a.1, a.1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere a]; norm_num
      have hc1 : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc_norm]; norm_num
      have hca : ⟪c, a.1⟫ = 0 := by rw [real_inner_comm]; exact hc_orth
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; dsimp only [rotVec]
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, ha1, hc1, hc_orth, hca, real_inner_comm a.1 x, real_inner_comm c x]
      nlinarith [Real.cos_sq_add_sin_sq φ]
    nlinarith [norm_nonneg (rotVec φ x), norm_nonneg x]
  have hrot_cont : Continuous (fun q : unitInterval × Metric.sphere (0 : E) 1 => rotVec (q.1.1 * θ) q.2.1) := by
    have hφ : Continuous (fun q : unitInterval × Metric.sphere (0 : E) 1 => q.1.1 * θ) :=
      (continuous_subtype_val.comp continuous_fst).mul continuous_const
    have hx : Continuous (fun q : unitInterval × Metric.sphere (0 : E) 1 => q.2.1) :=
      continuous_subtype_val.comp continuous_snd
    exact (hx.add (((Real.continuous_cos.comp hφ).sub continuous_const).smul
      (((hx.inner continuous_const).smul continuous_const).add ((hx.inner continuous_const).smul continuous_const)))).add
      ((Real.continuous_sin.comp hφ).smul
        (((hx.inner continuous_const).smul continuous_const).sub ((hx.inner continuous_const).smul continuous_const)))
  refine ⟨⟨fun q => ⟨rotVec (q.1.1 * θ) q.2.1, mem_sphere_zero_iff_norm.mpr (by rw [hrot_norm, norm_eq_of_mem_sphere q.2])⟩,
      hrot_cont.subtype_mk _⟩,
    fun x => Subtype.ext (by simp [rotVec]),
    Subtype.ext <| by
      change rotVec (1 * θ) a.1 = b.1; rw [one_mul, hb_eq]; dsimp only [rotVec]
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere a, hc_orth]; simp; module,
    fun u x => Subtype.ext <| by
      change rotVec (u.1 * θ) (-x.1) = -(rotVec (u.1 * θ) x.1)
      dsimp only [rotVec]; simp only [inner_neg_left, neg_smul]; module⟩

end SphereSimplyConnected

end SymmetryPhysics.Topology.GeometricBordism.Theta
