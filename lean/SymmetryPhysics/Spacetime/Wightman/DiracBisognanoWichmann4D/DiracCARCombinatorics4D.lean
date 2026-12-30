/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracHilbertAlg4D

/-!
# Polymorphic CAR Monomial Combinatorics & Abstract Tomita/Haag Helpers

Polymorphic Hilbert-space operator-algebra lemmas used to prove the full CAR and von Neumann
Bisognano–Wichmann theorem and twisted Haag wedge duality:

1. **Ordered CAR Products (`hilbertProd`):**
   Associativity, adjoint reversal, CAR annihilation/creation anticommutation identities, and
   list-sum representations of `IsHilbertAlg` elements.
2. **Modular Induction Step (`hilbert_carProd_step_cancel`, `hilbert_list_sum_delta_eq`):**
   Exact cancellation of the `(-1)^n` annihilation/creation anticommutator terms when propagating
   `J · Δ^{1/2}(B(L) Ω) = B(L.reverse) Ω` and linear combinations thereof.
3. **Abstract Tomita Bisognano–Wichmann & Twisted Haag Duality Engine:**
   Polymorphic proofs of `dom(Δ^{±1/2})` membership for commutants, graph-closure equality
   `closure(S_{𝒜}) = closure(S_{ℛ}) = graph(J · Δ^{1/2})`, and full twisted Haag wedge duality
   `ℛ_R' = Z ℛ_L Z*` and `ℛ_L' = Z ℛ_R Z*`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open scoped Classical InnerProductSpace

noncomputable section

/-- Ordered product `B(h₀) ∘ B(h₁) ∘ ⋯ ∘ B(h_{n-1})` in `B(H)`. -/
def hilbertProd {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (B : ι → H →L[ℂ] H) : List ι → (H →L[ℂ] H)
  | [] => ContinuousLinearMap.id ℂ H
  | h :: L => (B h).comp (hilbertProd B L)

lemma hilbertProd_append {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (B : ι → H →L[ℂ] H) (L₁ L₂ : List ι) :
    hilbertProd B (L₁ ++ L₂) = (hilbertProd B L₁).comp (hilbertProd B L₂) := by
  induction L₁ with
  | nil => exact ContinuousLinearMap.ext fun _ => rfl
  | cons h L ih => simp only [List.cons_append, hilbertProd, ih, ContinuousLinearMap.comp_assoc]

lemma hilbertProd_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} (B : ι → H →L[ℂ] H) (hB : ∀ h, (B h).adjoint = B h) (L : List ι) :
    (hilbertProd B L).adjoint = hilbertProd B L.reverse := by
  induction L with
  | nil => exact ContinuousLinearMap.adjoint_id
  | cons h L ih =>
    simp only [hilbertProd, ContinuousLinearMap.adjoint_comp, hB h, ih, List.reverse_cons, hilbertProd_append]
    rfl

lemma hilbert_parity_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : H →ₗᵢ[ℂ] H) (B : H →L[ℂ] H) (x : H) (k : ℕ)
    (hanti : P (B x) = -(B (P x))) (hx : P x = ((-1 : ℂ) ^ k) • x) :
    P (B x) = ((-1 : ℂ) ^ (k + 1)) • B x := by
  rw [hanti, hx, map_smul, pow_succ]; module

lemma hilbert_annihil_comp_prod {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (a c B : ι → H →L[ℂ] H) (hB_def : ∀ x, B x = a x + c x) (ip : ι → ι → ℂ)
    (haa : ∀ h₁ h₂, (a h₁).comp (a h₂) + (a h₂).comp (a h₁) = 0)
    (hac : ∀ h₁ h₂, (a h₁).comp (c h₂) + (c h₂).comp (a h₁) = ip h₁ h₂ • ContinuousLinearMap.id ℂ H)
    (h : ι) (L : List ι) :
    (a h).comp (hilbertProd B L) - ((-1 : ℂ) ^ L.length) • (hilbertProd B L).comp (a h) =
      ∑ i : Fin L.length, ((-1 : ℂ) ^ (i : ℕ) * ip h (L.get i)) • hilbertProd B (L.eraseIdx i) := by
  have hanti (h₀ : ι) : (a h).comp (B h₀) + (B h₀).comp (a h) = ip h h₀ • ContinuousLinearMap.id ℂ H := by
    rw [hB_def h₀, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
    calc (a h).comp (a h₀) + (a h).comp (c h₀) + ((a h₀).comp (a h) + (c h₀).comp (a h))
        = ((a h).comp (a h₀) + (a h₀).comp (a h)) + ((a h).comp (c h₀) + (c h₀).comp (a h)) := by abel
      _ = ip h h₀ • ContinuousLinearMap.id ℂ H := by rw [haa h h₀, hac h h₀, zero_add]
  induction L with
  | nil => simp [hilbertProd]
  | cons h₀ L ih =>
    simp only [List.length_cons, hilbertProd, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul,
      List.get_eq_getElem, List.getElem_cons_zero, List.eraseIdx_zero, List.tail_cons,
      Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ]
    have hL : (B h₀).comp ((a h).comp (hilbertProd B L) -
          ((-1 : ℂ) ^ L.length) • (hilbertProd B L).comp (a h)) =
        ∑ j : Fin L.length, ((-1 : ℂ) ^ (j : ℕ) * ip h L[j.val]) •
          (B h₀).comp (hilbertProd B (L.eraseIdx j)) := by
      rw [ih, ContinuousLinearMap.comp_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ContinuousLinearMap.comp_smul]; rfl
    have hstep1 : (a h).comp ((B h₀).comp (hilbertProd B L)) -
          ((-1 : ℂ) ^ (L.length + 1)) • ((B h₀).comp (hilbertProd B L)).comp (a h) =
        ((a h).comp (B h₀) + (B h₀).comp (a h)).comp (hilbertProd B L) -
        (B h₀).comp ((a h).comp (hilbertProd B L) -
          ((-1 : ℂ) ^ L.length) • (hilbertProd B L).comp (a h)) := by
      refine ContinuousLinearMap.ext fun x => ?_
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
        smul_apply, map_sub, map_smul, pow_succ]
      module
    rw [hstep1, hanti h₀, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, hL, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ, ← neg_smul]; congr 1; ring

lemma hilbert_prod_reverse_comp_create {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} (a c B : ι → H →L[ℂ] H) (hB_def : ∀ x, B x = a x + c x) (ip : ι → ι → ℂ)
    (hca : ∀ h, (a h).adjoint = c h) (hB : ∀ h, (B h).adjoint = B h)
    (hip : ∀ h₁ h₂, starRingEnd ℂ (ip h₁ h₂) = ip h₂ h₁)
    (haa : ∀ h₁ h₂, (a h₁).comp (a h₂) + (a h₂).comp (a h₁) = 0)
    (hac : ∀ h₁ h₂, (a h₁).comp (c h₂) + (c h₂).comp (a h₁) = ip h₁ h₂ • ContinuousLinearMap.id ℂ H)
    (h : ι) (L : List ι) :
    (hilbertProd B L.reverse).comp (c h) - ((-1 : ℂ) ^ L.length) • (c h).comp (hilbertProd B L.reverse) =
      ∑ i : Fin L.length, ((-1 : ℂ) ^ (i : ℕ) * ip (L.get i) h) • hilbertProd B (L.eraseIdx i).reverse := by
  have hadj := congr_arg ContinuousLinearMap.adjoint (hilbert_annihil_comp_prod a c B hB_def ip haa hac h L)
  rw [map_sub, ContinuousLinearMap.adjoint_comp, hca h, hilbertProd_adjoint B hB,
    map_smulₛₗ, ContinuousLinearMap.adjoint_comp, hca h, hilbertProd_adjoint B hB, map_sum] at hadj
  have hpow : starRingEnd ℂ ((-1 : ℂ) ^ L.length) = (-1 : ℂ) ^ L.length := by simp
  rw [hpow] at hadj; rw [hadj]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ, hilbertProd_adjoint B hB, map_mul, map_pow, map_neg, map_one, hip]

lemma hilbert_list_sum_ops {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (B : ι → H →L[ℂ] H) :
    (ContinuousLinearMap.id ℂ H = (([(1, [])] : List (ℂ × List ι)).map fun p => p.1 • hilbertProd B p.2).sum) ∧
    (∀ h : ι, B h = (([(1, [h])] : List (ℂ × List ι)).map fun p => p.1 • hilbertProd B p.2).sum) ∧
    (∀ (M₁ M₂ : List (ℂ × List ι)),
      (M₁.map fun p => p.1 • hilbertProd B p.2).sum + (M₂.map fun p => p.1 • hilbertProd B p.2).sum =
        ((M₁ ++ M₂).map fun p => p.1 • hilbertProd B p.2).sum) ∧
    (∀ (c : ℂ) (M : List (ℂ × List ι)),
      c • (M.map fun p => p.1 • hilbertProd B p.2).sum =
        ((M.map fun p => (c * p.1, p.2)).map fun p => p.1 • hilbertProd B p.2).sum) ∧
    (∀ (M₁ M₂ : List (ℂ × List ι)),
      ((M₁.map fun p => p.1 • hilbertProd B p.2).sum).comp (M₂.map fun p => p.1 • hilbertProd B p.2).sum =
        ((M₁.flatMap fun p => M₂.map fun q => (p.1 * q.1, p.2 ++ q.2)).map fun p => p.1 • hilbertProd B p.2).sum) := by
  refine ⟨by simp [hilbertProd], fun h => ContinuousLinearMap.ext fun x => by simp [hilbertProd],
    fun M₁ M₂ => by rw [List.map_append, List.sum_append], fun c M => ?_, fun M₁ M₂ => ?_⟩
  · induction M with
    | nil => simp
    | cons p ps ih => simp [smul_add, mul_smul, ih]
  · induction M₁ with
    | nil => exact ContinuousLinearMap.ext fun x => by simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
        ContinuousLinearMap.add_comp, ih]
      congr 1; clear ih; induction M₂ with
      | nil => exact ContinuousLinearMap.ext fun x => by simp
      | cons q qs ih2 =>
        simp only [List.map_cons, List.sum_cons, ContinuousLinearMap.comp_add, ih2]
        congr 1
        rw [hilbertProd_append, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]

lemma hilbert_isHilbertAlg_list_rep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (B : ι → H →L[ℂ] H) (K : Set ι) {T : H →L[ℂ] H} (hT : IsHilbertAlg (B '' K) T) :
    ∃ M : List (ℂ × List ι), (∀ p ∈ M, ∀ h ∈ p.2, h ∈ K) ∧
      T = (M.map fun p => p.1 • hilbertProd B p.2).sum := by
  have hLops := hilbert_list_sum_ops B
  induction hT with
  | id => exact ⟨[(1, [])], fun p hp h hh => (by rcases List.mem_singleton.mp hp with rfl; cases hh), hLops.1⟩
  | gen h =>
    rcases h with ⟨x, hx, rfl⟩
    exact ⟨[(1, [x])], fun p hp y hy => (by
      rcases List.mem_singleton.mp hp with rfl; rcases List.mem_singleton.mp hy with rfl; exact hx), hLops.2.1 x⟩
  | add _ _ ih1 ih2 =>
    rcases ih1 with ⟨M₁, hM₁, rfl⟩; rcases ih2 with ⟨M₂, hM₂, rfl⟩
    exact ⟨M₁ ++ M₂, fun p hp => (List.mem_append.mp hp).elim (hM₁ p) (hM₂ p), hLops.2.2.1 M₁ M₂⟩
  | smul c _ ih1 =>
    rcases ih1 with ⟨M, hM, rfl⟩
    exact ⟨M.map fun p => (c * p.1, p.2), fun p hp => (by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hM q hq),
      hLops.2.2.2.1 c M⟩
  | comp _ _ ih1 ih2 =>
    rcases ih1 with ⟨M₁, hM₁, rfl⟩; rcases ih2 with ⟨M₂, hM₂, rfl⟩
    exact ⟨M₁.flatMap fun p => M₂.map fun q => (p.1 * q.1, p.2 ++ q.2), fun r hr h hh => (by
      rcases List.mem_flatMap.mp hr with ⟨p, hp, hr'⟩; rcases List.mem_map.mp hr' with ⟨q, hq, rfl⟩
      exact (List.mem_append.mp hh).elim (hM₁ p hp h) (hM₂ q hq h)), hLops.2.2.2.2 M₁ M₂⟩

lemma hilbert_alg_delta_of_prod {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) (J : H ≃ₗᵢ⋆[ℂ] H)
    (B : ι → H →L[ℂ] H) (hB : ∀ h, (B h).adjoint = B h) (K : Set ι) (Ω : H)
    (hprod : ∀ L : List ι, (∀ h ∈ L, h ∈ K) →
      ∃ hdom : hilbertProd B L Ω ∈ D, J (T ⟨hilbertProd B L Ω, hdom⟩) = hilbertProd B L.reverse Ω)
    {A : H →L[ℂ] H} (hA : IsHilbertAlg (B '' K) A) :
    ∃ hdom : A Ω ∈ D, J (T ⟨A Ω, hdom⟩) = A.adjoint Ω := by
  obtain ⟨M, hM, rfl⟩ := hilbert_isHilbertAlg_list_rep B K hA
  clear hA
  induction M with
  | nil =>
    refine ⟨D.zero_mem, ?_⟩
    have hz : (⟨0, D.zero_mem⟩ : D) = 0 := Subtype.ext rfl
    simp [hz]
  | cons p ps ih =>
    obtain ⟨hp_d, hp_eq⟩ := hprod p.2 (hM p List.mem_cons_self)
    obtain ⟨hps_d, hps_eq⟩ := ih fun q hq => hM q (List.mem_cons_of_mem p hq)
    simp only [List.map_cons, List.sum_cons]
    have hdom : ((p.1 • hilbertProd B p.2 + (ps.map fun q => q.1 • hilbertProd B q.2).sum) Ω) ∈ D :=
      D.add_mem (D.smul_mem p.1 hp_d) hps_d
    refine ⟨hdom, ?_⟩
    have hsub : (⟨(p.1 • hilbertProd B p.2 + (ps.map fun q => q.1 • hilbertProd B q.2).sum) Ω, hdom⟩ : D) =
        p.1 • ⟨hilbertProd B p.2 Ω, hp_d⟩ + ⟨(ps.map fun q => q.1 • hilbertProd B q.2).sum Ω, hps_d⟩ :=
      Subtype.ext rfl
    rw [hsub, map_add, map_smul, map_add, map_smulₛₗ, hp_eq, hps_eq,
      map_add, map_smulₛₗ, hilbertProd_adjoint B hB p.2, add_apply, smul_apply]

lemma hilbert_carProd_step_cancel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) (J : H ≃ₗᵢ⋆[ℂ] H) (P : H →ₗᵢ[ℂ] H)
    (a c B : ι → H →L[ℂ] H) (hB_def : ∀ x, B x = a x + c x) (ip : ι → ι → ℂ)
    (hca : ∀ h, (a h).adjoint = c h) (hB : ∀ h, (B h).adjoint = B h)
    (hip : ∀ h₁ h₂, starRingEnd ℂ (ip h₁ h₂) = ip h₂ h₁)
    (haa : ∀ h₁ h₂, (a h₁).comp (a h₂) + (a h₂).comp (a h₁) = 0)
    (hac : ∀ h₁ h₂, (a h₁).comp (c h₂) + (c h₂).comp (a h₁) = ip h₁ h₂ • ContinuousLinearMap.id ℂ H)
    (Ω : H) (h : ι) (L : List ι) (ha_vac : a h Ω = 0)
    (hL_d : hilbertProd B L Ω ∈ D)
    (hL_eq : J (T ⟨hilbertProd B L Ω, hL_d⟩) = hilbertProd B L.reverse Ω)
    (hcr_d : c h (hilbertProd B L Ω) ∈ D)
    (hcr_eq : J (T ⟨c h (hilbertProd B L Ω), hcr_d⟩) =
      c h (P (J (T ⟨hilbertProd B L Ω, hL_d⟩))))
    (hP_rev : P (hilbertProd B L.reverse Ω) = ((-1 : ℂ) ^ L.length) • hilbertProd B L.reverse Ω)
    (hE_d : ∀ i : Fin L.length, hilbertProd B (L.eraseIdx i) Ω ∈ D)
    (hE_eq : ∀ i : Fin L.length,
      J (T ⟨hilbertProd B (L.eraseIdx i) Ω, hE_d i⟩) = hilbertProd B (L.eraseIdx i).reverse Ω) :
    ∃ hdom : hilbertProd B (h :: L) Ω ∈ D,
      J (T ⟨hilbertProd B (h :: L) Ω, hdom⟩) = hilbertProd B (h :: L).reverse Ω := by
  have hann_eq : a h (hilbertProd B L Ω) =
      ∑ i : Fin L.length, ((-1 : ℂ) ^ (i : ℕ) * ip h (L.get i)) • hilbertProd B (L.eraseIdx i) Ω := by
    have h1 := congr_arg (fun X : H →L[ℂ] H => X Ω) (hilbert_annihil_comp_prod a c B hB_def ip haa hac h L)
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, FunLike.coe_sum, Finset.sum_apply,
      ha_vac, map_zero, smul_zero, sub_zero] at h1
    exact h1
  have hann_d : a h (hilbertProd B L Ω) ∈ D := by
    rw [hann_eq]; exact D.sum_mem fun i _ => D.smul_mem _ (hE_d i)
  have htot_eq : hilbertProd B (h :: L) Ω = a h (hilbertProd B L Ω) + c h (hilbertProd B L Ω) := by
    change B h (hilbertProd B L Ω) = _; rw [hB_def h]; rfl
  have htot_d : hilbertProd B (h :: L) Ω ∈ D := htot_eq ▸ D.add_mem hann_d hcr_d
  refine ⟨htot_d, ?_⟩
  have hsub : (⟨hilbertProd B (h :: L) Ω, htot_d⟩ : D) =
      ⟨a h (hilbertProd B L Ω), hann_d⟩ + ⟨c h (hilbertProd B L Ω), hcr_d⟩ := Subtype.ext htot_eq
  have hsub_ann : (⟨a h (hilbertProd B L Ω), hann_d⟩ : D) =
      ∑ i : Fin L.length, ((-1 : ℂ) ^ (i : ℕ) * ip h (L.get i)) • ⟨hilbertProd B (L.eraseIdx i) Ω, hE_d i⟩ :=
    Subtype.ext (by simp [hann_eq])
  rw [hsub, map_add, map_add, hsub_ann, map_sum, map_sum, hcr_eq, hL_eq, hP_rev, map_smul]
  have hsum_eq : (∑ i : Fin L.length, J (T (((-1 : ℂ) ^ (i : ℕ) * ip h (L.get i)) •
        ⟨hilbertProd B (L.eraseIdx i) Ω, hE_d i⟩))) =
      ∑ i : Fin L.length, ((-1 : ℂ) ^ (i : ℕ) * ip (L.get i) h) • hilbertProd B (L.eraseIdx i).reverse Ω :=
    Finset.sum_congr rfl fun i _ => by
      rw [map_smul, map_smulₛₗ, hE_eq i, map_mul, map_pow, map_neg, map_one, hip]
  rw [hsum_eq]
  have h2 := congr_arg (fun X : H →L[ℂ] H => X Ω) (hilbert_prod_reverse_comp_create a c B hB_def ip hca hB hip haa hac h L)
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    smul_apply, FunLike.coe_sum, Finset.sum_apply] at h2
  rw [← h2, sub_add_cancel]
  have hBvac : c h Ω = B h Ω := by rw [hB_def h]; change c h Ω = a h Ω + c h Ω; rw [ha_vac, zero_add]
  rw [hBvac, List.reverse_cons, hilbertProd_append]; rfl

lemma hilbert_carProd_delta_all {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) (J : H ≃ₗᵢ⋆[ℂ] H) (P : H →ₗᵢ[ℂ] H)
    (a c B : ι → H →L[ℂ] H) (hB_def : ∀ x v, B x v = a x v + c x v) (ip : ι → ι → ℂ)
    (hca : ∀ h, (a h).adjoint = c h) (hB : ∀ h, (B h).adjoint = B h)
    (hip : ∀ h₁ h₂, starRingEnd ℂ (ip h₁ h₂) = ip h₂ h₁)
    (haa : ∀ h₁ h₂ v, a h₁ (a h₂ v) + a h₂ (a h₁ v) = 0)
    (hac : ∀ h₁ h₂ v, a h₁ (c h₂ v) + c h₂ (a h₁ v) = ip h₁ h₂ • v)
    (Ω : H) (K : Set ι)
    (hvac : ∃ hdom : Ω ∈ D, J (T ⟨Ω, hdom⟩) = Ω)
    (ha_vac : ∀ h : ι, a h Ω = 0)
    (hP_prod : ∀ L : List ι, P (hilbertProd B L Ω) = ((-1 : ℂ) ^ L.length) • hilbertProd B L Ω)
    (hcr : ∀ {h : ι} {Φ : H}, h ∈ K → (hΦ : Φ ∈ D) →
      ∃ hcr_d : c h Φ ∈ D, J (T ⟨c h Φ, hcr_d⟩) = c h (P (J (T ⟨Φ, hΦ⟩))))
    (L : List ι) (hL : ∀ h ∈ L, h ∈ K) :
    ∃ hdom : hilbertProd B L Ω ∈ D, J (T ⟨hilbertProd B L Ω, hdom⟩) = hilbertProd B L.reverse Ω := by
  have hB_def' (x : ι) : B x = a x + c x := ContinuousLinearMap.ext (hB_def x)
  have haa' (h₁ h₂ : ι) : (a h₁).comp (a h₂) + (a h₂).comp (a h₁) = 0 :=
    ContinuousLinearMap.ext (haa h₁ h₂)
  have hac' (h₁ h₂ : ι) : (a h₁).comp (c h₂) + (c h₂).comp (a h₁) = ip h₁ h₂ • ContinuousLinearMap.id ℂ H :=
    ContinuousLinearMap.ext (hac h₁ h₂)
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | h n ih =>
    cases L with
    | nil => exact hvac
    | cons h L' =>
      have hh : h ∈ K := hL h List.mem_cons_self
      have hL' : ∀ x ∈ L', x ∈ K := fun x hx => hL x (List.mem_cons_of_mem h hx)
      obtain ⟨hL'_d, hL'_eq⟩ := ih L'.length (by rw [← hn]; simp) L' hL' rfl
      obtain ⟨hcr_d, hcr_eq⟩ := hcr hh hL'_d
      have herase (i : Fin L'.length) :=
        ih (L'.eraseIdx i).length (by rw [List.length_eraseIdx_of_lt i.isLt, ← hn]; simp)
          (L'.eraseIdx i) (fun x hx => hL' x (List.mem_of_mem_eraseIdx hx)) rfl
      choose hE_d hE_eq using herase
      have hP_rev : P (hilbertProd B L'.reverse Ω) = ((-1 : ℂ) ^ L'.length) • hilbertProd B L'.reverse Ω := by
        simpa [List.length_reverse] using hP_prod L'.reverse
      exact hilbert_carProd_step_cancel T J P a c B hB_def' ip hca hB hip haa' hac' Ω h L' (ha_vac h)
        hL'_d hL'_eq hcr_d hcr_eq hP_rev hE_d hE_eq

lemma hilbert_conjJ_boost_conjJ_vac {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : H ≃ₗᵢ⋆[ℂ] H) (U : ℝ → H ≃ₗᵢ[ℂ] H) (hJ : ∀ x, J (J x) = x)
    (hcomm : ∀ t x, J (U t x) = U t (J x)) (Ω : H) (hJΩ : J Ω = Ω) (hUΩ : ∀ t, U t Ω = Ω)
    (t : ℝ) (B : H →L[ℂ] H) {Φ : H} (hB : B Ω = Φ) :
    J (U t (J (B (J (U (-t) (J Ω)))))) = U t Φ := by
  rw [hJΩ, hUΩ, hJΩ, hB, hcomm, hJ]

lemma hilbert_commutant_delta_of_core {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) (J : H ≃ₗᵢ⋆[ℂ] H)
    (hJ : ∀ x, J (J x) = x) (hJ_inner : ∀ x y, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (Ω : H) (hJΩ : J Ω = Ω)
    (conjJ : (H →L[ℂ] H) → (H →L[ℂ] H)) (hconjJ : ∀ X x, conjJ X x = J (X (J x)))
    (hconjJ_adj : ∀ X, (conjJ X).adjoint = conjJ X.adjoint)
    (𝒜_R 𝒜_L : Set (H →L[ℂ] H)) (hJ_maps : ∀ B ∈ 𝒜_R, conjJ B ∈ 𝒜_L)
    (V : Submodule ℂ H) (hV_carrier : ∀ x, x ∈ V ↔ ∃ B ∈ 𝒜_R, B Ω = x)
    (hR_act : ∀ B ∈ 𝒜_R, ∃ hdom : B Ω ∈ D, J (T ⟨B Ω, hdom⟩) = B.adjoint Ω)
    (hsub : V ≤ D)
    (hcore : closure { p : H × H | ∃ h : p.1 ∈ V, T ⟨p.1, hsub h⟩ = p.2 } =
      { p : H × H | ∃ h : p.1 ∈ D, T ⟨p.1, h⟩ = p.2 })
    (hsa : ∀ {x y : H}, (∀ u : D, ⟪T u, x⟫_ℂ = ⟪u.1, y⟫_ℂ) → ∃ hx : x ∈ D, T ⟨x, hx⟩ = y)
    {A : H →L[ℂ] H} (hA : A ∈ hilbertOpCommutant 𝒜_L) :
    ∃ hdom : A Ω ∈ D, J (T ⟨A Ω, hdom⟩) = A.adjoint Ω := by
  have hcore_eq : ∀ Φ : H, (hΦ : Φ ∈ V) → ⟪T ⟨Φ, hsub hΦ⟩, A Ω⟫_ℂ = ⟪Φ, J (A.adjoint Ω)⟫_ℂ := by
    intro Φ hΦ
    rcases (hV_carrier Φ).mp hΦ with ⟨B, hB, rfl⟩
    obtain ⟨hBd, hBeq⟩ := hR_act B hB
    have hsub_eq : (⟨B Ω, hsub hΦ⟩ : D) = ⟨B Ω, hBd⟩ := Subtype.ext rfl
    rw [hsub_eq]
    have hδB : T ⟨B Ω, hBd⟩ = conjJ B.adjoint Ω := by
      have h1 := congr_arg J hBeq; rw [hJ] at h1; rw [h1, hconjJ, hJΩ]
    calc ⟪T ⟨B Ω, hBd⟩, A Ω⟫_ℂ = ⟪conjJ B.adjoint Ω, A Ω⟫_ℂ := by rw [hδB]
      _ = ⟪Ω, conjJ B (A Ω)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, hconjJ_adj, ContinuousLinearMap.adjoint_adjoint]
      _ = ⟪Ω, A (conjJ B Ω)⟫_ℂ := by
          have hc := congr_arg (fun X : H →L[ℂ] H => X Ω) (hA (conjJ B) (hJ_maps B hB))
          simpa only [ContinuousLinearMap.comp_apply] using congr_arg (inner ℂ Ω) hc.symm
      _ = ⟪A.adjoint Ω, conjJ B Ω⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left A _ _).symm
      _ = ⟪J (conjJ B Ω), J (A.adjoint Ω)⟫_ℂ := (hJ_inner _ _).symm
      _ = ⟪B Ω, J (A.adjoint Ω)⟫_ℂ := by rw [hconjJ, hJ, hJΩ]
  have hadj_all : ∀ u : D, ⟪T u, A Ω⟫_ℂ = ⟪u.1, J (A.adjoint Ω)⟫_ℂ := fun u => by
    have hmem : (u.1, T u) ∈ closure { p : H × H | ∃ h : p.1 ∈ V, T ⟨p.1, hsub h⟩ = p.2 } := by
      rw [hcore]; exact ⟨u.2, rfl⟩
    exact (isClosed_eq (continuous_snd.inner continuous_const)
      (continuous_fst.inner continuous_const)).closure_subset_iff.mpr
      (by
        rintro ⟨x, y⟩ ⟨hx, hxy⟩
        dsimp only at hx hxy
        show ⟪y, A Ω⟫_ℂ = ⟪x, J (A.adjoint Ω)⟫_ℂ
        rw [← hxy]; exact hcore_eq x hx) hmem
  obtain ⟨hdom, hδeq⟩ := hsa hadj_all
  exact ⟨hdom, (congr_arg J hδeq).trans (hJ _)⟩

lemma hilbert_commutant_deltaInv_of_delta {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D₁ D₂ : Submodule ℂ H} (T₁ : D₁ →ₗ[ℂ] H) (T₂ : D₂ →ₗ[ℂ] H) (J : H ≃ₗᵢ⋆[ℂ] H)
    (hJ : ∀ x, J (J x) = x) (Ω : H) (hJΩ : J Ω = Ω)
    (conjJ : (H →L[ℂ] H) → (H →L[ℂ] H)) (hconjJ : ∀ X x, conjJ X x = J (X (J x)))
    (hconjJ_inv : ∀ X, conjJ (conjJ X) = X) (hconjJ_comp : ∀ X Y, conjJ (X.comp Y) = (conjJ X).comp (conjJ Y))
    (hconjJ_adj : ∀ X, (conjJ X).adjoint = conjJ X.adjoint)
    (hJ_dom : ∀ {x}, x ∈ D₁ → J x ∈ D₂)
    (hJ_eq : ∀ u : D₁, T₂ ⟨J u.1, hJ_dom u.2⟩ = J (T₁ u))
    (𝒜_R 𝒜_L : Set (H →L[ℂ] H)) (hJ_mapsL : ∀ B ∈ 𝒜_L, conjJ B ∈ 𝒜_R)
    (hdeltaL : ∀ {A : H →L[ℂ] H}, A ∈ hilbertOpCommutant 𝒜_L →
      ∃ hdom : A Ω ∈ D₁, J (T₁ ⟨A Ω, hdom⟩) = A.adjoint Ω)
    {X : H →L[ℂ] H} (hX : X ∈ hilbertOpCommutant 𝒜_R) :
    ∃ hdom : X Ω ∈ D₂, J (T₂ ⟨X Ω, hdom⟩) = X.adjoint Ω := by
  have hJX : conjJ X ∈ hilbertOpCommutant 𝒜_L := fun B hB => by
    have h1 := congr_arg conjJ (hX (conjJ B) (hJ_mapsL B hB))
    simpa [hconjJ_comp, hconjJ_inv] using h1
  obtain ⟨hdomR, hactR⟩ := hdeltaL hJX
  have hJvac : J (conjJ X Ω) = X Ω := by rw [hconjJ, hJ, hJΩ]
  have hdomL : X Ω ∈ D₂ := hJvac ▸ hJ_dom hdomR
  refine ⟨hdomL, ?_⟩
  have hsub : (⟨X Ω, hdomL⟩ : D₂) = ⟨J (conjJ X Ω), hJ_dom hdomR⟩ := Subtype.ext hJvac.symm
  rw [hsub, hJ_eq ⟨conjJ X Ω, hdomR⟩, hactR, hconjJ_adj, hconjJ, hJ, hJΩ]

lemma hilbert_tomita_graph_closure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) (J : H ≃ₗᵢ⋆[ℂ] H) (Ω : H)
    (𝒜 ℛ : Set (H →L[ℂ] H)) (h𝒜_sub_ℛ : 𝒜 ⊆ ℛ)
    (V : Submodule ℂ H) (hV_carrier : ∀ x, x ∈ V ↔ ∃ A ∈ 𝒜, A Ω = x)
    (h𝒜_act : ∀ A ∈ 𝒜, ∃ hdom : A Ω ∈ D, J (T ⟨A Ω, hdom⟩) = A.adjoint Ω)
    (hℛ_act : ∀ A ∈ ℛ, ∃ hdom : A Ω ∈ D, J (T ⟨A Ω, hdom⟩) = A.adjoint Ω)
    (hclosed : IsClosed { p : H × H | ∃ h : p.1 ∈ D, J (T ⟨p.1, h⟩) = p.2 })
    (hcore : ∀ (hsub : V ≤ D),
      closure { p : H × H | ∃ h : p.1 ∈ V, J (T ⟨p.1, hsub h⟩) = p.2 } =
      { p : H × H | ∃ h : p.1 ∈ D, J (T ⟨p.1, h⟩) = p.2 }) :
    closure { p : H × H | ∃ A ∈ 𝒜, A Ω = p.1 ∧ A.adjoint Ω = p.2 } =
      { p : H × H | ∃ h : p.1 ∈ D, J (T ⟨p.1, h⟩) = p.2 } ∧
    closure { p : H × H | ∃ A ∈ ℛ, A Ω = p.1 ∧ A.adjoint Ω = p.2 } =
      { p : H × H | ∃ h : p.1 ∈ D, J (T ⟨p.1, h⟩) = p.2 } := by
  have hsub : V ≤ D := fun x hx => by rcases (hV_carrier x).mp hx with ⟨A, hA, rfl⟩; exact (h𝒜_act A hA).1
  have hcar_eq : { p : H × H | ∃ A ∈ 𝒜, A Ω = p.1 ∧ A.adjoint Ω = p.2 } =
      { p : H × H | ∃ h : p.1 ∈ V, J (T ⟨p.1, hsub h⟩) = p.2 } := by
    ext ⟨x, y⟩; constructor
    · rintro ⟨A, hA, rfl, rfl⟩
      obtain ⟨hd, heq⟩ := h𝒜_act A hA
      have hv : A Ω ∈ V := (hV_carrier _).mpr ⟨A, hA, rfl⟩
      exact ⟨hv, by rw [show (⟨A Ω, hsub hv⟩ : D) = ⟨A Ω, hd⟩ from Subtype.ext rfl, heq]⟩
    · rintro ⟨hv, hy⟩
      rcases (hV_carrier x).mp hv with ⟨A, hA, hAe⟩
      obtain ⟨hd, heq⟩ := h𝒜_act A hA
      refine ⟨A, hA, hAe, ?_⟩
      have hsub_eq : (⟨x, hsub hv⟩ : D) = ⟨A Ω, hd⟩ := Subtype.ext hAe.symm
      rw [← hy, hsub_eq, heq]
  have hcar_cl : closure { p : H × H | ∃ A ∈ 𝒜, A Ω = p.1 ∧ A.adjoint Ω = p.2 } =
      { p : H × H | ∃ h : p.1 ∈ D, J (T ⟨p.1, h⟩) = p.2 } := by rw [hcar_eq]; exact hcore hsub
  have hvn_sub : { p : H × H | ∃ A ∈ ℛ, A Ω = p.1 ∧ A.adjoint Ω = p.2 } ⊆
      { p : H × H | ∃ h : p.1 ∈ D, J (T ⟨p.1, h⟩) = p.2 } := by
    rintro ⟨x, y⟩ ⟨A, hA, rfl, rfl⟩; exact hℛ_act A hA
  have hsub_vn : { p : H × H | ∃ A ∈ 𝒜, A Ω = p.1 ∧ A.adjoint Ω = p.2 } ⊆
      { p : H × H | ∃ A ∈ ℛ, A Ω = p.1 ∧ A.adjoint Ω = p.2 } := by
    rintro ⟨x, y⟩ ⟨A, hA, h1, h2⟩; exact ⟨A, h𝒜_sub_ℛ hA, h1, h2⟩
  exact ⟨hcar_cl, Set.Subset.antisymm (hclosed.closure_subset_iff.mpr hvn_sub) (hcar_cl ▸ closure_mono hsub_vn)⟩

lemma hilbert_haag_comm_vac {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : H) (𝒜_R 𝒜_L ℛ_R : Set (H →L[ℂ] H))
    (h𝒜_R_sub : 𝒜_R ⊆ ℛ_R)
    (hℛ_R_adj : ∀ D ∈ ℛ_R, D.adjoint ∈ ℛ_R)
    (h𝒜_L_adj : ∀ B ∈ 𝒜_L, B.adjoint ∈ 𝒜_L)
    (hℛ_L_comm : ∀ D ∈ ℛ_R, ∀ B ∈ 𝒜_L, D.comp B = B.comp D)
    (hdense_R : Dense { x : H | ∃ D ∈ 𝒜_R, D Ω = x })
    (hdense_L : Dense { x : H | ∃ B ∈ 𝒜_L, B Ω = x })
    {A : H →L[ℂ] H} (hA_comm_L : ∀ B ∈ 𝒜_L, A.comp B = B.comp A)
    (hX_cl : ∀ X : H →L[ℂ] H, (∀ D ∈ ℛ_R, X.comp D = D.comp X) →
      (X Ω, X.adjoint Ω) ∈ closure { p : H × H | ∃ B ∈ 𝒜_L, B Ω = p.1 ∧ B.adjoint Ω = p.2 }) :
    ∀ X₁ : H →L[ℂ] H, (∀ D ∈ ℛ_R, X₁.comp D = D.comp X₁) → A.comp X₁ = X₁.comp A := by
  have hcomm_vac : ∀ X : H →L[ℂ] H, (∀ D ∈ ℛ_R, X.comp D = D.comp X) → A (X Ω) = X (A Ω) := fun X hX => by
    have hinner_D (D : H →L[ℂ] H) (hD : D ∈ ℛ_R) : ⟪D Ω, A (X Ω)⟫_ℂ = ⟪D Ω, X (A Ω)⟫_ℂ := by
      have hEq_on_L : ∀ p ∈ { p : H × H | ∃ B ∈ 𝒜_L, B Ω = p.1 ∧ B.adjoint Ω = p.2 },
          ⟪D Ω, A p.1⟫_ℂ = ⟪D p.2, A Ω⟫_ℂ := by
        rintro ⟨p1, p2⟩ ⟨B, hB, rfl, rfl⟩
        have hAB := congr_arg (fun T : H →L[ℂ] H => T Ω) (hA_comm_L B hB)
        have hDB := congr_arg (fun T : H →L[ℂ] H => T Ω) (hℛ_L_comm D hD B.adjoint (h𝒜_L_adj B hB))
        calc ⟪D Ω, A (B Ω)⟫_ℂ = ⟪D Ω, B (A Ω)⟫_ℂ := by
              simpa only [ContinuousLinearMap.comp_apply] using congr_arg _ hAB
          _ = ⟪B.adjoint (D Ω), A Ω⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left B _ _).symm
          _ = ⟪D (B.adjoint Ω), A Ω⟫_ℂ := by
              simpa only [ContinuousLinearMap.comp_apply] using congr_arg (fun v => ⟪v, A Ω⟫_ℂ) hDB.symm
      have hlim := (isClosed_eq (continuous_const.inner (A.continuous.comp continuous_fst))
        ((D.continuous.comp continuous_snd).inner continuous_const)).closure_subset_iff.mpr hEq_on_L (hX_cl X hX)
      have hXadj : ∀ E ∈ ℛ_R, X.adjoint.comp E = E.comp X.adjoint := fun E hE => by
        have h1 := congr_arg ContinuousLinearMap.adjoint (hX E.adjoint (hℛ_R_adj E hE))
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint] at h1; exact h1.symm
      have hDX := congr_arg (fun T : H →L[ℂ] H => T Ω) (hXadj D hD)
      calc ⟪D Ω, A (X Ω)⟫_ℂ = ⟪D (X.adjoint Ω), A Ω⟫_ℂ := hlim
        _ = ⟪X.adjoint (D Ω), A Ω⟫_ℂ := by
            simpa only [ContinuousLinearMap.comp_apply] using congr_arg (fun v => ⟪v, A Ω⟫_ℂ) hDX.symm
        _ = ⟪D Ω, X (A Ω)⟫_ℂ := ContinuousLinearMap.adjoint_inner_left X _ _
    have hperp : ∀ x : H, ⟪x, A (X Ω) - X (A Ω)⟫_ℂ = 0 := fun x =>
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const).closure_subset_iff.mpr
        (by
          rintro _ ⟨D, hD, rfl⟩
          show ⟪D Ω, A (X Ω) - X (A Ω)⟫_ℂ = 0
          rw [inner_sub_right, hinner_D D (h𝒜_R_sub hD), sub_self]) (hdense_R x)
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp (hperp _))
  intro X₁ hX₁
  refine ContinuousLinearMap.ext fun x =>
    (isClosed_eq (A.continuous.comp X₁.continuous) (X₁.continuous.comp A.continuous)).closure_subset_iff.mpr ?_ (hdense_L x)
  rintro _ ⟨B, hB, rfl⟩
  have hB_comm : ∀ D ∈ ℛ_R, B.comp D = D.comp B := fun D hD => (hℛ_L_comm D hD B hB).symm
  have hcomp_comm : ∀ D ∈ ℛ_R, (X₁.comp B).comp D = D.comp (X₁.comp B) := fun D hD => by
    rw [ContinuousLinearMap.comp_assoc, hB_comm D hD, ← ContinuousLinearMap.comp_assoc, hX₁ D hD,
      ContinuousLinearMap.comp_assoc]
  exact (hcomm_vac (X₁.comp B) hcomp_comm).trans (congr_arg X₁ (hcomm_vac B hB_comm)).symm

lemma hilbert_twisted_haag_duality_of_core {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} (T : D →ₗ[ℂ] H) (J : H ≃ₗᵢ⋆[ℂ] H) (Ω : H)
    (Φ Ψ : (H →L[ℂ] H) → (H →L[ℂ] H))
    (hΦ_comm : ∀ 𝒮, hilbertOpCommutant (Φ '' 𝒮) = Φ '' hilbertOpCommutant 𝒮)
    (hΦ_sq : ∀ A, Φ (Φ A) = Ψ A)
    (𝒜_R 𝒜_L : Set (H →L[ℂ] H))
    (h𝒜_R_adj : ∀ A ∈ 𝒜_R, A.adjoint ∈ 𝒜_R)
    (h𝒜_L_tw_adj : ∀ B ∈ Φ '' 𝒜_L, B.adjoint ∈ Φ '' 𝒜_L)
    (hloc : Φ '' 𝒜_L ⊆ hilbertOpCommutant 𝒜_R)
    (hΨ_vnL : Ψ '' hilbertOpCommutant (hilbertOpCommutant 𝒜_L) = hilbertOpCommutant (hilbertOpCommutant 𝒜_L))
    (hdense_R : Dense { x : H | ∃ D ∈ 𝒜_R, D Ω = x })
    (hdense_L : Dense { x : H | ∃ B ∈ Φ '' 𝒜_L, B Ω = x })
    (V_L : Submodule ℂ H) (hV_L : ∀ x, x ∈ V_L ↔ ∃ B ∈ Φ '' 𝒜_L, B Ω = x)
    (hX_act : ∀ {X : H →L[ℂ] H}, X ∈ hilbertOpCommutant 𝒜_R →
      ∃ hdom : X Ω ∈ D, J (T ⟨X Ω, hdom⟩) = X.adjoint Ω)
    (hcoreL : ∀ (hsub : V_L ≤ D),
      closure { p : H × H | ∃ h : p.1 ∈ V_L, J (T ⟨p.1, hsub h⟩) = p.2 } =
      { p : H × H | ∃ h : p.1 ∈ D, J (T ⟨p.1, h⟩) = p.2 }) :
    hilbertOpCommutant (hilbertOpCommutant (hilbertOpCommutant 𝒜_R)) =
      Φ '' hilbertOpCommutant (hilbertOpCommutant 𝒜_L) ∧
    hilbertOpCommutant (hilbertOpCommutant (hilbertOpCommutant 𝒜_L)) =
      Φ '' hilbertOpCommutant (hilbertOpCommutant 𝒜_R) := by
  let ℛ_R := hilbertOpCommutant (hilbertOpCommutant 𝒜_R)
  let ℛ_L := hilbertOpCommutant (hilbertOpCommutant 𝒜_L)
  have htw_vn : Φ '' ℛ_L = hilbertOpCommutant (hilbertOpCommutant (Φ '' 𝒜_L)) := by
    rw [hΦ_comm, hΦ_comm]
  have hsub_bi (𝒮 : Set (H →L[ℂ] H)) : 𝒮 ⊆ hilbertOpCommutant (hilbertOpCommutant 𝒮) :=
    fun _ hA _ hB => (hB _ hA).symm
  have hanti {𝒮₁ 𝒮₂ : Set (H →L[ℂ] H)} (h : 𝒮₁ ⊆ 𝒮₂) : hilbertOpCommutant 𝒮₂ ⊆ hilbertOpCommutant 𝒮₁ :=
    fun _ hA B hB => hA B (h hB)
  have htriple (𝒮 : Set (H →L[ℂ] H)) :
      hilbertOpCommutant (hilbertOpCommutant (hilbertOpCommutant 𝒮)) = hilbertOpCommutant 𝒮 :=
    Set.Subset.antisymm (hanti (hsub_bi 𝒮)) (hsub_bi (hilbertOpCommutant 𝒮))
  have hsubL : V_L ≤ D := fun x hx => by
    rcases (hV_L x).mp hx with ⟨B, hB, rfl⟩; exact (hX_act (hloc hB)).1
  have heqL : { p : H × H | ∃ B ∈ Φ '' 𝒜_L, B Ω = p.1 ∧ B.adjoint Ω = p.2 } =
      { p : H × H | ∃ h : p.1 ∈ V_L, J (T ⟨p.1, hsubL h⟩) = p.2 } := by
    ext ⟨x, y⟩; constructor
    · rintro ⟨B, hB, rfl, rfl⟩
      obtain ⟨hd, heq⟩ := hX_act (hloc hB)
      have hv : B Ω ∈ V_L := (hV_L _).mpr ⟨B, hB, rfl⟩
      exact ⟨hv, by rw [show (⟨B Ω, hsubL hv⟩ : D) = ⟨B Ω, hd⟩ from Subtype.ext rfl, heq]⟩
    · rintro ⟨hv, hy⟩
      rcases (hV_L x).mp hv with ⟨B, hB, hBe⟩
      obtain ⟨hd, heq⟩ := hX_act (hloc hB)
      refine ⟨B, hB, hBe, ?_⟩
      have hsub_eq : (⟨x, hsubL hv⟩ : D) = ⟨B Ω, hd⟩ := Subtype.ext hBe.symm
      rw [← hy, hsub_eq, heq]
  have hL_cl : closure { p : H × H | ∃ B ∈ Φ '' 𝒜_L, B Ω = p.1 ∧ B.adjoint Ω = p.2 } =
      { p : H × H | ∃ h : p.1 ∈ D, J (T ⟨p.1, h⟩) = p.2 } := by rw [heqL]; exact hcoreL hsubL
  have hℛ_R_adj : ∀ D ∈ ℛ_R, D.adjoint ∈ ℛ_R := fun _ hD =>
    hilbertOpCommutant_adjoint (fun _ hB => hilbertOpCommutant_adjoint h𝒜_R_adj hB) hD
  have hRL : hilbertOpCommutant (Φ '' ℛ_L) = ℛ_R := by
    rw [htw_vn]
    refine Set.Subset.antisymm (fun A hA X₁ hX₁ => ?_) (fun A hA => hsub_bi _ (hanti hloc hA))
    exact hilbert_haag_comm_vac Ω 𝒜_R (Φ '' 𝒜_L) ℛ_R (hsub_bi 𝒜_R) hℛ_R_adj h𝒜_L_tw_adj
      (fun _ hD B hB => hD B (hloc hB)) hdense_R hdense_L (hanti (hsub_bi (Φ '' 𝒜_L)) hA)
      (fun X hX => hL_cl.symm ▸ hX_act (hanti (hsub_bi 𝒜_R) hX))
      X₁ (fun D hD => (hD X₁ hX₁).symm)
  have h1 : hilbertOpCommutant ℛ_R = Φ '' ℛ_L := by
    have := congr_arg hilbertOpCommutant hRL
    rw [htw_vn, htriple] at this; rw [← this, htw_vn]
  have h2 : hilbertOpCommutant ℛ_L = Φ '' ℛ_R := by
    have := congr_arg (Set.image Φ) hRL
    rw [← hΦ_comm, ← Set.image_comp] at this
    have hsq : (Φ ∘ Φ) '' ℛ_L = ℛ_L := (Set.image_congr fun A _ => hΦ_sq A).trans hΨ_vnL
    rwa [hsq] at this
  exact ⟨h1, h2⟩

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
