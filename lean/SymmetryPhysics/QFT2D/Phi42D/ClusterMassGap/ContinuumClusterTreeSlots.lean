/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterFaaDiBruno
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterGeom

/-!
# Rooted Tree Incidence-Slot Bijection and Block Boltzmann Factorization

Provides the shared combinatorial infrastructure for both bulk polymer activity bounds and
observable/bridging activity bounds:

1. **Tree incidence slots (`treeIncSlots`, `treeSlotEquiv`):**
   for any rooted spanning tree `p ∈ rootedTrees V hB₀`, constructs the canonical bijection
   `(Σ u : ↥V, Fin (treeIncSlots V B₀ p u).length) ≃ ↥(V.erase B₀) × Bool` linking every derivative
   slot at block `u` to the unique tree-edge endpoint `(e, isParent)`.
2. **Singleton-tree neighbor geometry (`toSingletonsEquiv`, `treeNbrs`, `card_treeNbrs_eq_len`,
   `sum_treeNbrs_gridDist`):**
   shows that for `V = toSingletons γ`, the incident edges at `u` connect `u` to `(treeIncSlots).length`
   distinct neighbor squares whose summed `gridDist` across all `u` equals twice the total tree-edge
   `gridDist`.
3. **Block Boltzmann factorization (`iterCoordDeriv_blockBulkW_eq_prod`):**
   factorizes `iterCoordDeriv zs (blockBulkW B)` into the product over `Δ ∈ B` of single-square
   derivatives `iterCoordDeriv (zs.filter (sqOf M ·.1 = Δ)) (bulkW Δ)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real BigOperators

noncomputable section

/-! ### 1. Rooted Tree Incidence-Slot Bijection -/

/-- Oriented edge-endpoint slots incident to block `u ∈ V` in a rooted tree `p` on `(V, B₀)`:
`(e, false)` denotes the child endpoint of edge `e ∈ V.erase B₀` (at `u = e`),
`(e, true)` denotes the parent endpoint of edge `e` (at `u = p e`). -/
def treeIncSlots (V : Finset (Finset (ℤ × ℤ))) (B₀ : Finset (ℤ × ℤ))
    (p : ↥V → ↥V) (u : ↥V) : List (↥(V.erase B₀) × Bool) :=
  (if hu : u.1 = B₀ then [] else [(⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩, false)]) ++
    ((V.erase B₀).attach.filter fun v => p ⟨v.1, Finset.mem_of_mem_erase v.2⟩ = u).toList.map
      fun v => (v, true)

theorem treeIncSites_eq_map_slots {M : ℕ} {Λ₀ : Finset (ℤ × ℤ)}
    (V : Finset (Finset (ℤ × ℤ))) (B₀ : Finset (ℤ × ℤ)) (p : ↥V → ↥V)
    (edgeSites : ↥(V.erase B₀) → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀))
    (u : ↥V) :
    treeIncSites V (B₀ := B₀) p edgeSites u =
      (treeIncSlots V B₀ p u).map fun s => if s.2 then (edgeSites s.1).1 else (edgeSites s.1).2 := by
  unfold treeIncSites treeIncSlots
  rw [List.map_append, List.map_map]
  congr 1
  split_ifs <;> rfl

theorem treeIncSlots_nodup (V : Finset (Finset (ℤ × ℤ))) (B₀ : Finset (ℤ × ℤ))
    (p : ↥V → ↥V) (u : ↥V) : (treeIncSlots V B₀ p u).Nodup := by
  unfold treeIncSlots
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · split_ifs
    · exact List.nodup_nil
    · exact List.nodup_singleton _
  · exact (Finset.nodup_toList _).map fun _ _ h => (Prod.mk.inj h).1
  · intro a ha b hb hab
    subst hab
    have hbf : a.2 = false := by
      split_ifs at ha
      · simp at ha
      · simp only [List.mem_singleton] at ha; rw [ha]
    have hbt : a.2 = true := by
      obtain ⟨v, _, hv⟩ := List.mem_map.mp hb; rw [← hv]
    exact Bool.false_ne_true (hbf.symm.trans hbt)

theorem mem_treeIncSlots_iff (V : Finset (Finset (ℤ × ℤ))) (B₀ : Finset (ℤ × ℤ))
    (p : ↥V → ↥V) (u : ↥V) (s : ↥(V.erase B₀) × Bool) :
    s ∈ treeIncSlots V B₀ p u ↔
      (s.2 = false ∧ s.1.1 = u.1) ∨
      (s.2 = true ∧ p ⟨s.1.1, Finset.mem_of_mem_erase s.1.2⟩ = u) := by
  unfold treeIncSlots
  rw [List.mem_append, List.mem_map]
  constructor
  · rintro (h1 | ⟨v, hv, rfl⟩)
    · split_ifs at h1 with hu
      · simp at h1
      · simp only [List.mem_singleton] at h1
        left; rw [h1]; exact ⟨rfl, rfl⟩
    · right
      have hvf := Finset.mem_filter.mp (Finset.mem_toList.mp hv)
      exact ⟨rfl, hvf.2⟩
  · rintro (⟨hb, hu⟩ | ⟨hb, hp⟩)
    · left
      have hne : u.1 ≠ B₀ := by rw [← hu]; exact (Finset.mem_erase.mp s.1.2).1
      rw [dif_neg hne, List.mem_singleton]
      exact Prod.ext (Subtype.ext hu) hb
    · right
      refine ⟨s.1, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hp⟩),
        Prod.ext rfl hb.symm⟩

/-- For any rooted tree `p` on `(V, B₀)`, the slot-to-endpoint map
`(u, a) ↦ (treeIncSlots V B₀ p u).get a` is a bijection onto `↥(V.erase B₀) × Bool`. -/
def treeSlotEquiv (V : Finset (Finset (ℤ × ℤ))) (B₀ : Finset (ℤ × ℤ))
    (p : ↥V → ↥V) :
    (Σ u : ↥V, Fin (treeIncSlots V B₀ p u).length) ≃ ↥(V.erase B₀) × Bool :=
  Equiv.ofBijective (fun ia => (treeIncSlots V B₀ p ia.1).get ia.2)
    ⟨by
      rintro ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ heq
      dsimp only at heq
      have hm1 : (treeIncSlots V B₀ p u₁).get a₁ ∈ treeIncSlots V B₀ p u₁ := List.get_mem _ _
      have hm2 : (treeIncSlots V B₀ p u₁).get a₁ ∈ treeIncSlots V B₀ p u₂ := by
        rw [heq]; exact List.get_mem _ _
      rw [mem_treeIncSlots_iff] at hm1 hm2
      have hu : u₁ = u₂ := by
        rcases hm1 with ⟨hf, h1⟩ | ⟨ht, h1⟩ <;> rcases hm2 with ⟨hf2, h2⟩ | ⟨ht2, h2⟩
        · exact Subtype.ext (h1.symm.trans h2)
        · exact absurd (hf.symm.trans ht2) Bool.false_ne_true
        · exact absurd (hf2.symm.trans ht) Bool.false_ne_true
        · exact h1.symm.trans h2
      subst hu
      exact Sigma.ext rfl (heq_of_eq ((List.Nodup.get_inj_iff (treeIncSlots_nodup V B₀ p u₁)).mp heq)),
     by
      rintro ⟨e, b⟩
      cases b with
      | false =>
        let u : ↥V := ⟨e.1, Finset.mem_of_mem_erase e.2⟩
        have hmem : (e, false) ∈ treeIncSlots V B₀ p u :=
          (mem_treeIncSlots_iff V B₀ p u (e, false)).mpr (Or.inl ⟨rfl, rfl⟩)
        obtain ⟨a, ha⟩ := List.mem_iff_get.mp hmem
        exact ⟨⟨u, a⟩, ha⟩
      | true =>
        let u : ↥V := p ⟨e.1, Finset.mem_of_mem_erase e.2⟩
        have hmem : (e, true) ∈ treeIncSlots V B₀ p u :=
          (mem_treeIncSlots_iff V B₀ p u (e, true)).mpr (Or.inr ⟨rfl, rfl⟩)
        obtain ⟨a, ha⟩ := List.mem_iff_get.mp hmem
        exact ⟨⟨u, a⟩, ha⟩⟩

theorem treeSlotEquiv_apply (V : Finset (Finset (ℤ × ℤ))) (B₀ : Finset (ℤ × ℤ))
    (p : ↥V → ↥V) (ia : Σ u : ↥V, Fin (treeIncSlots V B₀ p u).length) :
    treeSlotEquiv V B₀ p ia = (treeIncSlots V B₀ p ia.1).get ia.2 := rfl

theorem treeSlotEquiv_symm_fst_false (V : Finset (Finset (ℤ × ℤ))) (B₀ : Finset (ℤ × ℤ))
    (p : ↥V → ↥V) (e : ↥(V.erase B₀)) :
    ((treeSlotEquiv V B₀ p).symm (e, false)).1 = ⟨e.1, Finset.mem_of_mem_erase e.2⟩ := by
  set ia := (treeSlotEquiv V B₀ p).symm (e, false)
  have hmem : (e, false) ∈ treeIncSlots V B₀ p ia.1 := by
    have h : (treeIncSlots V B₀ p ia.1).get ia.2 = (e, false) :=
      (treeSlotEquiv V B₀ p).apply_symm_apply (e, false)
    rw [← h]; exact List.get_mem _ _
  rcases (mem_treeIncSlots_iff V B₀ p _ _).mp hmem with ⟨_, h1⟩ | ⟨hbad, _⟩
  · exact Subtype.ext h1.symm
  · exact absurd hbad Bool.false_ne_true

theorem treeSlotEquiv_symm_fst_true (V : Finset (Finset (ℤ × ℤ))) (B₀ : Finset (ℤ × ℤ))
    (p : ↥V → ↥V) (e : ↥(V.erase B₀)) :
    ((treeSlotEquiv V B₀ p).symm (e, true)).1 = p ⟨e.1, Finset.mem_of_mem_erase e.2⟩ := by
  set ia := (treeSlotEquiv V B₀ p).symm (e, true)
  have hmem : (e, true) ∈ treeIncSlots V B₀ p ia.1 := by
    have h : (treeIncSlots V B₀ p ia.1).get ia.2 = (e, true) :=
      (treeSlotEquiv V B₀ p).apply_symm_apply (e, true)
    rw [← h]; exact List.get_mem _ _
  rcases (mem_treeIncSlots_iff V B₀ p _ _).mp hmem with ⟨hbad, _⟩ | ⟨_, h2⟩
  · exact absurd hbad.symm Bool.false_ne_true
  · exact h2.symm

/-- In a rooted spanning tree `p`, no two distinct vertices form a 2-cycle `p (p u) = u`. -/
theorem isRootedTree_no_two_cycle {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)}
    {hB₀ : B₀ ∈ V} {p : ↥V → ↥V} (hp : IsRootedTree V hB₀ p)
    {u v : ↥V} (huv : u ≠ v) (h1 : p u = v) (h2 : p v = u) : False := by
  have hiter : ∀ k : ℕ, p^[k] u = if k % 2 = 0 then u else v := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      split_ifs with h1' h2'
      · omega
      · exact h1
      · exact h2
      · omega
  have hroot := hp.2.2 u
  rw [hiter V.card] at hroot
  split_ifs at hroot with hpar
  · have hpu : p u = u := by rw [hroot]; exact hp.1
    exact huv (h1.symm.trans hpu).symm
  · have hpv : p v = v := by rw [hroot]; exact hp.1
    exact huv (h2.symm.trans hpv)

/-! ### 2. Singleton-Tree Neighbor Geometry on `toSingletons γ` -/

/-- Canonical equivalence `↥γ ≃ ↥(toSingletons γ)`. -/
def toSingletonsEquiv (γ : Finset (ℤ × ℤ)) : ↥γ ≃ ↥(toSingletons γ) :=
  Equiv.ofBijective (fun Δ => ⟨{Δ.1}, Finset.mem_image_of_mem _ Δ.2⟩)
    ⟨fun _ _ h => Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h)),
     fun u => by
      obtain ⟨Δ, hΔ, hEq⟩ := mem_toSingletons.mp u.2
      exact ⟨⟨Δ, hΔ⟩, Subtype.ext hEq.symm⟩⟩

/-- Unique square of a singleton block `u ∈ toSingletons γ`. -/
def singSq {γ : Finset (ℤ × ℤ)} (u : ↥(toSingletons γ)) : ℤ × ℤ :=
  ((toSingletonsEquiv γ).symm u).1

theorem singSq_mem {γ : Finset (ℤ × ℤ)} (u : ↥(toSingletons γ)) : singSq u ∈ γ :=
  ((toSingletonsEquiv γ).symm u).2

theorem singSq_eq_block {γ : Finset (ℤ × ℤ)} (u : ↥(toSingletons γ)) :
    u.1 = {singSq u} := by
  have h := (toSingletonsEquiv γ).apply_symm_apply u
  exact (congrArg Subtype.val h).symm

theorem singSq_injective {γ : Finset (ℤ × ℤ)} {u v : ↥(toSingletons γ)}
    (h : singSq u = singSq v) : u = v :=
  Subtype.ext (by rw [singSq_eq_block u, singSq_eq_block v, h])

/-- Neighbor square attached to an oriented edge-endpoint slot `s` of `toSingletons γ`. -/
def treeNbrOfSlot {γ : Finset (ℤ × ℤ)} (B₀ : Finset (ℤ × ℤ))
    (p : ↥(toSingletons γ) → ↥(toSingletons γ))
    (s : ↥((toSingletons γ).erase B₀) × Bool) : ℤ × ℤ :=
  if s.2 then singSq ⟨s.1.1, Finset.mem_of_mem_erase s.1.2⟩
  else singSq (p ⟨s.1.1, Finset.mem_of_mem_erase s.1.2⟩)

/-- Neighbor squares of `u ∈ toSingletons γ` in a rooted tree `p` on `toSingletons γ`. -/
def treeNbrs {γ : Finset (ℤ × ℤ)} (B₀ : Finset (ℤ × ℤ))
    (p : ↥(toSingletons γ) → ↥(toSingletons γ)) (u : ↥(toSingletons γ)) : Finset (ℤ × ℤ) :=
  ((treeIncSlots (toSingletons γ) B₀ p u).map (treeNbrOfSlot B₀ p)).toFinset

theorem treeIncSlots_map_nbr_nodup {γ : Finset (ℤ × ℤ)} {B₀ : Finset (ℤ × ℤ)}
    {hB₀ : B₀ ∈ toSingletons γ} {p : ↥(toSingletons γ) → ↥(toSingletons γ)}
    (hp : IsRootedTree (toSingletons γ) hB₀ p) (u : ↥(toSingletons γ)) :
    ((treeIncSlots (toSingletons γ) B₀ p u).map (treeNbrOfSlot B₀ p)).Nodup := by
  refine List.Nodup.map_on ?_ (treeIncSlots_nodup _ B₀ p u)
  intro s₁ hs₁ s₂ hs₂ hfeq
  rw [mem_treeIncSlots_iff] at hs₁ hs₂
  rcases hs₁ with ⟨hf1, hu1⟩ | ⟨ht1, hp1⟩ <;> rcases hs₂ with ⟨hf2, hu2⟩ | ⟨ht2, hp2⟩
  · exact Prod.ext (Subtype.ext (hu1.trans hu2.symm)) (hf1.trans hf2.symm)
  · exfalso
    simp only [treeNbrOfSlot, hf1, ht2, Bool.false_eq_true, ↓reduceIte] at hfeq
    have hpe : p ⟨s₁.1.1, Finset.mem_of_mem_erase s₁.1.2⟩ = ⟨s₂.1.1, Finset.mem_of_mem_erase s₂.1.2⟩ :=
      singSq_injective hfeq
    have hs1u : (⟨s₁.1.1, Finset.mem_of_mem_erase s₁.1.2⟩ : ↥(toSingletons γ)) = u := Subtype.ext hu1
    rw [hs1u] at hpe
    have hne : u ≠ ⟨s₂.1.1, Finset.mem_of_mem_erase s₂.1.2⟩ := fun h =>
      hp.2.1 ⟨s₂.1.1, Finset.mem_of_mem_erase s₂.1.2⟩ (Finset.mem_erase.mp s₂.1.2).1 (hp2.trans h)
    exact isRootedTree_no_two_cycle hp hne hpe hp2
  · exfalso
    simp only [treeNbrOfSlot, ht1, hf2, Bool.false_eq_true, ↓reduceIte] at hfeq
    have hpe : ⟨s₁.1.1, Finset.mem_of_mem_erase s₁.1.2⟩ = p ⟨s₂.1.1, Finset.mem_of_mem_erase s₂.1.2⟩ :=
      singSq_injective hfeq
    have hs2u : (⟨s₂.1.1, Finset.mem_of_mem_erase s₂.1.2⟩ : ↥(toSingletons γ)) = u := Subtype.ext hu2
    rw [hs2u] at hpe
    have hne : u ≠ ⟨s₁.1.1, Finset.mem_of_mem_erase s₁.1.2⟩ := fun h =>
      hp.2.1 ⟨s₁.1.1, Finset.mem_of_mem_erase s₁.1.2⟩ (Finset.mem_erase.mp s₁.1.2).1 (hp1.trans h)
    exact isRootedTree_no_two_cycle hp hne hpe.symm hp1
  · simp only [treeNbrOfSlot, ht1, ht2, ↓reduceIte] at hfeq
    have hsub : (⟨s₁.1.1, Finset.mem_of_mem_erase s₁.1.2⟩ : ↥(toSingletons γ)) =
        ⟨s₂.1.1, Finset.mem_of_mem_erase s₂.1.2⟩ := singSq_injective hfeq
    exact Prod.ext (Subtype.ext (Subtype.mk.inj hsub)) (ht1.trans ht2.symm)

theorem card_treeNbrs_eq_len {γ : Finset (ℤ × ℤ)} {B₀ : Finset (ℤ × ℤ)}
    {hB₀ : B₀ ∈ toSingletons γ} {p : ↥(toSingletons γ) → ↥(toSingletons γ)}
    (hp : IsRootedTree (toSingletons γ) hB₀ p) (u : ↥(toSingletons γ)) :
    (treeNbrs B₀ p u).card = (treeIncSlots (toSingletons γ) B₀ p u).length := by
  unfold treeNbrs
  rw [List.toFinset_card_of_nodup (treeIncSlots_map_nbr_nodup hp u), List.length_map]

/-- The sum over all vertices `u` and neighbors `Δ' ∈ treeNbrs B₀ p u` of `gridDist (singSq u) Δ'`
equals twice the sum of `gridDist` over all tree edges `e ∈ V.erase B₀`. -/
theorem sum_treeNbrs_gridDist {γ : Finset (ℤ × ℤ)} {B₀ : Finset (ℤ × ℤ)}
    {hB₀ : B₀ ∈ toSingletons γ} {p : ↥(toSingletons γ) → ↥(toSingletons γ)}
    (hp : IsRootedTree (toSingletons γ) hB₀ p) :
    (∑ u : ↥(toSingletons γ), ∑ Δ' ∈ treeNbrs B₀ p u, (gridDist (singSq u) Δ' : ℝ)) =
      2 * ∑ e : ↥((toSingletons γ).erase B₀),
        (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ) := by
  have hu_sum : ∀ u : ↥(toSingletons γ),
      (∑ Δ' ∈ treeNbrs B₀ p u, (gridDist (singSq u) Δ' : ℝ)) =
        ∑ a : Fin (treeIncSlots (toSingletons γ) B₀ p u).length,
          (gridDist (singSq u) (treeNbrOfSlot B₀ p ((treeIncSlots (toSingletons γ) B₀ p u).get a)) : ℝ) :=
    fun u => by
      unfold treeNbrs
      rw [List.sum_toFinset _ (treeIncSlots_map_nbr_nodup hp u), List.map_map]
      have hof : (treeIncSlots (toSingletons γ) B₀ p u).map
          ((fun Δ' => (gridDist (singSq u) Δ' : ℝ)) ∘ treeNbrOfSlot B₀ p) =
          List.ofFn fun a : Fin (treeIncSlots (toSingletons γ) B₀ p u).length =>
            (gridDist (singSq u) (treeNbrOfSlot B₀ p ((treeIncSlots (toSingletons γ) B₀ p u).get a)) : ℝ) := by
        conv_lhs => rw [← List.ofFn_get (treeIncSlots (toSingletons γ) B₀ p u), List.map_ofFn]
        rfl
      rw [hof, List.sum_ofFn]
  simp_rw [hu_sum]
  rw [← Fintype.sum_sigma (f := fun ia : Σ u : ↥(toSingletons γ), Fin (treeIncSlots (toSingletons γ) B₀ p u).length =>
    (gridDist (singSq ia.1) (treeNbrOfSlot B₀ p ((treeIncSlots (toSingletons γ) B₀ p ia.1).get ia.2)) : ℝ))]
  rw [Fintype.sum_equiv (treeSlotEquiv (toSingletons γ) B₀ p)
    (fun ia => (gridDist (singSq ia.1) (treeNbrOfSlot B₀ p ((treeIncSlots (toSingletons γ) B₀ p ia.1).get ia.2)) : ℝ))
    (fun s => (gridDist (singSq (p ⟨s.1.1, Finset.mem_of_mem_erase s.1.2⟩))
        (singSq ⟨s.1.1, Finset.mem_of_mem_erase s.1.2⟩) : ℝ))
    (fun ia => by
      rw [← treeSlotEquiv_apply (toSingletons γ) B₀ p ia]
      rcases hs : treeSlotEquiv (toSingletons γ) B₀ p ia with ⟨e, b⟩
      have hia : ia = (treeSlotEquiv (toSingletons γ) B₀ p).symm (e, b) := by
        rw [← hs, Equiv.symm_apply_apply]
      have h1 : ia.1 = ((treeSlotEquiv (toSingletons γ) B₀ p).symm (e, b)).1 := congrArg Sigma.fst hia
      cases b with
      | false =>
        rw [h1, treeSlotEquiv_symm_fst_false]
        simp only [treeNbrOfSlot, Bool.false_eq_true, ↓reduceIte, gridDist_symm]
      | true =>
        rw [h1, treeSlotEquiv_symm_fst_true]
        simp only [treeNbrOfSlot, ↓reduceIte])]
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool, two_mul]

/-! ### 3. Block Boltzmann Derivative Factorization -/

/-- Differentiating `blockBulkW B = ∏ Δ ∈ B, bulkW Δ` along any list of sites `zs` in `B`
factorizes into the product over `Δ ∈ B` of single-square derivatives along `zs.filter (sqOf M ·.1 = Δ)`. -/
theorem iterCoordDeriv_blockBulkW_eq_prod {M : ℕ} {m : ℝ} {Λ₀ : Finset (ℤ × ℤ)} {lam : ℝ}
    (hlam : 0 ≤ lam) (B : Finset (ℤ × ℤ)) :
    ∀ (zs : List ↥(unionUnitSquares M Λ₀)),
      (∀ z ∈ zs, sqOf M z.1 ∈ B) →
      ∀ φ : ↥(unionUnitSquares M Λ₀) → ℝ,
        iterCoordDeriv zs (blockBulkW M m Λ₀ lam B) φ =
          ∏ Δ ∈ B, iterCoordDeriv (zs.filter fun z => sqOf M z.1 = Δ) (bulkW M m Λ₀ lam Δ) φ := by
  intro zs
  induction zs using List.reverseRecOn with
  | nil =>
    intro _ φ; simp [iterCoordDeriv, blockBulkW]
  | append_singleton zs z ih =>
    intro hzs φ
    have hzs' : ∀ w ∈ zs, sqOf M w.1 ∈ B := fun w hw => hzs w (List.mem_append_left _ hw)
    have hzB : sqOf M z.1 ∈ B := hzs z (List.mem_append_right _ (List.mem_singleton_self z))
    rw [iterCoordDeriv_append]
    change coordDeriv z (iterCoordDeriv zs (blockBulkW M m Λ₀ lam B)) φ = _
    rw [show iterCoordDeriv zs (blockBulkW M m Λ₀ lam B) =
        fun ψ => ∏ Δ ∈ B, iterCoordDeriv (zs.filter fun w => sqOf M w.1 = Δ) (bulkW M m Λ₀ lam Δ) ψ from
      funext fun ψ => ih hzs' ψ]
    have hsp : ∀ Δ ∈ B, IsSmoothPoly
        (iterCoordDeriv (zs.filter fun w => sqOf M w.1 = Δ) (bulkW M m Λ₀ lam Δ)) := fun Δ _ =>
      (isSmoothPoly_exp_neg_sqActionHD M m Λ₀ hlam Δ).iterDeriv _
    have hdep : ∀ Δ ∈ B, DependsOnlyOn M Λ₀ {Δ}
        (iterCoordDeriv (zs.filter fun w => sqOf M w.1 = Δ) (bulkW M m Λ₀ lam Δ)) := fun Δ _ =>
      (dependsOnlyOn_exp_neg_sqActionHD M m Λ₀ lam Δ).iterDeriv
        (isSmoothPoly_exp_neg_sqActionHD M m Λ₀ hlam Δ) _
    rw [coordDeriv_finsetProd B
      (f := fun Δ ψ => iterCoordDeriv (zs.filter fun w => sqOf M w.1 = Δ) (bulkW M m Λ₀ lam Δ) ψ)
      z φ (fun Δ hΔ => ((hsp Δ hΔ).contDiff 1).differentiable (by decide) φ)]
    rw [Finset.sum_eq_single (sqOf M z.1)]
    · rw [← Finset.mul_prod_erase B _ hzB]
      congr 1
      · rw [List.filter_append, List.filter_cons_of_pos (by simp), List.filter_nil, iterCoordDeriv_append]
        rfl
      · refine Finset.prod_congr rfl fun Δ hΔ => ?_
        have hne : sqOf M z.1 ≠ Δ := (Finset.mem_erase.mp hΔ).1.symm
        rw [List.filter_append, List.filter_cons_of_neg (by simp [hne]), List.filter_nil, List.append_nil]
    · intro Δ hΔ hne
      have h0 := coordDeriv_eq_zero_of_not_mem_support
        (((hsp Δ hΔ).contDiff 1).differentiable (by decide)) (hdep Δ hΔ)
        (x := z) (by simp [Ne.symm hne]) φ
      rw [h0, zero_mul]
    · intro h; exact absurd hzB h

end

end SymmetryPhysics.QFT2D.Phi42D
