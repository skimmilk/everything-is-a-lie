/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.SubdivisionMasterField
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalWitnessHelpers

/-!
# Combinatorial Orbit Subdivision, Holonomy Conjugation, and Vertex-Telescoping Lemmas

Provides three general algebraic building blocks linking a coarse planar map `(D₁, φ₁)` to a
subdivided planar map `(D₂, φ₂)` obtained by replacing each dart `d : D₁` with a nonempty chain
`chain d : List D₂`:

1. **Orbit-Subdivision Bijection (`permOrbit_subdivision`):**
   proves that `embed d := (chain d).head` induces an explicit bijection
   `PermOrbit φ₁ ≃ PermOrbit φ₂`, identifies `permOrbitList φ₂ (embed d) = (permOrbitList φ₁ d).flatMap chain`,
   and proves that for every `x` in the orbit of `embed d`, `permOrbitList φ₂ x` is a cyclic
   rotation of `(permOrbitList φ₁ d).flatMap chain`.
2. **Holonomy Conjugation and Reversal (`edgePathHol_append_conj`, `edgePathHol_reverse_inv`,
   `edgePathHol_flatMap_chain`):**
   proves that cyclic shifts of edge walks produce conjugate holonomies in `CompactU N`, reversal
   with orientation flip inverts holonomy, and flatMapping through edge chains evaluates identically
   to `edgePathHol (fun e => edgePathHol U (chain e))`.
3. **Closed-Cycle Vertex Telescoping (`list_sum_vertex_telescope`):**
   for any closed dart cycle `L` and vertex potential `ψ : V → ℝ`,
   `∑_{d ∈ L} (ψ (src d) - ψ (tgt d)) = 0`.
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open SymmetryPhysics.CompactLie
open SymmetryPhysics.YangMills2D.PlanarGraphReduction
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

/-! ### 1. Permutation-Orbit Subdivision Bijection -/

lemma permOrbitList_ne_nil {D : Type*} [Fintype D] [DecidableEq D]
    (φ : Equiv.Perm D) (d : D) : permOrbitList φ d ≠ [] := by
  intro h
  have hlen : (permOrbitList φ d).length = 0 := by rw [h]; rfl
  simp [permOrbitList] at hlen
  exact absurd hlen (permPeriod_pos φ d).ne'

lemma permOrbitList_head {D : Type*} [Fintype D] [DecidableEq D]
    (φ : Equiv.Perm D) (d : D) :
    (permOrbitList φ d)[0]'(List.length_pos_iff.mpr (permOrbitList_ne_nil φ d)) = d := by
  simp [permOrbitList]

lemma permOrbitList_step {D : Type*} [Fintype D] [DecidableEq D]
    (φ : Equiv.Perm D) (d : D) (k : ℕ) (hk : k < (permOrbitList φ d).length) :
    φ ((permOrbitList φ d)[k]'hk) =
      (permOrbitList φ d)[(k + 1) % (permOrbitList φ d).length]'(Nat.mod_lt _ (by omega)) := by
  have hlen : (permOrbitList φ d).length = permPeriod φ d := by simp [permOrbitList]
  have hget : ∀ m (hm : m < (permOrbitList φ d).length),
      (permOrbitList φ d)[m]'hm = (φ ^ m) d := fun m hm => by simp [permOrbitList]
  rw [hget k hk, hget _ (Nat.mod_lt _ (by omega))]
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
  by_cases hlt : k + 1 < permPeriod φ d
  · rw [hlen, Nat.mod_eq_of_lt hlt]
  · have heq : k + 1 = permPeriod φ d := by omega
    rw [hlen, heq, Nat.mod_self, pow_zero, Equiv.Perm.one_apply, pow_permPeriod]

/-- **Combinatorial Orbit-Subdivision Theorem:**
if `chain : D₁ → List D₂` partitions `D₂` into pairwise-disjoint nonempty `Nodup` lists along which
`φ₂` steps sequentially and jumps from the last element of `chain d` to the head of `chain (φ₁ d)`,
then `d ↦ (chain d).head` induces a bijection `PermOrbit φ₁ ≃ PermOrbit φ₂`, the `φ₂`-orbit list
of `(chain d).head` equals `(permOrbitList φ₁ d).flatMap chain`, and the `φ₂`-orbit list of any
element in that orbit is a cyclic rotation of `(permOrbitList φ₁ d).flatMap chain`. -/
theorem permOrbit_subdivision {D₁ D₂ : Type} [Fintype D₁] [DecidableEq D₁]
    [Fintype D₂] [DecidableEq D₂]
    (φ₁ : Equiv.Perm D₁) (φ₂ : Equiv.Perm D₂)
    (chain : D₁ → List D₂)
    (hne : ∀ d : D₁, chain d ≠ [])
    (hnodup : ∀ d : D₁, (chain d).Nodup)
    (hdisj : ∀ d₁ d₂ : D₁, d₁ ≠ d₂ → List.Disjoint (chain d₁) (chain d₂))
    (hcover : ∀ x : D₂, ∃ d : D₁, x ∈ chain d)
    (hstep : ∀ (d : D₁) (k : ℕ) (hk : k + 1 < (chain d).length),
      φ₂ ((chain d)[k]'(by omega)) = (chain d)[k + 1]'hk)
    (hjump : ∀ d : D₁,
      φ₂ ((chain d).getLast (hne d)) = (chain (φ₁ d)).head (hne (φ₁ d))) :
    let embed : D₁ → D₂ := fun d => (chain d).head (hne d)
    ∃ e : PermOrbit φ₁ ≃ PermOrbit φ₂,
      (∀ d : D₁, e (permOrbitMk φ₁ d) = permOrbitMk φ₂ (embed d)) ∧
      (∀ d : D₁, permOrbitList φ₂ (embed d) = (permOrbitList φ₁ d).flatMap chain) ∧
      (∀ (d : D₁) (x : D₂), permOrbitMk φ₂ x = permOrbitMk φ₂ (embed d) →
        ∃ A B : List D₂, (permOrbitList φ₁ d).flatMap chain = A ++ B ∧
          permOrbitList φ₂ x = B ++ A) := by
  intro embed
  -- For every `d : D₁`, `L := (permOrbitList φ₁ d).flatMap chain` is a `Nodup` closed `φ₂`-cycle!
  have hL_props : ∀ d : D₁,
      let L := (permOrbitList φ₁ d).flatMap chain
      (∀ x : D₂, permOrbitMk φ₂ x = permOrbitMk φ₂ (embed d) ↔ x ∈ L) ∧
      permOrbitList φ₂ (embed d) = L ∧
      (∀ U V : List D₂, ∀ x : D₂, L = U ++ [x] ++ V → (permOrbitList φ₂ x).tail = V ++ U) := by
    intro d L
    have hL_ne : L ≠ [] := by
      intro h0
      have hd_mem : d ∈ permOrbitList φ₁ d := (mem_permOrbitList_iff φ₁ d d).mpr rfl
      have hhead : embed d ∈ L := List.mem_flatMap.mpr ⟨d, hd_mem, List.head_mem (hne d)⟩
      rw [h0] at hhead; cases hhead
    have hL_nd : L.Nodup := by
      dsimp only [L]
      rw [List.nodup_flatMap]
      refine ⟨fun a _ => hnodup a, ?_⟩
      exact (permOrbitList_nodup φ₁ d).imp fun hne_ab => hdisj _ _ hne_ab
    -- Step condition `φ₂ L[m] = L[(m + 1) % L.length]`:
    -- Decompose `L` at every index `m` by locating which block `chain a` contains `L[m]`.
    have hflat_step : ∀ (a : D₁) (U V : List D₂) (hL_eq : L = U ++ chain a ++ V)
        (k : ℕ) (hk : k < (chain a).length),
          let m := U.length + k
          have hm : m < L.length := by rw [hL_eq]; simp; omega
          L[m]'hm = (chain a)[k]'hk ∧
          φ₂ (L[m]'hm) = L[(m + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hL_ne)) := by
      intro a U V hL_eq k hk m hm
      have hget_mk : L[m]'hm = (chain a)[k]'hk := by
        have h1 : (U ++ chain a ++ V)[U.length + k]'(by simp; omega) = (chain a)[k]'hk := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (Nat.le_add_right _ _)]
          simp
        simpa only [m, hL_eq] using h1
      refine ⟨hget_mk, ?_⟩
      by_cases hlast : k + 1 < (chain a).length
      · rw [hget_mk, hstep a k hlast]
        have hm1 : m + 1 < L.length := by rw [hL_eq]; simp; omega
        simp only [Nat.mod_eq_of_lt hm1]
        have h1 : (U ++ chain a ++ V)[U.length + (k + 1)]'(by simp; omega) = (chain a)[k + 1]'hlast := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (Nat.le_add_right _ _)]
          simp
        have hrew : m + 1 = U.length + (k + 1) := by dsimp only [m]; omega
        simpa only [hrew, hL_eq] using h1.symm
      · have hkeq : k + 1 = (chain a).length := by omega
        have hgl : (chain a)[k]'hk = (chain a).getLast (hne a) := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        rw [hget_mk, hgl, hjump a]
        have ha_mem : a ∈ permOrbitList φ₁ d := by
          have : embed a ∈ L := by rw [hL_eq]; exact List.mem_append_left _ (List.mem_append_right _ (List.head_mem (hne a)))
          rcases List.mem_flatMap.mp this with ⟨b, hb, hmem⟩
          by_cases hab : a = b
          · rwa [hab]
          · exact absurd hmem (hdisj a b hab (List.head_mem (hne a)))
        obtain ⟨j, hj, hja⟩ := List.getElem_of_mem ha_mem
        have hU_eq : U = ((permOrbitList φ₁ d).take j).flatMap chain := by
          have hsplit : permOrbitList φ₁ d =
              (permOrbitList φ₁ d).take j ++ [a] ++ (permOrbitList φ₁ d).drop (j + 1) := by
            rw [← hja, List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hj,
              List.take_append_drop]
          have hL2 : L = ((permOrbitList φ₁ d).take j).flatMap chain ++ chain a ++
              ((permOrbitList φ₁ d).drop (j + 1)).flatMap chain := by
            dsimp only [L]; conv_lhs => rw [hsplit]
            simp [List.flatMap_append]
          have hidx1 : L.idxOf (embed a) = U.length := by
            have h1 := hL_nd.idxOf_getElem U.length (by rw [hL_eq]; simp; exact Or.inl (List.length_pos_iff.mpr (hne a)))
            have hget0 : L[U.length]'(by rw [hL_eq]; simp; exact Or.inl (List.length_pos_iff.mpr (hne a))) = embed a := by
              have : (U ++ chain a ++ V)[U.length]'(by simp; exact Or.inl (List.length_pos_iff.mpr (hne a))) = (chain a)[0]'(List.length_pos_iff.mpr (hne a)) := by
                rw [List.getElem_append_left (by simp; exact List.length_pos_iff.mpr (hne a)),
                  List.getElem_append_right (le_refl _)]; simp
              simpa only [hL_eq, embed, List.head_eq_getElem_zero] using this
            rwa [hget0] at h1
          have hidx2 : L.idxOf (embed a) = (((permOrbitList φ₁ d).take j).flatMap chain).length := by
            set U₂ := ((permOrbitList φ₁ d).take j).flatMap chain
            have h1 := hL_nd.idxOf_getElem U₂.length (by rw [hL2]; simp; exact Or.inl (List.length_pos_iff.mpr (hne a)))
            have hget0 : L[U₂.length]'(by rw [hL2]; simp; exact Or.inl (List.length_pos_iff.mpr (hne a))) = embed a := by
              have : (U₂ ++ chain a ++ ((permOrbitList φ₁ d).drop (j + 1)).flatMap chain)[U₂.length]'(by simp; exact Or.inl (List.length_pos_iff.mpr (hne a))) =
                  (chain a)[0]'(List.length_pos_iff.mpr (hne a)) := by
                rw [List.getElem_append_left (by simp; exact List.length_pos_iff.mpr (hne a)),
                  List.getElem_append_right (le_refl _)]; simp
              simpa only [hL2, embed, List.head_eq_getElem_zero] using this
            rwa [hget0] at h1
          have hlen_U : U.length = (((permOrbitList φ₁ d).take j).flatMap chain).length := hidx1.symm.trans hidx2
          have htake : L.take U.length = U := by rw [hL_eq, List.append_assoc, List.take_left]
          have htake2 : L.take (((permOrbitList φ₁ d).take j).flatMap chain).length =
              ((permOrbitList φ₁ d).take j).flatMap chain := by
            rw [hL2, List.append_assoc, List.take_left]
          rw [← htake, hlen_U, htake2]
        have hstep_j := permOrbitList_step φ₁ d j hj
        rw [hja] at hstep_j
        by_cases hj1 : j + 1 < (permOrbitList φ₁ d).length
        · simp only [Nat.mod_eq_of_lt hj1] at hstep_j
          have hsplit2 : permOrbitList φ₁ d =
              (permOrbitList φ₁ d).take j ++ [a, φ₁ a] ++ (permOrbitList φ₁ d).drop (j + 2) := by
            rw [hstep_j, ← hja]
            have h1 := List.take_append_drop j (permOrbitList φ₁ d)
            rw [List.drop_eq_getElem_cons hj, List.drop_eq_getElem_cons hj1] at h1
            simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 ⊢
            exact h1.symm
          have hL3 : L = U ++ chain a ++ (chain (φ₁ a) ++ ((permOrbitList φ₁ d).drop (j + 2)).flatMap chain) := by
            dsimp only [L]; conv_lhs => rw [hsplit2]
            rw [hU_eq]; simp [List.flatMap_append, List.append_assoc]
          have hm1_lt : m + 1 < L.length := by
            rw [hL3]; dsimp only [m]; simp; have := List.length_pos_iff.mpr (hne (φ₁ a)); omega
          simp only [Nat.mod_eq_of_lt hm1_lt]
          set W := U ++ chain a ++ (chain (φ₁ a) ++ ((permOrbitList φ₁ d).drop (j + 2)).flatMap chain)
          have hget_next : W[U.length + (chain a).length]'(by dsimp only [W]; simp; exact Or.inl (List.length_pos_iff.mpr (hne (φ₁ a)))) =
              (chain (φ₁ a)).head (hne (φ₁ a)) := by
            dsimp only [W]
            rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; exact List.length_pos_iff.mpr (hne (φ₁ a)))]
            simp [List.head_eq_getElem_zero]
          have hrew : m + 1 = U.length + (chain a).length := by dsimp only [m]; omega
          simpa only [hrew, hL3] using hget_next.symm
        · have hj_last : j + 1 = (permOrbitList φ₁ d).length := by omega
          simp only [hj_last, Nat.mod_self, permOrbitList_head] at hstep_j
          have hsplit2 : permOrbitList φ₁ d = (permOrbitList φ₁ d).take j ++ [a] := by
            have h1 := List.take_append_drop j (permOrbitList φ₁ d)
            rw [List.drop_eq_getElem_cons hj, List.drop_eq_nil_of_le (by omega), hja] at h1
            exact h1.symm
          have hL3 : L = U ++ chain a := by
            dsimp only [L]; conv_lhs => rw [hsplit2]
            rw [hU_eq]; simp [List.flatMap_append]
          have hm1_eq : m + 1 = L.length := by rw [hL3]; dsimp only [m]; simp; omega
          simp only [hm1_eq, Nat.mod_self, hstep_j]
          have hsplit0 : permOrbitList φ₁ d = d :: (permOrbitList φ₁ d).tail := by
            have := List.cons_head_tail (permOrbitList_ne_nil φ₁ d)
            simpa [List.head_eq_getElem_zero, permOrbitList_head] using this.symm
          have hL0 : L = chain d ++ ((permOrbitList φ₁ d).tail).flatMap chain := by
            dsimp only [L]; conv_lhs => rw [hsplit0]; simp
          have hget0 : (chain d ++ ((permOrbitList φ₁ d).tail).flatMap chain)[0]'(by simp; exact Or.inl (List.length_pos_iff.mpr (hne d))) =
              (chain d).head (hne d) := by
            rw [List.getElem_append_left (List.length_pos_iff.mpr (hne d)), List.head_eq_getElem_zero]
          simpa only [hL0] using hget0.symm
    -- Now invoke `permOrbitList_of_cycle` on `L`!
    have hL_step : ∀ (m : ℕ) (hm : m < L.length),
        φ₂ (L[m]'hm) = L[(m + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hL_ne)) := by
      intro m hm
      have hmem : L[m]'hm ∈ L := List.getElem_mem hm
      rcases List.mem_flatMap.mp hmem with ⟨a, ha, hma⟩
      obtain ⟨j, hj, hja⟩ := List.getElem_of_mem ha
      have hsplit : permOrbitList φ₁ d =
          (permOrbitList φ₁ d).take j ++ [a] ++ (permOrbitList φ₁ d).drop (j + 1) := by
        rw [← hja, List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hj, List.take_append_drop]
      set U := ((permOrbitList φ₁ d).take j).flatMap chain
      set V := ((permOrbitList φ₁ d).drop (j + 1)).flatMap chain
      have hL_eq : L = U ++ chain a ++ V := by
        dsimp only [L, U, V]; conv_lhs => rw [hsplit]
        simp [List.flatMap_append, List.append_assoc]
      obtain ⟨k, hk, hka⟩ := List.getElem_of_mem hma
      have hpr := hflat_step a U V hL_eq k hk
      have hmeq : m = U.length + k := by
        have h1 := hL_nd.idxOf_getElem m hm
        have h2 := hL_nd.idxOf_getElem (U.length + k) (by rw [hL_eq]; simp; omega)
        rw [hpr.1, hka] at h2; linarith only [h1, h2]
      subst hmeq; exact hpr.2
    have hcyc := permOrbitList_of_cycle φ₂ hL_ne hL_nd hL_step
    have hd0 : L[0]'(List.length_pos_iff.mpr hL_ne) = embed d := by
      have hsplit0 : permOrbitList φ₁ d = d :: (permOrbitList φ₁ d).tail := by
        have := List.cons_head_tail (permOrbitList_ne_nil φ₁ d)
        simpa [List.head_eq_getElem_zero, permOrbitList_head] using this.symm
      have hL0 : L = chain d ++ ((permOrbitList φ₁ d).tail).flatMap chain := by
        dsimp only [L]; conv_lhs => rw [hsplit0]; simp
      have hget0 : (chain d ++ ((permOrbitList φ₁ d).tail).flatMap chain)[0]'(by simp; exact Or.inl (List.length_pos_iff.mpr (hne d))) =
          embed d := by
        rw [List.getElem_append_left (List.length_pos_iff.mpr (hne d))]; dsimp only [embed]; rw [List.head_eq_getElem_zero]
      simpa only [hL0] using hget0
    rw [hd0] at hcyc
    exact hcyc
  -- Build the orbit equivalence `e : PermOrbit φ₁ ≃ PermOrbit φ₂`!
  have hwell : ∀ d₁ d₂ : D₁, permOrbitMk φ₁ d₁ = permOrbitMk φ₁ d₂ →
      permOrbitMk φ₂ (embed d₁) = permOrbitMk φ₂ (embed d₂) := by
    intro d₁ d₂ h12
    have hmem : embed d₁ ∈ (permOrbitList φ₁ d₂).flatMap chain :=
      List.mem_flatMap.mpr ⟨d₁, (mem_permOrbitList_iff φ₁ d₂ d₁).mpr h12, List.head_mem (hne d₁)⟩
    exact ((hL_props d₂).1 (embed d₁)).mpr hmem
  have hinj : ∀ d₁ d₂ : D₁, permOrbitMk φ₂ (embed d₁) = permOrbitMk φ₂ (embed d₂) →
      permOrbitMk φ₁ d₁ = permOrbitMk φ₁ d₂ := by
    intro d₁ d₂ h12
    have hmem := ((hL_props d₂).1 (embed d₁)).mp h12
    rcases List.mem_flatMap.mp hmem with ⟨b, hb, hmb⟩
    have hEq : d₁ = b := by
      by_contra hne_b
      exact absurd hmb (hdisj d₁ b hne_b (List.head_mem (hne d₁)))
    rw [hEq]; exact (mem_permOrbitList_iff φ₁ d₂ b).mp hb
  let toFun : PermOrbit φ₁ → PermOrbit φ₂ :=
    Quot.lift (fun d => permOrbitMk φ₂ (embed d)) fun a b h =>
      hwell a b (Quot.sound h)
  have htoFun_inj : Function.Injective toFun := by
    intro f₁ f₂ hEq
    obtain ⟨d₁, rfl⟩ := permOrbitMk_surjective φ₁ f₁
    obtain ⟨d₂, rfl⟩ := permOrbitMk_surjective φ₁ f₂
    exact hinj d₁ d₂ hEq
  have htoFun_surj : Function.Surjective toFun := by
    intro g
    obtain ⟨x, rfl⟩ := permOrbitMk_surjective φ₂ g
    obtain ⟨d, hd⟩ := hcover x
    refine ⟨permOrbitMk φ₁ d, ?_⟩
    have hmem : x ∈ (permOrbitList φ₁ d).flatMap chain :=
      List.mem_flatMap.mpr ⟨d, (mem_permOrbitList_iff φ₁ d d).mpr rfl, hd⟩
    exact (((hL_props d).1 x).mpr hmem).symm
  refine ⟨Equiv.ofBijective toFun ⟨htoFun_inj, htoFun_surj⟩, fun _ => rfl,
    fun d => (hL_props d).2.1, fun d x hx => ?_⟩
  have hx_mem : x ∈ (permOrbitList φ₁ d).flatMap chain := ((hL_props d).1 x).mp hx
  obtain ⟨U, V, hUV⟩ := List.append_of_mem hx_mem
  refine ⟨U, x :: V, by simpa [List.append_assoc] using hUV, ?_⟩
  have htail := (hL_props d).2.2 U V x (by simpa [List.append_assoc] using hUV)
  have hcons : permOrbitList φ₂ x = x :: (permOrbitList φ₂ x).tail := by
    have := List.cons_head_tail (permOrbitList_ne_nil φ₂ x)
    simpa [List.head_eq_getElem_zero, permOrbitList_head] using this.symm
  rw [hcons, htail]; simp

/-! ### 2. Holonomy Conjugation, Reversal, and Subdivision Evaluation in `CompactU N` -/

lemma edgePathHol_append {N E : ℕ} (U : Fin E → CompactU N) (A B : List (Fin E × Bool)) :
    edgePathHol U (A ++ B) = edgePathHol U A * edgePathHol U B := by
  induction A with
  | nil => simp [edgePathHol]
  | cons s rest ih => simp only [List.cons_append, edgePathHol, ih, mul_assoc]

/-- Cyclic shift of a walk conjugates its holonomy in `CompactU N`. -/
lemma edgePathHol_append_conj {N E : ℕ} (U : Fin E → CompactU N) (A B : List (Fin E × Bool)) :
    ∃ g : CompactU N, edgePathHol U (B ++ A) = g * edgePathHol U (A ++ B) * g⁻¹ :=
  ⟨(edgePathHol U A)⁻¹, by
    rw [edgePathHol_append, edgePathHol_append]
    group⟩

/-- Reversing a walk and flipping every step orientation inverts its holonomy. -/
lemma edgePathHol_reverse_inv {N E : ℕ} (U : Fin E → CompactU N) (L : List (Fin E × Bool)) :
    edgePathHol U (L.reverse.map fun s => (s.1, !s.2)) = (edgePathHol U L)⁻¹ := by
  induction L with
  | nil => simp [edgePathHol]
  | cons s rest ih =>
    rcases s with ⟨e, b⟩
    simp only [List.reverse_cons, List.map_append, List.map_singleton, edgePathHol_append, ih,
      edgePathHol, mul_one, mul_inv_rev]
    congr 1
    cases b <;> simp [edgeStepHol]

/-- Evaluating `edgePathHol` on a subdivided walk `L.flatMap chain` equals evaluating on `L` with
the composite edge holonomies `e ↦ edgePathHol U (chain e)`. -/
lemma edgePathHol_flatMap_chain {N E₁ E₂ : ℕ}
    (chain : Fin E₁ → List (Fin E₂ × Bool)) (U : Fin E₂ → CompactU N)
    (L : List (Fin E₁ × Bool)) :
    edgePathHol (fun e => edgePathHol U (chain e)) L =
      edgePathHol U (L.flatMap fun s =>
        if s.2 then chain s.1 else (chain s.1).reverse.map fun t => (t.1, !t.2)) := by
  induction L with
  | nil => simp [edgePathHol]
  | cons s rest ih =>
    rcases s with ⟨e, b⟩
    simp only [List.flatMap_cons, edgePathHol_append, edgePathHol, ih]
    congr 1
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, edgeStepHol, edgePathHol_reverse_inv]
    · simp only [↓reduceIte, edgeStepHol]

/-! ### 3. Closed-Cycle Vertex Telescoping -/

/-- For any nonempty closed cycle `L` of steps `(u_k, v_k)` with `v_k = u_{(k+1) % m}`, the
sum of potential differences `∑_{s ∈ L} (ψ (src s) - ψ (tgt s))` telescopes identically to `0`. -/
lemma list_sum_vertex_telescope {α β : Type*} (src tgt : α → β) (ψ : β → ℝ)
    (L : List α) (hne : L ≠ [])
    (hclosed : ∀ (k : ℕ) (hk : k < L.length),
      tgt (L[k]'hk) = src (L[(k + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne)))) :
    (L.map fun s => ψ (src s) - ψ (tgt s)).sum = 0 := by
  have hlen : 0 < L.length := List.length_pos_iff.mpr hne
  have hsum : ∀ (m : ℕ) (hm : m ≤ L.length),
      ((L.take m).map fun s => ψ (src s) - ψ (tgt s)).sum =
        if m = 0 then (0 : ℝ) else ψ (src (L[0]'hlen)) - ψ (tgt (L[m - 1]'(by omega))) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have htm : L.take (m + 1) = L.take m ++ [L[m]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
      rw [htm, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih (by omega)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [if_neg hm0]
        have hconn := hclosed (m - 1) (by omega)
        have hmod : (m - 1 + 1) % L.length = m := by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
        simp only [hmod] at hconn
        simp only [Nat.add_sub_cancel]
        rw [hconn]; ring
  have hall := hsum L.length le_rfl
  rw [List.take_length, if_neg hlen.ne'] at hall
  have hlast := hclosed (L.length - 1) (by omega)
  have hmod : (L.length - 1 + 1) % L.length = 0 := by rw [Nat.sub_add_cancel hlen, Nat.mod_self]
  simp only [hmod] at hlast
  rw [hall, hlast, sub_self]

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
