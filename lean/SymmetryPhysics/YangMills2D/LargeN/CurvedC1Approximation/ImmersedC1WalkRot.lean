/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.ImmersedC1FaceEquiv

/-!
# Canonical Walk Cyclic-Rotation Identity for Immersed `C¹` Subdivision

Proves that for ANY `γ : GenericImmersedC1Loop` with `K ≥ 1` crossings and ANY fine admissible
inscribed polygon `P` (`D : FineInscribedData γ hne n α P`), the polygonal walk `P.canonicalWalk`
is an exact cyclic rotation of `γ.canonicalWalk.flatMap D.dartChain` (`canonicalWalk_rot`).
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

namespace GenericImmersedC1Loop

namespace FineInscribedData

variable {γ : GenericImmersedC1Loop} {hne : γ.crossings ≠ []}
  {n : ℕ} {α : ℝ} {P : GenericPolygonalLoop}

/-- **Canonical Walk Cyclic-Rotation Identity:**
`P.canonicalWalk` is a cyclic rotation of `γ.canonicalWalk.flatMap D.dartChain`. -/
theorem canonicalWalk_rot (D : FineInscribedData γ hne n α P) :
    ∃ A B : List (P.Edge × Bool),
      γ.canonicalWalk.flatMap D.dartChain = A ++ B ∧ P.canonicalWalk = B ++ A := by
  let m := P.numVertices
  let i₀ : Fin m := D.crSeg ⟨0, D.h2K_pos⟩
  have hseg_single : ∀ r : Fin (2 * γ.crossings.length), ∀ j : ℕ, 1 ≤ j → j < D.arcSteps r →
      P.segWalk ⟨((D.crSeg r).1 + j) % m, Nat.mod_lt _ P.numVertices_pos⟩ =
        [(⟨⟨((D.crSeg r).1 + j) % m, Nat.mod_lt _ P.numVertices_pos⟩, ⟨0, Nat.succ_pos _⟩⟩, true)] := by
    intro r j hj1 hj2
    unfold GenericPolygonalLoop.segWalk
    set u : Fin m := ⟨((D.crSeg r).1 + j) % m, Nat.mod_lt _ P.numVertices_pos⟩
    have hsub : P.numSub u = 1 := D.numSub_uncrossed (D.intermediate_uncrossed r hj1 hj2)
    have hlen : (List.finRange (P.numSub u)).length = 1 := by rw [List.length_finRange, hsub]
    match hL : List.finRange (P.numSub u) with
    | [a] =>
      have ha : a = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by have := a.2; omega)
      simp [ha]
    | [] => rw [hL] at hlen; simp at hlen
    | _ :: _ :: _ => rw [hL] at hlen; simp at hlen
  have hseg_cr : ∀ r : Fin (2 * γ.crossings.length),
      P.segWalk (D.crSeg r) =
        [(⟨D.crSeg r, ⟨0, Nat.succ_pos _⟩⟩, true),
         (⟨D.crSeg r, ⟨1, by rw [D.numSub_crSeg]; omega⟩⟩, true)] := by
    intro r; unfold GenericPolygonalLoop.segWalk
    have hsub : P.numSub (D.crSeg r) = 2 := D.numSub_crSeg r
    have hlen : (List.finRange (P.numSub (D.crSeg r))).length = 2 := by rw [List.length_finRange, hsub]
    match hL : List.finRange (P.numSub (D.crSeg r)) with
    | [a, b] =>
      have ha : a = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by
        have := congrArg (fun l : List (Fin (P.numSub (D.crSeg r))) => l[0]?) hL
        simp [hsub] at this; exact congrArg Fin.val this.symm)
      have hb : b = ⟨1, by rw [D.numSub_crSeg]; omega⟩ := Fin.ext (by
        have := congrArg (fun l : List (Fin (P.numSub (D.crSeg r))) => l[1]?) hL
        simp [hsub] at this; exact congrArg Fin.val this.symm)
      simp [ha, hb]
    | [] => rw [hL] at hlen; simp at hlen
    | [_] => rw [hL] at hlen; simp at hlen
    | _ :: _ :: _ :: _ => rw [hL] at hlen; simp at hlen
  let pre := ((List.finRange m).take i₀.1).flatMap P.segWalk ++ [(⟨i₀, ⟨0, Nat.succ_pos _⟩⟩, true)]
  let post := (⟨i₀, ⟨1, by rw [D.numSub_crSeg]; omega⟩⟩, true) ::
    ((List.finRange m).drop (i₀.1 + 1)).flatMap P.segWalk
  have hP_split : P.canonicalWalk = pre ++ post := by
    unfold GenericPolygonalLoop.canonicalWalk
    rw [← List.flatMap_def]
    have hfr : List.finRange m = (List.finRange m).take i₀.1 ++ [i₀] ++ (List.finRange m).drop (i₀.1 + 1) := by
      have h1 := List.take_append_drop i₀.1 (List.finRange m)
      rw [List.drop_eq_getElem_cons (by simp [i₀.2])] at h1
      simpa [List.append_assoc] using h1.symm
    conv_lhs => rw [hfr]
    simp only [List.flatMap_append, List.flatMap_cons,
      hseg_cr ⟨0, D.h2K_pos⟩, i₀, pre, post, List.append_assoc, List.cons_append, List.nil_append]
  let rotSeg (s : ℕ) : Fin m := ⟨(i₀.1 + s) % m, Nat.mod_lt _ P.numVertices_pos⟩
  have hpost_pre : post ++ pre =
      (⟨i₀, ⟨1, by rw [D.numSub_crSeg]; omega⟩⟩, true) ::
      ((List.range (m - 1)).flatMap fun t => P.segWalk (rotSeg (t + 1))) ++
      [(⟨i₀, ⟨0, Nat.succ_pos _⟩⟩, true)] := by
    have hrot_eq : ((List.finRange m).drop (i₀.1 + 1)) ++ ((List.finRange m).take i₀.1) =
        (List.range (m - 1)).map fun t => rotSeg (t + 1) := by
      refine List.ext_getElem (by simp; have := i₀.2; have := P.numVertices_pos; omega) fun t ht1 ht2 => ?_
      simp only [List.getElem_map, List.getElem_range]
      by_cases hlt : t < m - (i₀.1 + 1)
      · rw [List.getElem_append_left (by simp; omega), List.getElem_drop]
        apply Fin.ext; simp [rotSeg, Nat.mod_eq_of_lt (by omega : i₀.1 + (t + 1) < m)]; omega
      · rw [List.getElem_append_right (by simp; omega), List.getElem_take]
        apply Fin.ext; simp only [List.getElem_finRange, rotSeg]
        have h1 : i₀.1 + (t + 1) = (t - (m - (i₀.1 + 1))) + m := by have := i₀.2; simp at ht2; omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := i₀.2; simp at ht2; omega)]
        simp [List.length_drop, List.length_finRange]
    dsimp only [post, pre]
    rw [List.cons_append, ← List.append_assoc, ← List.flatMap_append, hrot_eq, List.flatMap_map]
    simp
  let prefSteps (k : ℕ) : ℕ :=
    ((List.finRange (2 * γ.crossings.length)).take k).map D.arcSteps |>.sum
  have hpref_pos : ∀ k, 1 ≤ k → k ≤ 2 * γ.crossings.length → 1 ≤ prefSteps k := by
    intro k hk1 hk2
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
    dsimp only [prefSteps]
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.map_append, List.sum_append]
    have := (D.arcSteps_spec ⟨k', by omega⟩).1; simp; omega
  have hmod_assoc : ∀ a b c : ℕ, (a + (b + c)) % m = ((a + b) % m + c) % m := fun a b c => by
    rw [← add_assoc, Nat.mod_add_mod]
  have hpref_cr : ∀ k (hk : k < 2 * γ.crossings.length),
      rotSeg (prefSteps k) = D.crSeg ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro _; apply Fin.ext; simp [prefSteps, rotSeg, i₀, Nat.mod_eq_of_lt i₀.2]
    | succ k ih =>
      intro hk
      have htk : (List.finRange (2 * γ.crossings.length)).take (k + 1) =
          (List.finRange (2 * γ.crossings.length)).take k ++ [⟨k, by omega⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
      have hps : prefSteps (k + 1) = prefSteps k + D.arcSteps ⟨k, by omega⟩ := by
        dsimp only [prefSteps]; rw [htk, List.map_append, List.sum_append]; simp
      rw [hps]
      have hih := ih (by omega)
      have hnext := (D.arcSteps_spec ⟨k, by omega⟩).2.2.2.2
      have hfn : finNext D.h2K_pos ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := Fin.ext (by simp [finNext, Nat.mod_eq_of_lt hk])
      rw [hfn] at hnext
      rw [← hnext]; apply Fin.ext; dsimp only [rotSeg]
      have h1 : (D.crSeg ⟨k, by omega⟩).1 = (i₀.1 + prefSteps k) % m := congrArg Fin.val hih.symm
      rw [h1]; exact hmod_assoc _ _ _
  have hpref_full : prefSteps (2 * γ.crossings.length) = m := by
    dsimp only [prefSteps]; rw [List.take_of_length_le (by simp)]
    have hcard : Fintype.card (Σ r : Fin (2 * γ.crossings.length), Fin (D.arcSteps r)) = m := by
      have heq : (Σ r : Fin (2 * γ.crossings.length), Fin (D.arcSteps r)) ≃ Fin m :=
        Equiv.ofBijective (fun p => ⟨((D.crSeg p.1).1 + p.2.1) % m, Nat.mod_lt _ P.numVertices_pos⟩)
          ⟨fun p₁ p₂ h => by obtain ⟨_, _, hu⟩ := D.seg_partition _; exact (hu p₁ h).trans (hu p₂ rfl).symm,
           fun u => let ⟨p, hp, _⟩ := D.seg_partition u; ⟨p, hp⟩⟩
      rw [Fintype.card_congr heq, Fintype.card_fin]
    rw [Fintype.card_sigma] at hcard; simp only [Fintype.card_fin] at hcard
    rw [← hcard]; exact (Fin.sum_univ_def D.arcSteps).symm
  have hflat_eq_map : ∀ (l : List ℕ) (f : ℕ → P.Edge × Bool) (g : ℕ → List (P.Edge × Bool)),
      (∀ x ∈ l, g x = [f x]) → l.flatMap g = l.map f := by
    intro l f g h; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.flatMap_cons, List.map_cons, h a List.mem_cons_self, List.singleton_append]
      exact congrArg (f a :: ·) (ih fun x hx => h x (List.mem_cons_of_mem a hx))
  have hind : ∀ k (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * γ.crossings.length),
      ((List.finRange (2 * γ.crossings.length)).take k).flatMap D.fwdChain =
        (⟨i₀, ⟨1, by rw [D.numSub_crSeg]; omega⟩⟩, true) ::
        ((List.range (prefSteps k - 1)).flatMap fun t => P.segWalk (rotSeg (t + 1))) ++
        [(⟨rotSeg (prefSteps k), ⟨0, Nat.succ_pos _⟩⟩, true)] := by
    intro k; induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk2
      by_cases hk0 : k = 0
      · subst hk0
        have htk : (List.finRange (2 * γ.crossings.length)).take 1 = [⟨0, D.h2K_pos⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [D.h2K_pos])]; simp
        have hps : prefSteps 1 = D.arcSteps ⟨0, D.h2K_pos⟩ := by dsimp only [prefSteps]; rw [htk]; simp
        rw [htk, List.flatMap_singleton, hps]
        unfold fwdChain
        have hmids : ((List.range (D.arcSteps ⟨0, D.h2K_pos⟩ - 1)).flatMap fun t => P.segWalk (rotSeg (t + 1))) =
            (List.range (D.arcSteps ⟨0, D.h2K_pos⟩ - 1)).map fun j =>
              (⟨⟨(i₀.1 + (j + 1)) % m, Nat.mod_lt _ P.numVertices_pos⟩, ⟨0, Nat.succ_pos _⟩⟩, true) :=
          hflat_eq_map _ _ _ fun j hj => by
            rw [List.mem_range] at hj
            exact hseg_single ⟨0, D.h2K_pos⟩ (j + 1) (by omega)
              (by have := (D.arcSteps_spec ⟨0, D.h2K_pos⟩).1; omega)
        have hlast : rotSeg (D.arcSteps ⟨0, D.h2K_pos⟩) = D.crSeg (finNext D.h2K_pos ⟨0, D.h2K_pos⟩) :=
          (D.arcSteps_spec ⟨0, D.h2K_pos⟩).2.2.2.2
        rw [hlast, hmids]
      · have htk : (List.finRange (2 * γ.crossings.length)).take (k + 1) =
            (List.finRange (2 * γ.crossings.length)).take k ++ [⟨k, by omega⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        have hps : prefSteps (k + 1) = prefSteps k + D.arcSteps ⟨k, by omega⟩ := by
          dsimp only [prefSteps]; rw [htk, List.map_append, List.sum_append]; simp
        have hcr_k : rotSeg (prefSteps k) = D.crSeg ⟨k, by omega⟩ := hpref_cr k (by omega)
        have hps_pos : 1 ≤ prefSteps k := hpref_pos k (by omega) (by omega)
        have harc_pos : 1 ≤ D.arcSteps ⟨k, by omega⟩ := (D.arcSteps_spec ⟨k, by omega⟩).1
        rw [htk, List.flatMap_append, List.flatMap_singleton, ih (by omega) (by omega)]
        have hrange_split : List.range (prefSteps (k + 1) - 1) =
            List.range (prefSteps k - 1) ++ [prefSteps k - 1] ++
            (List.range (D.arcSteps ⟨k, by omega⟩ - 1)).map (fun j => prefSteps k + j) := by
          rw [show prefSteps (k + 1) - 1 = prefSteps k + (D.arcSteps ⟨k, by omega⟩ - 1) by omega,
            List.range_add, show prefSteps k = (prefSteps k - 1) + 1 by omega, List.range_succ]
          simp [List.append_assoc]
        rw [hrange_split, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
        have hmid_seg : P.segWalk (rotSeg (prefSteps k - 1 + 1)) =
            [(⟨rotSeg (prefSteps k), ⟨0, Nat.succ_pos _⟩⟩, true),
             (⟨D.crSeg ⟨k, by omega⟩, ⟨1, by rw [D.numSub_crSeg]; omega⟩⟩, true)] := by
          rw [Nat.sub_add_cancel hps_pos, hcr_k]; exact hseg_cr ⟨k, by omega⟩
        have htail_seg : ((List.range (D.arcSteps ⟨k, by omega⟩ - 1)).flatMap fun j =>
            P.segWalk (rotSeg (prefSteps k + j + 1))) =
            (List.range (D.arcSteps ⟨k, by omega⟩ - 1)).map fun j =>
              (⟨⟨((D.crSeg ⟨k, by omega⟩).1 + (j + 1)) % m, Nat.mod_lt _ P.numVertices_pos⟩,
                ⟨0, Nat.succ_pos _⟩⟩, true) :=
          hflat_eq_map _ _ _ fun j hj => by
            rw [List.mem_range] at hj
            have hrot_j : rotSeg (prefSteps k + j + 1) =
                ⟨((D.crSeg ⟨k, by omega⟩).1 + (j + 1)) % m, Nat.mod_lt _ P.numVertices_pos⟩ := by
              apply Fin.ext; dsimp only [rotSeg]
              have h1 : (D.crSeg ⟨k, by omega⟩).1 = (i₀.1 + prefSteps k) % m := congrArg Fin.val hcr_k.symm
              rw [h1, show prefSteps k + j + 1 = prefSteps k + (j + 1) by omega]
              exact hmod_assoc _ _ _
            rw [hrot_j]; exact hseg_single ⟨k, by omega⟩ (j + 1) (by omega) (by omega)
        have hlast_k : rotSeg (prefSteps (k + 1)) = D.crSeg (finNext D.h2K_pos ⟨k, by omega⟩) := by
          rw [hps, ← (D.arcSteps_spec ⟨k, by omega⟩).2.2.2.2]; apply Fin.ext; dsimp only [rotSeg]
          have h1 : (D.crSeg ⟨k, by omega⟩).1 = (i₀.1 + prefSteps k) % m := congrArg Fin.val hcr_k.symm
          rw [h1]; exact hmod_assoc _ _ _
        unfold fwdChain
        rw [hmid_seg, htail_seg, hlast_k]
        simp only [List.cons_append, List.append_assoc, List.nil_append]
        rfl
  have hfull := hind (2 * γ.crossings.length) (by have := D.h2K_pos; omega) le_rfl
  rw [List.take_of_length_le (by simp), hpref_full] at hfull
  have hrot_m : rotSeg m = i₀ := Fin.ext (by dsimp only [rotSeg]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2])
  rw [hrot_m] at hfull
  have hcan_eq : γ.canonicalWalk.flatMap D.dartChain = post ++ pre := by
    unfold GenericImmersedC1Loop.canonicalWalk
    rw [List.flatMap_map]
    change (List.finRange (2 * γ.crossings.length)).flatMap D.fwdChain = post ++ pre
    rw [hfull, hpost_pre]
  exact ⟨post, pre, hcan_eq, hP_split⟩

end FineInscribedData

end GenericImmersedC1Loop

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
