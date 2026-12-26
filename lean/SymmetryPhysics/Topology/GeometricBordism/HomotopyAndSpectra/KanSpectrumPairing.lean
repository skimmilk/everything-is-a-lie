/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.GenEMSpectrumCohomology

/-!
# Mod-2 Kronecker Pairing and Generalized EM Homotopy–Cohomology Duality

Provides the core pairing and duality layer for Adams towers of Kan spectra:

1. **Mod-2 Kronecker pairing (`kanPiMod2Pairing`, `kanSpectrumPairing`):** natural pairing
   `H^t(X; 𝔽₂) → (π_t^s(X) →+ 𝔽₂)` vanishing on positive-degree Steenrod operations
   (`kanSpectrumPairing_actA_pos`) and agreeing with `genEMKanSpectrum_pi_nonneg` on
   `genEMFundClass` (`kanSpectrumPairing_genEMFundClass`).
2. **Homotopy–cohomology duality (`kanSpectrumPairingAHom`, `genEMPiEquivAHom`):**
   canonical additive group isomorphism
   `π_t^s(genEMKanSpectrum g) ≃+ AHom (freeAFType g) (suspendA t trivialAModule)`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism
open SimplicialOrderFaces SteenrodCupI SteenrodSquares SimplicialEM SimplicialEMLoop
  KanLoop KanHomotopy KanLoopPi KanSpectrumHofib KanSpectra KanSpectrumEM KanSpectrumGenEM
  ReducedSSetCohomology SpectrumCohomology HF2Cohomology GenEMCohomology
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.KanSpectrumPairing

/-! ### 1. Space-Level and Spectrum-Level Mod-2 Kronecker Pairing -/

section KroneckerPairing

private lemma ptSimplex_yoneda_δ {X : SSet.{0}} {x₀ : X _⦋0⦌} {m : ℕ}
    (s : X.PtSimplex (m + 1) x₀) (i : Fin (m + 2)) :
    X.δ i (SSet.yonedaEquiv s.map) = KanLoop.constSimplex X x₀ ⦋m⦌ := by
  have h := congrArg SSet.yonedaEquiv (s.δ_map i)
  rwa [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_const] at h

private lemma eval_cocycle_relStruct {X : SSet.{0}} {x₀ : X _⦋0⦌} {m : ℕ}
    (α : ReducedCocycle X x₀ (m + 1)) {s₁ s₂ : X.PtSimplex (m + 1) x₀}
    (R : SSet.PtSimplex.RelStruct s₁ s₂ (Fin.last (m + 1))) :
    α.1 (SSet.yonedaEquiv s₁.map) = α.1 (SSet.yonedaEquiv s₂.map) := by
  have hcoc : ∑ j : Fin (m + 3), α.1 (X.δ j (SSet.yonedaEquiv R.map)) = 0 := congrFun α.2.2 (SSet.yonedaEquiv R.map)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hcoc
  have hinit : ∑ j : Fin (m + 1), α.1 (X.δ j.castSucc.castSucc (SSet.yonedaEquiv R.map)) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have h := congrArg SSet.yonedaEquiv (R.δ_map_of_lt j.castSucc.castSucc (by change j.1 < m + 1; omega))
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_const] at h; rw [h]; exact α.2.1
  have h1 : X.δ (Fin.last (m + 1)).castSucc (SSet.yonedaEquiv R.map) = SSet.yonedaEquiv s₁.map := by
    have h := congrArg SSet.yonedaEquiv R.δ_castSucc_map; rwa [SSet.stdSimplex.yonedaEquiv_δ_comp] at h
  have h2 : X.δ (Fin.last (m + 2)) (SSet.yonedaEquiv R.map) = SSet.yonedaEquiv s₂.map := by
    have h := congrArg SSet.yonedaEquiv R.δ_succ_map; rwa [SSet.stdSimplex.yonedaEquiv_δ_comp] at h
  rw [hinit, zero_add, h1, h2] at hcoc
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hcoc

private lemma eval_cocycle_mulStruct {X : SSet.{0}} {x₀ : X _⦋0⦌} {m : ℕ}
    (α : ReducedCocycle X x₀ (m + 2)) {s₁ s₂ s₃ : X.PtSimplex (m + 2) x₀}
    (M : SSet.PtSimplex.MulStruct s₁ s₂ s₃ (Fin.last (m + 1))) :
    α.1 (SSet.yonedaEquiv s₃.map) = α.1 (SSet.yonedaEquiv s₁.map) + α.1 (SSet.yonedaEquiv s₂.map) := by
  have hcoc : ∑ j : Fin (m + 4), α.1 (X.δ j (SSet.yonedaEquiv M.map)) = 0 := congrFun α.2.2 (SSet.yonedaEquiv M.map)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hcoc
  have hinit : ∑ j : Fin (m + 1), α.1 (X.δ j.castSucc.castSucc.castSucc (SSet.yonedaEquiv M.map)) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have h := congrArg SSet.yonedaEquiv (M.δ_map_of_lt j.castSucc.castSucc.castSucc (by change j.1 < m + 1; omega))
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_const] at h; rw [h]; exact α.2.1
  have h0 : X.δ (Fin.last (m + 1)).castSucc.castSucc (SSet.yonedaEquiv M.map) = SSet.yonedaEquiv s₂.map := by
    have h := congrArg SSet.yonedaEquiv M.δ_castSucc_castSucc_map; rwa [SSet.stdSimplex.yonedaEquiv_δ_comp] at h
  have h1 : X.δ (Fin.last (m + 2)).castSucc (SSet.yonedaEquiv M.map) = SSet.yonedaEquiv s₃.map := by
    have h := congrArg SSet.yonedaEquiv M.δ_succ_castSucc_map; rwa [SSet.stdSimplex.yonedaEquiv_δ_comp] at h
  have h2 : X.δ (Fin.last (m + 3)) (SSet.yonedaEquiv M.map) = SSet.yonedaEquiv s₁.map := by
    have h := congrArg SSet.yonedaEquiv M.δ_succ_succ_map; rwa [SSet.stdSimplex.yonedaEquiv_δ_comp] at h
  rw [hinit, zero_add, h0, h1, h2] at hcoc
  exact (by decide : ∀ a b c : ZMod 2, b + c + a = 0 → c = a + b) _ _ _ hcoc

private def evalReducedCocycle (X : SSet.{0}) [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ)
    (α : ReducedCocycle X x₀ (m + 2)) : kanPiAddGroup X x₀ m →+ ZMod 2 where
  toFun x := Quot.lift (fun s => α.1 (SSet.yonedaEquiv s.map))
    (fun _ _ ⟨H⟩ => eval_cocycle_relStruct α (homotopy_to_relStruct_last H).some) (Additive.toMul x)
  map_zero' := by change α.1 (SSet.yonedaEquiv (SSet.const x₀ : Δ[m + 2] ⟶ X)) = 0; rw [yonedaEquiv_const]; exact α.2.1
  map_add' x y := by
    obtain ⟨a, rfl⟩ := Additive.ofMul.surjective x; obtain ⟨b, rfl⟩ := Additive.ofMul.surjective y
    refine Quot.inductionOn a fun s₁ => Quot.inductionOn b fun s₂ => ?_
    obtain ⟨s₃, ⟨M⟩⟩ := exists_mulStruct s₁ s₂
    exact (congrArg (Quot.lift (fun s : X.PtSimplex (m + 2) x₀ => α.1 (SSet.yonedaEquiv s.map))
      (fun _ _ ⟨H⟩ => eval_cocycle_relStruct α (homotopy_to_relStruct_last H).some))
      (kanPi_mul_eq_of_mulStruct M)).trans (eval_cocycle_mulStruct α M)

private def kanPiMod2PairingLin (X : SSet.{0}) [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ)
    (x : kanPiAddGroup X x₀ m) : ReducedCohomology X x₀ (m + 2) →ₗ[ZMod 2] ZMod 2 :=
  Submodule.liftQ (ReducedCoboundaryInCocycle X x₀ (m + 2))
    { toFun := fun α => evalReducedCocycle X x₀ m α x
      map_add' := fun _ _ => by obtain ⟨a, rfl⟩ := Additive.ofMul.surjective x; exact Quot.inductionOn a fun _ => rfl
      map_smul' := fun _ _ => by obtain ⟨a, rfl⟩ := Additive.ofMul.surjective x; exact Quot.inductionOn a fun _ => rfl }
    (fun α hα => by
      rw [LinearMap.mem_ker]; rw [ReducedCoboundaryInCocycle, LinearMap.mem_range] at hα
      rcases hα with ⟨β, hβ⟩
      obtain ⟨a, rfl⟩ := Additive.ofMul.surjective x
      refine Quot.inductionOn a fun s => ?_
      change α.1 (SSet.yonedaEquiv s.map) = 0
      rw [← congrFun (congrArg Subtype.val hβ) (SSet.yonedaEquiv s.map)]
      change ∑ i : Fin (m + 3), β.1 (X.δ i (SSet.yonedaEquiv s.map)) = 0
      exact Finset.sum_eq_zero fun i _ => by rw [ptSimplex_yoneda_δ s i]; exact β.2)

/-- Space-level mod-2 Kronecker pairing `H̃^{m+2}(X, x₀; 𝔽₂) → (π_{m+2}(X, x₀) →+ 𝔽₂)`. -/
def kanPiMod2Pairing (X : SSet.{0}) [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ)
    (u : ReducedCohomology X x₀ (m + 2)) : kanPiAddGroup X x₀ m →+ ZMod 2 where
  toFun x := kanPiMod2PairingLin X x₀ m x u
  map_zero' := Submodule.Quotient.induction_on _ u fun α => map_zero (evalReducedCocycle X x₀ m α)
  map_add' x y := Submodule.Quotient.induction_on _ u fun α => map_add (evalReducedCocycle X x₀ m α) x y

lemma kanPiMod2Pairing_mk {X : SSet.{0}} [SSet.KanComplex X] {x₀ : X _⦋0⦌} {m : ℕ}
    (α : ReducedCocycle X x₀ (m + 2)) (s : X.PtSimplex (m + 2) x₀) :
    kanPiMod2Pairing X x₀ m (reducedCohomologyMk X x₀ (m + 2) α) (Additive.ofMul (kanPiMk s)) =
      α.1 (SSet.yonedaEquiv s.map) := rfl

lemma kanPiMod2Pairing_zero_left (X : SSet.{0}) [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ)
    (x : kanPiAddGroup X x₀ m) : kanPiMod2Pairing X x₀ m 0 x = 0 := map_zero (kanPiMod2PairingLin X x₀ m x)
lemma kanPiMod2Pairing_add_left {X : SSet.{0}} [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ)
    (u v : ReducedCohomology X x₀ (m + 2)) (x : kanPiAddGroup X x₀ m) :
    kanPiMod2Pairing X x₀ m (u + v) x = kanPiMod2Pairing X x₀ m u x + kanPiMod2Pairing X x₀ m v x :=
  map_add (kanPiMod2PairingLin X x₀ m x) u v
lemma kanPiMod2Pairing_smul_left {X : SSet.{0}} [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ)
    (r : ZMod 2) (u : ReducedCohomology X x₀ (m + 2)) (x : kanPiAddGroup X x₀ m) :
    kanPiMod2Pairing X x₀ m (r • u) x = r * kanPiMod2Pairing X x₀ m u x :=
  map_smul (kanPiMod2PairingLin X x₀ m x) r u
lemma kanPiMod2Pairing_natural {X Y : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hf : f.app (op ⦋0⦌) x₀ = y₀) (m : ℕ)
    (u : ReducedCohomology Y y₀ (m + 2)) (x : kanPiAddGroup X x₀ m) :
    kanPiMod2Pairing X x₀ m (reducedCohomologyMap f hf (m + 2) u) x =
      kanPiMod2Pairing Y y₀ m u ((kanPiMonoidHom f hf (m + 1)).toAdditive x) := by
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective x
  refine Submodule.Quotient.induction_on _ u fun α => Quot.inductionOn a fun s => ?_
  change α.1 (f.app (op ⦋m + 2⦌) (SSet.yonedaEquiv s.map)) = α.1 (SSet.yonedaEquiv (s.map ≫ f)); rw [SSet.yonedaEquiv_comp]
lemma kanPiMod2Pairing_loop {Y : SSet.{0}} [SSet.KanComplex Y] (y₀ : Y _⦋0⦌) (m : ℕ)
    (u : ReducedCohomology Y y₀ (m + 3)) (x : kanPiAddGroup (kanLoopSpace Y y₀) (kanLoopBase Y y₀) m) :
    kanPiMod2Pairing (kanLoopSpace Y y₀) (kanLoopBase Y y₀) m (loopCohomologyMap Y y₀ (m + 2) u) x =
      kanPiMod2Pairing Y y₀ (m + 1) u ((kanLoopPiMulEquiv Y y₀ (m + 1)).toMonoidHom.toAdditive x) := by
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective x
  refine Submodule.Quotient.induction_on _ u fun α => Quot.inductionOn a fun s => ?_
  change α.1 (SSet.yonedaEquiv s.map).1 = α.1 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (SSet.yonedaEquiv s.map).1))
  rw [Equiv.apply_symm_apply]

private lemma evalFace_proper_ptSimplex {X : SSet.{0}} {x₀ : X _⦋0⦌} {p m : ℕ} (hp : p < m + 1)
    (α : ReducedCochain X x₀ p) (S : Finset (Fin (m + 2))) (s : X.PtSimplex (m + 1) x₀) :
    evalFace (ofSSet X) α.1 S (SSet.yonedaEquiv s.map) = 0 := by
  unfold evalFace; split_ifs with hc
  · rw [ofSSet_restrictFace]
    have hnot : ∃ k : Fin (m + 2), k ∉ S := by
      by_contra hall; push Not at hall
      have hcard : S.card = m + 2 := by rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ, Fintype.card_fin]
      omega
    rcases hnot with ⟨k, hk⟩
    let e := S.orderEmbOfFin hc
    have hne : ∀ j : Fin (p + 1), e j ≠ k := fun j hj => hk (hj ▸ S.orderEmbOfFin_mem hc j)
    let e' : ⦋p⦌ ⟶ ⦋m⦌ := SimplexCategory.mkHom
      { toFun := fun j => ⟨if (e j).1 < k.1 then (e j).1 else (e j).1 - 1, by
          have := (e j).2; have := k.2; have : (e j).1 ≠ k.1 := fun h => hne j (Fin.ext h); split_ifs <;> omega⟩
        monotone' := fun a b hab => by
          have hm : (e a).1 ≤ (e b).1 := e.monotone hab
          have : (e a).1 ≠ k.1 := fun h => hne a (Fin.ext h); have : (e b).1 ≠ k.1 := fun h => hne b (Fin.ext h)
          change (if (e a).1 < k.1 then (e a).1 else (e a).1 - 1) ≤ (if (e b).1 < k.1 then (e b).1 else (e b).1 - 1)
          split_ifs <;> omega }
    have hfac : SimplexCategory.mkHom e.toOrderHom = e' ≫ SimplexCategory.δ k := by
      ext j; change (e j).1 = (k.succAbove (e'.toOrderHom j)).1
      have hnej : (e j).1 ≠ k.1 := fun h => hne j (Fin.ext h)
      by_cases hlt : (e j).1 < k.1
      · rw [Fin.succAbove_of_castSucc_lt _ _ (by change (if (e j).1 < k.1 then (e j).1 else (e j).1 - 1) < k.1; rw [if_pos hlt]; exact hlt)]
        change (e j).1 = if (e j).1 < k.1 then (e j).1 else (e j).1 - 1; rw [if_pos hlt]
      · rw [Fin.succAbove_of_le_castSucc _ _ (by change k.1 ≤ (if (e j).1 < k.1 then (e j).1 else (e j).1 - 1); rw [if_neg hlt]; omega)]
        change (e j).1 = (if (e j).1 < k.1 then (e j).1 else (e j).1 - 1) + 1; rw [if_neg hlt]; omega
    rw [hfac, op_comp, X.map_comp]
    change α.1 (X.map e'.op (X.δ k (SSet.yonedaEquiv s.map))) = 0
    rw [ptSimplex_yoneda_δ s k, constSimplex_map]; exact α.2
  · rfl

lemma kanPiMod2Pairing_reducedSq_pos {X : SSet.{0}} [SSet.KanComplex X] (x₀ : X _⦋0⦌)
    {q k m : ℕ} (hk : 0 < k) (hdeg : q + k = m + 2)
    (u : ReducedCohomology X x₀ q) (x : kanPiAddGroup X x₀ m) :
    kanPiMod2Pairing X x₀ m (gradCast (M := ReducedCohomology X x₀) hdeg (reducedSq X x₀ q k u)) x = 0 := by
  by_cases hkq : k ≤ q
  · obtain ⟨a, rfl⟩ := Additive.ofMul.surjective x
    refine Submodule.Quotient.induction_on _ u fun α => Quot.inductionOn a fun s => ?_
    let c : ReducedCocycle X x₀ (q + k) :=
      ⟨cupIAt (ofSSet X) q q (q - k) (q + k) α.1 α.1,
       cupIAt_mem_reduced α.2.1, cupIAt_self_cocycle (ofSSet X) q (q - k) (q + k) α.1 α.2.2⟩
    have hsq : reducedSq X x₀ q k (reducedCohomologyMk X x₀ q α) = reducedCohomologyMk X x₀ (q + k) c := by
      simp [reducedSq, dif_pos hkq]; rfl
    change kanPiMod2Pairing X x₀ m (gradCast hdeg (reducedSq X x₀ q k (reducedCohomologyMk X x₀ q α)))
      (Additive.ofMul (kanPiMk s)) = 0
    rw [hsq]
    have hcast : ∀ {a₁ : ℕ} (ha : a₁ = m + 2)
        (hc : cupIAt (ofSSet X) q q (q - k) a₁ α.1 α.1 ∈ ReducedCocycle X x₀ a₁)
        (hqlt : q < a₁),
        kanPiMod2Pairing X x₀ m (gradCast (M := ReducedCohomology X x₀) ha
          (reducedCohomologyMk X x₀ a₁ ⟨cupIAt (ofSSet X) q q (q - k) a₁ α.1 α.1, hc⟩))
          (Additive.ofMul (kanPiMk s)) = 0 := by
      rintro _ rfl hc hqlt
      refine (kanPiMod2Pairing_mk ⟨cupIAt (ofSSet X) q q (q - k) (m + 2) α.1 α.1, hc⟩ s).trans ?_
      change cupIAt (ofSSet X) q q (q - k) (m + 2) α.1 α.1 (SSet.yonedaEquiv s.map) = 0
      unfold cupIAt
      exact Finset.sum_eq_zero fun U _ => by
        rw [evalFace_proper_ptSimplex (by omega) ⟨α.1, α.2.1⟩ (cupASet U) s, zero_mul]
    exact hcast hdeg c.2 (by omega)
  · simp [reducedSq, dif_neg hkq, map_zero, kanPiMod2Pairing_zero_left]

/-- Spectrum-level mod-2 Kronecker pairing `H^t(X; 𝔽₂) → (π_t^s(X) →+ 𝔽₂)`. -/
def kanSpectrumPairing (X : KanSpectrum) (t : ℕ) (u : (kanSpectrumMod2Cohomology X).carrier t) :
    kanStableHomotopyGroup X (t : ℤ) →+ ZMod 2 :=
  KanSeqColimit.lift (kanStepHom X (t : ℤ))
    (fun r => kanPiMod2Pairing (X.space (kanStableShift (t : ℤ) + r)) (X.base (kanStableShift (t : ℤ) + r))
      (kanStableDeg (t : ℤ) - 2 + r)
      (gradCast (M := ReducedCohomology (X.space (kanStableShift (t : ℤ) + r)) (X.base (kanStableShift (t : ℤ) + r)))
        (by unfold kanStableDeg kanStableShift; omega) (u.1 (kanStableShift (t : ℤ) + r))))
    (fun r a => by
      let n := kanStableShift (t : ℤ) + r; let m := kanStableDeg (t : ℤ) - 2 + r
      have hdeg : t + n = m + 2 := by unfold n m kanStableDeg kanStableShift; omega
      have hdeg1 : t + (n + 1) = (m + 1) + 2 := by omega
      have hcompat : u.1 n = reducedCohomologyMap (X.structMap n) (X.structMap_base n) (t + n)
          (loopCohomologyMap (X.space (n + 1)) (X.base (n + 1)) (t + n) (u.1 (n + 1))) := (u.2 n).symm
      have haux : ∀ {a₁ a₂ : ℕ} (hab : a₁ = a₂) (v : ReducedCohomology (X.space (n + 1)) (X.base (n + 1)) (a₁ + 1)),
          gradCast (M := ReducedCohomology (X.space n) (X.base n)) hab
            (reducedCohomologyMap (X.structMap n) (X.structMap_base n) a₁
              (loopCohomologyMap (X.space (n + 1)) (X.base (n + 1)) a₁ v)) =
          reducedCohomologyMap (X.structMap n) (X.structMap_base n) a₂
            (loopCohomologyMap (X.space (n + 1)) (X.base (n + 1)) a₂
              (gradCast (M := ReducedCohomology (X.space (n + 1)) (X.base (n + 1))) (congrArg (· + 1) hab) v)) := by
        rintro _ _ rfl _; rfl
      change kanPiMod2Pairing (X.space (n + 1)) (X.base (n + 1)) (m + 1)
          (gradCast (M := ReducedCohomology (X.space (n + 1)) (X.base (n + 1))) hdeg1 (u.1 (n + 1)))
          (kanSpectrumLevelStep X n m a) =
        kanPiMod2Pairing (X.space n) (X.base n) m (gradCast (M := ReducedCohomology (X.space n) (X.base n)) hdeg (u.1 n)) a
      rw [hcompat, haux hdeg (u.1 (n + 1)), kanPiMod2Pairing_natural, kanPiMod2Pairing_loop]; rfl)

lemma kanSpectrumPairing_zero_left (X : KanSpectrum) (t : ℕ) (x : kanStableHomotopyGroup X (t : ℤ)) :
    kanSpectrumPairing X t 0 x = 0 :=
  Quotient.inductionOn x fun ⟨_, a⟩ => by change kanPiMod2Pairing _ _ _ (gradCast _ 0) a = 0; rw [map_zero, kanPiMod2Pairing_zero_left]
lemma kanSpectrumPairing_add_left (X : KanSpectrum) (t : ℕ)
    (u v : (kanSpectrumMod2Cohomology X).carrier t) (x : kanStableHomotopyGroup X (t : ℤ)) :
    kanSpectrumPairing X t (u + v) x = kanSpectrumPairing X t u x + kanSpectrumPairing X t v x :=
  Quotient.inductionOn x fun ⟨_, a⟩ => by
    change kanPiMod2Pairing _ _ _ (gradCast _ (u.1 _ + v.1 _)) a = kanPiMod2Pairing _ _ _ (gradCast _ (u.1 _)) a + kanPiMod2Pairing _ _ _ (gradCast _ (v.1 _)) a
    rw [map_add, kanPiMod2Pairing_add_left]
lemma kanSpectrumPairing_smul_left (X : KanSpectrum) (t : ℕ) (c : ZMod 2)
    (u : (kanSpectrumMod2Cohomology X).carrier t) (x : kanStableHomotopyGroup X (t : ℤ)) :
    kanSpectrumPairing X t (c • u) x = c * kanSpectrumPairing X t u x :=
  Quotient.inductionOn x fun ⟨_, a⟩ => by
    change kanPiMod2Pairing _ _ _ (gradCast _ (c • u.1 _)) a = c * kanPiMod2Pairing _ _ _ (gradCast _ (u.1 _)) a
    rw [map_smul, kanPiMod2Pairing_smul_left]
lemma kanSpectrumPairing_natural {X Y : KanSpectrum} (f : KanSpectrumMap X Y) (t : ℕ)
    (u : (kanSpectrumMod2Cohomology Y).carrier t) (x : kanStableHomotopyGroup X (t : ℤ)) :
    kanSpectrumPairing X t ((kanSpectrumMod2CohomologyMap f).toFun t u) x =
      kanSpectrumPairing Y t u (f.inducedHom (t : ℤ) x) :=
  Quotient.inductionOn x fun ⟨r, a⟩ => by
    let n := kanStableShift (t : ℤ) + r; let m := kanStableDeg (t : ℤ) - 2 + r
    have hdeg : t + n = m + 2 := by unfold n m kanStableDeg kanStableShift; omega
    have hcomm : ∀ {a₁ a₂ : ℕ} (hab : a₁ = a₂) (v : ReducedCohomology (Y.space n) (Y.base n) a₁),
        gradCast (M := ReducedCohomology (X.space n) (X.base n)) hab (reducedCohomologyMap (f.level n) (f.level_base n) a₁ v) =
        reducedCohomologyMap (f.level n) (f.level_base n) a₂ (gradCast (M := ReducedCohomology (Y.space n) (Y.base n)) hab v) := by rintro _ _ rfl _; rfl
    change kanPiMod2Pairing (X.space n) (X.base n) m (gradCast hdeg (reducedCohomologyMap (f.level n) (f.level_base n) (t + n) (u.1 n))) a = _
    rw [hcomm hdeg (u.1 n), kanPiMod2Pairing_natural]; rfl

private lemma actA_zero_eq_counit_smul (M : GradedAModule) (q : ℕ) (a : steenrodDeg 0) (u : M.carrier q) :
    M.actA 0 q a u = steenrodCounit a.1 • u := by
  rcases a with ⟨aVal, ha⟩
  induction ha using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨I, hI0, rfl⟩
    have h1 : sqMonomial I = 1 := by
      induction I with
      | nil => rfl
      | cons k rest ih => simp only [List.sum_cons, Nat.add_eq_zero_iff] at hI0; rw [sqMonomial, hI0.1, sqGen_zero, one_mul, ih hI0.2]
    rw [show (⟨sqMonomial I, hI0 ▸ sqMonomial_mem_steenrodDeg I⟩ : steenrodDeg 0) = ⟨1, one_mem_steenrodDeg⟩ from Subtype.ext h1,
      M.actA_one, map_one, one_smul]
  | zero => change M.actA 0 q 0 u = steenrodCounit 0 • u; simp
  | add x y hx hy ihx ihy =>
    change M.actA 0 q (⟨x, hx⟩ + ⟨y, hy⟩) u = steenrodCounit (x + y) • u; rw [map_add, LinearMap.add_apply, map_add, add_smul, ihx, ihy]
  | smul r x hx ihx =>
    change M.actA 0 q (r • ⟨x, hx⟩) u = steenrodCounit (r • x) • u; rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, mul_smul, ihx]

/-- Positive-degree Steenrod operations pair trivially with stable homotopy classes. -/
theorem kanSpectrumPairing_actA_pos (X : KanSpectrum) {p : ℕ} (hp : 0 < p) (q : ℕ)
    (a : steenrodDeg p) (u : (kanSpectrumMod2Cohomology X).carrier q)
    (x : kanStableHomotopyGroup X ((q + p : ℕ) : ℤ)) :
    kanSpectrumPairing X (q + p) ((kanSpectrumMod2Cohomology X).actA p q a u) x = 0 := by
  have hsq : ∀ (k : ℕ) (hk : 0 < k) (d : ℕ) (v : (kanSpectrumMod2Cohomology X).carrier d)
      (y : kanStableHomotopyGroup X ((d + k : ℕ) : ℤ)),
      kanSpectrumPairing X (d + k) ((kanSpectrumMod2Cohomology X).actSq k d v) y = 0 := fun k hk d v y =>
    Quotient.inductionOn y fun ⟨r, s⟩ => by
      let n := kanStableShift ((d + k : ℕ) : ℤ) + r; let m := kanStableDeg ((d + k : ℕ) : ℤ) - 2 + r
      have hdeg : (d + k) + n = m + 2 := by unfold n m kanStableDeg kanStableShift; omega
      have hact : ((kanSpectrumMod2Cohomology X).actSq k d v).1 n =
          gradCast (M := ReducedCohomology (X.space n) (X.base n)) (by omega : (d + n) + k = (d + k) + n)
            (reducedSq (X.space n) (X.base n) (d + n) k (v.1 n)) :=
        congrArg (fun c : (kanSpectrumMod2Cohomology X).carrier (d + k) => c.1 n) (gradedAModuleOfSq_actSq _ _ _ _ k d v)
      change kanPiMod2Pairing (X.space n) (X.base n) m (gradCast hdeg (((kanSpectrumMod2Cohomology X).actSq k d v).1 n)) s = 0
      rw [hact, gradCast_trans]; exact kanPiMod2Pairing_reducedSq_pos (X.base n) hk (by omega) (v.1 n) s
  have hmon : ∀ (I : List ℕ) (hI : 0 < I.sum) (d : ℕ) (v : (kanSpectrumMod2Cohomology X).carrier d)
      (y : kanStableHomotopyGroup X ((d + I.sum : ℕ) : ℤ)),
      kanSpectrumPairing X (d + I.sum)
        ((kanSpectrumMod2Cohomology X).actA I.sum d ⟨sqMonomial I, sqMonomial_mem_steenrodDeg I⟩ v) y = 0 := by
    intro I; induction I with
    | nil => intro h; simp at h
    | cons k rest ih =>
      intro hI d v y
      by_cases hk : 0 < k
      · have hmul := (kanSpectrumMod2Cohomology X).actA_mul_cast k rest.sum d
          ⟨sqGen k, sqGen_mem_steenrodDeg k⟩ ⟨sqMonomial rest, sqMonomial_mem_steenrodDeg rest⟩ v
        have hcp : ∀ {a₁ a₂ : ℕ} (hab : a₁ = a₂) (w : (kanSpectrumMod2Cohomology X).carrier a₁)
            (z : kanStableHomotopyGroup X (a₂ : ℤ)),
            kanSpectrumPairing X a₂ ((kanSpectrumMod2Cohomology X).castDeg hab w) z =
              kanSpectrumPairing X a₁ w (hab ▸ z) := by rintro _ _ rfl _ _; rfl
        have hact_eq : (kanSpectrumMod2Cohomology X).actA (k :: rest).sum d
            ⟨sqMonomial (k :: rest), sqMonomial_mem_steenrodDeg (k :: rest)⟩ v =
            (kanSpectrumMod2Cohomology X).castDeg (by simp [List.sum_cons]; omega)
              ((kanSpectrumMod2Cohomology X).actSq k (d + rest.sum)
                ((kanSpectrumMod2Cohomology X).actA rest.sum d ⟨sqMonomial rest, sqMonomial_mem_steenrodDeg rest⟩ v)) := by
          have hsum_eq : (k :: rest).sum = k + rest.sum := List.sum_cons
          have heq1 : (kanSpectrumMod2Cohomology X).actA (k :: rest).sum d
              ⟨sqMonomial (k :: rest), sqMonomial_mem_steenrodDeg (k :: rest)⟩ v =
              (kanSpectrumMod2Cohomology X).castDeg (by rw [hsum_eq])
                ((kanSpectrumMod2Cohomology X).actA (k + rest.sum) d
                  ⟨sqGen k * sqMonomial rest, mul_mem_steenrodDeg (sqGen_mem_steenrodDeg k) (sqMonomial_mem_steenrodDeg rest)⟩ v) := by
            cases hsum_eq; rfl
          rw [heq1, hmul, GradedAModule.castDeg_trans]; rfl
        rw [hact_eq, hcp]; exact hsq k hk (d + rest.sum) _ _
      · have hk0 : k = 0 := by omega
        subst hk0
        have hsum : (0 :: rest).sum = rest.sum := by simp [List.sum_cons]
        have hstep : ∀ {a₁ a₂ : ℕ} (hab : a₁ = a₂) (b₁ : steenrodDeg a₁) (b₂ : steenrodDeg a₂)
            (hb : b₁.1 = b₂.1) (z : kanStableHomotopyGroup X ((d + a₁ : ℕ) : ℤ)),
            kanSpectrumPairing X (d + a₁) ((kanSpectrumMod2Cohomology X).actA a₁ d b₁ v) z =
              kanSpectrumPairing X (d + a₂) ((kanSpectrumMod2Cohomology X).actA a₂ d b₂ v) (hab ▸ z) := by
          rintro _ _ rfl b₁ b₂ hb z; rw [Subtype.ext hb]
        rw [hstep hsum ⟨sqMonomial (0 :: rest), sqMonomial_mem_steenrodDeg (0 :: rest)⟩
          ⟨sqMonomial rest, sqMonomial_mem_steenrodDeg rest⟩ (by simp [sqMonomial, sqGen_zero]) y]
        exact ih (by simpa [hsum] using hI) d v _
  rcases a with ⟨aVal, ha⟩
  induction ha using Submodule.span_induction with
  | mem w hw => rcases hw with ⟨I, hIp, rfl⟩; subst hIp; exact hmon I hp q u x
  | zero =>
    change kanSpectrumPairing X (q + p) ((kanSpectrumMod2Cohomology X).actA p q 0 u) x = 0
    rw [map_zero, LinearMap.zero_apply, kanSpectrumPairing_zero_left]
  | add y z hy hz ihy ihz =>
    change kanSpectrumPairing X (q + p) ((kanSpectrumMod2Cohomology X).actA p q (⟨y, hy⟩ + ⟨z, hz⟩) u) x = 0
    rw [map_add, LinearMap.add_apply, kanSpectrumPairing_add_left, ihy, ihz, add_zero]
  | smul r y hy ihy =>
    change kanSpectrumPairing X (q + p) ((kanSpectrumMod2Cohomology X).actA p q (r • ⟨y, hy⟩) u) x = 0
    rw [map_smul, LinearMap.smul_apply, kanSpectrumPairing_smul_left, ihy, mul_zero]

private lemma em_yoneda_eq_cocycle {k : ℕ} (f : Δ[k] ⟶ simplicialEM (ZMod 2) k) :
    (SSet.yonedaEquiv f).1 (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋k⦌)) =
      (simplicialEMHomEquivCocycles (ZMod 2) Δ[k] k f).1 (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋k⦌)) := by
  have hnat := ConcreteCategory.congr_hom (f.naturality (𝟙 ⦋k⦌).op) (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋k⦌))
  exact (congrFun (congrArg Subtype.val hnat) (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋k⦌))).symm.trans (by
    rw [op_id, (Δ[k] : SSet.{0}).map_id]; rfl)

private lemma kanSpectrumPairing_of_zero (X : KanSpectrum) (t : ℕ)
    (u : (kanSpectrumMod2Cohomology X).carrier t)
    (a : kanPiAddGroup (X.space (kanStableShift (t : ℤ))) (X.base (kanStableShift (t : ℤ)))
      (kanStableDeg (t : ℤ) - 2))
    (hdeg : t + kanStableShift (t : ℤ) = (kanStableDeg (t : ℤ) - 2) + 2) :
    kanSpectrumPairing X t u (KanSeqColimit.of (kanStepHom X (t : ℤ)) 0 a) =
      kanPiMod2Pairing (X.space (kanStableShift (t : ℤ))) (X.base (kanStableShift (t : ℤ)))
        (kanStableDeg (t : ℤ) - 2)
        (gradCast (M := ReducedCohomology (X.space (kanStableShift (t : ℤ))) (X.base (kanStableShift (t : ℤ))))
          hdeg (u.1 (kanStableShift (t : ℤ)))) a := rfl

private lemma em_pairing_eq_topEquiv (m : ℕ)
    (u : (simplicialEM (ZMod 2) (m + 2)).PtSimplex (m + 2) (simplicialEMBase (ZMod 2) (m + 2))) :
    kanPiMod2Pairing (simplicialEM (ZMod 2) (m + 2)) (simplicialEMBase (ZMod 2) (m + 2)) m
      (emFundClassReduced (m + 2)) (Additive.ofMul (kanPiMk u)) =
    relSimpCohomologyTopEquiv (ZMod 2) (m + 2)
      (kanPiSimplicialEMEquiv (ZMod 2) (m + 1) (m + 2) (Additive.ofMul (kanPiMk u))) :=
  (kanPiMod2Pairing_mk (emFundCocycleReduced (m + 2)) u).trans (em_yoneda_eq_cocycle u.map)

private def relCohCast' {m n₁ n₂ : ℕ} (h : n₁ = n₂) :
    RelSimpCohomology (ZMod 2) Δ[m] ∂Δ[m] n₁ ≃+ RelSimpCohomology (ZMod 2) Δ[m] ∂Δ[m] n₂ :=
  h ▸ AddEquiv.refl _

private lemma kanSeqColimitEquivZero_apply {A : ℕ → Type*} [∀ n, AddCommGroup (A n)]
    (s : ∀ n, A n →+ A (n + 1)) (hs : ∀ n, Function.Bijective (s n)) (a : A 0) :
    kanSeqColimitEquivZero s hs a = KanSeqColimit.of s 0 a := rfl

private lemma genEMKanSpectrum_pi_nonneg_surj_zero (g : ℕ → ℕ) (t : ℕ)
    (x : kanStableHomotopyGroup (genEMKanSpectrum g) (t : ℤ)) :
    ∃ a : kanLevelGroup (genEMKanSpectrum g) (t : ℤ) 0,
      KanSeqColimit.of (kanStepHom (genEMKanSpectrum g) (t : ℤ)) 0 a = x := by
  have hx : (genEMKanSpectrum_pi_nonneg g t).symm (genEMKanSpectrum_pi_nonneg g t x) = x :=
    (genEMKanSpectrum_pi_nonneg g t).symm_apply_apply x
  generalize genEMKanSpectrum_pi_nonneg g t x = y at hx
  unfold genEMKanSpectrum_pi_nonneg at hx
  simp only [AddEquiv.symm_trans_apply] at hx
  exact ⟨_, hx⟩

private lemma genEMKanSpectrum_pi_nonneg_of_zero (g : ℕ → ℕ) (t : ℕ) (i : Fin (g t))
    (a : kanLevelGroup (genEMKanSpectrum g) (t : ℤ) 0)
    (hdeg' : kanStableShift (t : ℤ) + t = (kanStableDeg (t : ℤ) - 2) + 2) :
    genEMKanSpectrum_pi_nonneg g t (KanSeqColimit.of (kanStepHom (genEMKanSpectrum g) (t : ℤ)) 0 a) i =
      relSimpCohomologyTopEquiv (ZMod 2) ((kanStableDeg (t : ℤ) - 2) + 2)
        (relCohCast' hdeg' (kanPiSimplicialEMEquiv (ZMod 2) ((kanStableDeg (t : ℤ) - 2) + 1)
          (kanStableShift (t : ℤ) + t)
          ((kanPiMonoidHom (genEMSpaceProj g (kanStableShift (t : ℤ)) t i) rfl
            ((kanStableDeg (t : ℤ) - 2) + 1)).toAdditive a))) := by
  have hstep : ∀ {α β γ : Type} [AddCommGroup α] [AddCommGroup β] [AddCommGroup γ]
      (e₁ : α ≃+ β) (e₂ : α ≃+ γ) (x : α), (e₁.symm.trans e₂) (e₁ x) = e₂ x := fun e₁ e₂ x => by
    rw [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  unfold genEMKanSpectrum_pi_nonneg
  exact congrFun (hstep (kanSeqColimitEquivZero (kanStepHom (genEMKanSpectrum g) (t : ℤ)) _) _ a) i

private lemma reducedCohomologyMap_gradCast' {X Y : SSet.{0}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) {a₁ a₂ : ℕ} (hab : a₁ = a₂) (v : ReducedCohomology Y y₀ a₁) :
    gradCast (M := ReducedCohomology X x₀) hab (reducedCohomologyMap f hf a₁ v) =
      reducedCohomologyMap f hf a₂ (gradCast (M := ReducedCohomology Y y₀) hab v) := by
  subst hab; rfl

private lemma em_pairing_gradCast {q m0 : ℕ} (hq : q = m0 + 2)
    (v : kanPiAddGroup (simplicialEM (ZMod 2) q) (simplicialEMBase (ZMod 2) q) m0) :
    kanPiMod2Pairing (simplicialEM (ZMod 2) q) (simplicialEMBase (ZMod 2) q) m0
      (gradCast (M := ReducedCohomology (simplicialEM (ZMod 2) q) (simplicialEMBase (ZMod 2) q)) hq
        (emFundClassReduced q)) v =
    relSimpCohomologyTopEquiv (ZMod 2) (m0 + 2)
      (relCohCast' hq (kanPiSimplicialEMEquiv (ZMod 2) (m0 + 1) q v)) := by
  subst hq; obtain ⟨b, rfl⟩ := Additive.ofMul.surjective v; exact Quot.inductionOn b (em_pairing_eq_topEquiv m0)

private lemma genEM_pairing_level_eq (g : ℕ → ℕ) (t n0 m0 : ℕ) (i : Fin (g t))
    (hdeg : t + n0 = m0 + 2) (hdeg' : n0 + t = m0 + 2)
    (a : kanPiAddGroup (genEMSpace g n0) (genEMSpaceBase g n0) m0) :
    kanPiMod2Pairing (genEMSpace g n0) (genEMSpaceBase g n0) m0
      (gradCast (M := ReducedCohomology (genEMSpace g n0) (genEMSpaceBase g n0)) hdeg
        ((genEMFundClass g t i).1 n0)) a =
    relSimpCohomologyTopEquiv (ZMod 2) (m0 + 2)
      (relCohCast' hdeg' (kanPiSimplicialEMEquiv (ZMod 2) (m0 + 1) (n0 + t)
        ((kanPiMonoidHom (genEMSpaceProj g n0 t i) rfl (m0 + 1)).toAdditive a))) := by
  have hpb : (genEMSpaceProj g n0 t i).app (op ⦋0⦌) (genEMSpaceBase g n0) = simplicialEMBase (ZMod 2) (n0 + t) := rfl
  have hfund : (genEMFundClass g t i).1 n0 =
      gradCast (M := ReducedCohomology (genEMSpace g n0) (genEMSpaceBase g n0)) (add_comm n0 t)
        (reducedCohomologyMap (genEMSpaceProj g n0 t i) hpb (n0 + t) (emFundClassReduced (n0 + t))) := rfl
  have hstep1 : gradCast (M := ReducedCohomology (genEMSpace g n0) (genEMSpaceBase g n0)) hdeg
      ((genEMFundClass g t i).1 n0) =
      reducedCohomologyMap (genEMSpaceProj g n0 t i) hpb (m0 + 2)
        (gradCast (M := ReducedCohomology (simplicialEM (ZMod 2) (n0 + t)) (simplicialEMBase (ZMod 2) (n0 + t))) hdeg'
          (emFundClassReduced (n0 + t))) := by
    refine (congrArg (gradCast (M := ReducedCohomology (genEMSpace g n0) (genEMSpaceBase g n0)) hdeg) hfund).trans ?_
    exact (gradCast_trans (M := ReducedCohomology (genEMSpace g n0) (genEMSpaceBase g n0))
      (add_comm n0 t) hdeg _).trans
      (reducedCohomologyMap_gradCast' (genEMSpaceProj g n0 t i) hpb hdeg' (emFundClassReduced (n0 + t)))
  exact (congrArg (fun u => kanPiMod2Pairing (genEMSpace g n0) (genEMSpaceBase g n0) m0 u a) hstep1).trans
    ((kanPiMod2Pairing_natural (genEMSpaceProj g n0 t i) hpb m0 _ a).trans (em_pairing_gradCast hdeg' _))

/-- On `genEMKanSpectrum g`, pairing with `genEMFundClass g t i` agrees with `genEMKanSpectrum_pi_nonneg`. -/
theorem kanSpectrumPairing_genEMFundClass (g : ℕ → ℕ) (t : ℕ) (i : Fin (g t))
    (x : kanStableHomotopyGroup (genEMKanSpectrum g) (t : ℤ)) :
    kanSpectrumPairing (genEMKanSpectrum g) t (genEMFundClass g t i) x =
      genEMKanSpectrum_pi_nonneg g t x i := by
  have hdeg : t + kanStableShift (t : ℤ) = (kanStableDeg (t : ℤ) - 2) + 2 := by
    unfold kanStableDeg kanStableShift; omega
  have hdeg' : kanStableShift (t : ℤ) + t = (kanStableDeg (t : ℤ) - 2) + 2 := by omega
  obtain ⟨a, rfl⟩ := genEMKanSpectrum_pi_nonneg_surj_zero g t x
  exact (kanSpectrumPairing_of_zero (genEMKanSpectrum g) t (genEMFundClass g t i) a hdeg).trans
    ((genEM_pairing_level_eq g t (kanStableShift (t : ℤ)) (kanStableDeg (t : ℤ) - 2) i hdeg hdeg' a).trans
      (genEMKanSpectrum_pi_nonneg_of_zero g t i a hdeg').symm)

end KroneckerPairing

/-! ### 2. Homotopy–Cohomology Duality `genEMPiEquivAHom` -/

section Duality

private def mkSuspTriv (t d : ℕ) (v : d = t → ZMod 2) : (suspendA t trivialAModule).carrier d :=
  fun _ _ => if hd : d = t then v hd else 0

private lemma suspendA_trivial_actA_zero (t : ℕ) (a : steenrodDeg 0) (v : (suspendA t trivialAModule).carrier t)
    (hle : PLift (t ≤ t + 0)) (h0 : PLift (t + 0 - t = 0)) :
    ((suspendA t trivialAModule).actA 0 t a v hle) h0 = steenrodCounit a.1 * (v ⟨le_rfl⟩) ⟨Nat.sub_self t⟩ := by
  change (if hq : t ≤ t then trivialAModule.castDeg (by omega : t - t + 0 = t + 0 - t)
      (trivialAModule.actA 0 (t - t) a (v ⟨hq⟩)) else 0) h0 = _
  rw [dif_pos le_rfl]
  have hcast : ∀ {a₁ a₂ : ℕ} (e : a₁ = a₂) (y : trivialAModule.carrier a₁) (w : PLift (a₂ = 0)),
      (trivialAModule.castDeg e y) w = y ⟨e.symm ▸ w.down⟩ := by rintro _ _ rfl _ _; rfl
  rw [hcast]; rfl

private lemma suspendA_trivial_actA_pos (t : ℕ) {p : ℕ} (hp : p ≠ 0) (q : ℕ)
    (a : steenrodDeg p) (v : (suspendA t trivialAModule).carrier q)
    (hle : PLift (t ≤ q + p)) (h0 : PLift (q + p - t = 0)) :
    ((suspendA t trivialAModule).actA p q a v hle) h0 = 0 := by
  change (if hq : t ≤ q then trivialAModule.castDeg (by omega) (trivialAModule.actA p (q - t) a (v ⟨hq⟩)) else 0) h0 = 0
  split_ifs with hq
  · have hcast : ∀ {a₁ a₂ : ℕ} (e : a₁ = a₂) (y : trivialAModule.carrier a₁) (w : PLift (a₂ = 0)),
        (trivialAModule.castDeg e y) w = y ⟨e.symm ▸ w.down⟩ := by rintro _ _ rfl _ _; rfl
    rw [hcast]; change (if h : p = 0 then _ else 0) = 0; rw [dif_neg hp]
  · rfl

/-- Canonical `𝒜`-module map `H^*(X; 𝔽₂) ⟶ Σ^t 𝔽₂` induced by `x ∈ π_t^s(X)` via `kanSpectrumPairing`. -/
def kanSpectrumPairingAHom (X : KanSpectrum) (t : ℕ) (x : kanStableHomotopyGroup X (t : ℤ)) :
    AHom (kanSpectrumMod2Cohomology X) (suspendA t trivialAModule) where
  toFun d :=
    { toFun := fun u => mkSuspTriv t d fun hd => kanSpectrumPairing X t (hd ▸ u) x
      map_add' := fun u v => funext fun _ => funext fun _ => by
        show (if hd : d = t then kanSpectrumPairing X t (hd ▸ (u + v)) x else 0) =
          (if hd : d = t then kanSpectrumPairing X t (hd ▸ u) x else 0) + (if hd : d = t then kanSpectrumPairing X t (hd ▸ v) x else 0)
        split_ifs with hd; · subst hd; exact kanSpectrumPairing_add_left X d u v x
        · exact (add_zero 0).symm
      map_smul' := fun r u => funext fun _ => funext fun _ => by
        show (if hd : d = t then kanSpectrumPairing X t (hd ▸ (r • u)) x else 0) = r * (if hd : d = t then kanSpectrumPairing X t (hd ▸ u) x else 0)
        split_ifs with hd; · subst hd; exact kanSpectrumPairing_smul_left X d r u x
        · exact (mul_zero r).symm }
  map_actA p q a u := funext fun hle => funext fun h0 => by
    have hqpt : q + p = t := by have h1 := hle.down; have h2 := h0.down; omega
    let vq : (suspendA t trivialAModule).carrier q := mkSuspTriv t q fun hd => kanSpectrumPairing X t (hd ▸ u) x
    show (if hd : q + p = t then kanSpectrumPairing X t (hd ▸ (kanSpectrumMod2Cohomology X).actA p q a u) x else 0) =
      ((suspendA t trivialAModule).actA p q a vq hle) h0
    rw [dif_pos hqpt]
    by_cases hp : p = 0
    · subst hp; have hqt : q = t := by omega
      subst hqt
      rw [suspendA_trivial_actA_zero q a vq hle h0, actA_zero_eq_counit_smul, kanSpectrumPairing_smul_left]
      exact congrArg (steenrodCounit a.1 * ·) (by show kanSpectrumPairing X q u x = if hd : q = q then _ else 0; rw [dif_pos rfl])
    · rw [suspendA_trivial_actA_pos t hp q a vq hle h0]
      subst hqpt; exact kanSpectrumPairing_actA_pos X (Nat.pos_of_ne_zero hp) q a u x

lemma kanSpectrumPairingAHom_add (X : KanSpectrum) (t : ℕ) (x y : kanStableHomotopyGroup X (t : ℤ)) :
    kanSpectrumPairingAHom X t (x + y) = kanSpectrumPairingAHom X t x + kanSpectrumPairingAHom X t y := by
  apply AHom.ext; funext d; apply LinearMap.ext; intro u; funext _ _
  show (if hd : d = t then kanSpectrumPairing X t (hd ▸ u) (x + y) else 0) =
    (if hd : d = t then kanSpectrumPairing X t (hd ▸ u) x else 0) + (if hd : d = t then kanSpectrumPairing X t (hd ▸ u) y else 0)
  split_ifs with hd; · exact map_add (kanSpectrumPairing X t (hd ▸ u)) x y
  · exact (add_zero 0).symm

lemma kanSpectrumPairingAHom_natural {X Y : KanSpectrum} (f : KanSpectrumMap X Y) (t : ℕ)
    (x : kanStableHomotopyGroup X (t : ℤ)) :
    (kanSpectrumPairingAHom X t x).comp (kanSpectrumMod2CohomologyMap f) =
      kanSpectrumPairingAHom Y t (f.inducedHom (t : ℤ) x) := by
  apply AHom.ext; funext d; apply LinearMap.ext; intro u; funext _ _
  show (if hd : d = t then kanSpectrumPairing X t (hd ▸ (kanSpectrumMod2CohomologyMap f).toFun d u) x else 0) =
    if hd : d = t then kanSpectrumPairing Y t (hd ▸ u) (f.inducedHom (t : ℤ) x) else 0
  split_ifs with hd; · subst hd; exact kanSpectrumPairing_natural f d u x
  · rfl

/-- Canonical duality isomorphism `π_t^s(genEMKanSpectrum g) ≃+ Hom_𝒜(freeAFType g, Σ^t 𝔽₂)`. -/
def genEMPiEquivAHom (g : ℕ → ℕ) (t : ℕ) :
    kanStableHomotopyGroup (genEMKanSpectrum g) (t : ℤ) ≃+ AHom (freeAFType g) (suspendA t trivialAModule) := by
  let toHom : kanStableHomotopyGroup (genEMKanSpectrum g) (t : ℤ) →+ AHom (freeAFType g) (suspendA t trivialAModule) :=
    { toFun := fun x => (kanSpectrumPairingAHom (genEMKanSpectrum g) t x).comp (genEMFreeAFTypeEval g)
      map_zero' := by
        apply AHom.ext; funext d; apply LinearMap.ext; intro u; funext _ _
        show (if hd : d = t then kanSpectrumPairing _ t _ 0 else 0) = 0; split_ifs <;> simp [map_zero]
      map_add' := fun x y => by rw [kanSpectrumPairingAHom_add]; apply AHom.ext; funext d; apply LinearMap.ext; intro u; rfl }
  let mkTarget : (Fin (g t) → ZMod 2) → ∀ d, Fin (g d) → (suspendA t trivialAModule).carrier d :=
    fun v d j => mkSuspTriv t d fun hd => v (hd ▸ j)
  let evalCoord : AHom (freeAFType g) (suspendA t trivialAModule) ≃+ (Fin (g t) → ZMod 2) :=
    { toFun := fun φ i => (φ.toFun t (freeAFTypeGen g t i) ⟨le_rfl⟩) ⟨Nat.sub_self t⟩
      invFun := fun v => (freeAFTypeHomEquiv g (suspendA t trivialAModule)).symm (mkTarget v)
      left_inv := fun φ => (freeAFTypeHomEquiv g (suspendA t trivialAModule)).injective <|
        ((freeAFTypeHomEquiv g (suspendA t trivialAModule)).apply_symm_apply
          (mkTarget fun i => (φ.toFun t (freeAFTypeGen g t i) ⟨le_rfl⟩) ⟨Nat.sub_self t⟩)).trans
          (funext fun d => funext fun j => funext fun hle => funext fun h0 => by
            have hdt : d = t := by have := hle.down; have := h0.down; omega
            subst hdt; show (if hd : d = d then _ else 0) = _; rw [dif_pos rfl]; rfl)
      right_inv := fun v => funext fun i => by
        have h := congrFun (congrFun ((freeAFTypeHomEquiv g (suspendA t trivialAModule)).apply_symm_apply (mkTarget v)) t) i
        exact (congrFun (congrFun h ⟨le_rfl⟩) ⟨Nat.sub_self t⟩).trans (by show (if hd : t = t then v (hd ▸ i) else 0) = v i; rw [dif_pos rfl])
      map_add' := fun _ _ => funext fun _ => rfl }
  have hcomp : ∀ x, evalCoord (toHom x) = genEMKanSpectrum_pi_nonneg g t x := fun x => funext fun i => by
    have hgen : (genEMFreeAFTypeEval g).toFun t (freeAFTypeGen g t i) = genEMFundClass g t i :=
      congrFun (congrFun ((freeAFTypeHomEquiv g _).apply_symm_apply (genEMFundClass g)) t) i
    show (if hd : t = t then kanSpectrumPairing (genEMKanSpectrum g) t (hd ▸ (genEMFreeAFTypeEval g).toFun t (freeAFTypeGen g t i)) x else 0) = _
    rw [dif_pos rfl, hgen, kanSpectrumPairing_genEMFundClass]
  refine AddEquiv.ofBijective toHom ((Function.Bijective.of_comp_iff' evalCoord.bijective toHom).mp ?_)
  rw [show (evalCoord ∘ toHom) = genEMKanSpectrum_pi_nonneg g t from funext hcomp]; exact (genEMKanSpectrum_pi_nonneg g t).bijective

lemma genEMPiEquivAHom_apply (g : ℕ → ℕ) (t : ℕ) (x : kanStableHomotopyGroup (genEMKanSpectrum g) (t : ℤ)) :
    genEMPiEquivAHom g t x = (kanSpectrumPairingAHom (genEMKanSpectrum g) t x).comp (genEMFreeAFTypeEval g) := rfl

/-- Concrete sanity check: on `hF2KanSpectrum`, `genEMPiEquivAHom` witnesses nontrivial `π_0^s ≃+ Hom_𝒜(𝒜, 𝔽₂)`. -/
theorem kanSpectrumPairing_sanity :
    Nontrivial (AHom (freeAFType (fun d => if d = 0 then 1 else 0)) (suspendA 0 trivialAModule)) := by
  let e := genEMPiEquivAHom (fun d => if d = 0 then 1 else 0) 0
  obtain ⟨x, y, hxy⟩ := kanSpectrumGenEM_sanity.1; exact ⟨e x, e y, fun h => hxy (e.injective h)⟩

end Duality

end SymmetryPhysics.Topology.GeometricBordism.KanSpectrumPairing
