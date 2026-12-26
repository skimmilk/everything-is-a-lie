/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanSpectrumCore

/-!
# Eilenberg–MacLane Kan Spectra `H G` and Stable Homotopy Groups

Constructs the Eilenberg–MacLane Kan spectrum `emKanSpectrum G` for any additive abelian group `G`
and computes all of its stable homotopy groups:

- `emLoopMap G n : K(G, n) ⟶ Ω_L K(G, n + 1)` and `emKanSpectrum G : KanSpectrum`.
- `kanPiSimplicialEMEquiv : Additive (π_{m+1}(K(G, n))) ≃+ H^n(Δ[m+1], ∂Δ[m+1]; G)` via an
  explicit `MulStruct` identifying Kan multiplication with pointwise addition.
- `relSimpCohomologyTopEquiv : H^k(Δ[k], ∂Δ[k]; G) ≃+ G`, `emKanSpectrum_step_bijective`,
  `emKanSpectrum_pi_zero : π_0^s(H G) ≃+ G`, and `emKanSpectrum_pi_ne_zero : π_k^s(H G) = 0` for `k ≠ 0`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism
open SimplicialEM SimplicialEMLoop KanLoop KanHomotopy KanLoopPi KanSpectrumHofib KanSpectra
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.KanSpectrumEM

/-! ### 1. Loop Structure Map `K(G, n) ⟶ Ω_L K(G, n + 1)` and `emKanSpectrum` -/

section EMLoopMap

variable (G : Type) [AddCommGroup G]

private def predSimp {k r : ℕ} (φ : (Δ[k + 1] : SSet.{0}) _⦋r⦌)
    (h : ∀ a : Fin (r + 1), φ a ≠ 0) : (Δ[k] : SSet.{0}) _⦋r⦌ :=
  SSet.stdSimplex.objMk.{0} (m := op ⦋r⦌)
    ⟨fun a => (φ a).pred (h a), fun _ _ hab => by
      change (φ _).1 - 1 ≤ (φ _).1 - 1; exact Nat.sub_le_sub_right (SSet.stdSimplex.monotone_apply φ hab) 1⟩

private def emExtFace (k r : ℕ) (α : Cochain G Δ[k] r) : Cochain G Δ[k + 1] r := fun φ =>
  if h : ∀ a : Fin (r + 1), φ a ≠ 0 then α (predSimp φ h) else 0

private lemma emExtFace_δ0 (k r : ℕ) (α : Cochain G Δ[k] r) (ψ : (Δ[k] : SSet.{0}) _⦋r⦌) :
    emExtFace G k r α ((SSet.stdSimplex.δ 0).app (op ⦋r⦌) ψ) = α ψ := by
  have hnz : ∀ a : Fin (r + 1), ((SSet.stdSimplex.δ 0).app (op ⦋r⦌) ψ) a ≠ 0 :=
    fun a => Fin.succ_ne_zero (ψ a)
  simp only [emExtFace, dif_pos hnz]
  exact congrArg α (SSet.stdSimplex.ext _ _ fun a => Fin.ext (by simp [predSimp]; rfl))

private lemma emExtFace_shiftMap {p q : SimplexCategory} (ψ : p ⟶ q) (r : ℕ) (α : Cochain G Δ[q.len] r) :
    cochainMap G (SSet.stdSimplex.map (shiftMap ψ)) r (emExtFace G q.len r α) =
      emExtFace G p.len r (cochainMap G (SSet.stdSimplex.map ψ) r α) := by
  funext φ
  change emExtFace G q.len r α ((SSet.stdSimplex.map (shiftMap ψ)).app (op ⦋r⦌) φ) = _
  have hiff : (∀ a : Fin (r + 1), ((SSet.stdSimplex.map (shiftMap ψ)).app (op ⦋r⦌) φ) a ≠ 0) ↔
      (∀ a : Fin (r + 1), φ a ≠ 0) :=
    forall_congr' fun a => by
      change (shiftMap ψ).toOrderHom (φ a) ≠ 0 ↔ φ a ≠ 0
      refine Fin.cases ?_ (fun i => ⟨fun _ => Fin.succ_ne_zero i, fun _ => Fin.succ_ne_zero _⟩) (φ a)
      have h0 : (shiftMap ψ).toOrderHom 0 = 0 := by unfold shiftMap; rfl
      rw [h0]; exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  by_cases hφ : ∀ a : Fin (r + 1), φ a ≠ 0
  · rw [emExtFace, dif_pos (hiff.mpr hφ), emExtFace, dif_pos hφ]
    refine congrArg α (SSet.stdSimplex.ext _ _ fun a => ?_)
    apply Fin.ext
    have h1 : (((SSet.stdSimplex.map (shiftMap ψ)).app (op ⦋r⦌) φ) a).1 =
        (ψ.toOrderHom ((φ a).pred (hφ a))).1 + 1 := by
      change ((shiftMap ψ).toOrderHom (φ a)).1 = _
      conv_lhs => rw [(Fin.succ_pred (φ a) (hφ a)).symm]
      unfold shiftMap; rfl
    change (((SSet.stdSimplex.map (shiftMap ψ)).app (op ⦋r⦌) φ) a).1 - 1 = (ψ.toOrderHom ((φ a).pred (hφ a))).1
    omega
  · rw [emExtFace, dif_neg (fun h => hφ (hiff.mp h)), emExtFace, dif_neg hφ]

private lemma emExtFace_zero (k r : ℕ) : emExtFace G k r 0 = 0 := by funext φ; simp [emExtFace]

/-- Canonical loop-spectrum structure map `K(G, n) ⟶ Ω_L K(G, n + 1)`. -/
def emLoopMap (n : ℕ) :
    simplicialEM G n ⟶ kanLoopSpace (simplicialEM G (n + 1)) (simplicialEMBase G (n + 1)) where
  app q := TypeCat.ofHom fun α =>
    ⟨⟨coboundary G Δ[q.unop.len + 1] n (emExtFace G q.unop.len n α.1),
      coboundary_coboundary G Δ[q.unop.len + 1] n _⟩,
     Subtype.ext (by
       change cochainMap G (SSet.stdSimplex.map (fromZero q.unop)) (n + 1)
           (coboundary G Δ[q.unop.len + 1] n (emExtFace G q.unop.len n α.1)) = 0
       rw [cochainMap_coboundary]
       have h0 : cochainMap G (SSet.stdSimplex.map (fromZero q.unop)) n (emExtFace G q.unop.len n α.1) = 0 := by
         funext φ; change emExtFace G q.unop.len n α.1 _ = 0; rw [emExtFace, dif_neg (fun h => h 0 rfl)]
       rw [h0, map_zero]),
     Subtype.ext (by
       change cochainMap G (SSet.stdSimplex.δ 0) (n + 1)
           (coboundary G Δ[q.unop.len + 1] n (emExtFace G q.unop.len n α.1)) = 0
       rw [cochainMap_coboundary,
         show cochainMap G (SSet.stdSimplex.δ 0) n (emExtFace G q.unop.len n α.1) = α.1 from
           funext (emExtFace_δ0 G q.unop.len n α.1)]
       exact α.2)⟩
  naturality _ _ φ := by
    ext α; apply Subtype.ext; apply Subtype.ext
    change coboundary G _ n (emExtFace G _ n (cochainMap G (SSet.stdSimplex.map φ.unop) n α.1)) =
      cochainMap G (SSet.stdSimplex.map (shiftMap φ.unop)) (n + 1) (coboundary G _ n (emExtFace G _ n α.1))
    rw [cochainMap_coboundary, emExtFace_shiftMap]

lemma emLoopMap_base (n : ℕ) :
    (emLoopMap G n).app (op ⦋0⦌) (simplicialEMBase G n) =
      kanLoopBase (simplicialEM G (n + 1)) (simplicialEMBase G (n + 1)) := by
  apply Subtype.ext; apply Subtype.ext
  change coboundary G Δ[1] n (emExtFace G 0 n 0) = 0; rw [emExtFace_zero, map_zero]

/-- Eilenberg–MacLane Kan spectrum `H G` with level `n` equal to `simplicialEM G n`. -/
def emKanSpectrum : KanSpectrum where
  space n := simplicialEM G n
  kan n := simplicialEM_kanComplex G n
  base n := simplicialEMBase G n
  structMap n := emLoopMap G n
  structMap_base n := emLoopMap_base G n

end EMLoopMap

/-! ### 2. Kan Homotopy Multiplication Equals Pointwise Addition on `K(G, n)` -/

section SimplicialEMKanPi

variable (G : Type) [AddCommGroup G]

/-- Pointwise sum of two pointed `m`-simplices in `K(G, n)`. -/
def emPtSimplexAdd {m n : ℕ} (s t : (simplicialEM G n).PtSimplex m (simplicialEMBase G n)) :
    (simplicialEM G n).PtSimplex m (simplicialEMBase G n) where
  map := s.map + t.map
  comm := (simplicialEMHomEquivCocycles_comp_eq_zero_iff G ∂Δ[m] n (s.map + t.map)).mpr (by
    have hs := (simplicialEMHomEquivCocycles_comp_eq_zero_iff G ∂Δ[m] n s.map).mp s.comm
    have ht := (simplicialEMHomEquivCocycles_comp_eq_zero_iff G ∂Δ[m] n t.map).mp t.comm
    change cochainMap G ∂Δ[m].ι n (simplicialEMHomEquivCocycles G Δ[m] n (s.map + t.map)).1 = 0
    rw [map_add]; exact (map_add (cochainMap G ∂Δ[m].ι n) _ _).trans (by rw [hs, ht, add_zero]))

private lemma em_const_eq_zero {m n : ℕ} :
    (SSet.const (simplicialEMBase G n) : Δ[m] ⟶ simplicialEM G n) = 0 :=
  (simplicialEMHomEquivCocycles G Δ[m] n).injective (Subtype.ext (funext fun _ => rfl))

private lemma em_hom_comp_cocycles {S T : SSet.{0}} {n : ℕ} (u : S ⟶ T) (f : T ⟶ simplicialEM G n) :
    (simplicialEMHomEquivCocycles G S n (u ≫ f)).1 = cochainMap G u n (simplicialEMHomEquivCocycles G T n f).1 := rfl

private lemma em_comp_add {S T : SSet.{0}} {n : ℕ} (u : S ⟶ T) (f g : T ⟶ simplicialEM G n) :
    u ≫ (f + g) = (u ≫ f) + (u ≫ g) :=
  (simplicialEMHomEquivCocycles G S n).injective (Subtype.ext (by
    rw [em_hom_comp_cocycles, map_add, AddSubgroup.coe_add, map_add, map_add, AddSubgroup.coe_add]
    rfl))

private lemma em_comp_zero {S T : SSet.{0}} {n : ℕ} (u : S ⟶ T) :
    u ≫ (0 : T ⟶ simplicialEM G n) = 0 :=
  (simplicialEMHomEquivCocycles G S n).injective (Subtype.ext (funext fun _ => rfl))

private lemma em_ptSimplex_δ_zero {m n : ℕ}
    (s : (simplicialEM G n).PtSimplex (m + 1) (simplicialEMBase G n)) (j : Fin (m + 2)) :
    SSet.stdSimplex.map (SimplexCategory.δ j) ≫ s.map = 0 := (s.δ_map j).trans (em_const_eq_zero G)

private lemma stdSimplex_δ_comp_map {p q : ℕ} (i : Fin (p + 2)) (φ : ⦋p + 1⦌ ⟶ ⦋q⦌) :
    SSet.stdSimplex.δ i ≫ SSet.stdSimplex.map φ = SSet.stdSimplex.map (SimplexCategory.δ i ≫ φ) :=
  (SSet.stdSimplex.map_comp (SimplexCategory.δ i) φ).symm

private lemma δ_comp_σ_of_val_lt {m : ℕ} (j : Fin (m + 3)) (k : Fin (m + 2)) (h : j.1 < k.1) :
    SimplexCategory.δ j ≫ SimplexCategory.σ k =
      SimplexCategory.σ (k.pred (Fin.ne_of_gt (by change 0 < k.1; omega))) ≫
        SimplexCategory.δ (j.castPred (Fin.ne_of_lt (by change j.1 < m + 2; have := k.isLt; omega))) := by
  let k' := k.pred (Fin.ne_of_gt (by change 0 < k.1; omega))
  let j' := j.castPred (Fin.ne_of_lt (by change j.1 < m + 2; have := k.isLt; omega))
  have hk : k = k'.succ := (Fin.succ_pred k _).symm
  have hj : j = j'.castSucc := (Fin.castSucc_castPred j _).symm
  exact (congrArg₂ (fun a b => SimplexCategory.δ a ≫ SimplexCategory.σ b) hj hk).trans
    (SimplexCategory.δ_comp_σ_of_le (by change j.1 ≤ k.1 - 1; omega))

/-- Explicit `MulStruct s t (s + t)` in `K(G, n)` via `σ_m^* t + σ_{m+1}^* s`. -/
def emPtSimplexMulStruct {m n : ℕ}
    (s t : (simplicialEM G n).PtSimplex (m + 1) (simplicialEMBase G n)) :
    SSet.PtSimplex.MulStruct s t (emPtSimplexAdd G s t) (Fin.last m) where
  map := SSet.stdSimplex.map (SimplexCategory.σ (Fin.last m).castSucc) ≫ t.map +
    SSet.stdSimplex.map (SimplexCategory.σ (Fin.last m).succ) ≫ s.map
  δ_castSucc_castSucc_map := by
    rw [em_comp_add, ← Category.assoc, ← Category.assoc, stdSimplex_δ_comp_map, stdSimplex_δ_comp_map,
      SimplexCategory.δ_comp_σ_self, CategoryTheory.Functor.map_id SSet.stdSimplex.{0}, Category.id_comp,
      SimplexCategory.δ_comp_σ_of_le (Fin.castSucc_le_castSucc_iff.mpr (le_refl _)),
      SSet.stdSimplex.map_comp, Category.assoc, em_ptSimplex_δ_zero, em_comp_zero, add_zero]
  δ_succ_castSucc_map := by
    rw [em_comp_add, ← Category.assoc, ← Category.assoc, stdSimplex_δ_comp_map, stdSimplex_δ_comp_map,
      SimplexCategory.δ_comp_σ_succ, CategoryTheory.Functor.map_id SSet.stdSimplex.{0}, Category.id_comp,
      show (Fin.last m).castSucc.succ = (Fin.last m).succ.castSucc from rfl,
      SimplexCategory.δ_comp_σ_self, CategoryTheory.Functor.map_id SSet.stdSimplex.{0}, Category.id_comp]
    exact add_comm t.map s.map
  δ_succ_succ_map := by
    rw [em_comp_add, ← Category.assoc, ← Category.assoc, stdSimplex_δ_comp_map, stdSimplex_δ_comp_map,
      SimplexCategory.δ_comp_σ_succ, CategoryTheory.Functor.map_id SSet.stdSimplex.{0}, Category.id_comp,
      SimplexCategory.δ_comp_σ_of_gt (by change m < m + 1; omega),
      SSet.stdSimplex.map_comp, Category.assoc, em_ptSimplex_δ_zero, em_comp_zero, zero_add]
  δ_map_of_lt j hj := by
    have hlt : j.1 < m := by simpa [Fin.lt_def, Fin.last] using hj
    rw [em_comp_add, ← Category.assoc, ← Category.assoc, stdSimplex_δ_comp_map, stdSimplex_δ_comp_map,
      δ_comp_σ_of_val_lt j (Fin.last m).castSucc hlt, δ_comp_σ_of_val_lt j (Fin.last m).succ (by change j.1 < m + 1; omega),
      SSet.stdSimplex.map_comp, SSet.stdSimplex.map_comp, Category.assoc, Category.assoc,
      em_ptSimplex_δ_zero, em_ptSimplex_δ_zero, em_comp_zero, em_comp_zero, add_zero, em_const_eq_zero]
  δ_map_of_gt j hj := by
    exfalso; have h1 := j.2; have h2 : m + 2 < j.1 := by simpa [Fin.lt_def, Fin.last] using hj
    exact absurd h2 (not_lt_of_ge (Nat.le_of_lt_succ h1))

/-- Canonical group isomorphism `Additive (π_{m+1}(K(G, n), 0)) ≃+ H^n(Δ[m+1], ∂Δ[m+1]; G)`. -/
def kanPiSimplicialEMEquiv (m n : ℕ) :
    Additive (kanPi (simplicialEM G n) (simplicialEMBase G n) (m + 1)) ≃+
      RelSimpCohomology G Δ[m + 1] ∂Δ[m + 1] n where
  toFun x := simplicialEM_relRepresentability G Δ[m + 1] ∂Δ[m + 1] n (Additive.toMul x)
  invFun c := Additive.ofMul ((simplicialEM_relRepresentability G Δ[m + 1] ∂Δ[m + 1] n).symm c)
  left_inv x := congrArg Additive.ofMul ((simplicialEM_relRepresentability G Δ[m + 1] ∂Δ[m + 1] n).left_inv _)
  right_inv c := (simplicialEM_relRepresentability G Δ[m + 1] ∂Δ[m + 1] n).right_inv c
  map_add' x y := by
    let a := Additive.toMul x; let b := Additive.toMul y
    change simplicialEM_relRepresentability G Δ[m + 1] ∂Δ[m + 1] n (a * b) =
      simplicialEM_relRepresentability G Δ[m + 1] ∂Δ[m + 1] n a +
      simplicialEM_relRepresentability G Δ[m + 1] ∂Δ[m + 1] n b
    refine Quot.inductionOn a fun s => Quot.inductionOn b fun t => ?_
    change simplicialEM_relRepresentability G Δ[m + 1] ∂Δ[m + 1] n (kanPiMk s * kanPiMk t) = _
    rw [kanPi_mul_eq_of_mulStruct (emPtSimplexMulStruct G s t)]
    change relSimpCohomologyMk G Δ[m + 1] ∂Δ[m + 1] n _ =
      relSimpCohomologyMk G Δ[m + 1] ∂Δ[m + 1] n _ + relSimpCohomologyMk G Δ[m + 1] ∂Δ[m + 1] n _
    rw [← map_add]; congr 1; apply Subtype.ext
    change (simplicialEMHomEquivCocycles G Δ[m + 1] n (s.map + t.map)).1 =
      (simplicialEMHomEquivCocycles G Δ[m + 1] n s.map).1 + (simplicialEMHomEquivCocycles G Δ[m + 1] n t.map).1
    rw [map_add]; rfl

end SimplicialEMKanPi

/-! ### 3. Top-Degree Evaluation `H^k(Δ[k], ∂Δ[k]; G) ≃+ G` and `π_*^s(H G)` -/

section EMStableHomotopy

variable (G : Type) [AddCommGroup G]

private def idSimp (k : ℕ) : (Δ[k] : SSet.{0}) _⦋k⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)

private lemma mem_boundary_iff_ne_idSimp {k : ℕ} (φ : (Δ[k] : SSet.{0}) _⦋k⦌) :
    φ ∈ (∂Δ[k] : (Δ[k] : SSet.{0}).Subcomplex).obj (op ⦋k⦌) ↔ φ ≠ idSimp k := by
  rw [SSet.mem_boundary_iff_notMem_range]
  constructor
  · rintro ⟨j, hj⟩ heq; subst heq; exact hj ⟨j, rfl⟩
  · intro hne; by_contra hsurj; push Not at hsurj
    have hinj := (Finite.injective_iff_surjective (f := fun a : Fin (k + 1) => φ a)).mpr hsurj
    have hsm : StrictMono (fun a : Fin (k + 1) => φ a) := (SSet.stdSimplex.monotone_apply φ).strictMono_of_injective hinj
    have hle : ∀ i : ℕ, (hi : i < k + 1) → (φ ⟨k - i, by omega⟩).1 ≤ k - i := fun i => by
      induction i with
      | zero => intro _; exact Nat.le_of_lt_succ (φ ⟨k, by omega⟩).2
      | succ i ih =>
        intro hi
        have hlt : (φ ⟨k - (i + 1), by omega⟩).1 < (φ ⟨k - i, by omega⟩).1 :=
          hsm (by change k - (i + 1) < k - i; omega)
        have := ih (by omega); omega
    exact hne (SSet.stdSimplex.ext _ _ fun a => Fin.ext (le_antisymm
      (by have ha := a.2; have h1 := hle (k - a.1) (by omega)
          have heq : (⟨k - (k - a.1), by omega⟩ : Fin (k + 1)) = a := Fin.ext (by dsimp only; omega)
          rw [heq] at h1; exact le_trans h1 (by change k - (k - a.1) ≤ a.1; omega))
      (hsm.id_le a)))

private lemma coboundary_emExtFace_idSimp (k : ℕ) (α : Cochain G Δ[k] k) :
    coboundary G Δ[k + 1] k (emExtFace G k k α) (idSimp (k + 1)) = α (idSimp k) := by
  rw [coboundary_apply, Fin.sum_univ_succ]
  have hrest : (∑ i : Fin (k + 1), (-1 : ℤ) ^ i.succ.val •
      emExtFace G k k α ((Δ[k + 1] : SSet.{0}).δ i.succ (idSimp (k + 1)))) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have h0 : ((Δ[k + 1] : SSet.{0}).δ i.succ (idSimp (k + 1))) 0 = 0 :=
        Fin.succAbove_of_castSucc_lt i.succ 0 (Fin.succ_pos i)
      dsimp only [emExtFace]; rw [dif_neg (fun h => h 0 h0), smul_zero]
  rw [hrest, add_zero, Fin.val_zero, pow_zero, one_zsmul]
  exact emExtFace_δ0 G k k α (idSimp k)

private lemma coboundary_emExtFace_mem_relCocycles (k : ℕ) (α : RelCocycles G Δ[k] ∂Δ[k] k) :
    coboundary G Δ[k + 1] k (emExtFace G k k α.1) ∈ RelCocycles G Δ[k + 1] ∂Δ[k + 1] (k + 1) :=
  AddSubgroup.mem_inf.mpr ⟨funext fun ⟨φ, hφ⟩ => by
    change (∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val • emExtFace G k k α.1 ((Δ[k + 1] : SSet.{0}).δ i φ)) = 0
    by_cases hnz : ∀ a : Fin (k + 2), φ a ≠ 0
    · have hnat := congrFun (cochainMap_coboundary G (SSet.stdSimplex.δ 0) k (emExtFace G k k α.1)) (predSimp φ hnz)
      have hφeq : (SSet.stdSimplex.δ 0).app (op ⦋k + 1⦌) (predSimp φ hnz) = φ :=
        SSet.stdSimplex.ext _ _ fun a => Fin.succ_pred (φ a) (hnz a)
      rw [cochainMap_apply, hφeq,
        show cochainMap G (SSet.stdSimplex.δ 0) k (emExtFace G k k α.1) = α.1 from funext (emExtFace_δ0 G k k α.1),
        show coboundary G Δ[k] k α.1 = 0 from (AddSubgroup.mem_inf.mp α.2).2] at hnat
      exact hnat
    · refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hnz_i : ∀ a : Fin (k + 1), ((Δ[k + 1] : SSet.{0}).δ i φ) a ≠ 0
      · rcases (SSet.mem_boundary_iff_notMem_range _).mp hφ with ⟨j, hj⟩
        push Not at hnz; obtain ⟨a₀, ha₀⟩ := hnz
        have hj0 : j ≠ 0 := fun h => hj ⟨a₀, ha₀.trans h.symm⟩
        have hmem : predSimp ((Δ[k + 1] : SSet.{0}).δ i φ) hnz_i ∈
            (∂Δ[k] : (Δ[k] : SSet.{0}).Subcomplex).obj (op ⦋k⦌) :=
          (SSet.mem_boundary_iff_notMem_range _).mpr ⟨j.pred hj0, fun ⟨a, ha⟩ =>
            hj ⟨i.succAbove a, by
              have h1 := congrArg Fin.succ ha
              change ((φ (i.succAbove a)).pred (hnz_i a)).succ = (j.pred hj0).succ at h1
              rw [Fin.succ_pred] at h1
              exact (Fin.succ_pred (φ (i.succAbove a)) (hnz_i a)).symm.trans h1⟩⟩
        have h0 : α.1 (predSimp ((Δ[k + 1] : SSet.{0}).δ i φ) hnz_i) = 0 :=
          congrFun (AddSubgroup.mem_inf.mp α.2).1 ⟨_, hmem⟩
        dsimp only [emExtFace]; rw [dif_pos hnz_i, h0, smul_zero]
      · dsimp only [emExtFace]; rw [dif_neg hnz_i, smul_zero],
    coboundary_coboundary G Δ[k + 1] k _⟩

/-- Direct top-degree isomorphism `H^k(Δ[k], ∂Δ[k]; G) ≃+ G` via evaluation on `id_k`. -/
def relSimpCohomologyTopEquiv (k : ℕ) : RelSimpCohomology G Δ[k] ∂Δ[k] k ≃+ G := by
  let ev : ∀ m : ℕ, RelSimpCohomology G Δ[m] ∂Δ[m] m →+ G := fun m =>
    QuotientAddGroup.lift (RelCoboundaries G Δ[m] ∂Δ[m] m)
      { toFun := fun α => α.1 (idSimp m), map_zero' := rfl, map_add' := fun _ _ => rfl } (by
        cases m with
        | zero => simp [RelCoboundaries]
        | succ m' =>
          rintro _ ⟨β, rfl⟩; rw [AddMonoidHom.mem_ker]
          change (∑ i : Fin (m' + 2), (-1 : ℤ) ^ i.val • β.1 ((Δ[m' + 1] : SSet.{0}).δ i (idSimp (m' + 1)))) = 0
          refine Finset.sum_eq_zero fun i _ => ?_
          have hmem : (Δ[m' + 1] : SSet.{0}).δ i (idSimp (m' + 1)) ∈
              (∂Δ[m' + 1] : (Δ[m' + 1] : SSet.{0}).Subcomplex).obj (op ⦋m'⦌) :=
            (SSet.mem_boundary_iff_notMem_range _).mpr ⟨i, fun ⟨a, ha⟩ => Fin.succAbove_ne i a ha⟩
          have h0 : β.1 ((Δ[m' + 1] : SSet.{0}).δ i (idSimp (m' + 1))) = 0 := congrFun β.2 ⟨_, hmem⟩
          rw [h0, smul_zero])
  have hinj : Function.Injective (ev k) := (injective_iff_map_eq_zero (ev k)).mpr fun x hx =>
    Quotient.inductionOn' x (fun α hα => by
      have h0 : α = 0 := Subtype.ext (funext fun φ => by
        by_cases h : φ = idSimp k
        · subst h; exact hα
        · exact congrFun (AddSubgroup.mem_inf.mp α.2).1 ⟨φ, (mem_boundary_iff_ne_idSimp φ).mpr h⟩)
      change relSimpCohomologyMk G Δ[k] ∂Δ[k] k α = 0; rw [h0, map_zero]) hx
  have hsurj : ∀ m : ℕ, Function.Surjective (ev m) := fun m => by
    induction m with
    | zero => exact (relSimpCohomology_deltaZero_zero G).surjective
    | succ m ih =>
      intro g; obtain ⟨x, hx⟩ := ih g
      refine Quotient.inductionOn' x (fun α hα => ?_) hx
      exact ⟨relSimpCohomologyMk G Δ[m + 1] ∂Δ[m + 1] (m + 1) ⟨_, coboundary_emExtFace_mem_relCocycles G m α⟩,
        (coboundary_emExtFace_idSimp G m α.1).trans hα⟩
  exact AddEquiv.ofBijective (ev k) ⟨hinj, hsurj k⟩

private lemma relSimpCohomologyTopEquiv_mk (k : ℕ) (α : RelCocycles G Δ[k] ∂Δ[k] k) :
    relSimpCohomologyTopEquiv G k (relSimpCohomologyMk G Δ[k] ∂Δ[k] k α) = α.1 (idSimp k) := rfl

private lemma simplicialEM_yoneda_eq_cocycles {k n : ℕ} (f : Δ[k] ⟶ simplicialEM G n) :
    (SSet.yonedaEquiv f).1 = (simplicialEMHomEquivCocycles G Δ[k] n f).1 := by
  funext φ
  have hnat := ConcreteCategory.congr_hom (f.naturality (SSet.stdSimplex.objEquiv φ).op) (idSimp k)
  have h0 : (Δ[k] : SSet.{0}).map (SSet.stdSimplex.objEquiv φ).op (idSimp k) = φ := by
    apply SSet.stdSimplex.ext; intro a; rfl
  have hval := congrFun (congrArg Subtype.val hnat) (idSimp n)
  change (f.app (op ⦋n⦌) ((Δ[k] : SSet.{0}).map (SSet.stdSimplex.objEquiv φ).op (idSimp k))).1 (idSimp n) =
    (SSet.yonedaEquiv f).1 ((SSet.stdSimplex.map (SSet.stdSimplex.objEquiv φ)).app (op ⦋n⦌) (idSimp n)) at hval
  rw [h0] at hval
  have hφ : φ = (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv φ)).app (op ⦋n⦌) (idSimp n) :=
    SSet.stdSimplex.ext _ _ fun _ => rfl
  exact (congrArg (SSet.yonedaEquiv f).1 hφ).trans hval.symm

private lemma emStep_topEquiv_comm (m : ℕ) (x : kanPiAddGroup (simplicialEM G (m + 2)) (simplicialEMBase G (m + 2)) m) :
    relSimpCohomologyTopEquiv G (m + 3) (kanPiSimplicialEMEquiv G (m + 2) (m + 3)
      (kanSpectrumLevelStep (emKanSpectrum G) (m + 2) m x)) =
    relSimpCohomologyTopEquiv G (m + 2) (kanPiSimplicialEMEquiv G (m + 1) (m + 2) x) := by
  let a := Additive.toMul x
  change relSimpCohomologyTopEquiv G (m + 3) (simplicialEM_relRepresentability G Δ[m + 3] ∂Δ[m + 3] (m + 3)
      (kanLoopPiEquiv (simplicialEM G (m + 3)) (simplicialEMBase G (m + 3)) (m + 2)
        (kanPiMap (emLoopMap G (m + 2)) (emLoopMap_base G (m + 2)) (m + 2) a))) =
    relSimpCohomologyTopEquiv G (m + 2) (simplicialEM_relRepresentability G Δ[m + 2] ∂Δ[m + 2] (m + 2) a)
  refine Quot.inductionOn a fun s => ?_
  let s' := kanLoopPtSimplexEquiv (simplicialEM G (m + 3)) (simplicialEMBase G (m + 3)) (m + 2)
    (ptSimplexMap (emLoopMap G (m + 2)) (emLoopMap_base G (m + 2)) s)
  have hyon : SSet.yonedaEquiv s'.map = ((emLoopMap G (m + 2)).app (op ⦋m + 2⦌) (SSet.yonedaEquiv s.map)).1 :=
    (Equiv.apply_symm_apply SSet.yonedaEquiv _).trans
      (congrArg Subtype.val (SSet.yonedaEquiv_comp s.map (emLoopMap G (m + 2))))
  have hval : (simplicialEMHomEquivCocycles G Δ[m + 3] (m + 3) s'.map).1 (idSimp (m + 3)) =
      (coboundary G Δ[m + 3] (m + 2) (emExtFace G (m + 2) (m + 2) (SSet.yonedaEquiv s.map).1)) (idSimp (m + 3)) :=
    (congrFun (simplicialEM_yoneda_eq_cocycles G s'.map).symm (idSimp (m + 3))).trans
      (congrFun (congrArg Subtype.val hyon) (idSimp (m + 3)))
  change (simplicialEMHomEquivCocycles G Δ[m + 3] (m + 3) s'.map).1 (idSimp (m + 3)) =
    (simplicialEMHomEquivCocycles G Δ[m + 2] (m + 2) s.map).1 (idSimp (m + 2))
  exact hval.trans ((coboundary_emExtFace_idSimp G (m + 2) (SSet.yonedaEquiv s.map).1).trans
    (congrFun (simplicialEM_yoneda_eq_cocycles G s.map) (idSimp (m + 2))))

lemma kanPi_simplicialEM_subsingleton (m n : ℕ) (h : m + 2 ≠ n) :
    Subsingleton (kanPiAddGroup (simplicialEM G n) (simplicialEMBase G n) m) := by
  have : Subsingleton (SimplicialHomotopyGroup G (m + 2) n) := simplicialHomotopyGroup_simplicialEM_ne G (m + 2) n h
  have : Subsingleton (RelSimpCohomology G Δ[m + 2] ∂Δ[m + 2] n) :=
    (simplicialEM_relRepresentability G Δ[m + 2] ∂Δ[m + 2] n).symm.subsingleton
  exact (kanPiSimplicialEMEquiv G (m + 1) n).toEquiv.subsingleton

/-- Every stabilization step `π_{m+2}(K(G, n)) →+ π_{m+3}(K(G, n + 1))` of `H G` is bijective. -/
theorem emKanSpectrum_step_bijective (n m : ℕ) :
    Function.Bijective (kanSpectrumLevelStep (emKanSpectrum G) n m) := by
  by_cases hnm : n = m + 2
  · subst hnm
    let eL := (kanPiSimplicialEMEquiv G (m + 2) (m + 3)).trans (relSimpCohomologyTopEquiv G (m + 3))
    let eR := (kanPiSimplicialEMEquiv G (m + 1) (m + 2)).trans (relSimpCohomologyTopEquiv G (m + 2))
    have heq : (eL : _ → G) ∘ kanSpectrumLevelStep (emKanSpectrum G) (m + 2) m = eR :=
      funext (emStep_topEquiv_comm G m)
    exact (Function.Bijective.of_comp_iff' eL.bijective _).mp (heq ▸ eR.bijective)
  · have h1 := kanPi_simplicialEM_subsingleton G m n (Ne.symm hnm)
    have h2 := kanPi_simplicialEM_subsingleton G (m + 1) (n + 1) (by omega)
    exact ⟨fun _ _ _ => h1.elim _ _, fun _ => ⟨0, h2.elim _ _⟩⟩

/-- If every transition map in a sequential directed system is bijective, `of 0` is an isomorphism. -/
def kanSeqColimitEquivZero {A : ℕ → Type*} [∀ n, AddCommGroup (A n)]
    (s : ∀ n, A n →+ A (n + 1)) (hs : ∀ n, Function.Bijective (s n)) :
    A 0 ≃+ KanSeqColimit A s := by
  have hiter : ∀ {m n : ℕ} (h : m ≤ n), Function.Bijective (iterStepTo s h) := fun {m n} h => by
    refine Nat.le_induction (by
      have : (iterStepTo s (le_refl m) : A m → A m) = id := funext (iterStepTo_refl s m)
      rw [this]; exact Function.bijective_id) (fun r hr ih => ?_) n h
    have : (iterStepTo s (Nat.le_succ_of_le hr) : A m → A (r + 1)) = s r ∘ iterStepTo s hr :=
      funext (iterStepTo_succ s hr)
    rw [this]; exact (hs r).comp ih
  refine AddEquiv.ofBijective (KanSeqColimit.of s 0) ⟨fun x y hxy => ?_, fun y => ?_⟩
  · obtain ⟨k, h0, _, heq⟩ := KanSeqColimit.mk_eq_iff.mp hxy; exact (hiter h0).1 heq
  · refine Quotient.inductionOn y fun ⟨n, b⟩ => ?_
    obtain ⟨a, ha⟩ := (hiter (Nat.zero_le n)).2 b
    exact ⟨a, by rw [← KanSeqColimit.of_iterStepTo s (Nat.zero_le n) a, ha]; rfl⟩

/-- `π_0^s(H G) ≃+ G` for every additive abelian group `G`. -/
def emKanSpectrum_pi_zero : kanStableHomotopyGroup (emKanSpectrum G) 0 ≃+ G :=
  (kanSeqColimitEquivZero (kanStepHom (emKanSpectrum G) 0) fun r =>
      emKanSpectrum_step_bijective G (kanStableShift 0 + r) (kanStableDeg 0 - 2 + r)).symm.trans
    ((kanPiSimplicialEMEquiv G 1 2).trans (relSimpCohomologyTopEquiv G 2))

/-- `π_k^s(H G) = 0` for every `k ≠ 0`. -/
theorem emKanSpectrum_pi_ne_zero (k : ℤ) (hk : k ≠ 0) :
    Subsingleton (kanStableHomotopyGroup (emKanSpectrum G) k) := by
  refine ⟨fun x y => Quotient.inductionOn₂ x y fun ⟨r₁, a₁⟩ ⟨r₂, a₂⟩ => ?_⟩
  have h1 : Subsingleton (kanLevelGroup (emKanSpectrum G) k r₁) :=
    kanPi_simplicialEM_subsingleton G (kanStableDeg k - 2 + r₁) (kanStableShift k + r₁)
      (by unfold kanStableDeg kanStableShift; omega)
  have h2 : Subsingleton (kanLevelGroup (emKanSpectrum G) k r₂) :=
    kanPi_simplicialEM_subsingleton G (kanStableDeg k - 2 + r₂) (kanStableShift k + r₂)
      (by unfold kanStableDeg kanStableShift; omega)
  change KanSeqColimit.of (kanStepHom (emKanSpectrum G) k) r₁ a₁ =
    KanSeqColimit.of (kanStepHom (emKanSpectrum G) k) r₂ a₂
  rw [h1.elim a₁ 0, h2.elim a₂ 0, map_zero, map_zero]

/-- Concrete non-vacuous sanity check: `Hℤ` has nontrivial `π_0^s ≃+ ℤ` and vanishing `π_1^s`,
and `H(𝔽₂)` has nontrivial `π_0^s ≃+ 𝔽₂`. -/
theorem emKanSpectrum_sanity :
    Nontrivial (kanStableHomotopyGroup (emKanSpectrum ℤ) 0) ∧
    Subsingleton (kanStableHomotopyGroup (emKanSpectrum ℤ) 1) ∧
    Nontrivial (kanStableHomotopyGroup (emKanSpectrum (ZMod 2)) 0) := by
  refine ⟨?_, emKanSpectrum_pi_ne_zero ℤ 1 (by omega), ?_⟩
  · let e := emKanSpectrum_pi_zero ℤ
    exact ⟨e.symm 0, e.symm 1, fun h => zero_ne_one (e.symm.injective h)⟩
  · let e := emKanSpectrum_pi_zero (ZMod 2)
    exact ⟨e.symm 0, e.symm 1, fun h => zero_ne_one (e.symm.injective h)⟩

end EMStableHomotopy

end SymmetryPhysics.Topology.GeometricBordism.KanSpectrumEM
