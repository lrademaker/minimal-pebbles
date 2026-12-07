import Pebbles.Syntax

namespace Pebbles

universe v u

structure Model (σ : Voc.{v}) where
  W : Type u
  le : W → W → Prop
  le_refl : ∀ w, le w w
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  D : Type u
  dom : W → D → Prop
  dom_mono : ∀ {w w'} c, le w w' → dom w c → dom w' c
  dom_nonempty : ∀ w, ∃ c, dom w c
  eqv : W → D → D → Prop
  eqv_refl : ∀ w c, eqv w c c
  eqv_symm : ∀ {w c d}, eqv w c d → eqv w d c
  eqv_trans : ∀ {w c d e}, eqv w c d → eqv w d e → eqv w c e
  eqv_mono : ∀ {w w'} c d, le w w' → eqv w c d → eqv w' c d
  rel : (R : σ.Rel) → W → (Fin (σ.ar R) → D) → Prop
  rel_mono : ∀ R {w w'} t, le w w' → rel R w t → rel R w' t
  rel_congr : ∀ R w (t t' : Fin (σ.ar R) → D), (∀ j, eqv w (t j) (t' j)) → rel R w t → rel R w t'
  abn : W → Prop
  abn_mono : ∀ {w w'}, le w w' → abn w → abn w'

variable {σ : Voc.{v}} {k : Nat}

def Forces (K : Model.{v, u} σ) : Formula σ k → K.W → (Fin k → K.D) → Prop
  | .rel R t, w, a => K.rel R w (fun j => a (t j))
  | .eq i j, w, a => K.eqv w (a i) (a j)
  | .fls, w, _ => K.abn w
  | .and φ ψ, w, a => Forces K φ w a ∧ Forces K ψ w a
  | .or φ ψ, w, a => Forces K φ w a ∨ Forces K ψ w a
  | .imp φ ψ, w, a => ∀ w', K.le w w' → Forces K φ w' a → Forces K ψ w' a
  | .ex i φ, w, a => ∃ c, K.dom w c ∧ Forces K φ w (upd a i c)
  | .all i φ, w, a => ∀ w', K.le w w' → ∀ c, K.dom w' c → Forces K φ w' (upd a i c)

theorem Forces.mono (K : Model.{v, u} σ) (φ : Formula σ k) :
    ∀ {w w' : K.W} (a : Fin k → K.D), K.le w w' → Forces K φ w a → Forces K φ w' a := by
  induction φ with
  | rel R t => intro w w' a h hs; exact K.rel_mono R _ h hs
  | eq i j => intro w w' a h hs; exact K.eqv_mono _ _ h hs
  | fls => intro w w' a h hs; exact K.abn_mono h hs
  | and φ ψ ih1 ih2 => intro w w' a h hs; exact ⟨ih1 a h hs.1, ih2 a h hs.2⟩
  | or φ ψ ih1 ih2 =>
    intro w w' a h hs
    exact hs.elim (fun x => Or.inl (ih1 a h x)) (fun x => Or.inr (ih2 a h x))
  | imp φ ψ _ _ => intro w w' a h hs w'' h' hφ; exact hs w'' (K.le_trans h h') hφ
  | ex i φ ih =>
    intro w w' a h hs
    obtain ⟨c, hc, hs⟩ := hs
    exact ⟨c, K.dom_mono c h hc, ih _ h hs⟩
  | all i φ _ => intro w w' a h hs w'' h' c hc; exact hs w'' (K.le_trans h h') c hc

def Model.IsFinite (K : Model.{v, u} σ) : Prop :=
  (∃ l : List K.W, ∀ w, w ∈ l) ∧ (∃ l : List K.D, ∀ c, c ∈ l)

def Model.Intuitionistic (K : Model.{v, u} σ) : Prop := ∀ w, ¬ K.abn w

end Pebbles
