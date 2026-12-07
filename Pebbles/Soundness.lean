import Pebbles.Game

namespace Pebbles

universe v u

variable {σ : Voc.{v}} {k : Nat}

theorem Triv.forces {M : Model.{v, u} σ} (φ : Formula σ k) :
    ∀ {n : Nat} {S : Fin k → Prop} {v : M.W} {b : Fin k → M.D},
      Triv M n S v b → φ.RankLE n → φ.FVIn S → Forces M φ v b := by
  induction φ with
  | rel R t => intro n S v b h _ hf; exact h.atom.2.2 R t hf
  | eq i j => intro n S v b h _ hf; exact h.atom.2.1 i j hf.1 hf.2
  | fls => intro n S v b h _ _; exact h.atom.1
  | and φ ψ ih1 ih2 => intro n S v b h hr hf; exact ⟨ih1 h hr.1 hf.1, ih2 h hr.2 hf.2⟩
  | or φ ψ ih1 _ => intro n S v b h hr hf; exact Or.inl (ih1 h hr.1 hf.1)
  | imp φ ψ _ ih2 => intro n S v b h hr hf v' hv _; exact ih2 (h.mono hv) hr.2 hf.2
  | ex i φ ih =>
    intro n S v b h hr hf
    obtain ⟨m, rfl, hr⟩ := hr
    obtain ⟨c, hc⟩ := M.dom_nonempty v
    exact ⟨c, hc, ih (h.2 i v (M.le_refl v) c hc) hr hf⟩
  | all i φ ih =>
    intro n S v b h hr hf v' hv d hd
    obtain ⟨m, rfl, hr⟩ := hr
    exact ih (h.2 i v' hv d hd) hr hf

def Pres (K M : Model.{v, u} σ) (p n : Nat) (S : Fin k → Prop) (w : K.W) (a : Fin k → K.D)
    (v : M.W) (b : Fin k → M.D) : Prop :=
  ∀ φ : Formula σ k, φ.BoundLE p n → φ.FVIn S → Forces K φ w a → Forces M φ v b

theorem pres_of_wins (φ : Formula σ k) :
    ∀ (K M : Model.{v, u} σ) (p n : Nat) (S : Fin k → Prop) (w : K.W) (a : Fin k → K.D)
      (v : M.W) (b : Fin k → M.D), Wins p K M n S w a v b → φ.BoundLE p n → φ.FVIn S →
        Forces K φ w a → Forces M φ v b := by
  induction φ with
  | rel R t =>
    intro K M p n S w a v b h _ hf hs
    exact (Wins.atom h).2.2 R t hf hs
  | eq i j =>
    intro K M p n S w a v b h _ hf hs
    exact (Wins.atom h).2.1 i j hf.1 hf.2 hs
  | fls =>
    intro K M p n S w a v b h _ _ hs
    exact (Wins.atom h).1 hs
  | and φ ψ ih1 ih2 =>
    intro K M p n S w a v b h hb hf hs
    exact ⟨ih1 K M p n S w a v b h hb.1 hf.1 hs.1, ih2 K M p n S w a v b h hb.2 hf.2 hs.2⟩
  | or φ ψ ih1 ih2 =>
    intro K M p n S w a v b h hb hf hs
    cases hs with
    | inl x => exact Or.inl (ih1 K M p n S w a v b h hb.1 hf.1 x)
    | inr x => exact Or.inr (ih2 K M p n S w a v b h hb.2 hf.2 x)
  | imp φ ψ ih1 ih2 =>
    intro K M p n S w a v b h hb hf hs v' hv hA
    obtain ⟨q, rfl, hb1, hb2⟩ := hb
    cases Classical.em (Triv M n S v' b) with
    | inl ht => exact Triv.forces ψ ht (Formula.BoundLE.rank ψ hb2) hf.2
    | inr ht =>
      obtain ⟨w', hw, hz2, hz1⟩ := Wins.world h v' hv ht
      have hA' : Forces K φ w' a := ih1 M K q n S v' b w' a hz2 hb1 hf.1 hA
      exact ih2 K M q n S w' a v' b hz1 hb2 hf.2 (hs w' hw hA')
  | ex i φ ih =>
    intro K M p n S w a v b h hb hf hs
    obtain ⟨m, rfl, hb⟩ := hb
    obtain ⟨c, hc, hs⟩ := hs
    obtain ⟨d, hd, h'⟩ := Wins.ex h i c hc
    exact ⟨d, hd, ih K M p m (ins i S) w (upd a i c) v (upd b i d) h' hb hf hs⟩
  | all i φ ih =>
    intro K M p n S w a v b h hb hf hs v' hv d hd
    obtain ⟨m, rfl, hb⟩ := hb
    obtain ⟨w', c, hw, hc, h'⟩ := Wins.all h i v' hv d hd
    exact ih K M p m (ins i S) w' (upd a i c) v' (upd b i d) h' hb hf (hs w' hw c hc)

theorem Wins.pres {p : Nat} {K M : Model.{v, u} σ} {n : Nat} {S : Fin k → Prop} {w : K.W}
    {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D} (h : Wins p K M n S w a v b) :
    Pres K M p n S w a v b :=
  fun φ hb hf hF => pres_of_wins φ K M p n S w a v b h hb hf hF

end Pebbles
