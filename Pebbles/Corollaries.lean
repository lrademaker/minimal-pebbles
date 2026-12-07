import Pebbles.Completeness

namespace Pebbles

universe v u

variable {σ : Voc.{v}} {k : Nat}

def PresRank (K M : Model.{v, u} σ) : Rel K M k :=
  fun n S w a v b =>
    ∀ φ : Formula σ k, φ.RankLE n → φ.FVIn S → Forces K φ w a → Forces M φ v b

theorem presRank_iff_forall_pres {K M : Model.{v, u} σ} {n : Nat} {S : Fin k → Prop} {w : K.W}
    {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D} :
    PresRank K M n S w a v b ↔ ∀ p, Pres K M p n S w a v b :=
  ⟨fun h p φ hb hf hF => h φ (Formula.BoundLE.rank φ hb) hf hF,
    fun h φ hr hf hF => by
      obtain ⟨p, hb⟩ := Formula.exists_bound φ hr
      exact h p φ hb hf hF⟩

theorem presRank_iff_forall_wins {K M : Model.{v, u} σ} (hK : K.IsFinite) (hM : M.IsFinite)
    {n : Nat} {S : Fin k → Prop} {w : K.W} {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D} :
    PresRank K M n S w a v b ↔ ∀ p, Wins p K M n S w a v b :=
  presRank_iff_forall_pres.trans
    ⟨fun h p => Pres.wins hK hM (h p), fun h p => (h p).pres⟩

abbrev wcStepU (G : GRel.{v, u} σ k) : GRel.{v, u} σ k :=
  fun K M n S w a v b =>
    ∀ v', M.le v v' → ∃ w', K.le w w' ∧ G M K n S v' b w' a ∧ G K M n S w' a v' b

def WinsU : Nat → GRel.{v, u} σ k
  | 0 => level wcTrue
  | p + 1 => level (wcStepU (WinsU p))

theorem WinsU.atom {p : Nat} {K M : Model.{v, u} σ} {n : Nat} {S : Fin k → Prop} {w : K.W}
    {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D} (h : WinsU p K M n S w a v b) :
    AtomPres K M S w a v b := by
  cases p with
  | zero => exact level.atom (Wc := wcTrue) h
  | succ p => exact level.atom (Wc := wcStepU (WinsU p)) h

theorem WinsU.world {p : Nat} {K M : Model.{v, u} σ} {n : Nat} {S : Fin k → Prop} {w : K.W}
    {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D} (h : WinsU (p + 1) K M n S w a v b) :
    ∀ v', M.le v v' →
      ∃ w', K.le w w' ∧ WinsU p M K n S v' b w' a ∧ WinsU p K M n S w' a v' b :=
  level.world (Wc := wcStepU (WinsU p)) h

theorem winsU_iff_wins :
    ∀ (p : Nat) (K M : Model.{v, u} σ), K.Intuitionistic → M.Intuitionistic →
      ∀ (n : Nat) (S : Fin k → Prop) (w : K.W) (a : Fin k → K.D) (v : M.W) (b : Fin k → M.D),
        WinsU p K M n S w a v b ↔ Wins p K M n S w a v b := by
  intro p
  induction p with
  | zero => intro K M _ _ n S w a v b; exact Iff.rfl
  | succ p ih =>
    intro K M hK hM n S w a v b
    constructor
    · exact level_mono (Wc := wcStepU (WinsU p)) (Wc' := wcStep (Wins p))
        (fun n S w a v b h v' hv _ => by
          obtain ⟨w', hw, h2, h1⟩ := h v' hv
          exact ⟨w', hw, (ih M K hM hK n S v' b w' a).mp h2,
            (ih K M hK hM n S w' a v' b).mp h1⟩)
        n S w a v b
    · exact level_mono (Wc := wcStep (Wins p)) (Wc' := wcStepU (WinsU p))
        (fun n S w a v b h v' hv => by
          obtain ⟨w', hw, h2, h1⟩ := h v' hv (not_triv hM n S v' b)
          exact ⟨w', hw, (ih M K hM hK n S v' b w' a).mpr h2,
            (ih K M hK hM n S w' a v' b).mpr h1⟩)
        n S w a v b

theorem winsU_iff_pres {K M : Model.{v, u} σ} (iK : K.Intuitionistic) (iM : M.Intuitionistic)
    (hK : K.IsFinite) (hM : M.IsFinite) {p n : Nat} {S : Fin k → Prop} {w : K.W}
    {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D} :
    WinsU p K M n S w a v b ↔ Pres K M p n S w a v b :=
  (winsU_iff_wins p K M iK iM n S w a v b).trans (wins_iff_pres hK hM)

theorem WinsU.pres {K M : Model.{v, u} σ} (iK : K.Intuitionistic) (iM : M.Intuitionistic)
    {p n : Nat} {S : Fin k → Prop} {w : K.W} {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D}
    (h : WinsU p K M n S w a v b) : Pres K M p n S w a v b :=
  ((winsU_iff_wins p K M iK iM n S w a v b).mp h).pres

end Pebbles
