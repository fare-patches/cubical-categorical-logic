{-
  When apex objects form a set, section preservation is propositional.
  The base objects are sets as well, since a section exhibits a retract.
  Here no presentation by marks is needed in the resulting bicategory.
-}
module Cubical.Categories.Span.Section.Sets where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functor.Properties
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Map
open import Cubical.Categories.Span.Bicategory
open import Cubical.Categories.Span.Section
open import Cubical.Categories.Span.Section.Bicategory
open import Cubical.WildCat.Base
open import Cubical.WildCat.Functor
open import Cubical.WildCat.Bicategory
open import Cubical.WildCat.Bicategory.Displayed
open import Cubical.WildCat.Bicategory.HomProperty₂

open Span
open SpanSection
open Functor
open WildCat
open WildNatIso
open WildNatTrans
open wildIsIso
open HomProperty₂

module _ {ℓ ℓ'} where
  private variable A B : Category ℓ ℓ'

  isPropPreserves : {S T : Span A B ℓ ℓ'}
    (s : SpanSection S) (t : SpanSection T)
    (m : SpanMap S T) → isSet (Category.ob (T .apex)) →
    isProp (PreservesSection s t m)
  isPropPreserves {A = A} {T = T} s t m set =
    isPropΣ (isSetFunctor set _ _) λ _ →
      isOfHLevelPathP 1 (isSetFunctor baseSet _ _) _ _
    where
    baseSet : isSet (Category.ob A)
    baseSet = isSetRetract (t .σ .F-ob) (T .left .F-ob)
      (λ a i → t .law i ⟅ a ⟆) set

  private
    Cat = Σ[ X ∈ Category ℓ ℓ' ] isSet (Category.ob X)
    Data : (X Y : Cat) → Span (X .fst) (Y .fst) ℓ ℓ' → Type (ℓ-max ℓ ℓ')
    Data X Y S = isSet (Category.ob (S .apex)) × SpanSection S

    sections : Decoration (Spans ℓ ℓ') fst Data
    sections .Decoration.one X = X .snd , identitySection (X .fst)
    sections .Decoration.seq X Y Z (u , s) (v , t) =
      isSetΣSndProp (isSet× u v) (λ _ → Y .snd _ _) , composeSection s t

    Base = decorated (Spans ℓ ℓ') fst sections
    module G = WildBicategory (SectionedSpans {ℓ} {ℓ'})

    condition : HomProperty₂ {r = ℓ-max ℓ ℓ'} Base
    condition .over X Y = PreservesSection (X .snd .snd) (Y .snd .snd)
    condition .prop X Y m =
      isPropPreserves (X .snd .snd) (Y .snd .snd) m (Y .snd .fst)
    condition .ids X = commutes {X = present (X .snd .snd)}
      {present (X .snd .snd)} (SectionCat _ _ .id {present (X .snd .snd)})
    condition .vertical X Y Z {f} {g} p q =
      commutes {X = x} {z} (SectionCat _ _ ._⋆_ {x} {y} {z}
        (compare {X = x} {y} f p) (compare {X = y} {z} g q))
      where
      x = present (X .snd .snd)
      y = present (Y .snd .snd)
      z = present (Z .snd .snd)
    condition .compose₂ X U Y V {f} {g} p q =
      commutes {X = seq x y} {seq u v}
        (tensor {X = x} {u} {y} {v}
          (compare {X = x} {u} f p) (compare {X = y} {v} g q))
      where
      x = present (X .snd .snd)
      y = present (Y .snd .snd)
      u = present (U .snd .snd)
      v = present (V .snd .snd)
    condition .left {a} X =
      commutes {X = seq (one (a .fst)) x} {x} (i .trans .N-ob x) ,
      commutes {X = x} {seq (one (a .fst)) x} (i .isIs x .inv')
      where
      x = present (X .snd .snd)
      i = G.unitorL _ _
    condition .right {b = b} X =
      commutes {X = seq x (one (b .fst))} {x} (i .trans .N-ob x) ,
      commutes {X = x} {seq x (one (b .fst))} (i .isIs x .inv')
      where
      x = present (X .snd .snd)
      i = G.unitorR _ _
    condition .assoc X Y Z =
      commutes {X = l} {r} (i .trans .N-ob (x , y , z)) ,
      commutes {X = r} {l} (i .isIs (x , y , z) .inv')
      where
      x = present (X .snd .snd)
      y = present (Y .snd .snd)
      z = present (Z .snd .snd)
      l = seq (seq x y) z
      r = seq x (seq y z)
      i = G.associator _ _ _ _

  SetSectionedSpans = restrict Base condition
