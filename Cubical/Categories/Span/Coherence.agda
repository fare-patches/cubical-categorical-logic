{-
  Triangle and pentagon for spans of functors. A map remembers both
  commuting paths. Equality therefore compares the witnesses as well as
  the apex functors, even when the object types are not sets.
-}
module Cubical.Categories.Span.Coherence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Limits.Pullback.Path
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Properties

private
  variable
    ℓA ℓA' ℓB ℓB' ℓC ℓC' ℓD ℓD' ℓE ℓE' : Level
    ℓS ℓS' ℓT ℓT' ℓU ℓU' ℓV ℓV' : Level
    A : Category ℓA ℓA'
    B : Category ℓB ℓB'
    C : Category ℓC ℓC'
    D : Category ℓD ℓD'
    E : Category ℓE ℓE'

open Span
open Functor

record SpanMap {A : Category ℓA ℓA'} {B : Category ℓB ℓB'}
               (S : Span A B ℓS ℓS') (T : Span A B ℓT ℓT') :
  Type (ℓ-max (ℓ-max (ℓ-max ℓA ℓA') (ℓ-max ℓB ℓB'))
              (ℓ-max (ℓ-max ℓS ℓS') (ℓ-max ℓT ℓT'))) where
  constructor spanMap
  field
    map : Functor (S .apex) (T .apex)
    legL : T .left ∘F map ≡ S .left
    legR : T .right ∘F map ≡ S .right

open SpanMap

isoMap : {S : Span A B ℓS ℓS'} {T : Span A B ℓT ℓT'} →
  SpanIso S T → SpanMap S T
isoMap (F , _ , _ , _ , p , q) = spanMap F p q

private
  -- Compose pointwise so the paths on objects compute by ordinary ∙.
  _∙F_ : {F G H : Functor A B} → F ≡ G → G ≡ H → F ≡ H
  _∙F_ {B = B} {F} {G} {H} p q = Functor≡
    (λ x → cong (λ K → K ⟅ x ⟆) p ∙ cong (λ K → K ⟅ x ⟆) q)
    (λ {x} {y} f → subst
      (λ r → PathP (λ i → B [ r x i , r y i ]) (F .F-hom f) (H .F-hom f))
      (funExt (λ z → cong-∙ (λ K → K ⟅ z ⟆) p q))
      (λ i → (p ∙ q) i .F-hom f))

infixr 15 _⋆S_
_⋆S_ : {S : Span A B ℓS ℓS'} {T : Span A B ℓT ℓT'}
       {U : Span A B ℓU ℓU'} → SpanMap S T → SpanMap T U → SpanMap S U
f ⋆S g = spanMap (g .map ∘F f .map)
  (Functor≡ (λ x i → g .legL i .F-ob (f .map ⟅ x ⟆))
            (λ h i → g .legL i .F-hom (f .map .F-hom h)) ∙F f .legL)
  (Functor≡ (λ x i → g .legR i .F-ob (f .map ⟅ x ⟆))
            (λ h i → g .legR i .F-hom (f .map .F-hom h)) ∙F f .legR)

-- Whiskering attaches a leg path to the matching path of the pullback.
whiskerR : {S : Span A B ℓS ℓS'} {T : Span A B ℓT ℓT'} →
  SpanMap S T → (U : Span B C ℓU ℓU') →
  SpanMap (composeSpan S U) (composeSpan T U)
whiskerR {S = S} {T} f U = spanMap
  (Q.Universal.pair P.apex (f .map ∘F P.π₁ , P.π₂ ,
    Functor≡ (λ x i → f .legR i .F-ob (x .fst .fst))
             (λ g i → f .legR i .F-hom (g .fst .fst)) ∙F P.commutes))
  (Functor≡ (λ x i → f .legL i .F-ob (x .fst .fst))
            (λ g i → f .legL i .F-hom (g .fst .fst)))
  (Functor≡ (λ _ → refl) (λ _ → refl))
  where
  module P = PathPullback (S .right) (U .left)
  module Q = PathPullback (T .right) (U .left)

whiskerL : (S : Span A B ℓS ℓS') {T : Span B C ℓT ℓT'} {U : Span B C ℓU ℓU'} →
  SpanMap T U → SpanMap (composeSpan S T) (composeSpan S U)
whiskerL S {T} {U} f = spanMap
  (Q.Universal.pair P.apex (P.π₁ , f .map ∘F P.π₂ ,
    P.commutes ∙F Functor≡ (λ x i → f .legL (~ i) .F-ob (x .fst .snd))
                          (λ g i → f .legL (~ i) .F-hom (g .fst .snd))))
  (Functor≡ (λ _ → refl) (λ _ → refl))
  (Functor≡ (λ x i → f .legR i .F-ob (x .fst .snd))
            (λ g i → f .legR i .F-hom (g .fst .snd)))
  where
  module P = PathPullback (S .right) (T .left)
  module Q = PathPullback (S .right) (U .left)

module Triangle {B : Category ℓB ℓB'} (S : Span A B ℓS ℓS')
              (T : Span B C ℓT ℓT') where
  private
    module P = PathPullback (S .right) (T .left)

  direct = whiskerR (isoMap (composeSpan-idR S)) T
  via = isoMap (composeSpan-assoc S (idSpan B) T) ⋆S
        whiskerL S (isoMap (composeSpan-idL T))

  -- Both routes join the matches on either side of the identity span.
  triangle : direct ≡ via
  triangle i .map = Functor≡ {F = direct .map} {G = via .map} (λ _ → refl)
    (λ f → Σ≡Prop (P.unique _ _) refl) i
  triangle i .legL = FunctorSquare (direct .legL) (via .legL)
    (λ j → composeSpan S T .left ∘F triangle j .map) refl
    (λ j k x → compPathRefl {x = direct .legL i0 .F-ob x} j k) i
  triangle i .legR = FunctorSquare (direct .legR) (via .legR)
    (λ j → composeSpan S T .right ∘F triangle j .map) refl
    (λ j k x → compPathRefl {x = direct .legR i0 .F-ob x} j k) i

module Pentagon (S : Span A B ℓS ℓS') (T : Span B C ℓT ℓT')
                (U : Span C D ℓU ℓU') (V : Span D E ℓV ℓV') where
  private
    UV = composeSpan U V
    TUV = composeSpan T UV
    target = composeSpan S TUV
    module P = PathPullback (S .right) (TUV .left)
    module Q = PathPullback (T .right) (UV .left)
    module R = PathPullback (U .right) (V .left)

  short = isoMap (composeSpan-assoc (composeSpan S T) U V) ⋆S
          isoMap (composeSpan-assoc S T UV)
  long = whiskerR (isoMap (composeSpan-assoc S T U)) V ⋆S
         isoMap (composeSpan-assoc S (composeSpan T U) V) ⋆S
         whiskerL S (isoMap (composeSpan-assoc T U V))

  -- Only the outer matches acquire reflexive paths through whiskering.
  pentagon : short ≡ long
  pentagon i .map = Functor≡ {F = short .map} {G = long .map}
    (λ { ((((((s , t) , p) , u) , q) , v) , r) j →
      (s , (t , (u , v) , lUnit r j) , q) , rUnit p j })
    (λ _ → ΣPathPProp (P.unique _ _) (ΣPathP (refl ,
      ΣPathPProp (Q.unique _ _) (ΣPathP (refl ,
        ΣPathPProp (R.unique _ _) refl))))) i
  pentagon i .legL = FunctorSquare (short .legL) (long .legL)
    (λ j → target .left ∘F pentagon j .map) refl
    (λ j k x → rUnit (cong (λ F → F ⟅ x ⟆) (short .legL)) j k) i
  pentagon i .legR = FunctorSquare (short .legR) (long .legR)
    (λ j → target .right ∘F pentagon j .map) refl
    (λ j k x → rUnit (cong (λ F → F ⟅ x ⟆) (short .legR)) j k) i

open Triangle public using (triangle)
open Pentagon public using (pentagon)
