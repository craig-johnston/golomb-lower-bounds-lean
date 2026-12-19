import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6233 : Forces 13 101 7 [1,0,0,0,0,5,0,0,2,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step6234 : Forces 13 101 7 [1,6,0,0,0,5,0,0,2,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step28903 : Forces 13 101 9 [1,0,6,0,0,5,0,0,2,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step114377 : Forces 13 101 11 [1,8,6,0,0,5,0,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step114378 : Forces 13 101 11 [1,8,6,10,0,5,0,0,2,0,4,3] [] Required := by
  refine priced 10002 [(278,p 0x1931492e992730f1ca40c51862883142),(1111,p 0x64c524aa649cc3c62902946)] ?_
  decide +kernel

theorem step114379 : Forces 13 101 11 [1,8,6,0,10,5,0,0,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step114380 : Forces 13 101 11 [1,8,6,0,0,5,10,0,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step182587 : Forces 13 101 12 [1,8,6,0,0,5,0,10,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step182588 : Forces 13 101 12 [1,8,6,11,0,5,0,10,2,0,4,3] [] Required := by
  refine priced 9999 [(235,p 0xc98a48c520a9273131ca40c51862883142),(118,p 0xc98a48c520992730f18a40c51852882942),(941,p 0x32629229482649cc3c62902946)] ?_
  decide +kernel

theorem step358915 : Forces 13 101 14 [1,8,6,0,11,5,0,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step358916 : Forces 13 101 14 [1,8,6,13,11,5,0,10,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step449408 : Forces 13 101 18 [1,8,6,0,11,5,13,10,2,0,4,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449409 : Forces 13 101 18 [1,8,6,17,11,5,13,10,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step449410 : Forces 13 101 18 [1,8,6,0,11,5,13,10,2,17,4,3] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step445207 : Forces 13 101 17 [1,8,6,0,11,5,13,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step449408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434199 : Forces 13 101 16 [1,8,6,0,11,5,13,10,2,0,4,3] [] Required := by
  refine advance 4 6 ?_ step445207
  decide +kernel

theorem step408946 : Forces 13 101 15 [1,8,6,0,11,5,13,10,2,0,4,3] [] Required := by
  refine advance 0 3 ?_ step434199
  decide +kernel

theorem step358917 : Forces 13 101 14 [1,8,6,0,11,5,13,10,2,0,4,3] [] Required := by
  refine advance 1 3 ?_ step408946
  decide +kernel

theorem step358918 : Forces 13 101 14 [1,8,6,0,11,5,0,10,2,13,4,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step270362 : Forces 13 101 13 [1,8,6,0,11,5,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358916⟩, True.intro⟩, True.intro⟩, step358917⟩, True.intro⟩, True.intro⟩, step358918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182589 : Forces 13 101 12 [1,8,6,0,11,5,0,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step270362
  decide +kernel

theorem step182590 : Forces 13 101 12 [1,8,6,0,0,5,11,10,2,0,4,3] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e68841842082102),(1428,p 0x1a2108)] ?_
  decide +kernel

theorem step182591 : Forces 13 101 12 [1,8,6,0,0,5,0,10,2,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step114381 : Forces 13 101 11 [1,8,6,0,0,5,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step182587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182588⟩, step182589⟩, True.intro⟩, step182590⟩, True.intro⟩, True.intro⟩, step182591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114382 : Forces 13 101 11 [1,8,6,0,0,5,0,0,2,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step61565 : Forces 13 101 10 [1,8,6,0,0,5,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114378⟩, step114379⟩, True.intro⟩, step114380⟩, step114381⟩, True.intro⟩, step114382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28904 : Forces 13 101 9 [1,8,6,0,0,5,0,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step61565
  decide +kernel

theorem step28905 : Forces 13 101 9 [1,0,6,8,0,5,0,0,2,0,4,3] [] Required := by
  refine priced 10002 [(238,p 0x32629265324e61e394818a31a3082),(238,p 0x32629265324e61e314818a3122082),(714,p 0x3262924d324e61e314814a3122082),(239,p 0x3262924d324e61a314814a3122082)] ?_
  decide +kernel

theorem step61566 : Forces 13 101 10 [1,0,6,0,8,5,0,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step182592 : Forces 13 101 12 [1,9,6,0,8,5,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step182593 : Forces 13 101 12 [1,9,6,11,8,5,0,0,2,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step182594 : Forces 13 101 12 [1,9,6,0,8,5,11,0,2,0,4,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step182595 : Forces 13 101 12 [1,9,6,0,8,5,0,11,2,0,4,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step182596 : Forces 13 101 12 [1,9,6,0,8,5,0,0,2,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step114383 : Forces 13 101 11 [1,9,6,0,8,5,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182593⟩, True.intro⟩, True.intro⟩, step182594⟩, step182595⟩, True.intro⟩, step182596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61567 : Forces 13 101 10 [1,9,6,0,8,5,0,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step114383
  decide +kernel

theorem step61568 : Forces 13 101 10 [1,0,6,9,8,5,0,0,2,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step114384 : Forces 13 101 11 [1,0,6,0,8,5,9,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step270363 : Forces 13 101 13 [1,10,6,0,8,5,9,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270364 : Forces 13 101 13 [1,10,6,12,8,5,9,0,2,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step270365 : Forces 13 101 13 [1,10,6,0,8,5,9,12,2,0,4,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step270366 : Forces 13 101 13 [1,10,6,0,8,5,9,0,2,12,4,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step182597 : Forces 13 101 12 [1,10,6,0,8,5,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270365⟩, True.intro⟩, step270366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114385 : Forces 13 101 11 [1,10,6,0,8,5,9,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step182597
  decide +kernel

theorem step114386 : Forces 13 101 11 [1,0,6,10,8,5,9,0,2,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step114387 : Forces 13 101 11 [1,0,6,0,8,5,9,10,2,0,4,3] [] Required := by
  refine priced 10002 [(441,p 0x19314918a40f18831a2082),(147,p 0x19314918a40d1083122082),(687,p 0xc98a48d1083122082),(49,p 0x32629218840e1882),(147,p 0x1529490e1882)] ?_
  decide +kernel

theorem step114388 : Forces 13 101 11 [1,0,6,0,8,5,9,0,2,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step61569 : Forces 13 101 10 [1,0,6,0,8,5,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step114385⟩, True.intro⟩, step114386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114387⟩, True.intro⟩, step114388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61570 : Forces 13 101 10 [1,0,6,0,8,5,0,9,2,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step61571 : Forces 13 101 10 [1,0,6,0,8,5,0,0,2,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step28906 : Forces 13 101 9 [1,0,6,0,8,5,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61567⟩, True.intro⟩, step61568⟩, True.intro⟩, True.intro⟩, step61569⟩, step61570⟩, True.intro⟩, step61571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61572 : Forces 13 101 10 [1,0,6,0,0,5,8,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step182598 : Forces 13 101 12 [1,9,6,0,0,5,8,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step182599 : Forces 13 101 12 [1,9,6,11,0,5,8,0,2,0,4,3] [] Required := by
  refine priced 10002 [(1111,p 0x3262924c941c4a0c3c72902946),(556,p 0x193149264a0e25061e2948)] ?_
  decide +kernel

theorem step182600 : Forces 13 101 12 [1,9,6,0,11,5,8,0,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step182601 : Forces 13 101 12 [1,9,6,0,0,5,8,11,2,0,4,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step182602 : Forces 13 101 12 [1,9,6,0,0,5,8,0,2,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step114389 : Forces 13 101 11 [1,9,6,0,0,5,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182599⟩, step182600⟩, True.intro⟩, True.intro⟩, step182601⟩, True.intro⟩, step182602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61573 : Forces 13 101 10 [1,9,6,0,0,5,8,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step114389
  decide +kernel

theorem step61574 : Forces 13 101 10 [1,0,6,9,0,5,8,0,2,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step114390 : Forces 13 101 11 [1,0,6,0,9,5,8,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step270367 : Forces 13 101 13 [1,10,6,0,9,5,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270368 : Forces 13 101 13 [1,10,6,12,9,5,8,0,2,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step270369 : Forces 13 101 13 [1,10,6,0,9,5,8,12,2,0,4,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step270370 : Forces 13 101 13 [1,10,6,0,9,5,8,0,2,12,4,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step182603 : Forces 13 101 12 [1,10,6,0,9,5,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270369⟩, True.intro⟩, step270370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114391 : Forces 13 101 11 [1,10,6,0,9,5,8,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step182603
  decide +kernel

theorem step114392 : Forces 13 101 11 [1,0,6,10,9,5,8,0,2,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step114393 : Forces 13 101 11 [1,0,6,0,9,5,8,10,2,0,4,3] [] Required := by
  refine priced 10002 [(441,p 0x19314918a40f18831a2082),(147,p 0x19314918a40d1083122082),(687,p 0xc98a48d1083122082),(49,p 0x32629218840e1882),(147,p 0x1529490e1882)] ?_
  decide +kernel

theorem step114394 : Forces 13 101 11 [1,0,6,0,9,5,8,0,2,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step61575 : Forces 13 101 10 [1,0,6,0,9,5,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step114391⟩, True.intro⟩, step114392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114393⟩, True.intro⟩, step114394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61576 : Forces 13 101 10 [1,0,6,0,0,5,8,9,2,0,4,3] [] Required := by
  refine priced 40 [(2,p 0x19314918a40c51c5a8c4cf1883162882),(2,p 0x3262923cd1083122082),(3,p 0x34910830e1882)] ?_
  decide +kernel

theorem step61577 : Forces 13 101 10 [1,0,6,0,0,5,8,0,2,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step28907 : Forces 13 101 9 [1,0,6,0,0,5,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61573⟩, True.intro⟩, step61574⟩, step61575⟩, True.intro⟩, True.intro⟩, step61576⟩, True.intro⟩, step61577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28908 : Forces 13 101 9 [1,0,6,0,0,5,0,8,2,0,4,3] [] Required := by
  refine priced 10002 [(597,p 0x32629231482a49cc4cf1883162882),(448,p 0x32629231482649cc3cd1483122082),(74,p 0x98e730d10840e1882),(1120,p 0xa1082)] ?_
  decide +kernel

theorem step28909 : Forces 13 101 9 [1,0,6,0,0,5,0,0,2,8,4,3] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step13277 : Forces 13 101 8 [1,0,6,0,0,5,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step28903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28904⟩, True.intro⟩, step28905⟩, step28906⟩, True.intro⟩, step28907⟩, step28908⟩, True.intro⟩, step28909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6235 : Forces 13 101 7 [1,0,6,0,0,5,0,0,2,0,4,3] [] Required := by
  refine advance 10 12 ?_ step13277
  decide +kernel

theorem step6236 : Forces 13 101 7 [1,0,0,6,0,5,0,0,2,0,4,3] [] Required := by
  refine priced 10004 [(55,p 0x64c524caa49cc4c72906962882),(361,p 0x64c524ca649cc3c72906962882),(221,p 0x64c524ba649cc3c72905922082),(388,p 0x64c524aa649cc3c72905922082),(222,p 0x64c524aa649cc3c62905922082),(27,p 0x64c52499e39cc3c629038a1082),(817,p 0xa1082)] ?_
  decide +kernel

theorem step28910 : Forces 13 101 9 [1,0,0,0,6,5,0,0,2,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step114395 : Forces 13 101 11 [1,8,0,0,6,5,0,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step270371 : Forces 13 101 13 [1,8,10,0,6,5,0,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step270372 : Forces 13 101 13 [1,8,10,12,6,5,0,0,2,0,4,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step358919 : Forces 13 101 14 [1,8,10,0,6,5,12,0,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step358920 : Forces 13 101 14 [1,8,10,13,6,5,12,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step358921 : Forces 13 101 14 [1,8,10,0,6,5,12,13,2,0,4,3] [] Required := by
  refine priced 10004 [(870,p 0x19314918a40a51c78c41852082902),(217,p 0x64c5242908)] ?_
  decide +kernel

theorem step358922 : Forces 13 101 14 [1,8,10,0,6,5,12,0,2,13,4,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step270373 : Forces 13 101 13 [1,8,10,0,6,5,12,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step358919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358921⟩, True.intro⟩, step358922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270374 : Forces 13 101 13 [1,8,10,0,6,5,0,12,2,0,4,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939468c41852082902),(370,p 0xc98a48c520992730939468a41842082102)] ?_
  decide +kernel

theorem step270375 : Forces 13 101 13 [1,8,10,0,6,5,0,0,2,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step182604 : Forces 13 101 12 [1,8,10,0,6,5,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270372⟩, True.intro⟩, True.intro⟩, step270373⟩, step270374⟩, True.intro⟩, step270375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114396 : Forces 13 101 11 [1,8,10,0,6,5,0,0,2,0,4,3] [] Required := by
  refine advance 4 6 ?_ step182604
  decide +kernel

theorem step114397 : Forces 13 101 11 [1,8,0,10,6,5,0,0,2,0,4,3] [] Required := by
  refine priced 10000 [(256,p 0x19314932a92730939439c83c618830c2),(513,p 0x19314932a92730939439c834518828c2),(385,p 0xc98a4933c739839ca24318818c2),(128,p 0x39ce)] ?_
  decide +kernel

theorem step270376 : Forces 13 101 13 [1,8,0,0,6,5,10,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step270377 : Forces 13 101 13 [1,8,12,0,6,5,10,0,2,0,4,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step270378 : Forces 13 101 13 [1,8,0,12,6,5,10,0,2,0,4,3] [] Required := by
  refine priced 10000 [(263,p 0x64c524c9483894184a0a34518828c2),(526,p 0x64c524b9283894184a0a34518828c2),(527,p 0x19314926420e24318818c2)] ?_
  decide +kernel

theorem step270379 : Forces 13 101 13 [1,8,0,0,6,5,10,12,2,0,4,3] [] Required := by
  refine priced 9999 [(278,p 0xc98a48c520628e314618a2933c618830c2),(555,p 0x19314918a40f2c518828c2)] ?_
  decide +kernel

theorem step270380 : Forces 13 101 13 [1,8,0,0,6,5,10,0,2,12,4,3] [] Required := by
  refine collision 4 7 8 12 21 ?_
  decide +kernel

theorem step182605 : Forces 13 101 12 [1,8,0,0,6,5,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270377⟩, step270378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270379⟩, True.intro⟩, step270380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114398 : Forces 13 101 11 [1,8,0,0,6,5,10,0,2,0,4,3] [] Required := by
  refine advance 4 6 ?_ step182605
  decide +kernel

theorem step114399 : Forces 13 101 11 [1,8,0,0,6,5,0,10,2,0,4,3] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728f34518828c2),(527,p 0x19314918a41324e610728d34418820c2),(526,p 0x18c6)] ?_
  decide +kernel

theorem step114400 : Forces 13 101 11 [1,8,0,0,6,5,0,0,2,10,4,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step61578 : Forces 13 101 10 [1,8,0,0,6,5,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114396⟩, step114397⟩, True.intro⟩, True.intro⟩, step114398⟩, step114399⟩, True.intro⟩, step114400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28911 : Forces 13 101 9 [1,8,0,0,6,5,0,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step61578
  decide +kernel

theorem step61579 : Forces 13 101 10 [1,0,8,0,6,5,0,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step270381 : Forces 13 101 13 [1,9,8,0,6,5,0,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step270382 : Forces 13 101 13 [1,9,8,12,6,5,0,0,2,0,4,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step270383 : Forces 13 101 13 [1,9,8,0,6,5,12,0,2,0,4,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step270384 : Forces 13 101 13 [1,9,8,0,6,5,0,12,2,0,4,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939468c41852082902),(370,p 0xc98a48c520992730939468a41842082102)] ?_
  decide +kernel

theorem step270385 : Forces 13 101 13 [1,9,8,0,6,5,0,0,2,12,4,3] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step182606 : Forces 13 101 12 [1,9,8,0,6,5,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270382⟩, True.intro⟩, True.intro⟩, step270383⟩, step270384⟩, True.intro⟩, step270385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114401 : Forces 13 101 11 [1,9,8,0,6,5,0,0,2,0,4,3] [] Required := by
  refine advance 4 6 ?_ step182606
  decide +kernel

theorem step61580 : Forces 13 101 10 [1,9,8,0,6,5,0,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step114401
  decide +kernel

theorem step61581 : Forces 13 101 10 [1,0,8,9,6,5,0,0,2,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step61582 : Forces 13 101 10 [1,0,8,0,6,5,9,0,2,0,4,3] [] Required := by
  refine priced 80 [(4,p 0x19314932520e250612828f1c831a3082),(1,p 0x19314932520e250612828f1883122082),(5,p 0x64c524992838b10830e1882),(7,p 0xa1082)] ?_
  decide +kernel

theorem step61583 : Forces 13 101 10 [1,0,8,0,6,5,0,9,2,0,4,3] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step61584 : Forces 13 101 10 [1,0,8,0,6,5,0,0,2,9,4,3] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step28912 : Forces 13 101 9 [1,0,8,0,6,5,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61580⟩, True.intro⟩, step61581⟩, True.intro⟩, True.intro⟩, step61582⟩, step61583⟩, True.intro⟩, step61584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28913 : Forces 13 101 9 [1,0,0,8,6,5,0,0,2,0,4,3] [] Required := by
  refine priced 10002 [(247,p 0x32629265924e612728739069a3082),(123,p 0x32629265324e612728739069a3082),(247,p 0x32629265324e61272873906962882),(618,p 0x1931492698e730739458e1882)] ?_
  decide +kernel

theorem step28914 : Forces 13 101 9 [1,0,0,0,6,5,8,0,2,0,4,3] [] Required := by
  refine priced 10000 [(208,p 0x32629264a41c4a0c25051e79a3082),(417,p 0x32629264a41c4a0c25051e6962882),(625,p 0xc98a49325071a48e1882),(625,p 0x38a1082)] ?_
  decide +kernel

theorem step28915 : Forces 13 101 9 [1,0,0,0,6,5,0,8,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc24e51a6922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step28916 : Forces 13 101 9 [1,0,0,0,6,5,0,0,2,8,4,3] [] Required := by
  refine priced 10003 [(61,p 0xcb261cc30e51e79e3882),(106,p 0xca649cc24e51e79a3082),(580,p 0xca649cc20e51e5962882),(228,p 0x9a239cc1ce51a38e1882),(301,p 0x4d11ce61638e1882),(228,p 0x44f1ce61638e1882),(73,p 0x38e1882)] ?_
  decide +kernel

theorem step13278 : Forces 13 101 8 [1,0,0,0,6,5,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step28910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28911⟩, step28912⟩, step28913⟩, True.intro⟩, True.intro⟩, step28914⟩, step28915⟩, True.intro⟩, step28916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6237 : Forces 13 101 7 [1,0,0,0,6,5,0,0,2,0,4,3] [] Required := by
  refine advance 10 12 ?_ step13278
  decide +kernel

theorem step6238 : Forces 13 101 7 [1,0,0,0,0,5,6,0,2,0,4,3] [] Required := by
  refine priced 10002 [(556,p 0x64c524992838941879e5922082),(555,p 0x64c524992838941879a4922082),(556,p 0x64c524992838941879a48e1882),(555,p 0x529438a1082)] ?_
  decide +kernel

theorem step6239 : Forces 13 101 7 [1,0,0,0,0,5,0,6,2,0,4,3] [] Required := by
  refine priced 10003 [(526,p 0x64c524629054939899a6962882),(527,p 0x64c52462904c939899a5922082),(1052,p 0x1238a1082)] ?_
  decide +kernel

theorem step6240 : Forces 13 101 7 [1,0,0,0,0,5,0,0,2,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x194c939889e5962882),(1,p 0x134c839879a4922082),(1,p 0x1344739869638e1882)] ?_
  decide +kernel

theorem step2398 : Forces 13 101 6 [1,0,0,0,0,5,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step6233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6234⟩, step6235⟩, step6236⟩, step6237⟩, True.intro⟩, step6238⟩, step6239⟩, True.intro⟩, step6240⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
