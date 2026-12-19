import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13347 : Forces 14 118 10 [1,7,0,0,0,4,0,0,6,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step25339 : Forces 14 118 11 [1,7,9,0,0,4,0,0,6,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step47001 : Forces 14 118 12 [1,7,9,10,0,4,0,0,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step47002 : Forces 14 118 12 [1,7,9,10,11,4,0,0,6,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step85505 : Forces 14 118 13 [1,7,9,10,0,4,11,0,6,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step85506 : Forces 14 118 13 [1,7,9,10,12,4,11,0,6,0,0,2,3] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step85507 : Forces 14 118 13 [1,7,9,10,0,4,11,12,6,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step85508 : Forces 14 118 13 [1,7,9,10,0,4,11,0,6,12,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab49529071483111ca40c51852882942),(1,p 0x6cd5a862d254941c4a0c3c62902946)] ?_
  decide +kernel

theorem step85509 : Forces 14 118 13 [1,7,9,10,0,4,11,0,6,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47003 : Forces 14 118 12 [1,7,9,10,0,4,11,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step85505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85506⟩, True.intro⟩, True.intro⟩, step85507⟩, True.intro⟩, step85508⟩, step85509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47004 : Forces 14 118 12 [1,7,9,10,0,4,0,11,6,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step47005 : Forces 14 118 12 [1,7,9,10,0,4,0,0,6,11,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step47006 : Forces 14 118 12 [1,7,9,10,0,4,0,0,6,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25340 : Forces 14 118 11 [1,7,9,10,0,4,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step47001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47002⟩, True.intro⟩, step47003⟩, step47004⟩, True.intro⟩, step47005⟩, step47006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25341 : Forces 14 118 11 [1,7,9,0,10,4,0,0,6,0,0,2,3] [] Required := by
  refine priced 10002 [(176,p 0x6db354936a94730939478e41862083102),(176,p 0x6db35492ea94730939478e41862083102),(177,p 0x6db35492ea94730939478c41862083102),(132,p 0x6db35492a992730839478c41862083102),(1057,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step47007 : Forces 14 118 12 [1,7,9,0,0,4,10,0,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step85510 : Forces 14 118 13 [1,7,9,11,0,4,10,0,6,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step85511 : Forces 14 118 13 [1,7,9,11,12,4,10,0,6,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step85512 : Forces 14 118 13 [1,7,9,11,0,4,10,12,6,0,0,2,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step85513 : Forces 14 118 13 [1,7,9,11,0,4,10,0,6,12,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab49529071483111ca40c51852882942),(1,p 0x6cd5a862d254941c4a0c3c62902946)] ?_
  decide +kernel

theorem step85514 : Forces 14 118 13 [1,7,9,11,0,4,10,0,6,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47008 : Forces 14 118 12 [1,7,9,11,0,4,10,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step85510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85511⟩, True.intro⟩, True.intro⟩, step85512⟩, True.intro⟩, step85513⟩, step85514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47009 : Forces 14 118 12 [1,7,9,0,11,4,10,0,6,0,0,2,3] [] Required := by
  refine priced 4999 [(266,p 0x36d9aa499290714830941478e41862083102),(53,p 0x36d9aa495250712830941478e41862083102),(266,p 0xdaa52924c841c2108),(266,p 0x36a94a4884202108)] ?_
  decide +kernel

theorem step47010 : Forces 14 118 12 [1,7,9,0,0,4,10,11,6,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step47011 : Forces 14 118 12 [1,7,9,0,0,4,10,0,6,11,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step47012 : Forces 14 118 12 [1,7,9,0,0,4,10,0,6,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25342 : Forces 14 118 11 [1,7,9,0,0,4,10,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step47007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47008⟩, step47009⟩, True.intro⟩, True.intro⟩, step47010⟩, True.intro⟩, step47011⟩, step47012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25343 : Forces 14 118 11 [1,7,9,0,0,4,0,10,6,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step25344 : Forces 14 118 11 [1,7,9,0,0,4,0,0,6,10,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step25345 : Forces 14 118 11 [1,7,9,0,0,4,0,0,6,0,10,2,3] [] Required := by
  refine priced 33 [(3,p 0x366a9255324e61e68c41842082102),(2,p 0x14a5134473986922106),(2,p 0x52944cf1ce61a2108),(2,p 0x14a5111ce71a2108)] ?_
  decide +kernel

theorem step13348 : Forces 14 118 10 [1,7,9,0,0,4,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step25339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25340⟩, step25341⟩, True.intro⟩, step25342⟩, step25343⟩, True.intro⟩, step25344⟩, step25345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25346 : Forces 14 118 11 [1,7,0,9,0,4,0,0,6,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step47013 : Forces 14 118 12 [1,7,10,9,0,4,0,0,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step47014 : Forces 14 118 12 [1,7,10,9,11,4,0,0,6,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step85515 : Forces 14 118 13 [1,7,10,9,0,4,11,0,6,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step85516 : Forces 14 118 13 [1,7,10,9,12,4,11,0,6,0,0,2,3] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step85517 : Forces 14 118 13 [1,7,10,9,0,4,11,12,6,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step85518 : Forces 14 118 13 [1,7,10,9,0,4,11,0,6,12,0,2,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step85519 : Forces 14 118 13 [1,7,10,9,0,4,11,0,6,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47015 : Forces 14 118 12 [1,7,10,9,0,4,11,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step85515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85516⟩, True.intro⟩, True.intro⟩, step85517⟩, True.intro⟩, step85518⟩, step85519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47016 : Forces 14 118 12 [1,7,10,9,0,4,0,11,6,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step47017 : Forces 14 118 12 [1,7,10,9,0,4,0,0,6,11,0,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step47018 : Forces 14 118 12 [1,7,10,9,0,4,0,0,6,0,11,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x3652924d120e61a3148),(1666,p 0x14a5133c7398314a)] ?_
  decide +kernel

theorem step25347 : Forces 14 118 11 [1,7,10,9,0,4,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step47013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47014⟩, True.intro⟩, step47015⟩, step47016⟩, True.intro⟩, step47017⟩, step47018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25348 : Forces 14 118 11 [1,7,0,9,10,4,0,0,6,0,0,2,3] [] Required := by
  refine priced 10000 [(233,p 0x6db35492ea92730939441c834618830c2),(465,p 0x6db35492ea92730839439c834518828c2),(232,p 0x6db35492a992730839439c834518828c2),(233,p 0xd94a5133c739818c6)] ?_
  decide +kernel

theorem step47019 : Forces 14 118 12 [1,7,0,9,0,4,10,0,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step85520 : Forces 14 118 13 [1,7,11,9,0,4,10,0,6,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step85521 : Forces 14 118 13 [1,7,11,9,12,4,10,0,6,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step85522 : Forces 14 118 13 [1,7,11,9,0,4,10,12,6,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step85523 : Forces 14 118 13 [1,7,11,9,0,4,10,0,6,12,0,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step85524 : Forces 14 118 13 [1,7,11,9,0,4,10,0,6,0,12,2,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step47020 : Forces 14 118 12 [1,7,11,9,0,4,10,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step85520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85521⟩, True.intro⟩, True.intro⟩, step85522⟩, True.intro⟩, step85523⟩, step85524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47021 : Forces 14 118 12 [1,7,0,9,11,4,10,0,6,0,0,2,3] [] Required := by
  refine priced 10002 [(455,p 0x36d9aa497290714830941442083c618830c2),(454,p 0x1b6cd524a928389418420a34418820c2),(455,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step47022 : Forces 14 118 12 [1,7,0,9,0,4,10,11,6,0,0,2,3] [] Required := by
  refine priced 10001 [(132,p 0x36d9aa48d520528e29462649483c618830c2),(394,p 0xdb6629229482239482c418820c2),(658,p 0xdb6529229481e314824418820c2),(263,p 0x6d929491e314824418820c2)] ?_
  decide +kernel

theorem step47023 : Forces 14 118 12 [1,7,0,9,0,4,10,0,6,11,0,2,3] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692a520e290622394834518828c2),(233,p 0x366ad435692a520e25061e39482c418820c2),(232,p 0x366ad431692a520e25061e39482c418820c2),(233,p 0x366ad431692a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step47024 : Forces 14 118 12 [1,7,0,9,0,4,10,0,6,0,11,2,3] [] Required := by
  refine priced 10002 [(1071,p 0x1b31492a4a0e25061e39482c418820c2),(358,p 0x192949264a0e25061e314824418820c2),(357,p 0x10840629418c6)] ?_
  decide +kernel

theorem step25349 : Forces 14 118 11 [1,7,0,9,0,4,10,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step47019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47020⟩, True.intro⟩, step47021⟩, True.intro⟩, True.intro⟩, step47022⟩, True.intro⟩, step47023⟩, step47024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47025 : Forces 14 118 12 [1,7,0,9,0,4,0,10,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step85525 : Forces 14 118 13 [1,7,11,9,0,4,0,10,6,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step85526 : Forces 14 118 13 [1,7,11,9,12,4,0,10,6,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step85527 : Forces 14 118 13 [1,7,11,9,0,4,12,10,6,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step85528 : Forces 14 118 13 [1,7,11,9,0,4,0,10,6,12,0,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step85529 : Forces 14 118 13 [1,7,11,9,0,4,0,10,6,0,12,2,3] [] Required := by
  refine priced 11 [(1,p 0x366a9229482649cc3c62903146),(2,p 0x52943c7398314a)] ?_
  decide +kernel

theorem step47026 : Forces 14 118 12 [1,7,11,9,0,4,0,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step85525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85526⟩, True.intro⟩, step85527⟩, True.intro⟩, True.intro⟩, step85528⟩, step85529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47027 : Forces 14 118 12 [1,7,0,9,11,4,0,10,6,0,0,2,3] [] Required := by
  refine priced 51 [(2,p 0x36d9aa48d520a94730939449c834618830c2),(2,p 0x36d9aa48c520992730939439c834618830c2),(1,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step47028 : Forces 14 118 12 [1,7,0,9,0,4,11,10,6,0,0,2,3] [] Required := by
  refine priced 10001 [(132,p 0x36d9aa48d520528e29462649483c618830c2),(394,p 0xdb6629229482239482c418820c2),(658,p 0xdb6529229481e314824418820c2),(263,p 0x6d929491e314824418820c2)] ?_
  decide +kernel

theorem step47029 : Forces 14 118 12 [1,7,0,9,0,4,0,10,6,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x366ad435691ab41528e626414834618830c2),(1,p 0x1b356a18b49324e61e314824418820c2)] ?_
  decide +kernel

theorem step47030 : Forces 14 118 12 [1,7,0,9,0,4,0,10,6,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step25350 : Forces 14 118 11 [1,7,0,9,0,4,0,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step47025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47026⟩, True.intro⟩, step47027⟩, True.intro⟩, step47028⟩, True.intro⟩, True.intro⟩, step47029⟩, step47030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25351 : Forces 14 118 11 [1,7,0,9,0,4,0,0,6,10,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x6cd5a86ad265528e622394834618830c2),(278,p 0x6cd5a86ad255528e622394834518828c2),(555,p 0x6cd5a862d255324e61e31482c418820c2)] ?_
  decide +kernel

theorem step47031 : Forces 14 118 12 [1,7,0,9,0,4,0,0,6,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step47032 : Forces 14 118 12 [1,7,11,9,0,4,0,0,6,0,10,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x3652924d120e61a3148),(1666,p 0x14a5133c7398314a)] ?_
  decide +kernel

theorem step47033 : Forces 14 118 12 [1,7,0,9,11,4,0,0,6,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step47034 : Forces 14 118 12 [1,7,0,9,0,4,11,0,6,0,10,2,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step132300 : Forces 14 118 14 [1,7,0,9,0,4,0,11,6,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step160409 : Forces 14 118 15 [1,7,13,9,0,4,0,11,6,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step160410 : Forces 14 118 15 [1,7,13,9,14,4,0,11,6,0,10,2,3] [] Required := by
  refine priced 10004 [(667,p 0xd9aa48d520992730839439c8),(2000,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step160411 : Forces 14 118 15 [1,7,13,9,0,4,14,11,6,0,10,2,3] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step160412 : Forces 14 118 15 [1,7,13,9,0,4,0,11,6,14,10,2,3] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step132301 : Forces 14 118 14 [1,7,13,9,0,4,0,11,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step160409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160410⟩, True.intro⟩, step160411⟩, True.intro⟩, True.intro⟩, step160412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132302 : Forces 14 118 14 [1,7,0,9,13,4,0,11,6,0,10,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step132303 : Forces 14 118 14 [1,7,0,9,0,4,13,11,6,0,10,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step132304 : Forces 14 118 14 [1,7,0,9,0,4,0,11,6,13,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step85530 : Forces 14 118 13 [1,7,0,9,0,4,0,11,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step132300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132301⟩, True.intro⟩, step132302⟩, True.intro⟩, step132303⟩, True.intro⟩, True.intro⟩, step132304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47035 : Forces 14 118 12 [1,7,0,9,0,4,0,11,6,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step85530
  decide +kernel

theorem step47036 : Forces 14 118 12 [1,7,0,9,0,4,0,0,6,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step25352 : Forces 14 118 11 [1,7,0,9,0,4,0,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step47031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47032⟩, True.intro⟩, step47033⟩, True.intro⟩, step47034⟩, step47035⟩, True.intro⟩, step47036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13349 : Forces 14 118 10 [1,7,0,9,0,4,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step25346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25347⟩, True.intro⟩, step25348⟩, True.intro⟩, step25349⟩, step25350⟩, True.intro⟩, step25351⟩, step25352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13350 : Forces 14 118 10 [1,7,0,0,9,4,0,0,6,0,0,2,3] [] Required := by
  refine priced 10003 [(602,p 0xdb66a9265528e612728f34618830c2),(75,p 0xdb66a9255324e612728f34518828c2),(75,p 0xdb66a9255324e610728f34418820c2),(150,p 0x6d529492678e73091c318818c2),(75,p 0x1b294a2678e73091c318818c2),(151,p 0x1b294a2278e73091c318818c2),(301,p 0x36529444f1ce61218c6)] ?_
  decide +kernel

theorem step25353 : Forces 14 118 11 [1,7,0,0,0,4,9,0,6,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step47037 : Forces 14 118 12 [1,7,10,0,0,4,9,0,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step85531 : Forces 14 118 13 [1,7,10,11,0,4,9,0,6,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step85532 : Forces 14 118 13 [1,7,10,11,12,4,9,0,6,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step85533 : Forces 14 118 13 [1,7,10,11,0,4,9,12,6,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step85534 : Forces 14 118 13 [1,7,10,11,0,4,9,0,6,12,0,2,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step85535 : Forces 14 118 13 [1,7,10,11,0,4,9,0,6,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47038 : Forces 14 118 12 [1,7,10,11,0,4,9,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step85531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85532⟩, True.intro⟩, True.intro⟩, step85533⟩, True.intro⟩, step85534⟩, step85535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47039 : Forces 14 118 12 [1,7,10,0,11,4,9,0,6,0,0,2,3] [] Required := by
  refine priced 4999 [(266,p 0x36d9aa499290714830941478e41862083102),(53,p 0x36d9aa495250712830941478e41862083102),(266,p 0xdaa52924c841c2108),(266,p 0x36a94a4884202108)] ?_
  decide +kernel

theorem step47040 : Forces 14 118 12 [1,7,10,0,0,4,9,11,6,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step47041 : Forces 14 118 12 [1,7,10,0,0,4,9,0,6,11,0,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step47042 : Forces 14 118 12 [1,7,10,0,0,4,9,0,6,0,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25354 : Forces 14 118 11 [1,7,10,0,0,4,9,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step47037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47038⟩, step47039⟩, True.intro⟩, True.intro⟩, step47040⟩, True.intro⟩, step47041⟩, step47042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47043 : Forces 14 118 12 [1,7,0,10,0,4,9,0,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step85536 : Forces 14 118 13 [1,7,11,10,0,4,9,0,6,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step85537 : Forces 14 118 13 [1,7,11,10,12,4,9,0,6,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step85538 : Forces 14 118 13 [1,7,11,10,0,4,9,12,6,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step85539 : Forces 14 118 13 [1,7,11,10,0,4,9,0,6,12,0,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step85540 : Forces 14 118 13 [1,7,11,10,0,4,9,0,6,0,12,2,3] [] Required := by
  refine priced 10 [(1,p 0x366a9254941c4a0c3c72903146),(1,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step47044 : Forces 14 118 12 [1,7,11,10,0,4,9,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step85536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85537⟩, True.intro⟩, True.intro⟩, step85538⟩, True.intro⟩, step85539⟩, step85540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47045 : Forces 14 118 12 [1,7,0,10,11,4,9,0,6,0,0,2,3] [] Required := by
  refine priced 10002 [(455,p 0x36d9aa497290714830941442083c618830c2),(454,p 0x1b6cd524a928389418420a34418820c2),(455,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step47046 : Forces 14 118 12 [1,7,0,10,0,4,9,11,6,0,0,2,3] [] Required := by
  refine priced 10001 [(132,p 0x36d9aa48d520528e29462649483c618830c2),(394,p 0xdb6629229482239482c418820c2),(658,p 0xdb6529229481e314824418820c2),(263,p 0x6d929491e314824418820c2)] ?_
  decide +kernel

theorem step47047 : Forces 14 118 12 [1,7,0,10,0,4,9,0,6,11,0,2,3] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692a520e290622394834518828c2),(233,p 0x366ad435692a520e25061e39482c418820c2),(232,p 0x366ad431692a520e25061e39482c418820c2),(233,p 0x366ad431692a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step47048 : Forces 14 118 12 [1,7,0,10,0,4,9,0,6,0,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25355 : Forces 14 118 11 [1,7,0,10,0,4,9,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step47043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47044⟩, True.intro⟩, step47045⟩, True.intro⟩, True.intro⟩, step47046⟩, True.intro⟩, step47047⟩, step47048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25356 : Forces 14 118 11 [1,7,0,0,10,4,9,0,6,0,0,2,3] [] Required := by
  refine priced 10004 [(690,p 0x6db35492a520e250612828f34518828c2),(230,p 0x6db35492a4a0e250610828f2c418820c2),(229,p 0x1b54a52499083891c318818c2),(230,p 0x6d529491284091c318818c2),(115,p 0x36529421081218c6)] ?_
  decide +kernel

theorem step25357 : Forces 14 118 11 [1,7,0,0,0,4,9,10,6,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6ca524529044d24418820c2)] ?_
  decide +kernel

theorem step25358 : Forces 14 118 11 [1,7,0,0,0,4,9,0,6,10,0,2,3] [] Required := by
  refine priced 99 [(1,p 0x6cd5a86ad254a41c520c4cf34518828c2),(5,p 0x6cd5a86ad254a41c520c44f34518828c2),(1,p 0x6cd5a86ad254a41c520c44f34418820c2),(4,p 0x6cd5a86ad254941c4a0c3cd24418820c2)] ?_
  decide +kernel

theorem step25359 : Forces 14 118 11 [1,7,0,0,0,4,9,0,6,0,10,2,3] [] Required := by
  refine priced 9999 [(714,p 0x366a9254941c4a0c44f2c418820c2),(357,p 0x366a9254941c4a0c3cd24418820c2),(358,p 0xa52842103491c318818c2),(1428,p 0x842059218c6),(357,p 0x59218c6)] ?_
  decide +kernel

theorem step13351 : Forces 14 118 10 [1,7,0,0,0,4,9,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step25353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25354⟩, step25355⟩, step25356⟩, True.intro⟩, True.intro⟩, step25357⟩, True.intro⟩, step25358⟩, step25359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25360 : Forces 14 118 11 [1,7,0,0,0,4,0,9,6,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step47049 : Forces 14 118 12 [1,7,10,0,0,4,0,9,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step85541 : Forces 14 118 13 [1,7,10,11,0,4,0,9,6,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step85542 : Forces 14 118 13 [1,7,10,11,12,4,0,9,6,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step85543 : Forces 14 118 13 [1,7,10,11,0,4,12,9,6,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step85544 : Forces 14 118 13 [1,7,10,11,0,4,0,9,6,12,0,2,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step85545 : Forces 14 118 13 [1,7,10,11,0,4,0,9,6,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47050 : Forces 14 118 12 [1,7,10,11,0,4,0,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step85541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85542⟩, True.intro⟩, step85543⟩, True.intro⟩, True.intro⟩, step85544⟩, step85545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47051 : Forces 14 118 12 [1,7,10,0,11,4,0,9,6,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step47052 : Forces 14 118 12 [1,7,10,0,0,4,11,9,6,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step47053 : Forces 14 118 12 [1,7,10,0,0,4,0,9,6,11,0,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step47054 : Forces 14 118 12 [1,7,10,0,0,4,0,9,6,0,11,2,3] [] Required := by
  refine priced 2 [(1,p 0x2a52923c73986922106)] ?_
  decide +kernel

theorem step25361 : Forces 14 118 11 [1,7,10,0,0,4,0,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step47049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47050⟩, step47051⟩, True.intro⟩, step47052⟩, True.intro⟩, True.intro⟩, step47053⟩, step47054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47055 : Forces 14 118 12 [1,7,0,10,0,4,0,9,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step85546 : Forces 14 118 13 [1,7,11,10,0,4,0,9,6,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step85547 : Forces 14 118 13 [1,7,11,10,12,4,0,9,6,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step85548 : Forces 14 118 13 [1,7,11,10,0,4,12,9,6,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step85549 : Forces 14 118 13 [1,7,11,10,0,4,0,9,6,12,0,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step85550 : Forces 14 118 13 [1,7,11,10,0,4,0,9,6,0,12,2,3] [] Required := by
  refine priced 11 [(1,p 0x366a9229482649cc3c62903146),(2,p 0x52943c7398314a)] ?_
  decide +kernel

theorem step47056 : Forces 14 118 12 [1,7,11,10,0,4,0,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step85546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85547⟩, True.intro⟩, step85548⟩, True.intro⟩, True.intro⟩, step85549⟩, step85550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47057 : Forces 14 118 12 [1,7,0,10,11,4,0,9,6,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step47058 : Forces 14 118 12 [1,7,0,10,0,4,11,9,6,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step47059 : Forces 14 118 12 [1,7,0,10,0,4,0,9,6,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x366ad435691ab41528e626414834618830c2),(1,p 0x1b356a18b49324e61e314824418820c2)] ?_
  decide +kernel

theorem step85551 : Forces 14 118 13 [1,7,0,10,0,4,0,9,6,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step160413 : Forces 14 118 15 [1,7,12,10,0,4,0,9,6,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step160414 : Forces 14 118 15 [1,7,12,10,14,4,0,9,6,0,11,2,3] [] Required := by
  refine priced 10004 [(667,p 0xd9aa48d520992730839439c8),(2000,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step160415 : Forces 14 118 15 [1,7,12,10,0,4,14,9,6,0,11,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step160416 : Forces 14 118 15 [1,7,12,10,0,4,0,9,6,14,11,2,3] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step132305 : Forces 14 118 14 [1,7,12,10,0,4,0,9,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step160413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160414⟩, True.intro⟩, step160415⟩, True.intro⟩, True.intro⟩, step160416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85552 : Forces 14 118 13 [1,7,12,10,0,4,0,9,6,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step132305
  decide +kernel

theorem step85553 : Forces 14 118 13 [1,7,0,10,12,4,0,9,6,0,11,2,3] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step85554 : Forces 14 118 13 [1,7,0,10,0,4,12,9,6,0,11,2,3] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step85555 : Forces 14 118 13 [1,7,0,10,0,4,0,9,6,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step47060 : Forces 14 118 12 [1,7,0,10,0,4,0,9,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step85551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85552⟩, True.intro⟩, step85553⟩, True.intro⟩, step85554⟩, True.intro⟩, True.intro⟩, step85555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25362 : Forces 14 118 11 [1,7,0,10,0,4,0,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step47055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47056⟩, True.intro⟩, step47057⟩, True.intro⟩, step47058⟩, True.intro⟩, True.intro⟩, step47059⟩, step47060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25363 : Forces 14 118 11 [1,7,0,0,10,4,0,9,6,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step25364 : Forces 14 118 11 [1,7,0,0,0,4,10,9,6,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6ca524529044d24418820c2)] ?_
  decide +kernel

theorem step25365 : Forces 14 118 11 [1,7,0,0,0,4,0,9,6,10,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step25366 : Forces 14 118 11 [1,7,0,0,0,4,0,9,6,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step13352 : Forces 14 118 10 [1,7,0,0,0,4,0,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step25360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25361⟩, step25362⟩, step25363⟩, True.intro⟩, step25364⟩, True.intro⟩, True.intro⟩, step25365⟩, step25366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13353 : Forces 14 118 10 [1,7,0,0,0,4,0,0,6,9,0,2,3] [] Required := by
  refine priced 9999 [(345,p 0xd9ab50d5a4caa51cc4cf34618830c2),(345,p 0xd9ab50d5a4aaa49cc44f34418820c2),(344,p 0xd9ab50d5a4aa649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step13354 : Forces 14 118 10 [1,7,0,0,0,4,0,0,6,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd524aa649cc3cd2c418820c2),(1,p 0x44739c69218c6),(1,p 0x44739c59218c6)] ?_
  decide +kernel

theorem step6325 : Forces 14 118 9 [1,7,0,0,0,4,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step13347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13348⟩, step13349⟩, step13350⟩, True.intro⟩, step13351⟩, step13352⟩, True.intro⟩, step13353⟩, step13354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2730 : Forces 14 118 8 [1,7,0,0,0,4,0,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6325
  decide +kernel

theorem step2731 : Forces 14 118 8 [1,0,7,0,0,4,0,0,6,0,0,2,3] [] Required := by
  refine priced 50 [(1,p 0x1b6cd524daa51cc4cf1c831a3082),(1,p 0x1b6cd524baa51cc4cf1c831a3082),(2,p 0x1b6cc524aa649cc3cd1483122082),(2,p 0x1b54a5249a239cc34910830e1882),(2,p 0x1b54a52499e39cc34910830e1882)] ?_
  decide +kernel

theorem step6326 : Forces 14 118 9 [1,0,0,7,0,4,0,0,6,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc4472906962882),(2,p 0x1b6ca524aa641cc3c62904922082),(2,p 0x1b294a2688e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step25367 : Forces 14 118 11 [1,8,0,7,0,4,0,0,6,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step25368 : Forces 14 118 11 [1,8,10,7,0,4,0,0,6,0,0,2,3] [] Required := by
  refine priced 5000 [(103,p 0x6db354932a94731320a40e51862883142),(361,p 0x1b6cd524aa649cc3c62903146),(206,p 0xdaa52924d320e61a3148)] ?_
  decide +kernel

theorem step25369 : Forces 14 118 11 [1,8,0,7,10,4,0,0,6,0,0,2,3] [] Required := by
  refine priced 10000 [(233,p 0x6db35492ea92730939441c834618830c2),(465,p 0x6db35492ea92730839439c834518828c2),(232,p 0x6db35492a992730839439c834518828c2),(233,p 0xd94a5133c739818c6)] ?_
  decide +kernel

theorem step25370 : Forces 14 118 11 [1,8,0,7,0,4,10,0,6,0,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x6db31492a4a0e25061e39482c418820c2),(715,p 0x6db29492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step47061 : Forces 14 118 12 [1,8,0,7,0,4,0,10,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step47062 : Forces 14 118 12 [1,8,11,7,0,4,0,10,6,0,0,2,3] [] Required := by
  refine priced 10000 [(108,p 0x36d9aa48d520a94731320a40e51862883142),(322,p 0x36d9aa48a52099273111ca40c51852882942),(645,p 0xdb6629229482649cc3c62902946),(215,p 0x36a94a49320e61a3148)] ?_
  decide +kernel

theorem step47063 : Forces 14 118 12 [1,8,0,7,11,4,0,10,6,0,0,2,3] [] Required := by
  refine priced 51 [(2,p 0x36d9aa48d520a94730939449c834618830c2),(2,p 0x36d9aa48c520992730939439c834618830c2),(1,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step47064 : Forces 14 118 12 [1,8,0,7,0,4,11,10,6,0,0,2,3] [] Required := by
  refine priced 10001 [(132,p 0x36d9aa48d520528e29462649483c618830c2),(394,p 0xdb6629229482239482c418820c2),(658,p 0xdb6529229481e314824418820c2),(263,p 0x6d929491e314824418820c2)] ?_
  decide +kernel

theorem step47065 : Forces 14 118 12 [1,8,0,7,0,4,0,10,6,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x366ad435691ab41528e626414834618830c2),(1,p 0x1b356a18b49324e61e314824418820c2)] ?_
  decide +kernel

theorem step47066 : Forces 14 118 12 [1,8,0,7,0,4,0,10,6,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step25371 : Forces 14 118 11 [1,8,0,7,0,4,0,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step47061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47062⟩, True.intro⟩, step47063⟩, True.intro⟩, step47064⟩, True.intro⟩, True.intro⟩, step47065⟩, step47066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25372 : Forces 14 118 11 [1,8,0,7,0,4,0,0,6,10,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x6cd5a86ad265528e622394834618830c2),(278,p 0x6cd5a86ad255528e622394834518828c2),(555,p 0x6cd5a862d255324e61e31482c418820c2)] ?_
  decide +kernel

theorem step25373 : Forces 14 118 11 [1,8,0,7,0,4,0,0,6,0,10,2,3] [] Required := by
  refine priced 8 [(1,p 0x36629255324e61e394834418820c2)] ?_
  decide +kernel

theorem step13355 : Forces 14 118 10 [1,8,0,7,0,4,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step25367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25368⟩, True.intro⟩, step25369⟩, True.intro⟩, step25370⟩, step25371⟩, True.intro⟩, step25372⟩, step25373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6327 : Forces 14 118 9 [1,8,0,7,0,4,0,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13355
  decide +kernel

theorem step6328 : Forces 14 118 9 [1,0,8,7,0,4,0,0,6,0,0,2,3] [] Required := by
  refine priced 10000 [(476,p 0xdb66a925d524e622394818a3162882),(476,p 0xdb6629255324e61e314818a3122082),(477,p 0x6d5294926890730d14a4122082)] ?_
  decide +kernel

theorem step6329 : Forces 14 118 9 [1,0,0,7,8,4,0,0,6,0,0,2,3] [] Required := by
  refine priced 10000 [(76,p 0xdb66a9265524e612728739069a3082),(382,p 0xdb66a925d524e61272873906962882),(76,p 0xdb66a9255324e60e72873906962882),(229,p 0x6db35492a99273073945922082),(153,p 0x6db31492a99273073945922082),(382,p 0x36a94a4934c739848e1882),(76,p 0x36a94a4933c739848e1882),(725,p 0xa1082)] ?_
  decide +kernel

theorem step6330 : Forces 14 118 9 [1,0,0,7,0,4,8,0,6,0,0,2,3] [] Required := by
  refine priced 10003 [(92,p 0xdb66a9264a41c520c4c929079a3082),(122,p 0xdb66a9254941c4a0c3c72906922082),(612,p 0xdb6629254941c4a0c3c72906922082),(122,p 0xdb6629254941c4a0c3c72904922082),(367,p 0xdb2529254941c4a0c3c62904922082),(61,p 0x6ad621080a1082)] ?_
  decide +kernel

theorem step6331 : Forces 14 118 9 [1,0,0,7,0,4,0,8,6,0,0,2,3] [] Required := by
  refine priced 9999 [(235,p 0xdb66a9235482a51cc4c929079a3082),(441,p 0xdb6629229482649cc3c62906922082),(442,p 0xdb65a9229482649cc3c62905922082),(29,p 0x6d729492641cc3462904922082),(147,p 0x356b0e738529438a1082)] ?_
  decide +kernel

theorem step6332 : Forces 14 118 9 [1,0,0,7,0,4,0,0,6,8,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4baa49cc4472906962882),(1,p 0x6cd5a8aa641cc3c62904922082)] ?_
  decide +kernel

theorem step6333 : Forces 14 118 9 [1,0,0,7,0,4,0,0,6,0,8,2,3] [] Required := by
  refine priced 10001 [(235,p 0x6cd524daa49cc4c829079a3082),(236,p 0x6cd524aa649cc4472906922082),(353,p 0x6cc524aa649cc3c62906922082),(235,p 0x6cc524aa649cc3c62905922082),(59,p 0x54a5249a241cc3462904922082),(235,p 0x133c739838a1082),(941,p 0xa1082)] ?_
  decide +kernel

theorem step2732 : Forces 14 118 8 [1,0,0,7,0,4,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step6326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6327⟩, step6328⟩, True.intro⟩, step6329⟩, True.intro⟩, step6330⟩, step6331⟩, True.intro⟩, step6332⟩, step6333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2733 : Forces 14 118 8 [1,0,0,0,7,4,0,0,6,0,0,2,3] [] Required := by
  refine priced 10003 [(135,p 0x1b6cd524daa51cc24e51e79a3082),(68,p 0x1b6cd524daa51cc24e51e69a3082),(135,p 0x1b6cd524baa49cc24e51e69a3082),(203,p 0x1b6cd524ba649cc24e51e69a3082),(270,p 0x1b6cd524ba649cc24e51e6922082),(135,p 0x1b5ca5249a239cc1ce51238e1882),(135,p 0x1b5ca52499e39cc1ce51238e1882),(135,p 0x3652944cf1ce61238e1882),(676,p 0xa1082)] ?_
  decide +kernel

theorem step2734 : Forces 14 118 8 [1,0,0,0,0,4,7,0,6,0,0,2,3] [] Required := by
  refine priced 10001 [(455,p 0x1b6cd524a94838941889e6922082),(454,p 0x1b6cd524a92838941889e6922082),(227,p 0x1b64a524992838941879a4922082),(228,p 0x1b54a524990838841879248e1882),(454,p 0x38a1082)] ?_
  decide +kernel

end Pure14L118
