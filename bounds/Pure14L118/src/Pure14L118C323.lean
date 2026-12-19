import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29964 : Forces 14 118 11 [1,3,8,0,0,0,6,0,5,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step29965 : Forces 14 118 11 [1,3,8,10,0,0,6,0,5,0,0,7,2] [] Required := by
  refine priced 10000 [(1429,p 0xdae52924c941c79e2948),(1428,p 0xdaa52924c841c79a2948)] ?_
  decide +kernel

theorem step137521 : Forces 14 118 14 [1,3,8,0,10,0,6,0,5,0,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step137522 : Forces 14 118 14 [1,3,8,13,10,0,6,0,5,0,0,7,2] [] Required := by
  refine priced 10000 [(189,p 0x6db35492a520e4c83143988),(377,p 0x6db31492a520e4c83143988),(189,p 0x6db31492a520e4c73143988),(94,p 0x36d94a493250722398a),(283,p 0x36c94a493250722398a),(283,p 0x36c94a49325071e398a),(94,p 0x36b94a49325071e398a)] ?_
  decide +kernel

theorem step163554 : Forces 14 118 15 [1,3,8,0,10,13,6,0,5,0,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step163555 : Forces 14 118 15 [1,3,8,14,10,13,6,0,5,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x6d52949264a0e)] ?_
  decide +kernel

theorem step163556 : Forces 14 118 15 [1,3,8,0,10,13,6,14,5,0,0,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step163557 : Forces 14 118 15 [1,3,8,0,10,13,6,0,5,14,0,7,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step163558 : Forces 14 118 15 [1,3,8,0,10,13,6,0,5,0,14,7,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step137523 : Forces 14 118 14 [1,3,8,0,10,13,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step163554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step163555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163556⟩, True.intro⟩, step163557⟩, step163558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163559 : Forces 14 118 15 [1,3,8,0,10,0,6,13,5,0,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step163560 : Forces 14 118 15 [1,3,8,14,10,0,6,13,5,0,0,7,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step163561 : Forces 14 118 15 [1,3,8,0,10,14,6,13,5,0,0,7,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step163562 : Forces 14 118 15 [1,3,8,0,10,0,6,13,5,14,0,7,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step163563 : Forces 14 118 15 [1,3,8,0,10,0,6,13,5,0,14,7,2] [] Required := by
  refine priced 5 [(1,p 0x2e52923c631458841842082102),(2,p 0xa528318c)] ?_
  decide +kernel

theorem step137524 : Forces 14 118 14 [1,3,8,0,10,0,6,13,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step163559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step163560⟩, True.intro⟩, step163561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163562⟩, step163563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163564 : Forces 14 118 15 [1,3,8,0,10,0,6,0,5,13,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step163565 : Forces 14 118 15 [1,3,8,14,10,0,6,0,5,13,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c73143188),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step174819 : Forces 14 118 16 [1,3,8,0,10,14,6,0,5,13,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174820 : Forces 14 118 16 [1,3,8,15,10,14,6,0,5,13,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c)] ?_
  decide +kernel

theorem step174821 : Forces 14 118 16 [1,3,8,0,10,14,6,15,5,13,0,7,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step174822 : Forces 14 118 16 [1,3,8,0,10,14,6,0,5,13,15,7,2] [] Required := by
  refine collision 4 6 10 13 24 ?_
  decide +kernel

theorem step163566 : Forces 14 118 15 [1,3,8,0,10,14,6,0,5,13,0,7,2] [] Required := by
  refine splitGap ?_ step174819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174821⟩, True.intro⟩, True.intro⟩, step174822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163567 : Forces 14 118 15 [1,3,8,0,10,0,6,14,5,13,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c731468a41852082902)] ?_
  decide +kernel

theorem step163568 : Forces 14 118 15 [1,3,8,0,10,0,6,0,5,13,14,7,2] [] Required := by
  refine priced 9 [(1,p 0x2a520e4c731468a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step137525 : Forces 14 118 14 [1,3,8,0,10,0,6,0,5,13,0,7,2] [] Required := by
  refine splitGap ?_ step163564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step163565⟩, True.intro⟩, step163566⟩, True.intro⟩, step163567⟩, True.intro⟩, True.intro⟩, step163568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163569 : Forces 14 118 15 [1,3,8,0,10,0,6,0,5,0,13,7,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step163570 : Forces 14 118 15 [1,3,8,14,10,0,6,0,5,0,13,7,2] [] Required := by
  refine collision 2 4 10 13 22 ?_
  decide +kernel

theorem step163571 : Forces 14 118 15 [1,3,8,0,10,14,6,0,5,0,13,7,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step163572 : Forces 14 118 15 [1,3,8,0,10,0,6,14,5,0,13,7,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step163573 : Forces 14 118 15 [1,3,8,0,10,0,6,0,5,14,13,7,2] [] Required := by
  refine priced 9 [(1,p 0x2a520e4c731468a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step137526 : Forces 14 118 14 [1,3,8,0,10,0,6,0,5,0,13,7,2] [] Required := by
  refine splitGap ?_ step163569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step163570⟩, True.intro⟩, step163571⟩, True.intro⟩, step163572⟩, True.intro⟩, step163573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95400 : Forces 14 118 13 [1,3,8,0,10,0,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step137521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137522⟩, True.intro⟩, step137523⟩, True.intro⟩, step137524⟩, True.intro⟩, step137525⟩, step137526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55316 : Forces 14 118 12 [1,3,8,0,10,0,6,0,5,0,0,7,2] [] Required := by
  refine advance 0 3 ?_ step95400
  decide +kernel

theorem step29966 : Forces 14 118 11 [1,3,8,0,10,0,6,0,5,0,0,7,2] [] Required := by
  refine advance 1 3 ?_ step55316
  decide +kernel

theorem step29967 : Forces 14 118 11 [1,3,8,0,0,10,6,0,5,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step29968 : Forces 14 118 11 [1,3,8,0,0,0,6,10,5,0,0,7,2] [] Required := by
  refine priced 10001 [(667,p 0x1b5ca52479a58841842082102),(666,p 0x1b5ca52479658841842082102),(667,p 0x1b54a5247962108),(2000,p 0x1754a5247962108),(667,p 0x5ca5287962108)] ?_
  decide +kernel

theorem step29969 : Forces 14 118 11 [1,3,8,0,0,0,6,0,5,10,0,7,2] [] Required := by
  refine priced 10003 [(1053,p 0x6cd5a86ad254a41c99e68a41852082902),(526,p 0x5ad64c841c7962108),(1053,p 0x1a294a)] ?_
  decide +kernel

theorem step29970 : Forces 14 118 11 [1,3,8,0,0,0,6,0,5,0,10,7,2] [] Required := by
  refine priced 8 [(1,p 0x325a924c941c79e58841842082102),(1,p 0xa94a49321071e5922106),(1,p 0x14a5084207962108)] ?_
  decide +kernel

theorem step16202 : Forces 14 118 10 [1,3,8,0,0,0,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step29964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29965⟩, step29966⟩, step29967⟩, True.intro⟩, step29968⟩, True.intro⟩, step29969⟩, step29970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7866 : Forces 14 118 9 [1,3,8,0,0,0,6,0,5,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16202
  decide +kernel

theorem step29971 : Forces 14 118 11 [1,3,0,8,0,0,6,0,5,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step29972 : Forces 14 118 11 [1,3,10,8,0,0,6,0,5,0,0,7,2] [] Required := by
  refine priced 10000 [(1429,p 0xdae52924c941c79e2948),(1428,p 0xdaa52924c841c79a2948)] ?_
  decide +kernel

theorem step55317 : Forces 14 118 12 [1,3,0,8,10,0,6,0,5,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step55318 : Forces 14 118 12 [1,3,11,8,10,0,6,0,5,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step55319 : Forces 14 118 12 [1,3,0,8,10,11,6,0,5,0,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4952907128309414420834518828c2),(1,p 0x1b6cd524a948389418420a34518828c2)] ?_
  decide +kernel

theorem step55320 : Forces 14 118 12 [1,3,0,8,10,0,6,11,5,0,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0x36d9aa48a520528e4c831439882c518828c2),(555,p 0x36d96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step55321 : Forces 14 118 12 [1,3,0,8,10,0,6,0,5,11,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step55322 : Forces 14 118 12 [1,3,0,8,10,0,6,0,5,0,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step29973 : Forces 14 118 11 [1,3,0,8,10,0,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step55317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55318⟩, True.intro⟩, True.intro⟩, step55319⟩, True.intro⟩, step55320⟩, True.intro⟩, step55321⟩, step55322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55323 : Forces 14 118 12 [1,3,0,8,0,10,6,0,5,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step55324 : Forces 14 118 12 [1,3,11,8,0,10,6,0,5,0,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa495290712830f1ca40c51852882942),(1,p 0x6d72949264a0e21061a2948)] ?_
  decide +kernel

theorem step55325 : Forces 14 118 12 [1,3,0,8,11,10,6,0,5,0,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4952907128309414420834518828c2),(1,p 0x1b6cd524a948389418420a34518828c2)] ?_
  decide +kernel

theorem step55326 : Forces 14 118 12 [1,3,0,8,0,10,6,11,5,0,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step55327 : Forces 14 118 12 [1,3,0,8,0,10,6,0,5,11,0,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step95401 : Forces 14 118 13 [1,3,0,8,0,10,6,0,5,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95402 : Forces 14 118 13 [1,3,12,8,0,10,6,0,5,0,11,7,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step95403 : Forces 14 118 13 [1,3,0,8,12,10,6,0,5,0,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step95404 : Forces 14 118 13 [1,3,0,8,0,10,6,12,5,0,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step95405 : Forces 14 118 13 [1,3,0,8,0,10,6,0,5,12,11,7,2] [] Required := by
  refine priced 10000 [(256,p 0x2a520e25062239482c518828c2),(513,p 0x2a520e25061e39482c518828c2),(257,p 0x2a520e25061e394824418820c2),(256,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step55328 : Forces 14 118 12 [1,3,0,8,0,10,6,0,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step95401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95402⟩, True.intro⟩, step95403⟩, True.intro⟩, True.intro⟩, step95404⟩, True.intro⟩, step95405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29974 : Forces 14 118 11 [1,3,0,8,0,10,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step55323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55324⟩, True.intro⟩, step55325⟩, True.intro⟩, True.intro⟩, step55326⟩, True.intro⟩, step55327⟩, step55328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55329 : Forces 14 118 12 [1,3,0,8,0,0,6,10,5,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step55330 : Forces 14 118 12 [1,3,11,8,0,0,6,10,5,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step95406 : Forces 14 118 13 [1,3,0,8,11,0,6,10,5,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step95407 : Forces 14 118 13 [1,3,12,8,11,0,6,10,5,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step95408 : Forces 14 118 13 [1,3,0,8,11,12,6,10,5,0,0,7,2] [] Required := by
  refine priced 10002 [(625,p 0x6db35491aa40a51c528c34618830c2),(417,p 0xdae529224418820c2)] ?_
  decide +kernel

theorem step95409 : Forces 14 118 13 [1,3,0,8,11,0,6,10,5,12,0,7,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step95410 : Forces 14 118 13 [1,3,0,8,11,0,6,10,5,0,12,7,2] [] Required := by
  refine collision 6 9 10 13 21 ?_
  decide +kernel

theorem step55331 : Forces 14 118 12 [1,3,0,8,11,0,6,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step95406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95407⟩, True.intro⟩, True.intro⟩, step95408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95409⟩, step95410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95411 : Forces 14 118 13 [1,3,0,8,0,11,6,10,5,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step95412 : Forces 14 118 13 [1,3,12,8,0,11,6,10,5,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step95413 : Forces 14 118 13 [1,3,0,8,12,11,6,10,5,0,0,7,2] [] Required := by
  refine priced 10002 [(625,p 0x6db35491aa40a51c528c34618830c2),(417,p 0xdae529224418820c2)] ?_
  decide +kernel

theorem step95414 : Forces 14 118 13 [1,3,0,8,0,11,6,10,5,12,0,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step95415 : Forces 14 118 13 [1,3,0,8,0,11,6,10,5,0,12,7,2] [] Required := by
  refine collision 6 9 10 13 21 ?_
  decide +kernel

theorem step55332 : Forces 14 118 12 [1,3,0,8,0,11,6,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step95411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95412⟩, True.intro⟩, step95413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95414⟩, step95415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55333 : Forces 14 118 12 [1,3,0,8,0,0,6,10,5,11,0,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step95416 : Forces 14 118 13 [1,3,0,8,0,0,6,10,5,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step95417 : Forces 14 118 13 [1,3,12,8,0,0,6,10,5,0,11,7,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step95418 : Forces 14 118 13 [1,3,0,8,12,0,6,10,5,0,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step95419 : Forces 14 118 13 [1,3,0,8,0,12,6,10,5,0,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step95420 : Forces 14 118 13 [1,3,0,8,0,0,6,10,5,12,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step55334 : Forces 14 118 12 [1,3,0,8,0,0,6,10,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step95416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95417⟩, True.intro⟩, step95418⟩, step95419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29975 : Forces 14 118 11 [1,3,0,8,0,0,6,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step55329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55330⟩, True.intro⟩, step55331⟩, step55332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55333⟩, step55334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29976 : Forces 14 118 11 [1,3,0,8,0,0,6,0,5,10,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step55335 : Forces 14 118 12 [1,3,0,8,0,0,6,0,5,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step55336 : Forces 14 118 12 [1,3,11,8,0,0,6,0,5,0,10,7,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step55337 : Forces 14 118 12 [1,3,0,8,11,0,6,0,5,0,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step55338 : Forces 14 118 12 [1,3,0,8,0,11,6,0,5,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step55339 : Forces 14 118 12 [1,3,0,8,0,0,6,11,5,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step55340 : Forces 14 118 12 [1,3,0,8,0,0,6,0,5,11,10,7,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c9a239482c518828c2),(422,p 0x54a41c9a239482c518828c2),(94,p 0x4c941c89e314824418820c2),(235,p 0x4c941c89e294824418820c2),(141,p 0x13210722394a1c318818c2),(47,p 0x1321071e314a1c318818c2),(93,p 0x21081e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step29977 : Forces 14 118 11 [1,3,0,8,0,0,6,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step55335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55336⟩, True.intro⟩, step55337⟩, step55338⟩, True.intro⟩, step55339⟩, True.intro⟩, step55340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16203 : Forces 14 118 10 [1,3,0,8,0,0,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step29971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29972⟩, True.intro⟩, step29973⟩, step29974⟩, True.intro⟩, step29975⟩, True.intro⟩, step29976⟩, step29977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7867 : Forces 14 118 9 [1,3,0,8,0,0,6,0,5,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16203
  decide +kernel

theorem step29978 : Forces 14 118 11 [1,3,0,0,8,0,6,0,5,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step55341 : Forces 14 118 12 [1,3,10,0,8,0,6,0,5,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step55342 : Forces 14 118 12 [1,3,10,11,8,0,6,0,5,0,0,7,2] [] Required := by
  refine priced 9999 [(377,p 0x1b6cd524b94839324c50e620630c3184),(189,p 0x6db35492e520e4c83143988),(189,p 0x6db35492a4a0e4c73143188),(188,p 0x6db31492a4a0e4c73143188),(189,p 0x36a94a49325071e318a),(189,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step95421 : Forces 14 118 13 [1,3,10,0,8,11,6,0,5,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step95422 : Forces 14 118 13 [1,3,10,12,8,11,6,0,5,0,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step95423 : Forces 14 118 13 [1,3,10,0,8,11,6,12,5,0,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step95424 : Forces 14 118 13 [1,3,10,0,8,11,6,0,5,12,0,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step95425 : Forces 14 118 13 [1,3,10,0,8,11,6,0,5,0,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step55343 : Forces 14 118 12 [1,3,10,0,8,11,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step95421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95423⟩, True.intro⟩, step95424⟩, step95425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55344 : Forces 14 118 12 [1,3,10,0,8,0,6,11,5,0,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48b520528e4c931478a41852082902),(1,p 0x36a94a48f18c5162106)] ?_
  decide +kernel

theorem step95426 : Forces 14 118 13 [1,3,10,0,8,0,6,0,5,11,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step95427 : Forces 14 118 13 [1,3,10,12,8,0,6,0,5,11,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step174823 : Forces 14 118 16 [1,3,10,0,8,12,6,0,5,11,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174824 : Forces 14 118 16 [1,3,10,15,8,12,6,0,5,11,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c)] ?_
  decide +kernel

theorem step174825 : Forces 14 118 16 [1,3,10,0,8,12,6,15,5,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step174826 : Forces 14 118 16 [1,3,10,0,8,12,6,0,5,11,15,7,2] [] Required := by
  refine collision 4 7 9 11 26 ?_
  decide +kernel

theorem step163574 : Forces 14 118 15 [1,3,10,0,8,12,6,0,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step174823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174825⟩, True.intro⟩, True.intro⟩, step174826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137527 : Forces 14 118 14 [1,3,10,0,8,12,6,0,5,11,0,7,2] [] Required := by
  refine advance 0 3 ?_ step163574
  decide +kernel

theorem step95428 : Forces 14 118 13 [1,3,10,0,8,12,6,0,5,11,0,7,2] [] Required := by
  refine advance 1 3 ?_ step137527
  decide +kernel

theorem step95429 : Forces 14 118 13 [1,3,10,0,8,0,6,12,5,11,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0xd9ab50d5a45ad04c831468a41852082902),(741,p 0x6cd5a85ad24c831468a41852082902),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step95430 : Forces 14 118 13 [1,3,10,0,8,0,6,0,5,11,12,7,2] [] Required := by
  refine priced 10003 [(1053,p 0x2a520e4c731468a41852082902),(526,p 0x26420e3c63142108),(1053,p 0x318c)] ?_
  decide +kernel

theorem step55345 : Forces 14 118 12 [1,3,10,0,8,0,6,0,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step95426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95427⟩, True.intro⟩, step95428⟩, True.intro⟩, step95429⟩, True.intro⟩, True.intro⟩, step95430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95431 : Forces 14 118 13 [1,3,10,0,8,0,6,0,5,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step95432 : Forces 14 118 13 [1,3,10,12,8,0,6,0,5,0,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step95433 : Forces 14 118 13 [1,3,10,0,8,12,6,0,5,0,11,7,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step95434 : Forces 14 118 13 [1,3,10,0,8,0,6,12,5,0,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step95435 : Forces 14 118 13 [1,3,10,0,8,0,6,0,5,12,11,7,2] [] Required := by
  refine priced 10003 [(1053,p 0x2a520e4c731468a41852082902),(526,p 0x26420e3c63142108),(1053,p 0x318c)] ?_
  decide +kernel

theorem step55346 : Forces 14 118 12 [1,3,10,0,8,0,6,0,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step95431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95432⟩, True.intro⟩, step95433⟩, True.intro⟩, step95434⟩, True.intro⟩, step95435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29979 : Forces 14 118 11 [1,3,10,0,8,0,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step55341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step55342⟩, True.intro⟩, step55343⟩, True.intro⟩, step55344⟩, True.intro⟩, step55345⟩, step55346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55347 : Forces 14 118 12 [1,3,0,10,8,0,6,0,5,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step55348 : Forces 14 118 12 [1,3,11,10,8,0,6,0,5,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step55349 : Forces 14 118 12 [1,3,0,10,8,11,6,0,5,0,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4952907128309414420834518828c2),(1,p 0x1b6cd524a948389418420a34518828c2)] ?_
  decide +kernel

theorem step55350 : Forces 14 118 12 [1,3,0,10,8,0,6,11,5,0,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0x36d9aa48a520528e4c831439882c518828c2),(555,p 0x36d96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step55351 : Forces 14 118 12 [1,3,0,10,8,0,6,0,5,11,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step55352 : Forces 14 118 12 [1,3,0,10,8,0,6,0,5,0,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step29980 : Forces 14 118 11 [1,3,0,10,8,0,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step55347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55348⟩, True.intro⟩, True.intro⟩, step55349⟩, True.intro⟩, step55350⟩, True.intro⟩, step55351⟩, step55352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55353 : Forces 14 118 12 [1,3,0,0,8,10,6,0,5,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step95436 : Forces 14 118 13 [1,3,11,0,8,10,6,0,5,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step95437 : Forces 14 118 13 [1,3,11,12,8,10,6,0,5,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step95438 : Forces 14 118 13 [1,3,11,0,8,10,6,12,5,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step137528 : Forces 14 118 14 [1,3,11,0,8,10,6,0,5,12,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step137529 : Forces 14 118 14 [1,3,11,13,8,10,6,0,5,12,0,7,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step137530 : Forces 14 118 14 [1,3,11,0,8,10,6,13,5,12,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step137531 : Forces 14 118 14 [1,3,11,0,8,10,6,0,5,12,13,7,2] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step95439 : Forces 14 118 13 [1,3,11,0,8,10,6,0,5,12,0,7,2] [] Required := by
  refine splitGap ?_ step137528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137530⟩, True.intro⟩, True.intro⟩, step137531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137532 : Forces 14 118 14 [1,3,11,0,8,10,6,0,5,0,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step137533 : Forces 14 118 14 [1,3,11,13,8,10,6,0,5,0,12,7,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step137534 : Forces 14 118 14 [1,3,11,0,8,10,6,13,5,0,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step137535 : Forces 14 118 14 [1,3,11,0,8,10,6,0,5,13,12,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step95440 : Forces 14 118 13 [1,3,11,0,8,10,6,0,5,0,12,7,2] [] Required := by
  refine splitGap ?_ step137532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137534⟩, True.intro⟩, step137535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55354 : Forces 14 118 12 [1,3,11,0,8,10,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step95436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95438⟩, True.intro⟩, step95439⟩, step95440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55355 : Forces 14 118 12 [1,3,0,11,8,10,6,0,5,0,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4952907128309414420834518828c2),(1,p 0x1b6cd524a948389418420a34518828c2)] ?_
  decide +kernel

theorem step55356 : Forces 14 118 12 [1,3,0,0,8,10,6,11,5,0,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step55357 : Forces 14 118 12 [1,3,0,0,8,10,6,0,5,11,0,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step55358 : Forces 14 118 12 [1,3,0,0,8,10,6,0,5,0,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step29981 : Forces 14 118 11 [1,3,0,0,8,10,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step55353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55354⟩, step55355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55356⟩, True.intro⟩, step55357⟩, step55358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29982 : Forces 14 118 11 [1,3,0,0,8,0,6,10,5,0,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c992628f2c518828c2),(1,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step29983 : Forces 14 118 11 [1,3,0,0,8,0,6,0,5,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25ca41c990628f2c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step55359 : Forces 14 118 12 [1,3,0,0,8,0,6,0,5,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step95441 : Forces 14 118 13 [1,3,11,0,8,0,6,0,5,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step95442 : Forces 14 118 13 [1,3,11,12,8,0,6,0,5,0,10,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b2d492a4a0e4473143188),(1,p 0xb94a49325071e398a)] ?_
  decide +kernel

theorem step137536 : Forces 14 118 14 [1,3,11,0,8,12,6,0,5,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step137537 : Forces 14 118 14 [1,3,11,13,8,12,6,0,5,0,10,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x365a924c941c420c),(1666,p 0x4210)] ?_
  decide +kernel

theorem step137538 : Forces 14 118 14 [1,3,11,0,8,12,6,13,5,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step137539 : Forces 14 118 14 [1,3,11,0,8,12,6,0,5,13,10,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step95443 : Forces 14 118 13 [1,3,11,0,8,12,6,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step137536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137538⟩, True.intro⟩, step137539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95444 : Forces 14 118 13 [1,3,11,0,8,0,6,12,5,0,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step95445 : Forces 14 118 13 [1,3,11,0,8,0,6,0,5,12,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55360 : Forces 14 118 12 [1,3,11,0,8,0,6,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step95441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95442⟩, True.intro⟩, step95443⟩, True.intro⟩, step95444⟩, True.intro⟩, step95445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55361 : Forces 14 118 12 [1,3,0,11,8,0,6,0,5,0,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step55362 : Forces 14 118 12 [1,3,0,0,8,11,6,0,5,0,10,7,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step55363 : Forces 14 118 12 [1,3,0,0,8,0,6,11,5,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step55364 : Forces 14 118 12 [1,3,0,0,8,0,6,0,5,11,10,7,2] [] Required := by
  refine priced 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step29984 : Forces 14 118 11 [1,3,0,0,8,0,6,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step55359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55360⟩, step55361⟩, True.intro⟩, step55362⟩, True.intro⟩, step55363⟩, True.intro⟩, step55364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16204 : Forces 14 118 10 [1,3,0,0,8,0,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step29978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29979⟩, step29980⟩, True.intro⟩, step29981⟩, True.intro⟩, step29982⟩, True.intro⟩, step29983⟩, step29984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7868 : Forces 14 118 9 [1,3,0,0,8,0,6,0,5,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16204
  decide +kernel

end Pure14L118
