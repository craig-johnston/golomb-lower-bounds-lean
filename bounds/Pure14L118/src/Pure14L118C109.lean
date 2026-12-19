import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25218 : Forces 14 118 11 [1,6,0,0,0,4,9,0,0,8,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step46812 : Forces 14 118 12 [1,6,10,0,0,4,9,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step46813 : Forces 14 118 12 [1,6,10,11,0,4,9,0,0,8,0,2,3] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071283111ca40e51862883142),(641,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step85319 : Forces 14 118 13 [1,6,10,0,11,4,9,0,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step85320 : Forces 14 118 13 [1,6,10,12,11,4,9,0,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step160371 : Forces 14 118 15 [1,6,10,0,11,4,9,12,0,8,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160372 : Forces 14 118 15 [1,6,10,14,11,4,9,12,0,8,0,2,3] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step186382 : Forces 14 118 19 [1,6,10,0,11,4,9,12,14,8,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186383 : Forces 14 118 19 [1,6,10,18,11,4,9,12,14,8,0,2,3] [] Required := by
  refine collision 1 4 7 10 34 ?_
  decide +kernel

theorem step186384 : Forces 14 118 19 [1,6,10,0,11,4,9,12,14,8,18,2,3] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step184864 : Forces 14 118 18 [1,6,10,0,11,4,9,12,14,8,0,2,3] [] Required := by
  refine splitGap ?_ step186382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180608 : Forces 14 118 17 [1,6,10,0,11,4,9,12,14,8,0,2,3] [] Required := by
  refine advance 0 3 ?_ step184864
  decide +kernel

theorem step173540 : Forces 14 118 16 [1,6,10,0,11,4,9,12,14,8,0,2,3] [] Required := by
  refine advance 1 3 ?_ step180608
  decide +kernel

theorem step160373 : Forces 14 118 15 [1,6,10,0,11,4,9,12,14,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step173540
  decide +kernel

theorem step160374 : Forces 14 118 15 [1,6,10,0,11,4,9,12,0,8,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step132249 : Forces 14 118 14 [1,6,10,0,11,4,9,12,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step160371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160373⟩, True.intro⟩, step160374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85321 : Forces 14 118 13 [1,6,10,0,11,4,9,12,0,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step132249
  decide +kernel

theorem step160375 : Forces 14 118 15 [1,6,10,0,11,4,9,0,12,8,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step160376 : Forces 14 118 15 [1,6,10,14,11,4,9,0,12,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step186385 : Forces 14 118 19 [1,6,10,0,11,4,9,14,12,8,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186386 : Forces 14 118 19 [1,6,10,18,11,4,9,14,12,8,0,2,3] [] Required := by
  refine collision 1 4 7 10 34 ?_
  decide +kernel

theorem step186387 : Forces 14 118 19 [1,6,10,0,11,4,9,14,12,8,18,2,3] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step184865 : Forces 14 118 18 [1,6,10,0,11,4,9,14,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step186385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180609 : Forces 14 118 17 [1,6,10,0,11,4,9,14,12,8,0,2,3] [] Required := by
  refine advance 0 3 ?_ step184865
  decide +kernel

theorem step173541 : Forces 14 118 16 [1,6,10,0,11,4,9,14,12,8,0,2,3] [] Required := by
  refine advance 1 3 ?_ step180609
  decide +kernel

theorem step160377 : Forces 14 118 15 [1,6,10,0,11,4,9,14,12,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step173541
  decide +kernel

theorem step160378 : Forces 14 118 15 [1,6,10,0,11,4,9,0,12,8,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step132250 : Forces 14 118 14 [1,6,10,0,11,4,9,0,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step160375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160377⟩, True.intro⟩, True.intro⟩, step160378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85322 : Forces 14 118 13 [1,6,10,0,11,4,9,0,12,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step132250
  decide +kernel

theorem step85323 : Forces 14 118 13 [1,6,10,0,11,4,9,0,0,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46814 : Forces 14 118 12 [1,6,10,0,11,4,9,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85321⟩, step85322⟩, True.intro⟩, step85323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85324 : Forces 14 118 13 [1,6,10,0,0,4,9,11,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step85325 : Forces 14 118 13 [1,6,10,12,0,4,9,11,0,8,0,2,3] [] Required := by
  refine priced 10002 [(196,p 0x1b356a365250292714931320a40e51862883142),(1373,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step85326 : Forces 14 118 13 [1,6,10,0,12,4,9,11,0,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step85327 : Forces 14 118 13 [1,6,10,0,0,4,9,11,12,8,0,2,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step85328 : Forces 14 118 13 [1,6,10,0,0,4,9,11,0,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46815 : Forces 14 118 12 [1,6,10,0,0,4,9,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85325⟩, step85326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85327⟩, True.intro⟩, step85328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85329 : Forces 14 118 13 [1,6,10,0,0,4,9,0,11,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step160379 : Forces 14 118 15 [1,6,10,12,0,4,9,0,11,8,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step160380 : Forces 14 118 15 [1,6,10,12,14,4,9,0,11,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c),(1,p 0x4210)] ?_
  decide +kernel

theorem step160381 : Forces 14 118 15 [1,6,10,12,0,4,9,14,11,8,0,2,3] [] Required := by
  refine priced 10002 [(476,p 0x1b356a1ab4911ca40c51852882942),(953,p 0x1b356a1e3148)] ?_
  decide +kernel

theorem step160382 : Forces 14 118 15 [1,6,10,12,0,4,9,0,11,8,14,2,3] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step132251 : Forces 14 118 14 [1,6,10,12,0,4,9,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step160379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160380⟩, True.intro⟩, True.intro⟩, step160381⟩, True.intro⟩, True.intro⟩, step160382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85330 : Forces 14 118 13 [1,6,10,12,0,4,9,0,11,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step132251
  decide +kernel

theorem step85331 : Forces 14 118 13 [1,6,10,0,12,4,9,0,11,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step160383 : Forces 14 118 15 [1,6,10,0,0,4,9,12,11,8,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step160384 : Forces 14 118 15 [1,6,10,14,0,4,9,12,11,8,0,2,3] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step173542 : Forces 14 118 16 [1,6,10,0,14,4,9,12,11,8,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step173543 : Forces 14 118 16 [1,6,10,15,14,4,9,12,11,8,0,2,3] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step173544 : Forces 14 118 16 [1,6,10,0,14,4,9,12,11,8,15,2,3] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step160385 : Forces 14 118 15 [1,6,10,0,14,4,9,12,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step173542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160386 : Forces 14 118 15 [1,6,10,0,0,4,9,12,11,8,14,2,3] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step132252 : Forces 14 118 14 [1,6,10,0,0,4,9,12,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step160383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160384⟩, step160385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85332 : Forces 14 118 13 [1,6,10,0,0,4,9,12,11,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step132252
  decide +kernel

theorem step85333 : Forces 14 118 13 [1,6,10,0,0,4,9,0,11,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46816 : Forces 14 118 12 [1,6,10,0,0,4,9,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step85329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85330⟩, step85331⟩, True.intro⟩, True.intro⟩, step85332⟩, True.intro⟩, True.intro⟩, step85333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46817 : Forces 14 118 12 [1,6,10,0,0,4,9,0,0,8,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25219 : Forces 14 118 11 [1,6,10,0,0,4,9,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step46812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46813⟩, step46814⟩, True.intro⟩, True.intro⟩, step46815⟩, step46816⟩, True.intro⟩, step46817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46818 : Forces 14 118 12 [1,6,0,10,0,4,9,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step46819 : Forces 14 118 12 [1,6,11,10,0,4,9,0,0,8,0,2,3] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071283111ca40e51862883142),(641,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step46820 : Forces 14 118 12 [1,6,0,10,11,4,9,0,0,8,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad46d7290714830941442083c618830c2),(790,p 0xd9ab5154c841c420c24318818c2),(789,p 0x4a52)] ?_
  decide +kernel

theorem step46821 : Forces 14 118 12 [1,6,0,10,0,4,9,11,0,8,0,2,3] [] Required := by
  refine priced 10005 [(455,p 0x366ad46cb4a0524e292622414834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step46822 : Forces 14 118 12 [1,6,0,10,0,4,9,0,11,8,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad435692a520e290622394834518828c2),(435,p 0x366ad431692a4a0e25061e39482c418820c2),(434,p 0x1b356a2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step46823 : Forces 14 118 12 [1,6,0,10,0,4,9,0,0,8,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25220 : Forces 14 118 11 [1,6,0,10,0,4,9,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step46818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46819⟩, True.intro⟩, step46820⟩, True.intro⟩, True.intro⟩, step46821⟩, step46822⟩, True.intro⟩, step46823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46824 : Forces 14 118 12 [1,6,0,0,10,4,9,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step85334 : Forces 14 118 13 [1,6,11,0,10,4,9,0,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step85335 : Forces 14 118 13 [1,6,11,12,10,4,9,0,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step85336 : Forces 14 118 13 [1,6,11,0,10,4,9,12,0,8,0,2,3] [] Required := by
  refine priced 2500 [(111,p 0x1b356a365a50292714930949488e41862083102),(278,p 0xd98b5152528162106),(222,p 0x4a52)] ?_
  decide +kernel

theorem step173545 : Forces 14 118 16 [1,6,11,0,10,4,9,0,12,8,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step173546 : Forces 14 118 16 [1,6,11,15,10,4,9,0,12,8,0,2,3] [] Required := by
  refine priced 100 [(1,p 0xd9ab50d5a4c94838a418420a),(1,p 0xd9ab50d5a4b94838a418420a),(3,p 0xd9ab50d5a4b948389418420a),(1,p 0xd9ab50d5a4a948389418420a),(1,p 0xd9ab50d5a4a948388418420a),(1,p 0xd9ab50b5a4a948388418420a),(4,p 0x366ad454841c420c),(2,p 0x4210)] ?_
  decide +kernel

theorem step180610 : Forces 14 118 17 [1,6,11,0,10,4,9,15,12,8,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180611 : Forces 14 118 17 [1,6,11,16,10,4,9,15,12,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 27 ?_
  decide +kernel

theorem step180612 : Forces 14 118 17 [1,6,11,0,10,4,9,15,12,8,16,2,3] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step173547 : Forces 14 118 16 [1,6,11,0,10,4,9,15,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step180610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173548 : Forces 14 118 16 [1,6,11,0,10,4,9,0,12,8,15,2,3] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step160387 : Forces 14 118 15 [1,6,11,0,10,4,9,0,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step173545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173547⟩, True.intro⟩, True.intro⟩, step173548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132253 : Forces 14 118 14 [1,6,11,0,10,4,9,0,12,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step160387
  decide +kernel

theorem step85337 : Forces 14 118 13 [1,6,11,0,10,4,9,0,12,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step132253
  decide +kernel

theorem step85338 : Forces 14 118 13 [1,6,11,0,10,4,9,0,0,8,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46825 : Forces 14 118 12 [1,6,11,0,10,4,9,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85336⟩, step85337⟩, True.intro⟩, step85338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46826 : Forces 14 118 12 [1,6,0,11,10,4,9,0,0,8,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad46d7290714830941442083c618830c2),(790,p 0xd9ab5154c841c420c24318818c2),(789,p 0x4a52)] ?_
  decide +kernel

theorem step46827 : Forces 14 118 12 [1,6,0,0,10,4,9,11,0,8,0,2,3] [] Required := by
  refine priced 9996 [(180,p 0x366ad46cd4a0524e29261492913c618830c2),(270,p 0x366ad46cc4a0524e29261292913c618830c2),(811,p 0x6cd5a8a92940d24318818c2),(901,p 0x94a418c6)] ?_
  decide +kernel

theorem step85339 : Forces 14 118 13 [1,6,0,0,10,4,9,0,11,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step85340 : Forces 14 118 13 [1,6,12,0,10,4,9,0,11,8,0,2,3] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step85341 : Forces 14 118 13 [1,6,0,12,10,4,9,0,11,8,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step85342 : Forces 14 118 13 [1,6,0,0,10,4,9,12,11,8,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step85343 : Forces 14 118 13 [1,6,0,0,10,4,9,0,11,8,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step46828 : Forces 14 118 12 [1,6,0,0,10,4,9,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step85339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85340⟩, step85341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85342⟩, True.intro⟩, True.intro⟩, step85343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46829 : Forces 14 118 12 [1,6,0,0,10,4,9,0,0,8,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25221 : Forces 14 118 11 [1,6,0,0,10,4,9,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step46824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46825⟩, step46826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46827⟩, step46828⟩, True.intro⟩, step46829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25222 : Forces 14 118 11 [1,6,0,0,0,4,9,10,0,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step46830 : Forces 14 118 12 [1,6,0,0,0,4,9,0,10,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step46831 : Forces 14 118 12 [1,6,11,0,0,4,9,0,10,8,0,2,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step46832 : Forces 14 118 12 [1,6,0,11,0,4,9,0,10,8,0,2,3] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692a520e290622394834518828c2),(233,p 0x366ad435692a520e25061e39482c418820c2),(232,p 0x366ad431692a520e25061e39482c418820c2),(233,p 0x366ad431692a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step85344 : Forces 14 118 13 [1,6,0,0,11,4,9,0,10,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step85345 : Forces 14 118 13 [1,6,12,0,11,4,9,0,10,8,0,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step85346 : Forces 14 118 13 [1,6,0,12,11,4,9,0,10,8,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step85347 : Forces 14 118 13 [1,6,0,0,11,4,9,12,10,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step85348 : Forces 14 118 13 [1,6,0,0,11,4,9,0,10,8,12,2,3] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step46833 : Forces 14 118 12 [1,6,0,0,11,4,9,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step85344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85345⟩, step85346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85347⟩, True.intro⟩, True.intro⟩, step85348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46834 : Forces 14 118 12 [1,6,0,0,0,4,9,11,10,8,0,2,3] [] Required := by
  refine priced 49 [(1,p 0x1b356a1ab48d5a05ace5513c618830c2),(4,p 0x6cd5a86ad244f2c418820c2)] ?_
  decide +kernel

theorem step46835 : Forces 14 118 12 [1,6,0,0,0,4,9,0,10,8,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25223 : Forces 14 118 11 [1,6,0,0,0,4,9,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step46830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46831⟩, step46832⟩, step46833⟩, True.intro⟩, True.intro⟩, step46834⟩, True.intro⟩, True.intro⟩, step46835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25224 : Forces 14 118 11 [1,6,0,0,0,4,9,0,0,8,10,2,3] [] Required := by
  refine priced 4 [(1,p 0xaa2420e3491c318818c2),(1,p 0x54842069218c6)] ?_
  decide +kernel

theorem step13301 : Forces 14 118 10 [1,6,0,0,0,4,9,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step25218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25219⟩, step25220⟩, step25221⟩, True.intro⟩, True.intro⟩, step25222⟩, step25223⟩, True.intro⟩, step25224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25225 : Forces 14 118 11 [1,6,0,0,0,4,0,9,0,8,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step46836 : Forces 14 118 12 [1,6,10,0,0,4,0,9,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step46837 : Forces 14 118 12 [1,6,10,11,0,4,0,9,0,8,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad46cc4a0a9473111ca40c51862883142),(869,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step85349 : Forces 14 118 13 [1,6,10,0,11,4,0,9,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step85350 : Forces 14 118 13 [1,6,10,12,11,4,0,9,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step85351 : Forces 14 118 13 [1,6,10,0,11,4,12,9,0,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step85352 : Forces 14 118 13 [1,6,10,0,11,4,0,9,12,8,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step85353 : Forces 14 118 13 [1,6,10,0,11,4,0,9,0,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46838 : Forces 14 118 12 [1,6,10,0,11,4,0,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85350⟩, True.intro⟩, True.intro⟩, step85351⟩, True.intro⟩, step85352⟩, True.intro⟩, step85353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85354 : Forces 14 118 13 [1,6,10,0,0,4,11,9,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step85355 : Forces 14 118 13 [1,6,10,12,0,4,11,9,0,8,0,2,3] [] Required := by
  refine priced 10002 [(196,p 0x1b356a365250292714931320a40e51862883142),(1373,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step85356 : Forces 14 118 13 [1,6,10,0,12,4,11,9,0,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step85357 : Forces 14 118 13 [1,6,10,0,0,4,11,9,12,8,0,2,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step85358 : Forces 14 118 13 [1,6,10,0,0,4,11,9,0,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46839 : Forces 14 118 12 [1,6,10,0,0,4,11,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85355⟩, step85356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85357⟩, True.intro⟩, step85358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85359 : Forces 14 118 13 [1,6,10,0,0,4,0,9,11,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step85360 : Forces 14 118 13 [1,6,10,12,0,4,0,9,11,8,0,2,3] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step85361 : Forces 14 118 13 [1,6,10,0,12,4,0,9,11,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step85362 : Forces 14 118 13 [1,6,10,0,0,4,12,9,11,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step85363 : Forces 14 118 13 [1,6,10,0,0,4,0,9,11,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46840 : Forces 14 118 12 [1,6,10,0,0,4,0,9,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step85359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85360⟩, step85361⟩, True.intro⟩, step85362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46841 : Forces 14 118 12 [1,6,10,0,0,4,0,9,0,8,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25226 : Forces 14 118 11 [1,6,10,0,0,4,0,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step46836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46837⟩, step46838⟩, True.intro⟩, step46839⟩, True.intro⟩, step46840⟩, True.intro⟩, step46841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25227 : Forces 14 118 11 [1,6,0,10,0,4,0,9,0,8,0,2,3] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d9a941524e622394834618830c2),(897,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step46842 : Forces 14 118 12 [1,6,0,0,10,4,0,9,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step85364 : Forces 14 118 13 [1,6,11,0,10,4,0,9,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step85365 : Forces 14 118 13 [1,6,11,12,10,4,0,9,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step132254 : Forces 14 118 14 [1,6,11,0,10,4,12,9,0,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132255 : Forces 14 118 14 [1,6,11,13,10,4,12,9,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step132256 : Forces 14 118 14 [1,6,11,0,10,4,12,9,13,8,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step132257 : Forces 14 118 14 [1,6,11,0,10,4,12,9,0,8,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step85366 : Forces 14 118 13 [1,6,11,0,10,4,12,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step132254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132256⟩, True.intro⟩, step132257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85367 : Forces 14 118 13 [1,6,11,0,10,4,0,9,12,8,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad63c73982108),(370,p 0x39ce)] ?_
  decide +kernel

theorem step85368 : Forces 14 118 13 [1,6,11,0,10,4,0,9,0,8,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46843 : Forces 14 118 12 [1,6,11,0,10,4,0,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85365⟩, True.intro⟩, True.intro⟩, step85366⟩, True.intro⟩, step85367⟩, True.intro⟩, step85368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46844 : Forces 14 118 12 [1,6,0,11,10,4,0,9,0,8,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x366ad46cc4a0a92730939441c834618830c2),(1,p 0x366ad46cb4a0a92730839441c834618830c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step85369 : Forces 14 118 13 [1,6,0,0,10,4,11,9,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step132258 : Forces 14 118 14 [1,6,12,0,10,4,11,9,0,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132259 : Forces 14 118 14 [1,6,12,13,10,4,11,9,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step132260 : Forces 14 118 14 [1,6,12,0,10,4,11,9,13,8,0,2,3] [] Required := by
  refine priced 42 [(3,p 0x1b356a1ab48d5a078c41862083102),(1,p 0x1b356a162106)] ?_
  decide +kernel

theorem step132261 : Forces 14 118 14 [1,6,12,0,10,4,11,9,0,8,13,2,3] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step85370 : Forces 14 118 13 [1,6,12,0,10,4,11,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step132258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132260⟩, True.intro⟩, step132261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85371 : Forces 14 118 13 [1,6,0,12,10,4,11,9,0,8,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step85372 : Forces 14 118 13 [1,6,0,0,10,4,11,9,12,8,0,2,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step85373 : Forces 14 118 13 [1,6,0,0,10,4,11,9,0,8,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step46845 : Forces 14 118 12 [1,6,0,0,10,4,11,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step85369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85370⟩, step85371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85372⟩, True.intro⟩, step85373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46846 : Forces 14 118 12 [1,6,0,0,10,4,0,9,11,8,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step46847 : Forces 14 118 12 [1,6,0,0,10,4,0,9,0,8,11,2,3] [] Required := by
  refine priced 5 [(1,p 0xa92941120e60e728d24318818c2),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step25228 : Forces 14 118 11 [1,6,0,0,10,4,0,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step46842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46843⟩, step46844⟩, True.intro⟩, True.intro⟩, step46845⟩, True.intro⟩, step46846⟩, True.intro⟩, step46847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25229 : Forces 14 118 11 [1,6,0,0,0,4,10,9,0,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step25230 : Forces 14 118 11 [1,6,0,0,0,4,0,9,10,8,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step25231 : Forces 14 118 11 [1,6,0,0,0,4,0,9,0,8,10,2,3] [] Required := by
  refine priced 10001 [(667,p 0x1929282641cc3cd24418820c2),(333,p 0x1529282641cc3cd24418820c2),(667,p 0x1529282241cc3cd24318818c2),(333,p 0x1525281e39cc34d24318818c2)] ?_
  decide +kernel

theorem step13302 : Forces 14 118 10 [1,6,0,0,0,4,0,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step25225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25226⟩, step25227⟩, step25228⟩, True.intro⟩, step25229⟩, True.intro⟩, step25230⟩, True.intro⟩, step25231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25232 : Forces 14 118 11 [1,6,0,0,0,4,0,0,9,8,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step25233 : Forces 14 118 11 [1,6,10,0,0,4,0,0,9,8,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step25234 : Forces 14 118 11 [1,6,0,10,0,4,0,0,9,8,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x6cd5a86ad265528e622394834618830c2),(278,p 0x6cd5a86ad255528e622394834518828c2),(555,p 0x6cd5a862d255324e61e31482c418820c2)] ?_
  decide +kernel

theorem step46848 : Forces 14 118 12 [1,6,0,0,10,4,0,0,9,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step46849 : Forces 14 118 12 [1,6,11,0,10,4,0,0,9,8,0,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step46850 : Forces 14 118 12 [1,6,0,11,10,4,0,0,9,8,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step85374 : Forces 14 118 13 [1,6,0,0,10,4,11,0,9,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step85375 : Forces 14 118 13 [1,6,12,0,10,4,11,0,9,8,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x1b356a1ab499290714830941478c41862083102),(715,p 0x1ab5884202108)] ?_
  decide +kernel

theorem step85376 : Forces 14 118 13 [1,6,0,12,10,4,11,0,9,8,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step85377 : Forces 14 118 13 [1,6,0,0,10,4,11,12,9,8,0,2,3] [] Required := by
  refine priced 9997 [(645,p 0x6cd5a86ad2356818b3913c618830c2),(161,p 0xd9ab50b1c318818c2)] ?_
  decide +kernel

theorem step85378 : Forces 14 118 13 [1,6,0,0,10,4,11,0,9,8,12,2,3] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step46851 : Forces 14 118 12 [1,6,0,0,10,4,11,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step85374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85375⟩, step85376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85377⟩, True.intro⟩, True.intro⟩, step85378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46852 : Forces 14 118 12 [1,6,0,0,10,4,0,11,9,8,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step46853 : Forces 14 118 12 [1,6,0,0,10,4,0,0,9,8,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step25235 : Forces 14 118 11 [1,6,0,0,10,4,0,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step46848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46849⟩, step46850⟩, True.intro⟩, True.intro⟩, step46851⟩, step46852⟩, True.intro⟩, True.intro⟩, step46853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46854 : Forces 14 118 12 [1,6,0,0,0,4,10,0,9,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step46855 : Forces 14 118 12 [1,6,11,0,0,4,10,0,9,8,0,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step46856 : Forces 14 118 12 [1,6,0,11,0,4,10,0,9,8,0,2,3] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692a520e290622394834518828c2),(233,p 0x366ad435692a520e25061e39482c418820c2),(232,p 0x366ad431692a520e25061e39482c418820c2),(233,p 0x366ad431692a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step85379 : Forces 14 118 13 [1,6,0,0,11,4,10,0,9,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step132262 : Forces 14 118 14 [1,6,12,0,11,4,10,0,9,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step132263 : Forces 14 118 14 [1,6,12,13,11,4,10,0,9,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step132264 : Forces 14 118 14 [1,6,12,0,11,4,10,13,9,8,0,2,3] [] Required := by
  refine priced 42 [(3,p 0x1b356a1ab48d5a078c41862083102),(1,p 0x1b356a162106)] ?_
  decide +kernel

theorem step132265 : Forces 14 118 14 [1,6,12,0,11,4,10,0,9,8,13,2,3] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step85380 : Forces 14 118 13 [1,6,12,0,11,4,10,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step132262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132264⟩, True.intro⟩, True.intro⟩, step132265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85381 : Forces 14 118 13 [1,6,0,12,11,4,10,0,9,8,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step85382 : Forces 14 118 13 [1,6,0,0,11,4,10,12,9,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step85383 : Forces 14 118 13 [1,6,0,0,11,4,10,0,9,8,12,2,3] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step46857 : Forces 14 118 12 [1,6,0,0,11,4,10,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step85379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85380⟩, step85381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85382⟩, True.intro⟩, True.intro⟩, step85383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46858 : Forces 14 118 12 [1,6,0,0,0,4,10,11,9,8,0,2,3] [] Required := by
  refine priced 49 [(1,p 0x1b356a1ab48d5a05ace5513c618830c2),(4,p 0x6cd5a86ad244f2c418820c2)] ?_
  decide +kernel

theorem step46859 : Forces 14 118 12 [1,6,0,0,0,4,10,0,9,8,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step25236 : Forces 14 118 11 [1,6,0,0,0,4,10,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step46854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46855⟩, step46856⟩, step46857⟩, True.intro⟩, True.intro⟩, step46858⟩, True.intro⟩, True.intro⟩, step46859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25237 : Forces 14 118 11 [1,6,0,0,0,4,0,10,9,8,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step25238 : Forces 14 118 11 [1,6,0,0,0,4,0,0,9,8,10,2,3] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step13303 : Forces 14 118 10 [1,6,0,0,0,4,0,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step25232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25233⟩, step25234⟩, step25235⟩, True.intro⟩, step25236⟩, step25237⟩, True.intro⟩, True.intro⟩, step25238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13304 : Forces 14 118 10 [1,6,0,0,0,4,0,0,0,8,9,2,3] [] Required := by
  refine priced 10000 [(1333,p 0x369a241cc3cd24418820c2),(667,p 0x2a8a239cc34b1c318818c2),(667,p 0x1344f1ce61a2108)] ?_
  decide +kernel

theorem step6296 : Forces 14 118 9 [1,6,0,0,0,4,0,0,0,0,8,2,3] [] Required := by
  refine priced 10001 [(714,p 0xdb2aa641cc3cd24418820c2),(715,p 0xdaa9a241cc34d24318818c2),(714,p 0x55344739c69218c6),(2143,p 0x1344739c59218c6)] ?_
  decide +kernel

theorem step2693 : Forces 14 118 8 [1,0,6,0,0,4,0,0,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db6baa49cc44f1883162882),(2,p 0x36daaaa641cc3cd1083122082),(2,p 0xdaa9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
