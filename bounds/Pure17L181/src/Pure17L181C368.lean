import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step78783 : Forces 17 181 15 [1,3,8,0,13,0,6,0,0,9,0,0,10,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8cb25a0e54931478c41862083102),(4,p 0x10a0e6a184d5a8cae5a0e54831478c41862083102),(12,p 0x10a0e6a174d5a8cae520e4c831478c41852082902),(8,p 0x10a0e69b64c5a8baa4a0e44731458841842082102),(4,p 0x20e71964b5a8aa2420e3c63142108),(2,p 0x839c64b5ac99084063182108)] ?_
  decide +kernel

theorem step78784 : Forces 17 181 15 [1,3,8,14,13,0,6,0,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x8507350c26ad46592d072a498a1cc40c61863083182),(4,p 0x8507350c26ad46572d072a418a1cc40c61863083182),(12,p 0x2141cd42e9ab5195ca41c99062873103186),(8,p 0x850734db262d45d5250722398a),(4,p 0x10738cb25ad455121071e318a),(2,p 0x41ce325ad64c8420318c)] ?_
  decide +kernel

theorem step98574 : Forces 17 181 16 [1,3,8,0,13,14,6,0,0,9,0,0,10,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad46592d0714830941478c41862083102),(4,p 0x8507350c26ad46572d0714830841478c41862083102),(12,p 0x8507350ba6ad4657290712830841478c41852082902),(8,p 0x42839a6d9316a2ea92838841858841842082102),(4,p 0x41ce32c96b51544841c2108),(2,p 0x41ce325ad64c84202108)] ?_
  decide +kernel

theorem step98575 : Forces 17 181 16 [1,3,8,15,13,14,6,0,0,9,0,0,10,0,5,2] [] Required := by
  refine collision 0 4 4 6 27 ?_
  decide +kernel

theorem step98576 : Forces 17 181 16 [1,3,8,0,13,14,6,15,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141cd42d9ab517292814938949868a41852082902)] ?_
  decide +kernel

theorem step124038 : Forces 17 181 17 [1,3,8,0,13,14,6,0,15,9,0,0,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d0714830941478c41862083102),(4,p 0x42839a861356a18b4972d0714830841478c41862083102),(12,p 0x42839a85d356a18b497290712830841478c41852082902),(8,p 0x2141cd36c98b50b5a4a92838841858841842082102),(4,p 0x10738cb25ad444841c2108),(2,p 0x10738c96b5884202108)] ?_
  decide +kernel

theorem step124039 : Forces 17 181 17 [1,3,8,16,13,14,6,0,15,9,0,0,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step124040 : Forces 17 181 17 [1,3,8,0,13,14,6,16,15,9,0,0,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141cd42d9ab50b5a468a41852082902)] ?_
  decide +kernel

theorem step152465 : Forces 17 181 18 [1,3,8,0,13,14,6,0,15,9,16,0,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d0714830941478c41862083102),(4,p 0x2141cd428316358a18c4972d0714830841478c41862083102),(12,p 0x2141cd427316358a18c497290712830841478c41852082902),(8,p 0x850734d98c58c628a92838841858841842082102),(4,p 0x41ce32631644841c2108),(2,p 0x41ce18c6084202108)] ?_
  decide +kernel

theorem step152466 : Forces 17 181 18 [1,3,8,17,13,14,6,0,15,9,16,0,10,0,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step171043 : Forces 17 181 19 [1,3,8,0,13,14,6,17,15,9,16,0,10,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c48c62078c41862083102),(4,p 0x10a0e6a1418b1ac50c62478c41862083102),(12,p 0x10a0e6a1398b1ac50c62478c41852082902),(8,p 0x850734d98c58c62858841842082102),(4,p 0x839c64c62c2108),(2,p 0x20e70c6302108)] ?_
  decide +kernel

theorem step171044 : Forces 17 181 19 [1,3,8,18,13,14,6,17,15,9,16,0,10,0,5,2] [] Required := by
  refine collision 0 6 7 11 57 ?_
  decide +kernel

theorem step176811 : Forces 17 181 20 [1,3,8,0,13,14,6,17,15,9,16,18,10,0,5,2] [19] Required := by
  refine priced 282 [(8,p 0x2141cd20e61072c78c41862083102),(12,p 0x2141cd20e60e72c78c41852082902),(8,p 0x85073458841842082102),(6,p 0x107382108)] ?_
  decide +kernel

theorem step176812 : Forces 17 181 20 [1,3,8,19,13,14,6,17,15,9,16,18,10,0,5,2] [] Required := by
  refine collision 0 5 10 13 44 ?_
  decide +kernel

theorem step176813 : Forces 17 181 20 [1,3,8,0,13,14,6,17,15,9,16,18,10,19,5,2] [] Required := by
  refine collision 8 10 13 15 24 ?_
  decide +kernel

theorem step171045 : Forces 17 181 19 [1,3,8,0,13,14,6,17,15,9,16,18,10,0,5,2] [] Required := by
  refine splitGap ?_ step176811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171046 : Forces 17 181 19 [1,3,8,0,13,14,6,17,15,9,16,0,10,18,5,2] [] Required := by
  refine collision 9 11 13 16 25 ?_
  decide +kernel

theorem step152467 : Forces 17 181 18 [1,3,8,0,13,14,6,17,15,9,16,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step171043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171045⟩, True.intro⟩, step171046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152468 : Forces 17 181 18 [1,3,8,0,13,14,6,0,15,9,16,17,10,0,5,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step152469 : Forces 17 181 18 [1,3,8,0,13,14,6,0,15,9,16,0,10,17,5,2] [] Required := by
  refine collision 8 10 13 16 24 ?_
  decide +kernel

theorem step124041 : Forces 17 181 17 [1,3,8,0,13,14,6,0,15,9,16,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step152465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152467⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152468⟩, True.intro⟩, step152469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124042 : Forces 17 181 17 [1,3,8,0,13,14,6,0,15,9,0,16,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141cd20e61b356a16b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step124043 : Forces 17 181 17 [1,3,8,0,13,14,6,0,15,9,0,0,10,16,5,2] [] Required := by
  refine collision 4 7 12 16 33 ?_
  decide +kernel

theorem step98577 : Forces 17 181 16 [1,3,8,0,13,14,6,0,15,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step124038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124040⟩, True.intro⟩, True.intro⟩, step124041⟩, step124042⟩, True.intro⟩, step124043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124044 : Forces 17 181 17 [1,3,8,0,13,14,6,0,0,9,15,0,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d0714830941478c41862083102),(4,p 0x42839a85062c6b146572d0714830841478c41862083102),(12,p 0x42839a84e62c6b14657290712830841478c41852082902),(8,p 0x2141cd366316318a2ea92838841858841842082102),(4,p 0x10738c98c59544841c2108),(2,p 0x1073863184c84202108)] ?_
  decide +kernel

theorem step124045 : Forces 17 181 17 [1,3,8,16,13,14,6,0,0,9,15,0,10,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step152470 : Forces 17 181 18 [1,3,8,0,13,14,6,16,0,9,15,0,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step152471 : Forces 17 181 18 [1,3,8,17,13,14,6,16,0,9,15,0,10,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac519312816938a4984a4a),(4,p 0x8507350a0c58d628c96940b49c524c),(12,p 0x85073509cc58d628c96940a49c4a4c),(8,p 0x42839a6cc62c63145ca4a04a4e),(4,p 0x839c64c62c5252),(2,p 0x20e70c6304a52)] ?_
  decide +kernel

theorem step152472 : Forces 17 181 18 [1,3,8,0,13,14,6,16,17,9,15,0,10,0,5,2] [] Required := by
  refine collision 4 7 7 9 33 ?_
  decide +kernel

theorem step152473 : Forces 17 181 18 [1,3,8,0,13,14,6,16,0,9,15,17,10,0,5,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step152474 : Forces 17 181 18 [1,3,8,0,13,14,6,16,0,9,15,0,10,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step124046 : Forces 17 181 17 [1,3,8,0,13,14,6,16,0,9,15,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step152470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152472⟩, True.intro⟩, True.intro⟩, step152473⟩, True.intro⟩, step152474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152475 : Forces 17 181 18 [1,3,8,0,13,14,6,0,16,9,15,0,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d0714830941478c41862083102),(4,p 0x2141cd428316358a18c4972d0714830841478c41862083102),(12,p 0x2141cd427316358a18c497290712830841478c41852082902),(8,p 0x850734d98c58c628a92838841858841842082102),(4,p 0x41ce32631644841c2108),(2,p 0x41ce18c6084202108)] ?_
  decide +kernel

theorem step152476 : Forces 17 181 18 [1,3,8,17,13,14,6,0,16,9,15,0,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step152477 : Forces 17 181 18 [1,3,8,0,13,14,6,17,16,9,15,0,10,0,5,2] [] Required := by
  refine collision 4 7 7 9 33 ?_
  decide +kernel

theorem step152478 : Forces 17 181 18 [1,3,8,0,13,14,6,0,16,9,15,17,10,0,5,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step152479 : Forces 17 181 18 [1,3,8,0,13,14,6,0,16,9,15,0,10,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step124047 : Forces 17 181 17 [1,3,8,0,13,14,6,0,16,9,15,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step152475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152478⟩, True.intro⟩, step152479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124048 : Forces 17 181 17 [1,3,8,0,13,14,6,0,0,9,15,16,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141cd20e61072c7b946d72d0714830941478e41872083902),(2,p 0x39ce264210)] ?_
  decide +kernel

theorem step124049 : Forces 17 181 17 [1,3,8,0,13,14,6,0,0,9,15,0,10,16,5,2] [] Required := by
  refine collision 4 7 12 16 33 ?_
  decide +kernel

theorem step98578 : Forces 17 181 16 [1,3,8,0,13,14,6,0,0,9,15,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step124044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124046⟩, step124047⟩, True.intro⟩, True.intro⟩, step124048⟩, True.intro⟩, step124049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98579 : Forces 17 181 16 [1,3,8,0,13,14,6,0,0,9,0,15,10,0,5,2] [] Required := by
  refine priced 9996 [(203,p 0x42839a41cc4282d46d9310716830a41488e41872083902),(67,p 0x42839a41cc4282d46d92d0714830a41478e41872083902),(608,p 0x42839a41cc366ad45d5290710830841468a41852082902),(473,p 0x739c2d6b264210)] ?_
  decide +kernel

theorem step98580 : Forces 17 181 16 [1,3,8,0,13,14,6,0,0,9,0,0,10,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step78785 : Forces 17 181 15 [1,3,8,0,13,14,6,0,0,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step98574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98576⟩, step98577⟩, True.intro⟩, step98578⟩, step98579⟩, True.intro⟩, step98580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78786 : Forces 17 181 15 [1,3,8,0,13,0,6,14,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x8507350b66ad45ca4a0524e4c831468a41852082902),(1,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step98581 : Forces 17 181 16 [1,3,8,0,13,0,6,0,14,9,0,0,10,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step98582 : Forces 17 181 16 [1,3,8,15,13,0,6,0,14,9,0,0,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step124050 : Forces 17 181 17 [1,3,8,0,13,15,6,0,14,9,0,0,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d0714830941478c41862083102),(4,p 0x42839a861356a18b4972d0714830841478c41862083102),(12,p 0x42839a85d356a18b497290712830841478c41852082902),(8,p 0x2141cd36c98b50b5a4a92838841858841842082102),(4,p 0x10738cb25ad444841c2108),(2,p 0x10738c96b5884202108)] ?_
  decide +kernel

theorem step124051 : Forces 17 181 17 [1,3,8,16,13,15,6,0,14,9,0,0,10,0,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step124052 : Forces 17 181 17 [1,3,8,0,13,15,6,16,14,9,0,0,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141cd42d9ab50b5a468a41852082902)] ?_
  decide +kernel

theorem step152480 : Forces 17 181 18 [1,3,8,0,13,15,6,0,14,9,16,0,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d0714830941478c41862083102),(4,p 0x2141cd428316358a18c4972d0714830841478c41862083102),(12,p 0x2141cd427316358a18c497290712830841478c41852082902),(8,p 0x850734d98c58c628a92838841858841842082102),(4,p 0x41ce32631644841c2108),(2,p 0x41ce18c6084202108)] ?_
  decide +kernel

theorem step152481 : Forces 17 181 18 [1,3,8,17,13,15,6,0,14,9,16,0,10,0,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step152482 : Forces 17 181 18 [1,3,8,0,13,15,6,17,14,9,16,0,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step171047 : Forces 17 181 19 [1,3,8,0,13,15,6,0,14,9,16,17,10,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e5992d0714830941478c41862083102),(4,p 0x42839a41cc20e5972d0714830841478c41862083102),(12,p 0x42839a41cc1ce597290712830841478c41852082902),(8,p 0x850734a92838841858841842082102),(4,p 0x839c44841c2108),(2,p 0x20e7084202108)] ?_
  decide +kernel

theorem step171048 : Forces 17 181 19 [1,3,8,18,13,15,6,0,14,9,16,17,10,0,5,2] [] Required := by
  refine collision 0 5 10 13 43 ?_
  decide +kernel

theorem step171049 : Forces 17 181 19 [1,3,8,0,13,15,6,18,14,9,16,17,10,0,5,2] [] Required := by
  refine collision 4 8 9 13 52 ?_
  decide +kernel

theorem step171050 : Forces 17 181 19 [1,3,8,0,13,15,6,0,14,9,16,17,10,18,5,2] [] Required := by
  refine collision 9 11 13 16 25 ?_
  decide +kernel

theorem step152483 : Forces 17 181 18 [1,3,8,0,13,15,6,0,14,9,16,17,10,0,5,2] [] Required := by
  refine splitGap ?_ step171047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152484 : Forces 17 181 18 [1,3,8,0,13,15,6,0,14,9,16,0,10,17,5,2] [] Required := by
  refine collision 4 7 12 16 34 ?_
  decide +kernel

theorem step124053 : Forces 17 181 17 [1,3,8,0,13,15,6,0,14,9,16,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step152480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152483⟩, True.intro⟩, step152484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124054 : Forces 17 181 17 [1,3,8,0,13,15,6,0,14,9,0,16,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141cd20e61b356a16b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step124055 : Forces 17 181 17 [1,3,8,0,13,15,6,0,14,9,0,0,10,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step98583 : Forces 17 181 16 [1,3,8,0,13,15,6,0,14,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step124050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124052⟩, True.intro⟩, True.intro⟩, step124053⟩, step124054⟩, True.intro⟩, step124055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98584 : Forces 17 181 16 [1,3,8,0,13,0,6,15,14,9,0,0,10,0,5,2] [] Required := by
  refine priced 10000 [(172,p 0x42839a861396a1ab48c5a05ace54a31478e41872083902),(518,p 0x2141cd42d9ab50c5a45ad04c831468a41852082902),(517,p 0x10a0e69b64c5a85ad244731458841842082102)] ?_
  decide +kernel

theorem step124056 : Forces 17 181 17 [1,3,8,0,13,0,6,0,14,9,15,0,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step124057 : Forces 17 181 17 [1,3,8,16,13,0,6,0,14,9,15,0,10,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step152485 : Forces 17 181 18 [1,3,8,0,13,16,6,0,14,9,15,0,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d0714830941478c41862083102),(4,p 0x2141cd428316358a18c4972d0714830841478c41862083102),(12,p 0x2141cd427316358a18c497290712830841478c41852082902),(8,p 0x850734d98c58c628a92838841858841842082102),(4,p 0x41ce32631644841c2108),(2,p 0x41ce18c6084202108)] ?_
  decide +kernel

theorem step152486 : Forces 17 181 18 [1,3,8,17,13,16,6,0,14,9,15,0,10,0,5,2] [] Required := by
  refine collision 2 5 8 11 38 ?_
  decide +kernel

theorem step152487 : Forces 17 181 18 [1,3,8,0,13,16,6,17,14,9,15,0,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step171051 : Forces 17 181 19 [1,3,8,0,13,16,6,0,14,9,15,17,10,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e5992d0714830941478c41862083102),(4,p 0x42839a41cc20e5972d0714830841478c41862083102),(12,p 0x42839a41cc1ce597290712830841478c41852082902),(8,p 0x850734a92838841858841842082102),(4,p 0x839c44841c2108),(2,p 0x20e7084202108)] ?_
  decide +kernel

theorem step171052 : Forces 17 181 19 [1,3,8,18,13,16,6,0,14,9,15,17,10,0,5,2] [] Required := by
  refine collision 1 5 10 13 42 ?_
  decide +kernel

theorem step171053 : Forces 17 181 19 [1,3,8,0,13,16,6,18,14,9,15,17,10,0,5,2] [] Required := by
  refine collision 7 9 10 12 32 ?_
  decide +kernel

theorem step171054 : Forces 17 181 19 [1,3,8,0,13,16,6,0,14,9,15,17,10,18,5,2] [] Required := by
  refine collision 8 10 13 15 23 ?_
  decide +kernel

theorem step152488 : Forces 17 181 18 [1,3,8,0,13,16,6,0,14,9,15,17,10,0,5,2] [] Required := by
  refine splitGap ?_ step171051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152489 : Forces 17 181 18 [1,3,8,0,13,16,6,0,14,9,15,0,10,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step124058 : Forces 17 181 17 [1,3,8,0,13,16,6,0,14,9,15,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step152485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152488⟩, True.intro⟩, step152489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124059 : Forces 17 181 17 [1,3,8,0,13,0,6,16,14,9,15,0,10,0,5,2] [] Required := by
  refine priced 10002 [(635,p 0x85073509ac58d62863124c831468a41852082902),(159,p 0x42839a74d62c631444731468a41852082902),(317,p 0x42839a74d62c631444731458a41842082102),(159,p 0x42839a6cd62c631444731458a41842082102)] ?_
  decide +kernel

theorem step124060 : Forces 17 181 17 [1,3,8,0,13,0,6,0,14,9,15,16,10,0,5,2] [] Required := by
  refine priced 34 [(2,p 0x42839a41cc2e520e4c831468a41852082902),(1,p 0x42839a41cc2a520e44731458a41852082902),(1,p 0x42839a39cc2a520e44731458a41852082902)] ?_
  decide +kernel

theorem step124061 : Forces 17 181 17 [1,3,8,0,13,0,6,0,14,9,15,0,10,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step98585 : Forces 17 181 16 [1,3,8,0,13,0,6,0,14,9,15,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step124056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124057⟩, True.intro⟩, step124058⟩, True.intro⟩, step124059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124060⟩, True.intro⟩, step124061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98586 : Forces 17 181 16 [1,3,8,0,13,0,6,0,14,9,0,15,10,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x42839a41cc366ad431692e520e4c831478c41852082902),(1,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(2,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step98587 : Forces 17 181 16 [1,3,8,0,13,0,6,0,14,9,0,0,10,15,5,2] [] Required := by
  refine priced 13 [(1,p 0x10b66ad42d692a520e44731458a41852082902),(1,p 0xdb262d42d692a4a0e44731458841842082102)] ?_
  decide +kernel

theorem step78787 : Forces 17 181 15 [1,3,8,0,13,0,6,0,14,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step98581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98582⟩, True.intro⟩, step98583⟩, True.intro⟩, step98584⟩, True.intro⟩, True.intro⟩, step98585⟩, step98586⟩, True.intro⟩, step98587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98588 : Forces 17 181 16 [1,3,8,0,13,0,6,0,0,9,14,0,10,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step98589 : Forces 17 181 16 [1,3,8,15,13,0,6,0,0,9,14,0,10,0,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step124062 : Forces 17 181 17 [1,3,8,0,13,15,6,0,0,9,14,0,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d0714830941478c41862083102),(4,p 0x42839a85062c6b146572d0714830841478c41862083102),(12,p 0x42839a84e62c6b14657290712830841478c41852082902),(8,p 0x2141cd366316318a2ea92838841858841842082102),(4,p 0x10738c98c59544841c2108),(2,p 0x1073863184c84202108)] ?_
  decide +kernel

theorem step124063 : Forces 17 181 17 [1,3,8,16,13,15,6,0,0,9,14,0,10,0,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step152490 : Forces 17 181 18 [1,3,8,0,13,15,6,16,0,9,14,0,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step152491 : Forces 17 181 18 [1,3,8,17,13,15,6,16,0,9,14,0,10,0,5,2] [] Required := by
  refine collision 1 4 4 6 28 ?_
  decide +kernel

theorem step171055 : Forces 17 181 19 [1,3,8,0,13,15,6,16,17,9,14,0,10,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c48c62078c41862083102),(4,p 0x10a0e6a1418b1ac50c62478c41862083102),(12,p 0x10a0e6a1398b1ac50c62478c41852082902),(8,p 0x850734d98c58c62858841842082102),(4,p 0x839c64c62c2108),(2,p 0x20e70c6302108)] ?_
  decide +kernel

theorem step171056 : Forces 17 181 19 [1,3,8,18,13,15,6,16,17,9,14,0,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step171057 : Forces 17 181 19 [1,3,8,0,13,15,6,16,17,9,14,18,10,0,5,2] [] Required := by
  refine collision 4 6 11 13 28 ?_
  decide +kernel

theorem step171058 : Forces 17 181 19 [1,3,8,0,13,15,6,16,17,9,14,0,10,18,5,2] [] Required := by
  refine collision 9 11 13 15 23 ?_
  decide +kernel

theorem step152492 : Forces 17 181 18 [1,3,8,0,13,15,6,16,17,9,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step171055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171057⟩, True.intro⟩, step171058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152493 : Forces 17 181 18 [1,3,8,0,13,15,6,16,0,9,14,17,10,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step152494 : Forces 17 181 18 [1,3,8,0,13,15,6,16,0,9,14,0,10,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step124064 : Forces 17 181 17 [1,3,8,0,13,15,6,16,0,9,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step152490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152492⟩, True.intro⟩, True.intro⟩, step152493⟩, True.intro⟩, step152494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152495 : Forces 17 181 18 [1,3,8,0,13,15,6,0,16,9,14,0,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d0714830941478c41862083102),(4,p 0x2141cd428316358a18c4972d0714830841478c41862083102),(12,p 0x2141cd427316358a18c497290712830841478c41852082902),(8,p 0x850734d98c58c628a92838841858841842082102),(4,p 0x41ce32631644841c2108),(2,p 0x41ce18c6084202108)] ?_
  decide +kernel

theorem step152496 : Forces 17 181 18 [1,3,8,17,13,15,6,0,16,9,14,0,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step152497 : Forces 17 181 18 [1,3,8,0,13,15,6,17,16,9,14,0,10,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step152498 : Forces 17 181 18 [1,3,8,0,13,15,6,0,16,9,14,17,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x850734839841cb1ce5172d0714830941478e41872083902),(3,p 0xe7384210)] ?_
  decide +kernel

theorem step152499 : Forces 17 181 18 [1,3,8,0,13,15,6,0,16,9,14,0,10,17,5,2] [] Required := by
  refine collision 4 7 12 16 34 ?_
  decide +kernel

theorem step124065 : Forces 17 181 17 [1,3,8,0,13,15,6,0,16,9,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step152495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152498⟩, True.intro⟩, step152499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124066 : Forces 17 181 17 [1,3,8,0,13,15,6,0,0,9,14,16,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141cd20e61072c7b946d72d0714830941478e41872083902),(2,p 0x39ce264210)] ?_
  decide +kernel

theorem step124067 : Forces 17 181 17 [1,3,8,0,13,15,6,0,0,9,14,0,10,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step98590 : Forces 17 181 16 [1,3,8,0,13,15,6,0,0,9,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step124062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124064⟩, step124065⟩, True.intro⟩, True.intro⟩, step124066⟩, True.intro⟩, step124067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98591 : Forces 17 181 16 [1,3,8,0,13,0,6,15,0,9,14,0,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x42839a84d62c6b145cb4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step124068 : Forces 17 181 17 [1,3,8,0,13,0,6,0,15,9,14,0,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step124069 : Forces 17 181 17 [1,3,8,16,13,0,6,0,15,9,14,0,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step152500 : Forces 17 181 18 [1,3,8,0,13,16,6,0,15,9,14,0,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d0714830941478c41862083102),(4,p 0x2141cd428316358a18c4972d0714830841478c41862083102),(12,p 0x2141cd427316358a18c497290712830841478c41852082902),(8,p 0x850734d98c58c628a92838841858841842082102),(4,p 0x41ce32631644841c2108),(2,p 0x41ce18c6084202108)] ?_
  decide +kernel

theorem step152501 : Forces 17 181 18 [1,3,8,17,13,16,6,0,15,9,14,0,10,0,5,2] [] Required := by
  refine collision 2 5 8 11 38 ?_
  decide +kernel

theorem step152502 : Forces 17 181 18 [1,3,8,0,13,16,6,17,15,9,14,0,10,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step171059 : Forces 17 181 19 [1,3,8,0,13,16,6,0,15,9,14,17,10,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e5992d0714830941478c41862083102),(4,p 0x42839a41cc20e5972d0714830841478c41862083102),(12,p 0x42839a41cc1ce597290712830841478c41852082902),(8,p 0x850734a92838841858841842082102),(4,p 0x839c44841c2108),(2,p 0x20e7084202108)] ?_
  decide +kernel

theorem step171060 : Forces 17 181 19 [1,3,8,18,13,16,6,0,15,9,14,17,10,0,5,2] [] Required := by
  refine collision 3 5 10 12 31 ?_
  decide +kernel

theorem step171061 : Forces 17 181 19 [1,3,8,0,13,16,6,18,15,9,14,17,10,0,5,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step171062 : Forces 17 181 19 [1,3,8,0,13,16,6,0,15,9,14,17,10,18,5,2] [] Required := by
  refine collision 9 11 13 15 23 ?_
  decide +kernel

theorem step152503 : Forces 17 181 18 [1,3,8,0,13,16,6,0,15,9,14,17,10,0,5,2] [] Required := by
  refine splitGap ?_ step171059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152504 : Forces 17 181 18 [1,3,8,0,13,16,6,0,15,9,14,0,10,17,5,2] [] Required := by
  refine collision 8 10 13 16 24 ?_
  decide +kernel

theorem step124070 : Forces 17 181 17 [1,3,8,0,13,16,6,0,15,9,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step152500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152503⟩, True.intro⟩, step152504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124071 : Forces 17 181 17 [1,3,8,0,13,0,6,16,15,9,14,0,10,0,5,2] [] Required := by
  refine priced 10002 [(635,p 0x85073509ac58d62863124c831468a41852082902),(159,p 0x42839a74d62c631444731468a41852082902),(317,p 0x42839a74d62c631444731458a41842082102),(159,p 0x42839a6cd62c631444731458a41842082102)] ?_
  decide +kernel

theorem step124072 : Forces 17 181 17 [1,3,8,0,13,0,6,0,15,9,14,16,10,0,5,2] [] Required := by
  refine priced 34 [(2,p 0x42839a41cc2e520e4c831468a41852082902),(1,p 0x42839a41cc2a520e44731458a41852082902),(1,p 0x42839a39cc2a520e44731458a41852082902)] ?_
  decide +kernel

theorem step124073 : Forces 17 181 17 [1,3,8,0,13,0,6,0,15,9,14,0,10,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step98592 : Forces 17 181 16 [1,3,8,0,13,0,6,0,15,9,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step124068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124069⟩, True.intro⟩, step124070⟩, True.intro⟩, step124071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124072⟩, True.intro⟩, step124073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98593 : Forces 17 181 16 [1,3,8,0,13,0,6,0,0,9,14,15,10,0,5,2] [] Required := by
  refine priced 10003 [(286,p 0x42839a41cc20e590728db2620e54a31488e41872083902),(571,p 0x10a0e690730caa520e44831468a41852082902),(572,p 0x739c4c8420318c)] ?_
  decide +kernel

theorem step98594 : Forces 17 181 16 [1,3,8,0,13,0,6,0,0,9,14,0,10,15,5,2] [] Required := by
  refine priced 8 [(1,p 0xe9ac58c628baa4a0e44731458a41852082902),(2,p 0x63184c8420318c)] ?_
  decide +kernel

theorem step78788 : Forces 17 181 15 [1,3,8,0,13,0,6,0,0,9,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step98588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98589⟩, True.intro⟩, step98590⟩, True.intro⟩, step98591⟩, step98592⟩, True.intro⟩, True.intro⟩, step98593⟩, True.intro⟩, step98594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78789 : Forces 17 181 15 [1,3,8,0,13,0,6,0,0,9,0,14,10,0,5,2] [] Required := by
  refine priced 9995 [(101,p 0x85073483988505a8db25a0e54a31488e41872083902),(67,p 0x85073483988505a8db25a0e54931488e41872083902),(100,p 0x850734839884f5a8db25a0e54931488e41872083902),(202,p 0x85073483986cd5a8cae520e4c831468a41852082902),(402,p 0x85073483986cd5a8baa520e44831468a41852082902),(638,p 0xe7385ad64c8420318c)] ?_
  decide +kernel

theorem step78790 : Forces 17 181 15 [1,3,8,0,13,0,6,0,0,9,0,0,10,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d6cc5a8baa4a0e44731468a41852082902),(3,p 0x325ad64c8420318c)] ?_
  decide +kernel

theorem step61913 : Forces 17 181 14 [1,3,8,0,13,0,6,0,0,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step78783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78784⟩, True.intro⟩, step78785⟩, True.intro⟩, step78786⟩, step78787⟩, True.intro⟩, step78788⟩, step78789⟩, True.intro⟩, step78790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78791 : Forces 17 181 15 [1,3,8,0,0,13,6,0,0,9,0,0,10,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8cb25a0e29062678c41862083102),(4,p 0x10a0e6a184d5a8cae5a0e29062278c41862083102),(12,p 0x10a0e6a174d5a8cae520e25062278c41852082902),(8,p 0x10a0e69b64c5a8baa4a0e21061e58841842082102),(4,p 0x10738cb25ad455121071a2108),(2,p 0x10738c96b5932108162108)] ?_
  decide +kernel

theorem step78792 : Forces 17 181 15 [1,3,8,14,0,13,6,0,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 9997 [(526,p 0x8507350ba6ad46572d071483111ca40e51872883942),(1579,p 0x41ce36b96b51544841c294a),(527,p 0x64b5ac4210)] ?_
  decide +kernel

theorem step78793 : Forces 17 181 15 [1,3,8,0,14,13,6,0,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 10002 [(213,p 0x8507350c272d46d72d0714830941488e41872083902),(266,p 0x8507350c272d46d72d0714830941478e41872083902),(53,p 0x8507350b66ad45d5290712830841478a41852082902),(106,p 0x42839a6d92d6a2ea92838841858841842082102),(213,p 0x42839a6d92d6a2a992838841858841842082102),(1383,p 0x1ce7192d6b264210)] ?_
  decide +kernel

theorem step78794 : Forces 17 181 15 [1,3,8,0,0,13,6,14,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 9997 [(147,p 0x8507350c272d46cc4a05a4e2d262a88e41872083902),(588,p 0x8507350b66ad45ca4a0524e25262268a41852082902),(441,p 0x42839a6db316a2e525025271e58841842082102),(148,p 0xe738c96b5894a4294a)] ?_
  decide +kernel

theorem step98595 : Forces 17 181 16 [1,3,8,0,0,13,6,0,14,9,0,0,10,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e29062678c41862083102),(4,p 0x8507350c26ad431692e5a0e29062278c41862083102),(12,p 0x8507350ba6ad431692e520e25062278c41852082902),(8,p 0x850734db262d42d692a4a0e21061e58841842082102),(4,p 0x41ce32c96b51121071a2108),(2,p 0x41ce325ad62108162108)] ?_
  decide +kernel

theorem step98596 : Forces 17 181 16 [1,3,8,15,0,13,6,0,14,9,0,0,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step124074 : Forces 17 181 17 [1,3,8,0,15,13,6,0,14,9,0,0,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d0714830941478c41862083102),(4,p 0x42839a861356a18b4972d0714830841478c41862083102),(12,p 0x42839a85d356a18b497290712830841478c41852082902),(8,p 0x2141cd36c98b50b5a4a92838841858841842082102),(4,p 0x10738cb25ad444841c2108),(2,p 0x10738c96b5884202108)] ?_
  decide +kernel

theorem step124075 : Forces 17 181 17 [1,3,8,16,15,13,6,0,14,9,0,0,10,0,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step124076 : Forces 17 181 17 [1,3,8,0,15,13,6,16,14,9,0,0,10,0,5,2] [] Required := by
  refine priced 10002 [(392,p 0x42839a85b356a18b48b5a078c41852082902),(196,p 0x2141cd42d9ab50b5a468a41852082902),(785,p 0x2141cd36c98b50b5a458841842082102),(1176,p 0x325ad6)] ?_
  decide +kernel

theorem step152505 : Forces 17 181 18 [1,3,8,0,15,13,6,0,14,9,16,0,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d0714830941478c41862083102),(4,p 0x2141cd428316358a18c4972d0714830841478c41862083102),(12,p 0x2141cd427316358a18c497290712830841478c41852082902),(8,p 0x850734d98c58c628a92838841858841842082102),(4,p 0x41ce32631644841c2108),(2,p 0x41ce18c6084202108)] ?_
  decide +kernel

theorem step152506 : Forces 17 181 18 [1,3,8,17,15,13,6,0,14,9,16,0,10,0,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step152507 : Forces 17 181 18 [1,3,8,0,15,13,6,17,14,9,16,0,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step152508 : Forces 17 181 18 [1,3,8,0,15,13,6,0,14,9,16,17,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x850734839841cb1ce5172d0714830941478e41872083902),(3,p 0xe7384210)] ?_
  decide +kernel

theorem step152509 : Forces 17 181 18 [1,3,8,0,15,13,6,0,14,9,16,0,10,17,5,2] [] Required := by
  refine collision 4 7 12 16 34 ?_
  decide +kernel

theorem step124077 : Forces 17 181 17 [1,3,8,0,15,13,6,0,14,9,16,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step152505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152508⟩, True.intro⟩, step152509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124078 : Forces 17 181 17 [1,3,8,0,15,13,6,0,14,9,0,16,10,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141cd20e621396a1ab4972d0714830941478e41872083902),(1,p 0x2141cd20e61b356a16b495290712830841468a41852082902),(3,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step124079 : Forces 17 181 17 [1,3,8,0,15,13,6,0,14,9,0,0,10,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step98597 : Forces 17 181 16 [1,3,8,0,15,13,6,0,14,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step124074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124076⟩, True.intro⟩, True.intro⟩, step124077⟩, step124078⟩, True.intro⟩, step124079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98598 : Forces 17 181 16 [1,3,8,0,0,13,6,15,14,9,0,0,10,0,5,2] [] Required := by
  refine priced 9999 [(417,p 0x2141cd42d9ab50c5a45ad02d672278a41852082902),(416,p 0x10a0e6a16cd5a862d22d682268a41852082902),(417,p 0x850734db262d42d691e58841842082102)] ?_
  decide +kernel

theorem step98599 : Forces 17 181 16 [1,3,8,0,0,13,6,0,14,9,15,0,10,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0x42839a85062c731435892e5a0e29062678e41872083902),(967,p 0x2141cd366b16318a2a4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step98600 : Forces 17 181 16 [1,3,8,0,0,13,6,0,14,9,0,15,10,0,5,2] [] Required := by
  refine priced 10004 [(189,p 0x42839a41cc4272d43569325a0e29062678e41872083902),(566,p 0x42839a41cc366ad431692a520e25062268a41852082902),(188,p 0x42839a39cc3662d42d692a4a0e21061e58841842082102),(189,p 0x2141cd3662d42d692a4a0e21061e58841842082102),(189,p 0xb5ac294a)] ?_
  decide +kernel

theorem step98601 : Forces 17 181 16 [1,3,8,0,0,13,6,0,14,9,0,0,10,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62108162108)] ?_
  decide +kernel

theorem step78795 : Forces 17 181 15 [1,3,8,0,0,13,6,0,14,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step98595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98596⟩, step98597⟩, True.intro⟩, True.intro⟩, step98598⟩, True.intro⟩, True.intro⟩, step98599⟩, step98600⟩, True.intro⟩, step98601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98602 : Forces 17 181 16 [1,3,8,0,0,13,6,0,0,9,14,0,10,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e29062678c41862083102),(4,p 0x8507350a0c58d628cae5a0e29062278c41862083102),(12,p 0x85073509cc58d628cae520e25062278c41852082902),(8,p 0x850734d98c58c628baa4a0e21061e58841842082102),(4,p 0x41ce32631655121071a2108),(2,p 0x41ce18c6132108162108)] ?_
  decide +kernel

theorem step98603 : Forces 17 181 16 [1,3,8,15,0,13,6,0,0,9,14,0,10,0,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step124080 : Forces 17 181 17 [1,3,8,0,15,13,6,0,0,9,14,0,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d0714830941478c41862083102),(4,p 0x42839a85062c6b146572d0714830841478c41862083102),(12,p 0x42839a84e62c6b14657290712830841478c41852082902),(8,p 0x2141cd366316318a2ea92838841858841842082102),(4,p 0x10738c98c59544841c2108),(2,p 0x1073863184c84202108)] ?_
  decide +kernel

theorem step124081 : Forces 17 181 17 [1,3,8,16,15,13,6,0,0,9,14,0,10,0,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step152510 : Forces 17 181 18 [1,3,8,0,15,13,6,16,0,9,14,0,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step152511 : Forces 17 181 18 [1,3,8,17,15,13,6,16,0,9,14,0,10,0,5,2] [] Required := by
  refine collision 1 4 4 6 28 ?_
  decide +kernel

theorem step152512 : Forces 17 181 18 [1,3,8,0,15,13,6,16,17,9,14,0,10,0,5,2] [] Required := by
  refine priced 10006 [(313,p 0x2141cd4283163d8a1ac48c62088e41872083902),(937,p 0x850734d9ac58c62858841842082102)] ?_
  decide +kernel

theorem step152513 : Forces 17 181 18 [1,3,8,0,15,13,6,16,0,9,14,17,10,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step152514 : Forces 17 181 18 [1,3,8,0,15,13,6,16,0,9,14,0,10,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step124082 : Forces 17 181 17 [1,3,8,0,15,13,6,16,0,9,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step152510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152512⟩, True.intro⟩, True.intro⟩, step152513⟩, True.intro⟩, step152514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124083 : Forces 17 181 17 [1,3,8,0,15,13,6,0,16,9,14,0,10,0,5,2] [] Required := by
  refine priced 10005 [(385,p 0x2141cd428316398a1ac4972d0714830941478e41872083902),(769,p 0x850734d9ac58c628a92838841858841842082102),(384,p 0x1ce70c6304210)] ?_
  decide +kernel

theorem step124084 : Forces 17 181 17 [1,3,8,0,15,13,6,0,0,9,14,16,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141cd20e61072c7b946d72d0714830941478e41872083902),(2,p 0x39ce264210)] ?_
  decide +kernel

theorem step124085 : Forces 17 181 17 [1,3,8,0,15,13,6,0,0,9,14,0,10,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step98604 : Forces 17 181 16 [1,3,8,0,15,13,6,0,0,9,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step124080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124082⟩, step124083⟩, True.intro⟩, True.intro⟩, step124084⟩, True.intro⟩, step124085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124086 : Forces 17 181 17 [1,3,8,0,0,13,6,15,0,9,14,0,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step124087 : Forces 17 181 17 [1,3,8,16,0,13,6,15,0,9,14,0,10,0,5,2] [] Required := by
  refine priced 9996 [(270,p 0x2141cd428316398a365a502d2714931120a40e51872883942),(1081,p 0x42839a6cd62c63145ca4a04a4e3c52902946)] ?_
  decide +kernel

theorem step152515 : Forces 17 181 18 [1,3,8,0,16,13,6,15,0,9,14,0,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step152516 : Forces 17 181 18 [1,3,8,17,16,13,6,15,0,9,14,0,10,0,5,2] [] Required := by
  refine collision 0 4 4 6 29 ?_
  decide +kernel

theorem step152517 : Forces 17 181 18 [1,3,8,0,16,13,6,15,17,9,14,0,10,0,5,2] [] Required := by
  refine priced 10006 [(313,p 0x2141cd4283163d8a1ac48c62088e41872083902),(937,p 0x850734d9ac58c62858841842082102)] ?_
  decide +kernel

theorem step152518 : Forces 17 181 18 [1,3,8,0,16,13,6,15,0,9,14,17,10,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step152519 : Forces 17 181 18 [1,3,8,0,16,13,6,15,0,9,14,0,10,17,5,2] [] Required := by
  refine collision 5 8 12 16 34 ?_
  decide +kernel

theorem step124088 : Forces 17 181 17 [1,3,8,0,16,13,6,15,0,9,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step152515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152517⟩, True.intro⟩, True.intro⟩, step152518⟩, True.intro⟩, step152519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124089 : Forces 17 181 17 [1,3,8,0,0,13,6,15,16,9,14,0,10,0,5,2] [] Required := by
  refine priced 9996 [(270,p 0x8507350a0c58e6286b1231882688e41872083902),(1081,p 0x2141cd366b16318a1e58841842082102),(271,p 0xc630294a)] ?_
  decide +kernel

theorem step124090 : Forces 17 181 17 [1,3,8,0,0,13,6,15,0,9,14,16,10,0,5,2] [] Required := by
  refine priced 9997 [(370,p 0x2141cd20e61072c83946cc4a05a4e2d262688e41872083902),(618,p 0x2141cd2e525025271e58841842082102),(123,p 0x10a0e69525281e58841842082102)] ?_
  decide +kernel

theorem step124091 : Forces 17 181 17 [1,3,8,0,0,13,6,15,0,9,14,0,10,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step98605 : Forces 17 181 16 [1,3,8,0,0,13,6,15,0,9,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step124086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124087⟩, step124088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124089⟩, True.intro⟩, True.intro⟩, step124090⟩, True.intro⟩, step124091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98606 : Forces 17 181 16 [1,3,8,0,0,13,6,0,15,9,14,0,10,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0x42839a85062c731435892e5a0e29062678e41872083902),(967,p 0x2141cd366b16318a2a4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step98607 : Forces 17 181 16 [1,3,8,0,0,13,6,0,0,9,14,15,10,0,5,2] [] Required := by
  refine priced 10005 [(395,p 0x42839a41cc20e590728db25a0e29062688e41872083902),(131,p 0x10a0e68e730baa4a0e21061e58841842082102),(395,p 0x850734baa4a0e21061e58841842082102),(132,p 0x850734ba64a0e21061e58841842082102),(263,p 0x4c8420294a)] ?_
  decide +kernel

theorem step98608 : Forces 17 181 16 [1,3,8,0,0,13,6,0,0,9,14,0,10,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6132108162108)] ?_
  decide +kernel

theorem step78796 : Forces 17 181 15 [1,3,8,0,0,13,6,0,0,9,14,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step98602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98603⟩, step98604⟩, True.intro⟩, True.intro⟩, step98605⟩, step98606⟩, True.intro⟩, True.intro⟩, step98607⟩, True.intro⟩, step98608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78797 : Forces 17 181 15 [1,3,8,0,0,13,6,0,0,9,0,14,10,0,5,2] [] Required := by
  refine priced 9996 [(31,p 0x85073483988505a8db6620e2d062a88e41872083902),(126,p 0x85073483988505a8db25a0e29062688e41872083902),(62,p 0x850734839884e5a8db25a0e29062678e41872083902),(565,p 0x85073483986cd5a8caa520e25062268a41852082902),(250,p 0x85073473986cc5a8baa4a0e21061e58841842082102),(63,p 0xb5ac4210)] ?_
  decide +kernel

theorem step78798 : Forces 17 181 15 [1,3,8,0,0,13,6,0,0,9,0,0,10,14,5,2] [] Required := by
  refine collision 5 7 13 15 19 ?_
  decide +kernel

theorem step61914 : Forces 17 181 14 [1,3,8,0,0,13,6,0,0,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step78791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78792⟩, step78793⟩, True.intro⟩, True.intro⟩, step78794⟩, step78795⟩, True.intro⟩, step78796⟩, step78797⟩, True.intro⟩, step78798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61915 : Forces 17 181 14 [1,3,8,0,0,0,6,13,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e6a16cd5a8b96940a49c9a268a41852082902)] ?_
  decide +kernel

end Pure17L181
