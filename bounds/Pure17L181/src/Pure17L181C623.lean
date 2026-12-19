import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step65677 : Forces 17 181 14 [1,3,8,0,0,0,10,0,0,6,0,0,9,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x2141cd4309ab51964b41caa678c41862083102),(4,p 0x2141cd4309ab5195cb41caa278c41862083102),(12,p 0x2141cd42e9ab5195ca41c9a278c41852082902),(8,p 0x2141cd36c98b51754941c89e58841842082102),(4,p 0x41ce32c96b51544841c79a2108),(2,p 0x41ce325ad64c84206962108)] ?_
  decide +kernel

theorem step65678 : Forces 17 181 14 [1,3,8,13,0,0,10,0,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10002 [(556,p 0x10a0e6a16cd5a8caa520e44f18a40a51852882942),(555,p 0x10a0e69b6cd5a8baa520e44f18a40a51852882942),(278,p 0x2141cd36c98b51754941c89e2948),(278,p 0x16b588420318c)] ?_
  decide +kernel

theorem step82169 : Forces 17 181 15 [1,3,8,0,13,0,10,0,0,6,0,0,9,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8cb25a0e54931478c41862083102),(4,p 0x10a0e6a184d5a8cae5a0e54831478c41862083102),(12,p 0x10a0e6a174d5a8cae520e4c831478c41852082902),(8,p 0x10a0e69b64c5a8baa4a0e44731458841842082102),(4,p 0x20e71964b5a8aa2420e3c63142108),(2,p 0x839c64b5ac99084063182108)] ?_
  decide +kernel

theorem step82170 : Forces 17 181 15 [1,3,8,14,13,0,10,0,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x8507350c26ad46592d072a498a1cc40c61863083182),(4,p 0x8507350c26ad46572d072a418a1cc40c61863083182),(12,p 0x2141cd42e9ab5195ca41c99062873103186),(8,p 0x850734db262d45d5250722398a),(4,p 0x10738cb25ad455121071e318a),(2,p 0x41ce325ad64c8420318c)] ?_
  decide +kernel

theorem step102893 : Forces 17 181 16 [1,3,8,0,13,14,10,0,0,6,0,0,9,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad46592d0714830941478c41862083102),(4,p 0x8507350c26ad46572d0714830841478c41862083102),(12,p 0x8507350ba6ad4657290712830841478c41852082902),(8,p 0x42839a6d9316a2ea92838841858841842082102),(4,p 0x41ce32c96b51544841c2108),(2,p 0x41ce325ad64c84202108)] ?_
  decide +kernel

theorem step102894 : Forces 17 181 16 [1,3,8,15,13,14,10,0,0,6,0,0,9,0,5,2] [] Required := by
  refine collision 0 4 4 6 27 ?_
  decide +kernel

theorem step102895 : Forces 17 181 16 [1,3,8,0,13,14,10,15,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141cd42d9ab5172d2814938949868a41852082902)] ?_
  decide +kernel

theorem step130113 : Forces 17 181 17 [1,3,8,0,13,14,10,0,15,6,0,0,9,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d0714830941478c41862083102),(4,p 0x42839a861356a18b4972d0714830841478c41862083102),(12,p 0x42839a85d356a18b497290712830841478c41852082902),(8,p 0x2141cd36c98b50b5a4a92838841858841842082102),(4,p 0x10738cb25ad444841c2108),(2,p 0x10738c96b5884202108)] ?_
  decide +kernel

theorem step130114 : Forces 17 181 17 [1,3,8,16,13,14,10,0,15,6,0,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step130115 : Forces 17 181 17 [1,3,8,0,13,14,10,16,15,6,0,0,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step130116 : Forces 17 181 17 [1,3,8,0,13,14,10,0,15,6,16,0,9,0,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step130117 : Forces 17 181 17 [1,3,8,0,13,14,10,0,15,6,0,16,9,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141cd20e61b356a18b497290712830841468a41852082902),(370,p 0x10a0e690730d9ab50c5a4a94838841868a41852082902)] ?_
  decide +kernel

theorem step130118 : Forces 17 181 17 [1,3,8,0,13,14,10,0,15,6,0,0,9,16,5,2] [] Required := by
  refine collision 8 10 13 15 21 ?_
  decide +kernel

theorem step102896 : Forces 17 181 16 [1,3,8,0,13,14,10,0,15,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step130113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130115⟩, True.intro⟩, True.intro⟩, step130116⟩, step130117⟩, True.intro⟩, step130118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130119 : Forces 17 181 17 [1,3,8,0,13,14,10,0,0,6,15,0,9,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d0714830941478c41862083102),(4,p 0x42839a85062c6b146572d0714830841478c41862083102),(12,p 0x42839a84e62c6b14657290712830841478c41852082902),(8,p 0x2141cd366316318a2ea92838841858841842082102),(4,p 0x10738c98c59544841c2108),(2,p 0x1073863184c84202108)] ?_
  decide +kernel

theorem step130120 : Forces 17 181 17 [1,3,8,16,13,14,10,0,0,6,15,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step130121 : Forces 17 181 17 [1,3,8,0,13,14,10,16,0,6,15,0,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x85073509ac58d628b96940a49c68a41852082902)] ?_
  decide +kernel

theorem step130122 : Forces 17 181 17 [1,3,8,0,13,14,10,0,16,6,15,0,9,0,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step130123 : Forces 17 181 17 [1,3,8,0,13,14,10,0,0,6,15,16,9,0,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step130124 : Forces 17 181 17 [1,3,8,0,13,14,10,0,0,6,15,0,9,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step102897 : Forces 17 181 16 [1,3,8,0,13,14,10,0,0,6,15,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step130119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130121⟩, step130122⟩, True.intro⟩, True.intro⟩, step130123⟩, True.intro⟩, step130124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102898 : Forces 17 181 16 [1,3,8,0,13,14,10,0,0,6,0,15,9,0,5,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step102899 : Forces 17 181 16 [1,3,8,0,13,14,10,0,0,6,0,0,9,15,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step82171 : Forces 17 181 15 [1,3,8,0,13,14,10,0,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102895⟩, step102896⟩, True.intro⟩, step102897⟩, step102898⟩, True.intro⟩, step102899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82172 : Forces 17 181 15 [1,3,8,0,13,0,10,14,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x8507350b66ad464b4a0524e4c831468a41852082902),(416,p 0x8507350b66ad45cb4a0524e44831468a41852082902),(417,p 0x850734db662d45ca4a04a4e44731458a41842082102),(417,p 0xb5ac318c)] ?_
  decide +kernel

theorem step82173 : Forces 17 181 15 [1,3,8,0,13,0,10,0,14,6,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(536,p 0x8507350b66ad431692e520e4c831468a41852082902),(357,p 0x850734fb66ad42d692a520e44731468a41852082902),(178,p 0x850734eb662d42d692a4a0e44731458a41842082102),(179,p 0x850734db262d42d692a4a0e44731458841842082102),(714,p 0xb5ac318c)] ?_
  decide +kernel

theorem step82174 : Forces 17 181 15 [1,3,8,0,13,0,10,0,0,6,14,0,9,0,5,2] [] Required := by
  refine priced 10000 [(541,p 0x85073509ac58d628cae520e44831468a41852082902),(270,p 0x850734e9ac58d628baa520e44731468a41852082902),(540,p 0x850734d9ac58c628baa4a0e44731458841842082102)] ?_
  decide +kernel

theorem step82175 : Forces 17 181 15 [1,3,8,0,13,0,10,0,0,6,0,14,9,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x85073483988505a8db25a0e54a31478e41872083902),(1,p 0x85073483986cd5a8cae520e4c831468a41852082902),(1,p 0x85073483986cd5a8baa520e44831468a41852082902),(1,p 0x739c4c8420318c)] ?_
  decide +kernel

theorem step82176 : Forces 17 181 15 [1,3,8,0,13,0,10,0,0,6,0,0,9,14,5,2] [] Required := by
  refine priced 9999 [(882,p 0x216cd5a8baa520e44831468a41852082902),(147,p 0x1b64c5a8baa4a0e44731468a41852082902),(736,p 0x6572d6a2a42103c63142108),(735,p 0x325ad6548420318c)] ?_
  decide +kernel

theorem step65679 : Forces 17 181 14 [1,3,8,0,13,0,10,0,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step82169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82170⟩, True.intro⟩, step82171⟩, True.intro⟩, step82172⟩, step82173⟩, True.intro⟩, step82174⟩, step82175⟩, True.intro⟩, step82176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82177 : Forces 17 181 15 [1,3,8,0,0,13,10,0,0,6,0,0,9,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8cb25a0e29062678c41862083102),(4,p 0x10a0e6a184d5a8cae5a0e29062278c41862083102),(12,p 0x10a0e6a174d5a8cae520e25062278c41852082902),(8,p 0x10a0e69b64c5a8baa4a0e21061e58841842082102),(4,p 0x10738cb25ad455121071a2108),(2,p 0x10738c96b5932108162108)] ?_
  decide +kernel

theorem step82178 : Forces 17 181 15 [1,3,8,14,0,13,10,0,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10002 [(261,p 0x8507350b66ad46d729071483111ca40e51862883142),(261,p 0x8507350b66ad465729071283111ca40c51862883142),(87,p 0x8507350b66ad45d5250710830f18a40a51852882942),(695,p 0x10a0e69b6cc5a8baa420e21061a2948),(87,p 0x2139cd36c96b5154c841c314a)] ?_
  decide +kernel

theorem step102900 : Forces 17 181 16 [1,3,8,0,14,13,10,0,0,6,0,0,9,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad46592d0714830941478c41862083102),(4,p 0x8507350c26ad46572d0714830841478c41862083102),(12,p 0x8507350ba6ad4657290712830841478c41852082902),(8,p 0x42839a6d9316a2ea92838841858841842082102),(4,p 0x41ce32c96b51544841c2108),(2,p 0x41ce325ad64c84202108)] ?_
  decide +kernel

theorem step102901 : Forces 17 181 16 [1,3,8,15,14,13,10,0,0,6,0,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step102902 : Forces 17 181 16 [1,3,8,0,14,13,10,15,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141cd42d9ab5172d2814938949868a41852082902)] ?_
  decide +kernel

theorem step130125 : Forces 17 181 17 [1,3,8,0,14,13,10,0,15,6,0,0,9,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d0714830941478c41862083102),(4,p 0x42839a861356a18b4972d0714830841478c41862083102),(12,p 0x42839a85d356a18b497290712830841478c41852082902),(8,p 0x2141cd36c98b50b5a4a92838841858841842082102),(4,p 0x10738cb25ad444841c2108),(2,p 0x10738c96b5884202108)] ?_
  decide +kernel

theorem step130126 : Forces 17 181 17 [1,3,8,16,14,13,10,0,15,6,0,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step130127 : Forces 17 181 17 [1,3,8,0,14,13,10,16,15,6,0,0,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step130128 : Forces 17 181 17 [1,3,8,0,14,13,10,0,15,6,16,0,9,0,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step130129 : Forces 17 181 17 [1,3,8,0,14,13,10,0,15,6,0,16,9,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141cd20e61b356a18b497290712830841468a41852082902),(370,p 0x10a0e690730d9ab50c5a4a94838841868a41852082902)] ?_
  decide +kernel

theorem step130130 : Forces 17 181 17 [1,3,8,0,14,13,10,0,15,6,0,0,9,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102903 : Forces 17 181 16 [1,3,8,0,14,13,10,0,15,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step130125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130127⟩, True.intro⟩, True.intro⟩, step130128⟩, step130129⟩, True.intro⟩, step130130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130131 : Forces 17 181 17 [1,3,8,0,14,13,10,0,0,6,15,0,9,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d0714830941478c41862083102),(4,p 0x42839a85062c6b146572d0714830841478c41862083102),(12,p 0x42839a84e62c6b14657290712830841478c41852082902),(8,p 0x2141cd366316318a2ea92838841858841842082102),(4,p 0x10738c98c59544841c2108),(2,p 0x1073863184c84202108)] ?_
  decide +kernel

theorem step130132 : Forces 17 181 17 [1,3,8,16,14,13,10,0,0,6,15,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step156635 : Forces 17 181 18 [1,3,8,0,14,13,10,16,0,6,15,0,9,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step156636 : Forces 17 181 18 [1,3,8,17,14,13,10,16,0,6,15,0,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 39 ?_
  decide +kernel

theorem step156637 : Forces 17 181 18 [1,3,8,0,14,13,10,16,17,6,15,0,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156638 : Forces 17 181 18 [1,3,8,0,14,13,10,16,0,6,15,17,9,0,5,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step156639 : Forces 17 181 18 [1,3,8,0,14,13,10,16,0,6,15,0,9,17,5,2] [] Required := by
  refine collision 6 8 12 14 26 ?_
  decide +kernel

theorem step130133 : Forces 17 181 17 [1,3,8,0,14,13,10,16,0,6,15,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step156635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156637⟩, True.intro⟩, True.intro⟩, step156638⟩, True.intro⟩, step156639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130134 : Forces 17 181 17 [1,3,8,0,14,13,10,0,16,6,15,0,9,0,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step130135 : Forces 17 181 17 [1,3,8,0,14,13,10,0,0,6,15,16,9,0,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step130136 : Forces 17 181 17 [1,3,8,0,14,13,10,0,0,6,15,0,9,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102904 : Forces 17 181 16 [1,3,8,0,14,13,10,0,0,6,15,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step130131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130133⟩, step130134⟩, True.intro⟩, True.intro⟩, step130135⟩, True.intro⟩, step130136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102905 : Forces 17 181 16 [1,3,8,0,14,13,10,0,0,6,0,15,9,0,5,2] [] Required := by
  refine priced 9997 [(177,p 0x42839a41cc4282d46d92d0714830941478e41872083902),(531,p 0x42839a41cc366ad4657290712830841468a41852082902),(265,p 0x2141cd20e61b356a2ea94838841868a41852082902),(177,p 0x739c2d6b264210)] ?_
  decide +kernel

theorem step102906 : Forces 17 181 16 [1,3,8,0,14,13,10,0,0,6,0,0,9,15,5,2] [] Required := by
  refine priced 10000 [(435,p 0x85b356a2ea94838841868a41852082902),(869,p 0x36c96b5174c841c58841842082102),(1739,p 0x36b96b51544841c2108)] ?_
  decide +kernel

theorem step82179 : Forces 17 181 15 [1,3,8,0,14,13,10,0,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102902⟩, step102903⟩, True.intro⟩, step102904⟩, step102905⟩, True.intro⟩, step102906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82180 : Forces 17 181 15 [1,3,8,0,0,13,10,14,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x8507350b66ad45cb4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step102907 : Forces 17 181 16 [1,3,8,0,0,13,10,0,14,6,0,0,9,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e29062678c41862083102),(4,p 0x8507350c26ad431692e5a0e29062278c41862083102),(12,p 0x8507350ba6ad431692e520e25062278c41852082902),(8,p 0x850734db262d42d692a4a0e21061e58841842082102),(4,p 0x41ce32c96b51121071a2108),(2,p 0x41ce325ad62108162108)] ?_
  decide +kernel

theorem step102908 : Forces 17 181 16 [1,3,8,15,0,13,10,0,14,6,0,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step130137 : Forces 17 181 17 [1,3,8,0,15,13,10,0,14,6,0,0,9,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d0714830941478c41862083102),(4,p 0x42839a861356a18b4972d0714830841478c41862083102),(12,p 0x42839a85d356a18b497290712830841478c41852082902),(8,p 0x2141cd36c98b50b5a4a92838841858841842082102),(4,p 0x10738cb25ad444841c2108),(2,p 0x10738c96b5884202108)] ?_
  decide +kernel

theorem step130138 : Forces 17 181 17 [1,3,8,16,15,13,10,0,14,6,0,0,9,0,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step130139 : Forces 17 181 17 [1,3,8,0,15,13,10,16,14,6,0,0,9,0,5,2] [] Required := by
  refine priced 9999 [(104,p 0x42839a85b356a18b48b5a078c41862083102),(729,p 0x42839a85b356a18b48b5a068a41852082902),(417,p 0x2141cd36c98b50b5a458841842082102)] ?_
  decide +kernel

theorem step156640 : Forces 17 181 18 [1,3,8,0,15,13,10,0,14,6,16,0,9,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d0714830941478c41862083102),(4,p 0x2141cd428316358a18c4972d0714830841478c41862083102),(12,p 0x2141cd427316358a18c497290712830841478c41852082902),(8,p 0x850734d98c58c628a92838841858841842082102),(4,p 0x41ce32631644841c2108),(2,p 0x41ce18c6084202108)] ?_
  decide +kernel

theorem step156641 : Forces 17 181 18 [1,3,8,17,15,13,10,0,14,6,16,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 6 28 ?_
  decide +kernel

theorem step156642 : Forces 17 181 18 [1,3,8,0,15,13,10,17,14,6,16,0,9,0,5,2] [] Required := by
  refine priced 9999 [(156,p 0x10a0e6a1398b1ac50d62478c41862083102),(625,p 0x10a0e6a1358b1ac50c62468a41852082902),(469,p 0x850734d98c58c62858841842082102)] ?_
  decide +kernel

theorem step156643 : Forces 17 181 18 [1,3,8,0,15,13,10,0,14,6,16,17,9,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141cd20e617290712830841468a41852082902),(370,p 0x10a0e690730a94838841868a41852082902)] ?_
  decide +kernel

theorem step156644 : Forces 17 181 18 [1,3,8,0,15,13,10,0,14,6,16,0,9,17,5,2] [] Required := by
  refine collision 9 11 13 15 22 ?_
  decide +kernel

theorem step130140 : Forces 17 181 17 [1,3,8,0,15,13,10,0,14,6,16,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step156640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156643⟩, True.intro⟩, step156644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130141 : Forces 17 181 17 [1,3,8,0,15,13,10,0,14,6,0,16,9,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141cd20e61b356a18b497290712830841468a41852082902),(370,p 0x10a0e690730d9ab50c5a4a94838841868a41852082902)] ?_
  decide +kernel

theorem step130142 : Forces 17 181 17 [1,3,8,0,15,13,10,0,14,6,0,0,9,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102909 : Forces 17 181 16 [1,3,8,0,15,13,10,0,14,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step130137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130139⟩, True.intro⟩, True.intro⟩, step130140⟩, step130141⟩, True.intro⟩, step130142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102910 : Forces 17 181 16 [1,3,8,0,0,13,10,15,14,6,0,0,9,0,5,2] [] Required := by
  refine priced 9999 [(104,p 0x10a0e6a16cd5a862d22d682278c41862083102),(729,p 0x10a0e6a16cd5a862d22d682268a41852082902),(417,p 0x850734db262d42d691e58841842082102),(417,p 0xb5ac294a)] ?_
  decide +kernel

theorem step102911 : Forces 17 181 16 [1,3,8,0,0,13,10,0,14,6,15,0,9,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x42839a84d62c6b1431892e520e25062268c41852082902),(334,p 0x42839a84d62c6b1431892e520e21061e68a41852082902),(333,p 0x2141cd366b16318a2a4a0e21061e58a41842082102),(333,p 0x2141cd366b16318a2a4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step102912 : Forces 17 181 16 [1,3,8,0,0,13,10,0,14,6,0,15,9,0,5,2] [] Required := by
  refine priced 4998 [(86,p 0x42839a41cc4272d435692e520e29062278c41862083102),(345,p 0x42839a41cc366ad431692e520e25062268a41852082902),(86,p 0x42839a41cc366ad431692a520e21061e68a41852082902)] ?_
  decide +kernel

theorem step102913 : Forces 17 181 16 [1,3,8,0,0,13,10,0,14,6,0,0,9,15,5,2] [] Required := by
  refine collision 8 10 13 15 20 ?_
  decide +kernel

theorem step82181 : Forces 17 181 15 [1,3,8,0,0,13,10,0,14,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102908⟩, step102909⟩, True.intro⟩, True.intro⟩, step102910⟩, True.intro⟩, True.intro⟩, step102911⟩, step102912⟩, True.intro⟩, step102913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102914 : Forces 17 181 16 [1,3,8,0,0,13,10,0,0,6,14,0,9,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e29062678c41862083102),(4,p 0x8507350a0c58d628cae5a0e29062278c41862083102),(12,p 0x85073509cc58d628cae520e25062278c41852082902),(8,p 0x850734d98c58c628baa4a0e21061e58841842082102),(4,p 0x41ce32631655121071a2108),(2,p 0x41ce18c6132108162108)] ?_
  decide +kernel

theorem step102915 : Forces 17 181 16 [1,3,8,15,0,13,10,0,0,6,14,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step130143 : Forces 17 181 17 [1,3,8,0,15,13,10,0,0,6,14,0,9,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d0714830941478c41862083102),(4,p 0x42839a85062c6b146572d0714830841478c41862083102),(12,p 0x42839a84e62c6b14657290712830841478c41852082902),(8,p 0x2141cd366316318a2ea92838841858841842082102),(4,p 0x10738c98c59544841c2108),(2,p 0x1073863184c84202108)] ?_
  decide +kernel

theorem step130144 : Forces 17 181 17 [1,3,8,16,15,13,10,0,0,6,14,0,9,0,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step156645 : Forces 17 181 18 [1,3,8,0,15,13,10,16,0,6,14,0,9,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step156646 : Forces 17 181 18 [1,3,8,17,15,13,10,16,0,6,14,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 6 28 ?_
  decide +kernel

theorem step156647 : Forces 17 181 18 [1,3,8,0,15,13,10,16,17,6,14,0,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156648 : Forces 17 181 18 [1,3,8,0,15,13,10,16,0,6,14,17,9,0,5,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step156649 : Forces 17 181 18 [1,3,8,0,15,13,10,16,0,6,14,0,9,17,5,2] [] Required := by
  refine collision 6 8 12 14 26 ?_
  decide +kernel

theorem step130145 : Forces 17 181 17 [1,3,8,0,15,13,10,16,0,6,14,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step156645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156647⟩, True.intro⟩, True.intro⟩, step156648⟩, True.intro⟩, step156649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156650 : Forces 17 181 18 [1,3,8,0,15,13,10,0,16,6,14,0,9,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d0714830941478c41862083102),(4,p 0x2141cd428316358a18c4972d0714830841478c41862083102),(12,p 0x2141cd427316358a18c497290712830841478c41852082902),(8,p 0x850734d98c58c628a92838841858841842082102),(4,p 0x41ce32631644841c2108),(2,p 0x41ce18c6084202108)] ?_
  decide +kernel

theorem step156651 : Forces 17 181 18 [1,3,8,17,15,13,10,0,16,6,14,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 6 28 ?_
  decide +kernel

theorem step172354 : Forces 17 181 19 [1,3,8,0,15,13,10,17,16,6,14,0,9,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c48c62078c41862083102),(4,p 0x10a0e6a1418b1ac50c62478c41862083102),(12,p 0x10a0e6a1398b1ac50c62478c41852082902),(8,p 0x850734d98c58c62858841842082102),(4,p 0x839c64c62c2108),(2,p 0x20e70c6302108)] ?_
  decide +kernel

theorem step172355 : Forces 17 181 19 [1,3,8,18,15,13,10,17,16,6,14,0,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 33 ?_
  decide +kernel

theorem step172356 : Forces 17 181 19 [1,3,8,0,15,13,10,17,16,6,14,18,9,0,5,2] [] Required := by
  refine collision 6 8 11 13 27 ?_
  decide +kernel

theorem step172357 : Forces 17 181 19 [1,3,8,0,15,13,10,17,16,6,14,0,9,18,5,2] [] Required := by
  refine collision 5 7 13 15 23 ?_
  decide +kernel

theorem step156652 : Forces 17 181 18 [1,3,8,0,15,13,10,17,16,6,14,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step172354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172356⟩, True.intro⟩, step172357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156653 : Forces 17 181 18 [1,3,8,0,15,13,10,0,16,6,14,17,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x850734839841cb20e5192d0714830941478e41872083902),(1,p 0xe7384210)] ?_
  decide +kernel

theorem step156654 : Forces 17 181 18 [1,3,8,0,15,13,10,0,16,6,14,0,9,17,5,2] [] Required := by
  refine collision 8 10 13 15 22 ?_
  decide +kernel

theorem step130146 : Forces 17 181 17 [1,3,8,0,15,13,10,0,16,6,14,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step156650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156653⟩, True.intro⟩, step156654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130147 : Forces 17 181 17 [1,3,8,0,15,13,10,0,0,6,14,16,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141cd20e61072c83946d92d0714830941478e41872083902),(1,p 0x39ce264210)] ?_
  decide +kernel

theorem step130148 : Forces 17 181 17 [1,3,8,0,15,13,10,0,0,6,14,0,9,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102916 : Forces 17 181 16 [1,3,8,0,15,13,10,0,0,6,14,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step130143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130145⟩, step130146⟩, True.intro⟩, True.intro⟩, step130147⟩, True.intro⟩, step130148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130149 : Forces 17 181 17 [1,3,8,0,0,13,10,15,0,6,14,0,9,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step130150 : Forces 17 181 17 [1,3,8,16,0,13,10,15,0,6,14,0,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0e69d358b1ac517292814938f18a40a51852882942),(1,p 0x42839a6cd62c63145ca4a04a4e3c52902946)] ?_
  decide +kernel

theorem step156655 : Forces 17 181 18 [1,3,8,0,16,13,10,15,0,6,14,0,9,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step156656 : Forces 17 181 18 [1,3,8,17,16,13,10,15,0,6,14,0,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step156657 : Forces 17 181 18 [1,3,8,0,16,13,10,15,17,6,14,0,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step172358 : Forces 17 181 19 [1,3,8,0,16,13,10,15,0,6,14,17,9,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step172359 : Forces 17 181 19 [1,3,8,18,16,13,10,15,0,6,14,17,9,0,5,2] [] Required := by
  refine collision 2 4 11 13 26 ?_
  decide +kernel

theorem step172360 : Forces 17 181 19 [1,3,8,0,16,13,10,15,18,6,14,17,9,0,5,2] [] Required := by
  refine collision 5 8 8 11 38 ?_
  decide +kernel

theorem step172361 : Forces 17 181 19 [1,3,8,0,16,13,10,15,0,6,14,17,9,18,5,2] [] Required := by
  refine collision 6 8 13 16 25 ?_
  decide +kernel

theorem step156658 : Forces 17 181 18 [1,3,8,0,16,13,10,15,0,6,14,17,9,0,5,2] [] Required := by
  refine splitGap ?_ step172358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156659 : Forces 17 181 18 [1,3,8,0,16,13,10,15,0,6,14,0,9,17,5,2] [] Required := by
  refine priced 5 [(1,p 0x6cd62c63145ca4a058841842082102)] ?_
  decide +kernel

theorem step130151 : Forces 17 181 17 [1,3,8,0,16,13,10,15,0,6,14,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step156655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156657⟩, True.intro⟩, True.intro⟩, step156658⟩, True.intro⟩, step156659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130152 : Forces 17 181 17 [1,3,8,0,0,13,10,15,16,6,14,0,9,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x42839a84d62c6b1431892268c41852082902),(666,p 0x2141cd366b16318a1e58841842082102)] ?_
  decide +kernel

theorem step130153 : Forces 17 181 17 [1,3,8,0,0,13,10,15,0,6,14,16,9,0,5,2] [] Required := by
  refine collision 6 8 11 13 25 ?_
  decide +kernel

theorem step130154 : Forces 17 181 17 [1,3,8,0,0,13,10,15,0,6,14,0,9,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102917 : Forces 17 181 16 [1,3,8,0,0,13,10,15,0,6,14,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step130149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130150⟩, step130151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130152⟩, True.intro⟩, True.intro⟩, step130153⟩, True.intro⟩, step130154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102918 : Forces 17 181 16 [1,3,8,0,0,13,10,0,15,6,14,0,9,0,5,2] [] Required := by
  refine priced 10000 [(227,p 0x42839a85062c83143589325a0e29062678e41872083902),(114,p 0x42839a84e62c6b1435892e5a0e29062278c41862083102),(341,p 0x2141cd366b16318a2a4a0e21061e58a41842082102),(568,p 0x2141cd366b16318a2a4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step102919 : Forces 17 181 16 [1,3,8,0,0,13,10,0,0,6,14,15,9,0,5,2] [] Required := by
  refine priced 10003 [(159,p 0x42839a41cc20e590728db2620e2d062a88e41872083902),(238,p 0x42839a41cc20e590728db25a0e2d062688e41872083902),(635,p 0x850734baa420e21061e58841842082102),(79,p 0x839c55121071a2108)] ?_
  decide +kernel

theorem step102920 : Forces 17 181 16 [1,3,8,0,0,13,10,0,0,6,14,0,9,15,5,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step82182 : Forces 17 181 15 [1,3,8,0,0,13,10,0,0,6,14,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102915⟩, step102916⟩, True.intro⟩, True.intro⟩, step102917⟩, step102918⟩, True.intro⟩, True.intro⟩, step102919⟩, True.intro⟩, step102920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82183 : Forces 17 181 15 [1,3,8,0,0,13,10,0,0,6,0,14,9,0,5,2] [] Required := by
  refine collision 5 7 11 13 23 ?_
  decide +kernel

theorem step82184 : Forces 17 181 15 [1,3,8,0,0,13,10,0,0,6,0,0,9,14,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step65680 : Forces 17 181 14 [1,3,8,0,0,13,10,0,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step82177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82178⟩, step82179⟩, True.intro⟩, True.intro⟩, step82180⟩, step82181⟩, True.intro⟩, step82182⟩, step82183⟩, True.intro⟩, step82184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65681 : Forces 17 181 14 [1,3,8,0,0,0,10,13,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e6a16cd5a8b96940a49c9a268a41852082902),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step65682 : Forces 17 181 14 [1,3,8,0,0,0,10,0,13,6,0,0,9,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x10a0e6a16cd5a862d25ca41c99e68a41852082902),(666,p 0x10a0e69b6cc5a85ad254941c89e58a41842082102),(1334,p 0x1a294a)] ?_
  decide +kernel

theorem step65683 : Forces 17 181 14 [1,3,8,0,0,0,10,0,0,6,13,0,9,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x10a0e6a1358b1ac5195ca41c8a268a41852082902),(666,p 0x10a0e69b358b18c51754941c89e58a41842082102),(667,p 0x1a294a)] ?_
  decide +kernel

theorem step65684 : Forces 17 181 14 [1,3,8,0,0,0,10,0,0,6,0,13,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e690730d9ab5195ca41c8a268a41852082902)] ?_
  decide +kernel

theorem step65685 : Forces 17 181 14 [1,3,8,0,0,0,10,0,0,6,0,0,9,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad64c84206962108)] ?_
  decide +kernel

theorem step44917 : Forces 17 181 13 [1,3,8,0,0,0,10,0,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step65677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65678⟩, step65679⟩, step65680⟩, True.intro⟩, step65681⟩, step65682⟩, True.intro⟩, step65683⟩, step65684⟩, True.intro⟩, step65685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23989 : Forces 17 181 12 [1,3,8,0,0,0,10,0,0,6,0,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step44917
  decide +kernel

theorem step9867 : Forces 17 181 11 [1,3,8,0,0,0,10,0,0,6,0,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step23989
  decide +kernel

theorem step9868 : Forces 17 181 11 [1,3,8,0,0,0,0,10,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141cd42d9ab5172d282a9a268a41852082902),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step9869 : Forces 17 181 11 [1,3,8,0,0,0,0,0,10,6,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(163,p 0x2141cd42e9ab50d5a4baeaa278c41862083102),(217,p 0x2141cd42d9ab50d5a4baa9a268c41862083102),(82,p 0x2141cd42d9ab50d5a4baa9a268a41852082902),(217,p 0x2141cd42d9ab50c5a4baa9a268a41852082902),(408,p 0x2141cd36c98b50b5a4aa689e58841842082102),(109,p 0x2141cd36c96b50b5a4aa279a58841842082102),(625,p 0x739c64b5ac79a294a)] ?_
  decide +kernel

theorem step9870 : Forces 17 181 11 [1,3,8,0,0,0,0,0,0,6,10,0,9,0,5,2] [] Required := by
  refine priced 10004 [(84,p 0x2141cd428316418a36daebaa88e41872083902),(220,p 0x2141cd428316418a36caeaa678e41862083102),(197,p 0x2141cd366b16358a2ebaa89e68a41852082902),(114,p 0x2141cd366b16318a2eba689e68a41852082902),(539,p 0x2141cd366b16318a2eaa289e58841842082102),(122,p 0xe7389a279a294a),(220,p 0x39ce2279a294a),(121,p 0x79a294a)] ?_
  decide +kernel

theorem step9871 : Forces 17 181 11 [1,3,8,0,0,0,0,0,0,6,0,10,9,0,5,2] [] Required := by
  refine priced 9999 [(159,p 0x2141cd20e621416a36caaaa278c41862083102),(459,p 0x2141cd20e61d356a32baa9a278c41852082902),(230,p 0x2141cd20e61b356a32baa99e68a41852082902),(106,p 0x2141cd20e61b356a2a9a289a58841842082102),(283,p 0x2689e6962108),(441,p 0x9a279a294a),(283,p 0x89e318c)] ?_
  decide +kernel

theorem step9872 : Forces 17 181 11 [1,3,8,0,0,0,0,0,0,6,0,0,9,10,5,2] [] Required := by
  refine priced 10000 [(18,p 0x861396a36caeaa689041872083902),(114,p 0x861356a36caeaa678e41872083902),(18,p 0x861356a32caeaa678e41872083902),(246,p 0x85d356a32baaaa268c41862083102),(13,p 0x85d356a32baa9a268c41852082902),(42,p 0x75b316a2eba689e68a41852082902),(464,p 0x75b316a2eaa689e58a41842082102),(41,p 0x6db316a2eaa689e58a41842082102),(41,p 0x6d9316a2a9a279a58a41842082102),(5,p 0x6d92d6a2a9a279a58a41842082102),(39,p 0x6592d6a2a9a279a58a41842082102),(4,p 0x6592d6a2a9a279a48841842082102),(41,p 0x6592d6a2a9a279648841842082102),(91,p 0x6592d6a268a269648841842082102),(5,p 0x19316b268a269648841842082102),(986,p 0x64b5ac9a279a294a),(135,p 0x192d6b2689e318c)] ?_
  decide +kernel

theorem step3584 : Forces 17 181 10 [1,3,8,0,0,0,0,0,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b2689e6962108)] ?_
  decide +kernel

theorem step3585 : Forces 17 181 10 [1,3,0,8,0,0,0,0,0,6,0,0,0,0,5,2] [9] Required := by
  refine priced 282 [(4,p 0x861861356a32caeaa6394834618830c2),(4,p 0x861861356a32baeaa2394834618830c2),(12,p 0x86185d356a32baa9a2394834518828c2),(8,p 0x8616d9316a2eaa689e294824418820c2),(4,p 0x216d964b5a8aa289e314a1c318818c2),(2,p 0x85b64b5ac9a279a294a1c318818c2)] ?_
  decide +kernel

theorem step3586 : Forces 17 181 10 [1,3,9,8,0,0,0,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(85,p 0x430c30a0b51b6575d51ca40e51872883942),(129,p 0x430c309cb51b6575511ca40e51862883142),(42,p 0x430c2e9ab5195d54d11ca40c51862883142),(428,p 0x430c2d9ab5195d54d118a40c51852882942),(256,p 0x10c2db262d45d54513c52902946),(43,p 0x2175b64c5a8aaa8a2314a),(299,p 0x216d95cb5a8aa289e294a),(171,p 0x75b318c2279a294a)] ?_
  decide +kernel

theorem step3587 : Forces 17 181 10 [1,3,0,8,9,0,0,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10006 [(17,p 0x430c30a0b51d6595cb31451883c718838c2),(33,p 0x430c2e9ab519657549314418834618830c2),(66,p 0x430c2e9ab5195d74c8314398834618830c2),(17,p 0x430c2e9ab5195d74c8314398834518828c2),(698,p 0x430c2e9ab5195d54c8314398834518828c2),(66,p 0x430b6c98b5195d5448314398834518828c2),(17,p 0x430b6c98b5195d544731439882c518828c2),(66,p 0x430b6c98b5175d544731439882c518828c2)] ?_
  decide +kernel

theorem step3588 : Forces 17 181 10 [1,3,0,8,0,9,0,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(174,p 0x430c30a0b51b6592ce62641483c718838c2),(54,p 0x430c309cb51965728e622414834618830c2),(54,p 0x430c2e9ab51965528e622394834618830c2),(161,p 0x430c2e9ab5195d528e622394834618830c2),(54,p 0x430c2d9ab5195d524e61e394834518828c2),(362,p 0x430bac98b51755320e61e314824418820c2),(242,p 0x430b6c98b51755120e61a314824418820c2),(67,p 0xe7386318)] ?_
  decide +kernel

end Pure17L181
