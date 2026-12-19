import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step81937 : Forces 17 181 15 [1,3,8,0,10,0,9,0,0,6,0,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8cb25a0e54931478c41862083102),(4,p 0x10a0e6a184d5a8cae5a0e54831478c41862083102),(12,p 0x10a0e6a174d5a8cae520e4c831478c41852082902),(8,p 0x10a0e69b64c5a8baa4a0e44731458841842082102),(4,p 0x20e71964b5a8aa2420e3c63142108),(2,p 0x839c64b5ac99084063182108)] ?_
  decide +kernel

theorem step81938 : Forces 17 181 15 [1,3,8,14,10,0,9,0,0,6,0,0,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x8507350c26ad46592d072a498a1cc40c61863083182),(4,p 0x8507350c26ad46572d072a418a1cc40c61863083182),(12,p 0x2141cd42e9ab5195ca41c99062873103186),(8,p 0x850734db262d45d5250722398a),(4,p 0x10738cb25ad455121071e318a),(2,p 0x41ce325ad64c8420318c)] ?_
  decide +kernel

theorem step81939 : Forces 17 181 15 [1,3,8,0,10,14,9,0,0,6,0,0,13,0,5,2] [] Required := by
  refine priced 5001 [(86,p 0x8507350c282d46d92d0714830a41488e41872083902),(259,p 0x8507350b66ad4657290712830841478c41862083102),(172,p 0x2139cd32b96b51544841c2108),(690,p 0x1ce7192d6b264210)] ?_
  decide +kernel

theorem step81940 : Forces 17 181 15 [1,3,8,0,10,0,9,14,0,6,0,0,13,0,5,2] [] Required := by
  refine priced 10001 [(167,p 0x8507350b66ad464b4a0524e4c831478c41862083102),(166,p 0x8507350b66ad464b4a0524e4c831468c41852082902),(167,p 0x8507350b66ad45cb4a0524e44831468c41852082902),(167,p 0x8507350b66ad45cb4a0524e44831468a41852082902),(333,p 0x850734eb662d45ca4a0524e44831468a41852082902),(1667,p 0xe738c96b5894a4318c)] ?_
  decide +kernel

theorem step102368 : Forces 17 181 16 [1,3,8,0,10,0,9,0,14,6,0,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step102369 : Forces 17 181 16 [1,3,8,15,10,0,9,0,14,6,0,0,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d072a498a1cc40c61863083182),(4,p 0x42839a861356a18b4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a174d5a862d25ca41c99062873103186),(8,p 0x42839a6d9316a16b495250722398a),(4,p 0x41ce32c96b51121071e318a),(2,p 0x10738c96b588420318c)] ?_
  decide +kernel

theorem step129321 : Forces 17 181 17 [1,3,8,0,10,15,9,0,14,6,0,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d0714830941478c41862083102),(4,p 0x42839a861356a18b4972d0714830841478c41862083102),(12,p 0x42839a85d356a18b497290712830841478c41852082902),(8,p 0x2141cd36c98b50b5a4a92838841858841842082102),(4,p 0x10738cb25ad444841c2108),(2,p 0x10738c96b5884202108)] ?_
  decide +kernel

theorem step129322 : Forces 17 181 17 [1,3,8,16,10,15,9,0,14,6,0,0,13,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step129323 : Forces 17 181 17 [1,3,8,0,10,15,9,16,14,6,0,0,13,0,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step156050 : Forces 17 181 18 [1,3,8,0,10,15,9,0,14,6,16,0,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d0714830941478c41862083102),(4,p 0x2141cd428316358a18c4972d0714830841478c41862083102),(12,p 0x2141cd427316358a18c497290712830841478c41852082902),(8,p 0x850734d98c58c628a92838841858841842082102),(4,p 0x41ce32631644841c2108),(2,p 0x41ce18c6084202108)] ?_
  decide +kernel

theorem step156051 : Forces 17 181 18 [1,3,8,17,10,15,9,0,14,6,16,0,13,0,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step156052 : Forces 17 181 18 [1,3,8,0,10,15,9,17,14,6,16,0,13,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0e6a1358b1ac50c62478c41862083102),(2308,p 0xe7386318)] ?_
  decide +kernel

theorem step156053 : Forces 17 181 18 [1,3,8,0,10,15,9,0,14,6,16,17,13,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x850734839841cb1ee5192d0714830a41478e41872083902),(1,p 0xe7384210)] ?_
  decide +kernel

theorem step156054 : Forces 17 181 18 [1,3,8,0,10,15,9,0,14,6,16,0,13,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step129324 : Forces 17 181 17 [1,3,8,0,10,15,9,0,14,6,16,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step156050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156053⟩, True.intro⟩, step156054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129325 : Forces 17 181 17 [1,3,8,0,10,15,9,0,14,6,0,16,13,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x2141cd20e61b356a18b497290712830841478c41862083102),(2308,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step129326 : Forces 17 181 17 [1,3,8,0,10,15,9,0,14,6,0,0,13,16,5,2] [] Required := by
  refine collision 4 7 12 15 34 ?_
  decide +kernel

theorem step102370 : Forces 17 181 16 [1,3,8,0,10,15,9,0,14,6,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step129321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129323⟩, True.intro⟩, True.intro⟩, step129324⟩, step129325⟩, True.intro⟩, step129326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102371 : Forces 17 181 16 [1,3,8,0,10,0,9,15,14,6,0,0,13,0,5,2] [] Required := by
  refine priced 9999 [(156,p 0x42839a85d356a1ab48b5a05ace54931478c41862083102),(625,p 0x2141cd42d9ab50c5a45ad04c831468a41852082902),(469,p 0x10a0e69b64c5a85ad244731458841842082102)] ?_
  decide +kernel

theorem step129327 : Forces 17 181 17 [1,3,8,0,10,0,9,0,14,6,15,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step129328 : Forces 17 181 17 [1,3,8,16,10,0,9,0,14,6,15,0,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d072a498a1cc40c61863083182),(4,p 0x2141cd428316358a18c4972d072a418a1cc40c61863083182),(12,p 0x85073509cc58d62863125ca41c99062873103186),(8,p 0x10a0e69b318b18c515250722398a),(4,p 0x10738c98c59121071e318a),(2,p 0x41ce18c608420318c)] ?_
  decide +kernel

theorem step129329 : Forces 17 181 17 [1,3,8,0,10,16,9,0,14,6,15,0,13,0,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step129330 : Forces 17 181 17 [1,3,8,0,10,0,9,16,14,6,15,0,13,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x85073509ac58d62863124c831468a41852082902),(588,p 0x42839a74d62c631444731458a41852082902),(589,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step129331 : Forces 17 181 17 [1,3,8,0,10,0,9,0,14,6,15,16,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step129332 : Forces 17 181 17 [1,3,8,0,10,0,9,0,14,6,15,0,13,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step102372 : Forces 17 181 16 [1,3,8,0,10,0,9,0,14,6,15,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step129327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129328⟩, True.intro⟩, step129329⟩, True.intro⟩, step129330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129331⟩, True.intro⟩, step129332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102373 : Forces 17 181 16 [1,3,8,0,10,0,9,0,14,6,0,15,13,0,5,2] [] Required := by
  refine priced 10001 [(103,p 0x42839a41cc4282d43569325a0e54a31478e41872083902),(619,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(309,p 0x42839a41cc366ad431692a520e44731468a41852082902),(103,p 0x39ce16b588420318c)] ?_
  decide +kernel

theorem step102374 : Forces 17 181 16 [1,3,8,0,10,0,9,0,14,6,0,0,13,15,5,2] [] Required := by
  refine collision 8 10 13 15 20 ?_
  decide +kernel

theorem step81941 : Forces 17 181 15 [1,3,8,0,10,0,9,0,14,6,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step102368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102369⟩, True.intro⟩, step102370⟩, True.intro⟩, step102371⟩, True.intro⟩, True.intro⟩, step102372⟩, step102373⟩, True.intro⟩, step102374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102375 : Forces 17 181 16 [1,3,8,0,10,0,9,0,0,6,14,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step102376 : Forces 17 181 16 [1,3,8,15,10,0,9,0,0,6,14,0,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d072a498a1cc40c61863083182),(4,p 0x42839a85062c6b146572d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b1ac5195ca41c99062873103186),(8,p 0x42839a6cc62c63145d5250722398a),(4,p 0x41ce32631655121071e318a),(2,p 0x1073863184c8420318c)] ?_
  decide +kernel

theorem step129333 : Forces 17 181 17 [1,3,8,0,10,15,9,0,0,6,14,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d0714830941478c41862083102),(4,p 0x42839a85062c6b146572d0714830841478c41862083102),(12,p 0x42839a84e62c6b14657290712830841478c41852082902),(8,p 0x2141cd366316318a2ea92838841858841842082102),(4,p 0x10738c98c59544841c2108),(2,p 0x1073863184c84202108)] ?_
  decide +kernel

theorem step129334 : Forces 17 181 17 [1,3,8,16,10,15,9,0,0,6,14,0,13,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step129335 : Forces 17 181 17 [1,3,8,0,10,15,9,16,0,6,14,0,13,0,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step156055 : Forces 17 181 18 [1,3,8,0,10,15,9,0,16,6,14,0,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d0714830941478c41862083102),(4,p 0x2141cd428316358a18c4972d0714830841478c41862083102),(12,p 0x2141cd427316358a18c497290712830841478c41852082902),(8,p 0x850734d98c58c628a92838841858841842082102),(4,p 0x41ce32631644841c2108),(2,p 0x41ce18c6084202108)] ?_
  decide +kernel

theorem step156056 : Forces 17 181 18 [1,3,8,17,10,15,9,0,16,6,14,0,13,0,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step156057 : Forces 17 181 18 [1,3,8,0,10,15,9,17,16,6,14,0,13,0,5,2] [] Required := by
  refine priced 9993 [(519,p 0x2141cd428316418a1ac48c62088e41872083902),(130,p 0x850734d9ac58c62868a41852082902)] ?_
  decide +kernel

theorem step156058 : Forces 17 181 18 [1,3,8,0,10,15,9,0,16,6,14,17,13,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x850734839841cb1ee5192d0714830a41478e41872083902),(1,p 0xe7384210)] ?_
  decide +kernel

theorem step156059 : Forces 17 181 18 [1,3,8,0,10,15,9,0,16,6,14,0,13,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step129336 : Forces 17 181 17 [1,3,8,0,10,15,9,0,16,6,14,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step156055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156058⟩, True.intro⟩, step156059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129337 : Forces 17 181 17 [1,3,8,0,10,15,9,0,0,6,14,16,13,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141cd20e61072c83946d92d0714830a41478e41872083902)] ?_
  decide +kernel

theorem step129338 : Forces 17 181 17 [1,3,8,0,10,15,9,0,0,6,14,0,13,16,5,2] [] Required := by
  refine collision 4 7 12 15 34 ?_
  decide +kernel

theorem step102377 : Forces 17 181 16 [1,3,8,0,10,15,9,0,0,6,14,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step129333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129335⟩, step129336⟩, True.intro⟩, True.intro⟩, step129337⟩, True.intro⟩, step129338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102378 : Forces 17 181 16 [1,3,8,0,10,0,9,15,0,6,14,0,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x42839a7cd62c6b145cb4a0524e44831468a41852082902),(1,p 0x39ce18c6094a4318c)] ?_
  decide +kernel

theorem step129339 : Forces 17 181 17 [1,3,8,0,10,0,9,0,15,6,14,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step129340 : Forces 17 181 17 [1,3,8,16,10,0,9,0,15,6,14,0,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d072a498a1cc40c61863083182),(4,p 0x2141cd428316358a18c4972d072a418a1cc40c61863083182),(12,p 0x85073509cc58d62863125ca41c99062873103186),(8,p 0x10a0e69b318b18c515250722398a),(4,p 0x10738c98c59121071e318a),(2,p 0x41ce18c608420318c)] ?_
  decide +kernel

theorem step129341 : Forces 17 181 17 [1,3,8,0,10,16,9,0,15,6,14,0,13,0,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step129342 : Forces 17 181 17 [1,3,8,0,10,0,9,16,15,6,14,0,13,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x85073509ac58d62863124c831468a41852082902),(588,p 0x42839a74d62c631444731458a41852082902),(589,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step129343 : Forces 17 181 17 [1,3,8,0,10,0,9,0,15,6,14,16,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step129344 : Forces 17 181 17 [1,3,8,0,10,0,9,0,15,6,14,0,13,16,5,2] [] Required := by
  refine collision 8 10 13 15 21 ?_
  decide +kernel

theorem step102379 : Forces 17 181 16 [1,3,8,0,10,0,9,0,15,6,14,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step129339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129340⟩, True.intro⟩, step129341⟩, True.intro⟩, step129342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129343⟩, True.intro⟩, step129344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102380 : Forces 17 181 16 [1,3,8,0,10,0,9,0,0,6,14,15,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e690730cae520e44831468a41852082902)] ?_
  decide +kernel

theorem step102381 : Forces 17 181 16 [1,3,8,0,10,0,9,0,0,6,14,0,13,15,5,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step81942 : Forces 17 181 15 [1,3,8,0,10,0,9,0,0,6,14,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step102375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102376⟩, True.intro⟩, step102377⟩, True.intro⟩, step102378⟩, step102379⟩, True.intro⟩, True.intro⟩, step102380⟩, True.intro⟩, step102381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81943 : Forces 17 181 15 [1,3,8,0,10,0,9,0,0,6,0,14,13,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x85073483988505a8db25a0e54a31478e41872083902),(1,p 0x85073483986cd5a8cae520e4c831468a41852082902),(1,p 0x85073483986cd5a8baa520e44831468a41852082902),(1,p 0x739c4c8420318c)] ?_
  decide +kernel

theorem step81944 : Forces 17 181 15 [1,3,8,0,10,0,9,0,0,6,0,0,13,14,5,2] [] Required := by
  refine priced 9999 [(882,p 0x216cd5a8baa520e44831468a41852082902),(147,p 0x1b64c5a8baa4a0e44731468a41852082902),(736,p 0x6572d6a2a42103c63142108),(735,p 0x325ad6548420318c)] ?_
  decide +kernel

theorem step65594 : Forces 17 181 14 [1,3,8,0,10,0,9,0,0,6,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step81937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81938⟩, True.intro⟩, step81939⟩, True.intro⟩, step81940⟩, step81941⟩, True.intro⟩, step81942⟩, step81943⟩, True.intro⟩, step81944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65595 : Forces 17 181 14 [1,3,8,0,10,0,9,0,0,6,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac99084063182108)] ?_
  decide +kernel

theorem step65596 : Forces 17 181 14 [1,3,8,0,0,10,9,0,0,6,0,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x2186184d5a8cb25a0e29062678c41862083102),(4,p 0x2186184d5a8cae5a0e29062278c41862083102),(12,p 0x2186174d5a8cae520e25062278c41852082902),(8,p 0x2185b64c5a8baa4a0e21061e58841842082102),(4,p 0x10b6cb25ad455121071a2108),(2,p 0x10b6c96b5932108162108)] ?_
  decide +kernel

theorem step65597 : Forces 17 181 14 [1,3,8,13,0,10,9,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(476,p 0x10c30b66ad46d72d071483111ca40e51862883142),(476,p 0x42db6c96b5154c841c314a),(953,p 0x42db2c96b51544841c314a),(476,p 0x42db25ad64c8420294a)] ?_
  decide +kernel

theorem step65598 : Forces 17 181 14 [1,3,8,0,13,10,9,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(303,p 0x10c30c282d46d92d0714830a41488e41872083902),(61,p 0x10c30c27ad46d92d0714830a41488e41872083902),(242,p 0x10c30b66ad4657290712830841478c41862083102),(667,p 0x42db2b96b51544841c2108),(424,p 0x75b318c264210)] ?_
  decide +kernel

theorem step81945 : Forces 17 181 15 [1,3,8,0,0,10,9,13,0,6,0,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30c26ad464c4a05a4e29262678c41862083102),(4,p 0x10c30c26ad464b4a05a4e29262278c41862083102),(12,p 0x10c30ba6ad464b4a0524e25262278c41852082902),(8,p 0x8616d9316a2e525025271e58841842082102),(4,p 0x10b6cb25ad429291a2108),(2,p 0x42db25ad62529162108)] ?_
  decide +kernel

theorem step81946 : Forces 17 181 15 [1,3,8,14,0,10,9,13,0,6,0,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step81947 : Forces 17 181 15 [1,3,8,0,14,10,9,13,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x86185d356a325a502d2714930949478c41862083102),(185,p 0x430c2d9ab5172d2814938949878c41862083102),(370,p 0x42db2b96b50a4a42108),(370,p 0x75b64b5ac4a52),(1297,p 0x3adb25ad6)] ?_
  decide +kernel

theorem step81948 : Forces 17 181 15 [1,3,8,0,0,10,9,13,14,6,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x430c2d9ab50c5a462d02d672678c41862083102),(1053,p 0x10c2db262d42d691e58841842082102),(175,p 0x216d92d6b162108),(702,p 0x1b64b5ac294a)] ?_
  decide +kernel

theorem step81949 : Forces 17 181 15 [1,3,8,0,0,10,9,13,0,6,14,0,0,0,5,2] [] Required := by
  refine priced 10003 [(375,p 0x86185062c83146cc4a0624e2d262a89041872083902),(34,p 0x86184d62c6b1464b4a05a4e29262278c41862083102),(272,p 0x430b66316318a2e525025271e58841842082102),(239,p 0x2175b318b18c51525281a48841842082102),(494,p 0x10b663182529162108)] ?_
  decide +kernel

theorem step102382 : Forces 17 181 16 [1,3,8,0,0,10,9,13,0,6,0,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step102383 : Forces 17 181 16 [1,3,8,15,0,10,9,13,0,6,0,14,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step102384 : Forces 17 181 16 [1,3,8,0,15,10,9,13,0,6,0,14,0,0,5,2] [] Required := by
  refine priced 9999 [(71,p 0x430a0d621416a366a50312716930a49489041872083902),(638,p 0x218506b0e9ab5192d2814938a49878c41862083102),(426,p 0x84d6b4b96b50a4a42108),(780,p 0xe9ad68b5ac4a52),(496,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step102385 : Forces 17 181 16 [1,3,8,0,0,10,9,13,15,6,0,14,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x10c283586cd5a862d22d682268c41852082902),(834,p 0x10b66b5864b5a86922106)] ?_
  decide +kernel

theorem step102386 : Forces 17 181 16 [1,3,8,0,0,10,9,13,0,6,15,14,0,0,5,2] [] Required := by
  refine priced 10008 [(455,p 0x430a0d6106ac83546cc4a0624e2d262a88e41872083902),(454,p 0x42e9ad61525281a48841842082102),(455,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step129345 : Forces 17 181 17 [1,3,8,0,0,10,9,13,0,6,0,14,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step129346 : Forces 17 181 17 [1,3,8,16,0,10,9,13,0,6,0,14,15,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x2141cd20e61b356a325a5029271493111ca40e51862883142),(1250,p 0x41ce325ad45494a0314a),(833,p 0x10738c96b50a4a4314a)] ?_
  decide +kernel

theorem step129347 : Forces 17 181 17 [1,3,8,0,16,10,9,13,0,6,0,14,15,0,5,2] [] Required := by
  refine priced 9997 [(241,p 0x2141cd20e621416a3662502d2716930a49489041872083902),(361,p 0x10a0e690730d9ab5192d2814938a49878c41862083102),(964,p 0x10738b96b50a4a42108),(241,p 0xe7385ad6)] ?_
  decide +kernel

theorem step129348 : Forces 17 181 17 [1,3,8,0,0,10,9,13,16,6,0,14,15,0,5,2] [] Required := by
  refine collision 7 9 11 13 29 ?_
  decide +kernel

theorem step129349 : Forces 17 181 17 [1,3,8,0,0,10,9,13,0,6,16,14,15,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step129350 : Forces 17 181 17 [1,3,8,0,0,10,9,13,0,6,0,14,15,16,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e58841842082102),(1666,p 0x2e5ad429291a2108)] ?_
  decide +kernel

theorem step102387 : Forces 17 181 16 [1,3,8,0,0,10,9,13,0,6,0,14,15,0,5,2] [] Required := by
  refine splitGap ?_ step129345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129346⟩, step129347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129348⟩, True.intro⟩, step129349⟩, True.intro⟩, True.intro⟩, step129350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102388 : Forces 17 181 16 [1,3,8,0,0,10,9,13,0,6,0,14,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step81950 : Forces 17 181 15 [1,3,8,0,0,10,9,13,0,6,0,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step102382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102383⟩, step102384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102385⟩, True.intro⟩, step102386⟩, True.intro⟩, step102387⟩, step102388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102389 : Forces 17 181 16 [1,3,8,0,0,10,9,13,0,6,0,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a05a4e29262678c41862083102),(4,p 0x8507350c26ad464b4a05a4e29262278c41862083102),(12,p 0x8507350ba6ad464b4a0524e25262278c41852082902),(8,p 0x42839a6d9316a2e525025271e58841842082102),(4,p 0x10738cb25ad429291a2108),(2,p 0x41ce325ad62529162108)] ?_
  decide +kernel

theorem step102390 : Forces 17 181 16 [1,3,8,15,0,10,9,13,0,6,0,0,14,0,5,2] [] Required := by
  refine priced 10002 [(303,p 0x42839a85b356a325a502d2714931120a40e51872883942),(758,p 0x42839a6d9316a2e525025271e2948),(909,p 0x41ce32b96b50a4a4314a)] ?_
  decide +kernel

theorem step102391 : Forces 17 181 16 [1,3,8,0,15,10,9,13,0,6,0,0,14,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0x2141cd42e9ab5192d2816938a49878c41862083102),(371,p 0x2141cd42d9ab5192d2814938a49878c41862083102),(370,p 0x10738cae5ad45494a02108),(370,p 0x739c64b5ac4a52),(1482,p 0x39ce325ad6)] ?_
  decide +kernel

theorem step102392 : Forces 17 181 16 [1,3,8,0,0,10,9,13,15,6,0,0,14,0,5,2] [] Required := by
  refine priced 9999 [(104,p 0x10a0e6a16cd5a862d22d682278c41862083102),(729,p 0x10a0e6a16cd5a862d22d682268a41852082902),(417,p 0x850734db262d42d691e58841842082102),(417,p 0xb5ac294a)] ?_
  decide +kernel

theorem step102393 : Forces 17 181 16 [1,3,8,0,0,10,9,13,0,6,15,0,14,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x42839a85062c83146cc4a05a4e2d262a89041872083902),(351,p 0x2141cd366316318a2e525025271e58841842082102),(351,p 0x10a0e69b318b18c51729281e58841842082102),(175,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step129351 : Forces 17 181 17 [1,3,8,0,0,10,9,13,0,6,0,15,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step129352 : Forces 17 181 17 [1,3,8,16,0,10,9,13,0,6,0,15,14,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x2141cd20e61b356a325a5029271493111ca40e51862883142),(1250,p 0x41ce325ad45494a0314a),(833,p 0x10738c96b50a4a4314a)] ?_
  decide +kernel

theorem step129353 : Forces 17 181 17 [1,3,8,0,16,10,9,13,0,6,0,15,14,0,5,2] [] Required := by
  refine priced 9997 [(241,p 0x2141cd20e621416a3662502d2716930a49489041872083902),(361,p 0x10a0e690730d9ab5192d2814938a49878c41862083102),(964,p 0x10738b96b50a4a42108),(241,p 0xe7385ad6)] ?_
  decide +kernel

theorem step129354 : Forces 17 181 17 [1,3,8,0,0,10,9,13,16,6,0,15,14,0,5,2] [] Required := by
  refine collision 7 9 11 13 29 ?_
  decide +kernel

theorem step129355 : Forces 17 181 17 [1,3,8,0,0,10,9,13,0,6,16,15,14,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step129356 : Forces 17 181 17 [1,3,8,0,0,10,9,13,0,6,0,15,14,16,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e58841842082102),(1666,p 0x2e5ad429291a2108)] ?_
  decide +kernel

theorem step102394 : Forces 17 181 16 [1,3,8,0,0,10,9,13,0,6,0,15,14,0,5,2] [] Required := by
  refine splitGap ?_ step129351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129352⟩, step129353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129354⟩, True.intro⟩, step129355⟩, True.intro⟩, True.intro⟩, step129356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102395 : Forces 17 181 16 [1,3,8,0,0,10,9,13,0,6,0,0,14,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step81951 : Forces 17 181 15 [1,3,8,0,0,10,9,13,0,6,0,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step102389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102390⟩, step102391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102392⟩, True.intro⟩, step102393⟩, step102394⟩, True.intro⟩, step102395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81952 : Forces 17 181 15 [1,3,8,0,0,10,9,13,0,6,0,0,0,14,5,2] [] Required := by
  refine collision 5 7 13 15 19 ?_
  decide +kernel

theorem step65599 : Forces 17 181 14 [1,3,8,0,0,10,9,13,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step81945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81946⟩, step81947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81948⟩, True.intro⟩, step81949⟩, step81950⟩, step81951⟩, step81952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65600 : Forces 17 181 14 [1,3,8,0,0,10,9,0,13,6,0,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step65601 : Forces 17 181 14 [1,3,8,0,0,10,9,0,0,6,13,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

end Pure17L181
