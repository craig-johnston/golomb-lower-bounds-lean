import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89450 : Forces 17 181 15 [1,3,0,0,9,0,0,0,10,8,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4caea92628f34618830c2),(4,p 0x8506b109ab50c5a4baea90628f34618830c2),(12,p 0x8506b0e9ab50c5a4baa990628f34518828c2),(8,p 0x84d6b0c98b50b5a4aa688e628b24418820c2),(4,p 0x6b5a64b5a88a278c62891c318818c2),(2,p 0x6b5a2d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step89451 : Forces 17 181 15 [1,3,14,0,9,0,0,0,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step89452 : Forces 17 181 15 [1,3,0,14,9,0,0,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x42835874d5a862d25d54c8314398834518828c2),(1,p 0x16b5913c631818c6)] ?_
  decide +kernel

theorem step111586 : Forces 17 181 16 [1,3,0,0,9,14,0,0,10,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e612728f34618830c2),(4,p 0x42835884d5a862d25d728e610728f34618830c2),(12,p 0x42835874d5a862d25d524e610728f34518828c2),(8,p 0x426b5864c5a85ad255320e60e728b24418820c2),(4,p 0x1ad6992d6a2288e73091c318818c2),(2,p 0x1ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step111587 : Forces 17 181 16 [1,3,15,0,9,14,0,0,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step111588 : Forces 17 181 16 [1,3,0,15,9,14,0,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d431692ea92730739439c82c518828c2)] ?_
  decide +kernel

theorem step140963 : Forces 17 181 17 [1,3,0,0,9,14,15,0,10,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step140964 : Forces 17 181 17 [1,3,16,0,9,14,15,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step140965 : Forces 17 181 17 [1,3,0,16,9,14,15,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d25ca41c4a0c2c518828c2),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step140966 : Forces 17 181 17 [1,3,0,0,9,14,15,16,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d4316916b40d2c518828c2)] ?_
  decide +kernel

theorem step140967 : Forces 17 181 17 [1,3,0,0,9,14,15,0,10,8,16,12,0,6,5,2] [] Required := by
  refine priced 10002 [(426,p 0x8506b0835639aa325a0e290612828f34618830c2),(425,p 0x2141ac1ad597290710830d2c518828c2),(213,p 0x35ad1084091c318818c2),(425,p 0x21081218c6)] ?_
  decide +kernel

theorem step140968 : Forces 17 181 17 [1,3,0,0,9,14,15,0,10,8,0,12,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step111589 : Forces 17 181 16 [1,3,0,0,9,14,15,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step140963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140964⟩, step140965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140966⟩, True.intro⟩, True.intro⟩, step140967⟩, True.intro⟩, step140968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111590 : Forces 17 181 16 [1,3,0,0,9,14,0,15,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 10002 [(308,p 0x2141ac4272d4316918b41728e612728f34618830c2),(615,p 0x2141ac3662d4316916b41524e610728d2c518828c2),(154,p 0x6b5a2d6b0e73891c318818c2),(308,p 0x5ad61ce71218c6)] ?_
  decide +kernel

theorem step111591 : Forces 17 181 16 [1,3,0,0,9,14,0,0,10,8,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step111592 : Forces 17 181 16 [1,3,0,0,9,14,0,0,10,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e612728f34618830c2),(4,p 0x84d5a862d25d728e610728f34618830c2),(12,p 0x74d5a862d25d524e610728f34518828c2),(8,p 0x64c5a85ad255320e60e728b24418820c2),(4,p 0x192d6a2288e73091c318818c2),(2,p 0xb5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step89453 : Forces 17 181 15 [1,3,0,0,9,14,0,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step111586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111587⟩, step111588⟩, True.intro⟩, True.intro⟩, step111589⟩, step111590⟩, True.intro⟩, True.intro⟩, step111591⟩, True.intro⟩, step111592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89454 : Forces 17 181 15 [1,3,0,0,9,0,14,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 10004 [(164,p 0x42835884f5a86ad264b41ca92628f34618830c2),(246,p 0x4283586cc5a862d25ca41c990628d2c518828c2),(574,p 0x4283586cc5a862d25ca41c88e628d2c518828c2),(491,p 0xb5ac421018c61218c6),(164,p 0x2d6b10840631818c6)] ?_
  decide +kernel

theorem step89455 : Forces 17 181 15 [1,3,0,0,9,0,0,14,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 10002 [(308,p 0x42835884e5a862d231682ea92628f34618830c2),(615,p 0x4283586cc5a862d22d682a990628d2c518828c2),(154,p 0x6b5a2d6b1e68c62891c318818c2),(308,p 0x16b58f18c61218c6)] ?_
  decide +kernel

theorem step89456 : Forces 17 181 15 [1,3,0,0,9,0,0,0,10,8,14,12,0,6,5,2] [] Required := by
  refine priced 10004 [(561,p 0x2141ac20d58e6a8caea92628f34618830c2),(187,p 0x10a0d60d6acbaa88e628f2c518828c2),(187,p 0xd6b489e68c628b1c318818c2),(280,p 0x35ad2278c63091c318818c2),(187,p 0x44f18c61218c6)] ?_
  decide +kernel

theorem step89457 : Forces 17 181 15 [1,3,0,0,9,0,0,0,10,8,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4caea92628f34618830c2),(4,p 0x109ab50c5a4baea90628f34618830c2),(12,p 0xe9ab50c5a4baa990628f34518828c2),(8,p 0xc98b50b5a4aa688e628b24418820c2),(4,p 0x64b5a88a278c62891c318818c2),(2,p 0x2d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step71560 : Forces 17 181 14 [1,3,0,0,9,0,0,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step89450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89451⟩, step89452⟩, True.intro⟩, step89453⟩, step89454⟩, step89455⟩, True.intro⟩, True.intro⟩, step89456⟩, True.intro⟩, step89457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53214 : Forces 17 181 13 [1,3,0,0,9,0,0,0,10,8,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71560
  decide +kernel

theorem step53215 : Forces 17 181 13 [1,3,0,0,9,0,0,0,10,8,0,0,12,6,5,2] [] Required := by
  refine collision 8 10 12 14 18 ?_
  decide +kernel

theorem step53216 : Forces 17 181 13 [1,3,0,0,9,0,0,0,0,8,10,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c28316358a32caea92628f34618830c2),(4,p 0x10c28316358a32baea90628f34618830c2),(12,p 0x10c27316358a32baa990628f34518828c2),(8,p 0x10b66316318a2eaa688e628b24418820c2),(4,p 0x6d9318b2a8a278c62891c318818c2),(2,p 0x6cc6309a278c63091c318818c2)] ?_
  decide +kernel

theorem step53217 : Forces 17 181 13 [1,3,12,0,9,0,0,0,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c61344739c2108)] ?_
  decide +kernel

theorem step53218 : Forces 17 181 13 [1,3,0,12,9,0,0,0,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x861398b18c5195d5448314398834518828c2),(1,p 0x2689e318c)] ?_
  decide +kernel

theorem step53219 : Forces 17 181 13 [1,3,0,0,9,12,0,0,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x861418b20c51965728e612729134618830c2),(256,p 0x74c630aa288e730b1c318818c2),(257,p 0x74c630aa278e730b1c318818c2),(512,p 0x6cc630aa278e730b1c318818c2),(257,p 0x1b318c2a88e738b1c318818c2),(256,p 0x1344739c2108),(513,p 0x4210)] ?_
  decide +kernel

theorem step89458 : Forces 17 181 15 [1,3,0,0,9,0,12,0,0,8,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step89459 : Forces 17 181 15 [1,3,14,0,9,0,12,0,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step111593 : Forces 17 181 16 [1,3,0,14,9,0,12,0,0,8,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step111594 : Forces 17 181 16 [1,3,15,14,9,0,12,0,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step140969 : Forces 17 181 17 [1,3,0,14,9,15,12,0,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c96838a4184a0a34618830c2),(4,p 0x10c28316358a32b96838a418420a34618830c2),(12,p 0x10c27316358a32b948389418420a34518828c2),(8,p 0x85b318b18c51754941c420c24418820c2),(4,p 0x1b64c62caa2420e1c318818c2),(2,p 0x1b318c2642101c318818c2)] ?_
  decide +kernel

theorem step140970 : Forces 17 181 17 [1,3,16,14,9,15,12,0,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c96838a4184a0a),(4,p 0x10c28316358a32b96838a418420a),(12,p 0x10c27316358a32b948389418420a),(8,p 0x85b318b18c51754941c420c),(4,p 0x1b64c62caa2420e),(2,p 0x1b318c264210)] ?_
  decide +kernel

theorem step140971 : Forces 17 181 17 [1,3,0,14,9,15,12,16,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 10007 [(556,p 0x861418b20c519312816938a4984a4a3c718838c2),(555,p 0x74c63052521c318818c2)] ?_
  decide +kernel

theorem step140972 : Forces 17 181 17 [1,3,0,14,9,15,12,0,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step140973 : Forces 17 181 17 [1,3,0,14,9,15,12,0,0,8,10,16,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0x10a0d6106ac83546592d0714830941442083c718838c2),(185,p 0x109cd61754941c420c2c518828c2),(555,p 0x264210)] ?_
  decide +kernel

theorem step140974 : Forces 17 181 17 [1,3,0,14,9,15,12,0,0,8,10,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step111595 : Forces 17 181 16 [1,3,0,14,9,15,12,0,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140971⟩, step140972⟩, True.intro⟩, True.intro⟩, step140973⟩, step140974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140975 : Forces 17 181 17 [1,3,0,14,9,0,12,15,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step140976 : Forces 17 181 17 [1,3,16,14,9,0,12,15,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x10c28316418a32625031272e518a24c41061873083982),(46,p 0x10c28316418a32625031272a498a20c40e61863083182),(2,p 0x10c283163d8a3262502d272a498a20c40e61863083182),(78,p 0x10c28316358a325a502d272a418a1cc40c61863083182),(321,p 0x430a0c58c628c96940a49c99062873103186),(379,p 0x217cc62c63145ca4a04a4e4473143188),(81,p 0x10b66316318a2e5250252722398a),(308,p 0x42c98c59729281e398a),(14,p 0x36631825291e318a),(29,p 0xd98c6094a4318c),(754,p 0x18c6094a4318c),(224,p 0xc630318c)] ?_
  decide +kernel

theorem step164229 : Forces 17 181 18 [1,3,0,14,9,16,12,15,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step164230 : Forces 17 181 18 [1,3,17,14,9,16,12,15,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 5 5 8 43 ?_
  decide +kernel

theorem step164231 : Forces 17 181 18 [1,3,0,14,9,16,12,15,17,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step164232 : Forces 17 181 18 [1,3,0,14,9,16,12,15,0,8,10,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164233 : Forces 17 181 18 [1,3,0,14,9,16,12,15,0,8,10,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step140977 : Forces 17 181 17 [1,3,0,14,9,16,12,15,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164231⟩, True.intro⟩, True.intro⟩, step164232⟩, step164233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164234 : Forces 17 181 18 [1,3,0,14,9,0,12,15,16,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step164235 : Forces 17 181 18 [1,3,17,14,9,0,12,15,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step177305 : Forces 17 181 20 [1,3,0,14,9,17,12,15,16,8,10,0,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step177306 : Forces 17 181 20 [1,3,19,14,9,17,12,15,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 3 5 23 ?_
  decide +kernel

theorem step177307 : Forces 17 181 20 [1,3,0,14,9,17,12,15,16,8,10,19,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 29 ?_
  decide +kernel

theorem step177899 : Forces 17 181 21 [1,3,0,14,9,17,12,15,16,8,10,0,19,6,5,2] [20] Required := by
  refine priced 282 [(4,p 0x21418b1ac50c624631034618830c2),(4,p 0x10a0c58d628631234618830c2),(12,p 0x109cc58d628631234518828c2),(8,p 0x6cc62c631424418820c2),(4,p 0x3263161c318818c2),(2,p 0x63181c318818c2)] ?_
  decide +kernel

theorem step177900 : Forces 17 181 21 [1,3,20,14,9,17,12,15,16,8,10,0,19,6,5,2] [] Required := by
  refine collision 2 4 8 11 34 ?_
  decide +kernel

theorem step177901 : Forces 17 181 21 [1,3,0,14,9,17,12,15,16,8,10,20,19,6,5,2] [] Required := by
  refine collision 10 12 12 15 30 ?_
  decide +kernel

theorem step177308 : Forces 17 181 20 [1,3,0,14,9,17,12,15,16,8,10,0,19,6,5,2] [] Required := by
  refine splitGap ?_ step177899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174602 : Forces 17 181 19 [1,3,0,14,9,17,12,15,16,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step177305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177307⟩, step177308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164236 : Forces 17 181 18 [1,3,0,14,9,17,12,15,16,8,10,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step174602
  decide +kernel

theorem step164237 : Forces 17 181 18 [1,3,0,14,9,0,12,15,16,8,10,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164238 : Forces 17 181 18 [1,3,0,14,9,0,12,15,16,8,10,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 14 23 ?_
  decide +kernel

theorem step140978 : Forces 17 181 17 [1,3,0,14,9,0,12,15,16,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164235⟩, True.intro⟩, True.intro⟩, step164236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164237⟩, step164238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140979 : Forces 17 181 17 [1,3,0,14,9,0,12,15,0,8,10,16,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x10a0d6106ac735464c4a05a4e4c8314398834618830c2),(1429,p 0x12948631818c6)] ?_
  decide +kernel

theorem step140980 : Forces 17 181 17 [1,3,0,14,9,0,12,15,0,8,10,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step111596 : Forces 17 181 16 [1,3,0,14,9,0,12,15,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140976⟩, True.intro⟩, True.intro⟩, step140977⟩, True.intro⟩, True.intro⟩, step140978⟩, True.intro⟩, True.intro⟩, step140979⟩, step140980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111597 : Forces 17 181 16 [1,3,0,14,9,0,12,0,15,8,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step111598 : Forces 17 181 16 [1,3,0,14,9,0,12,0,0,8,10,15,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac20d58e6a8cb25a0e4c8314398834618830c2),(1429,p 0x990840631818c6)] ?_
  decide +kernel

theorem step111599 : Forces 17 181 16 [1,3,0,14,9,0,12,0,0,8,10,0,15,6,5,2] [] Required := by
  refine priced 9999 [(333,p 0x10a0c58e628cae5a0e548314418834618830c2),(667,p 0x109ac58c628bae520e44731439882c518828c2),(333,p 0x4c8420318c)] ?_
  decide +kernel

theorem step89460 : Forces 17 181 15 [1,3,0,14,9,0,12,0,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111594⟩, True.intro⟩, True.intro⟩, step111595⟩, True.intro⟩, step111596⟩, step111597⟩, True.intro⟩, True.intro⟩, step111598⟩, step111599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89461 : Forces 17 181 15 [1,3,0,0,9,14,12,0,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x430a0c590628db25a0e2d061482913c718838c2),(513,p 0x1d318c2a890838b1c318818c2),(256,p 0x6cc63099084091c318818c2)] ?_
  decide +kernel

theorem step111600 : Forces 17 181 16 [1,3,0,0,9,0,12,14,0,8,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step111601 : Forces 17 181 16 [1,3,15,0,9,0,12,14,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step140981 : Forces 17 181 17 [1,3,0,15,9,0,12,14,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step140982 : Forces 17 181 17 [1,3,16,15,9,0,12,14,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step164239 : Forces 17 181 18 [1,3,0,15,9,16,12,14,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step164240 : Forces 17 181 18 [1,3,17,15,9,16,12,14,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step164241 : Forces 17 181 18 [1,3,0,15,9,16,12,14,17,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step164242 : Forces 17 181 18 [1,3,0,15,9,16,12,14,0,8,10,17,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a3c718838c2),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step164243 : Forces 17 181 18 [1,3,0,15,9,16,12,14,0,8,10,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step140983 : Forces 17 181 17 [1,3,0,15,9,16,12,14,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164241⟩, True.intro⟩, True.intro⟩, step164242⟩, step164243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140984 : Forces 17 181 17 [1,3,0,15,9,0,12,14,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step140985 : Forces 17 181 17 [1,3,0,15,9,0,12,14,0,8,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step140986 : Forces 17 181 17 [1,3,0,15,9,0,12,14,0,8,10,0,16,6,5,2] [] Required := by
  refine priced 10003 [(267,p 0x85062c831464c4a05a4e549314418834618830c2),(533,p 0x84e62c63145cb4a0524e44831431882c518828c2),(667,p 0x18c61525281a318a1c318818c2)] ?_
  decide +kernel

theorem step111602 : Forces 17 181 16 [1,3,0,15,9,0,12,14,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140982⟩, True.intro⟩, True.intro⟩, step140983⟩, True.intro⟩, True.intro⟩, step140984⟩, True.intro⟩, True.intro⟩, step140985⟩, step140986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140987 : Forces 17 181 17 [1,3,0,0,9,15,12,14,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step140988 : Forces 17 181 17 [1,3,16,0,9,15,12,14,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step164244 : Forces 17 181 18 [1,3,0,16,9,15,12,14,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step164245 : Forces 17 181 18 [1,3,17,16,9,15,12,14,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step164246 : Forces 17 181 18 [1,3,0,16,9,15,12,14,17,8,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step164247 : Forces 17 181 18 [1,3,0,16,9,15,12,14,0,8,10,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step164248 : Forces 17 181 18 [1,3,0,16,9,15,12,14,0,8,10,0,17,6,5,2] [] Required := by
  refine priced 10007 [(455,p 0x10a0c590628c98940b49c524c34618830c2),(1136,p 0x19318b2a4a5024318818c2)] ?_
  decide +kernel

theorem step140989 : Forces 17 181 17 [1,3,0,16,9,15,12,14,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164246⟩, True.intro⟩, True.intro⟩, step164247⟩, step164248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140990 : Forces 17 181 17 [1,3,0,0,9,15,12,14,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step140991 : Forces 17 181 17 [1,3,0,0,9,15,12,14,0,8,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step140992 : Forces 17 181 17 [1,3,0,0,9,15,12,14,0,8,10,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step111603 : Forces 17 181 16 [1,3,0,0,9,15,12,14,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140988⟩, step140989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140990⟩, True.intro⟩, True.intro⟩, step140991⟩, step140992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140993 : Forces 17 181 17 [1,3,0,0,9,0,12,14,15,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step140994 : Forces 17 181 17 [1,3,16,0,9,0,12,14,15,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6063182108)] ?_
  decide +kernel

theorem step164249 : Forces 17 181 18 [1,3,0,16,9,0,12,14,15,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step164250 : Forces 17 181 18 [1,3,17,16,9,0,12,14,15,8,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step164251 : Forces 17 181 18 [1,3,0,16,9,17,12,14,15,8,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 29 ?_
  decide +kernel

theorem step164252 : Forces 17 181 18 [1,3,0,16,9,0,12,14,15,8,10,17,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0d60f6ac6b544c831439882c518828c2),(2500,p 0x631818c6)] ?_
  decide +kernel

theorem step164253 : Forces 17 181 18 [1,3,0,16,9,0,12,14,15,8,10,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step140995 : Forces 17 181 17 [1,3,0,16,9,0,12,14,15,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164250⟩, True.intro⟩, True.intro⟩, step164251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164252⟩, step164253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140996 : Forces 17 181 17 [1,3,0,0,9,16,12,14,15,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step140997 : Forces 17 181 17 [1,3,0,0,9,0,12,14,15,8,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step140998 : Forces 17 181 17 [1,3,0,0,9,0,12,14,15,8,10,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step111604 : Forces 17 181 16 [1,3,0,0,9,0,12,14,15,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140994⟩, step140995⟩, True.intro⟩, step140996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140997⟩, step140998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111605 : Forces 17 181 16 [1,3,0,0,9,0,12,14,0,8,10,15,0,6,5,2] [] Required := by
  refine priced 10004 [(328,p 0x2141ac20d58f6a8c98940b49ca92629134618830c2),(328,p 0x2141ac20d58e6a8c98940b49c990628f34618830c2),(492,p 0x6b5a25290c63091c318818c2),(655,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step111606 : Forces 17 181 16 [1,3,0,0,9,0,12,14,0,8,10,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step89462 : Forces 17 181 15 [1,3,0,0,9,0,12,14,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111601⟩, step111602⟩, True.intro⟩, step111603⟩, True.intro⟩, True.intro⟩, step111604⟩, True.intro⟩, True.intro⟩, step111605⟩, step111606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111607 : Forces 17 181 16 [1,3,0,0,9,0,12,0,14,8,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step111608 : Forces 17 181 16 [1,3,15,0,9,0,12,0,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step140999 : Forces 17 181 17 [1,3,0,15,9,0,12,0,14,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step141000 : Forces 17 181 17 [1,3,16,15,9,0,12,0,14,8,10,0,0,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ec98c59321071e318a)] ?_
  decide +kernel

theorem step164254 : Forces 17 181 18 [1,3,0,15,9,16,12,0,14,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step164255 : Forces 17 181 18 [1,3,17,15,9,16,12,0,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step177309 : Forces 17 181 20 [1,3,0,15,9,16,12,17,14,8,10,0,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step177310 : Forces 17 181 20 [1,3,19,15,9,16,12,17,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 22 ?_
  decide +kernel

theorem step177311 : Forces 17 181 20 [1,3,0,15,9,16,12,17,14,8,10,19,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 29 ?_
  decide +kernel

theorem step177312 : Forces 17 181 20 [1,3,0,15,9,16,12,17,14,8,10,0,19,6,5,2] [] Required := by
  refine collision 8 11 12 16 32 ?_
  decide +kernel

theorem step174603 : Forces 17 181 19 [1,3,0,15,9,16,12,17,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step177309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177311⟩, step177312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164256 : Forces 17 181 18 [1,3,0,15,9,16,12,17,14,8,10,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step174603
  decide +kernel

theorem step164257 : Forces 17 181 18 [1,3,0,15,9,16,12,0,14,8,10,17,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x8506b0835641aa1ad4992d0714830941442083c718838c2),(1177,p 0x842018c6)] ?_
  decide +kernel

theorem step164258 : Forces 17 181 18 [1,3,0,15,9,16,12,0,14,8,10,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step141001 : Forces 17 181 17 [1,3,0,15,9,16,12,0,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164257⟩, step164258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164259 : Forces 17 181 18 [1,3,0,15,9,0,12,16,14,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step164260 : Forces 17 181 18 [1,3,17,15,9,0,12,16,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step164261 : Forces 17 181 18 [1,3,0,15,9,17,12,16,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step164262 : Forces 17 181 18 [1,3,0,15,9,0,12,16,14,8,10,17,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0735644831439882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step164263 : Forces 17 181 18 [1,3,0,15,9,0,12,16,14,8,10,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step141002 : Forces 17 181 17 [1,3,0,15,9,0,12,16,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164260⟩, True.intro⟩, True.intro⟩, step164261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164262⟩, step164263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141003 : Forces 17 181 17 [1,3,0,15,9,0,12,0,14,8,10,16,0,6,5,2] [] Required := by
  refine priced 9997 [(263,p 0x10a0d6106ac835435a9325a0e54931441883c618830c2),(526,p 0x42835839ab2e520e44831439882c518828c2),(264,p 0x6b5a21081a318a1c318818c2),(1052,p 0x10840631818c6)] ?_
  decide +kernel

theorem step141004 : Forces 17 181 17 [1,3,0,15,9,0,12,0,14,8,10,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step111609 : Forces 17 181 16 [1,3,0,15,9,0,12,0,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141000⟩, True.intro⟩, True.intro⟩, step141001⟩, True.intro⟩, step141002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141003⟩, step141004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141005 : Forces 17 181 17 [1,3,0,0,9,15,12,0,14,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step141006 : Forces 17 181 17 [1,3,16,0,9,15,12,0,14,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step164264 : Forces 17 181 18 [1,3,0,16,9,15,12,0,14,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step164265 : Forces 17 181 18 [1,3,17,16,9,15,12,0,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step177313 : Forces 17 181 20 [1,3,0,16,9,15,12,17,14,8,10,0,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step177314 : Forces 17 181 20 [1,3,19,16,9,15,12,17,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 22 ?_
  decide +kernel

theorem step177315 : Forces 17 181 20 [1,3,0,16,9,15,12,17,14,8,10,19,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 29 ?_
  decide +kernel

theorem step177316 : Forces 17 181 20 [1,3,0,16,9,15,12,17,14,8,10,0,19,6,5,2] [] Required := by
  refine collision 8 11 12 16 32 ?_
  decide +kernel

theorem step174604 : Forces 17 181 19 [1,3,0,16,9,15,12,17,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step177313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177315⟩, step177316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164266 : Forces 17 181 18 [1,3,0,16,9,15,12,17,14,8,10,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step174604
  decide +kernel

theorem step164267 : Forces 17 181 18 [1,3,0,16,9,15,12,0,14,8,10,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step164268 : Forces 17 181 18 [1,3,0,16,9,15,12,0,14,8,10,0,17,6,5,2] [] Required := by
  refine priced 9999 [(323,p 0x21418b1ac50c624b968389418420a34518828c2),(322,p 0x109cc58c62863125ca41c420c2c518828c2),(1290,p 0x19318b26420e1c318818c2)] ?_
  decide +kernel

theorem step141007 : Forces 17 181 17 [1,3,0,16,9,15,12,0,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164267⟩, step164268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141008 : Forces 17 181 17 [1,3,0,0,9,15,12,16,14,8,10,0,0,6,5,2] [] Required := by
  refine priced 10006 [(417,p 0x2185062c8314358918c4113c718838c2),(208,p 0x42c98c58b1c318818c2),(1042,p 0x3ac98c58b1c318818c2)] ?_
  decide +kernel

theorem step141009 : Forces 17 181 17 [1,3,0,0,9,15,12,0,14,8,10,16,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0d6106ac835439a932620e2d061482913c718838c2),(513,p 0x35ad10840b1c318818c2),(256,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step141010 : Forces 17 181 17 [1,3,0,0,9,15,12,0,14,8,10,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step111610 : Forces 17 181 16 [1,3,0,0,9,15,12,0,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141006⟩, step141007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141009⟩, step141010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141011 : Forces 17 181 17 [1,3,0,0,9,0,12,15,14,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step141012 : Forces 17 181 17 [1,3,16,0,9,0,12,15,14,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6063182108)] ?_
  decide +kernel

theorem step164269 : Forces 17 181 18 [1,3,0,16,9,0,12,15,14,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step164270 : Forces 17 181 18 [1,3,17,16,9,0,12,15,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 37 ?_
  decide +kernel

theorem step164271 : Forces 17 181 18 [1,3,0,16,9,17,12,15,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 29 ?_
  decide +kernel

theorem step164272 : Forces 17 181 18 [1,3,0,16,9,0,12,15,14,8,10,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164273 : Forces 17 181 18 [1,3,0,16,9,0,12,15,14,8,10,0,17,6,5,2] [] Required := by
  refine priced 10000 [(588,p 0x10a0c58d62863124c831439882c518828c2),(1177,p 0x19318b1e318a24318818c2)] ?_
  decide +kernel

theorem step141013 : Forces 17 181 17 [1,3,0,16,9,0,12,15,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164270⟩, True.intro⟩, True.intro⟩, step164271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164272⟩, step164273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141014 : Forces 17 181 17 [1,3,0,0,9,16,12,15,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step141015 : Forces 17 181 17 [1,3,0,0,9,0,12,15,14,8,10,16,0,6,5,2] [] Required := by
  refine priced 9998 [(308,p 0x42835841ab20d50d6a4a92629134618830c2),(307,p 0x2141ac20d58e6a8990628f34518828c2),(462,p 0x35ad0c63091c318818c2),(1846,p 0x18c61218c6)] ?_
  decide +kernel

theorem step141016 : Forces 17 181 17 [1,3,0,0,9,0,12,15,14,8,10,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step111611 : Forces 17 181 16 [1,3,0,0,9,0,12,15,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141012⟩, step141013⟩, True.intro⟩, step141014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141015⟩, step141016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111612 : Forces 17 181 16 [1,3,0,0,9,0,12,0,14,8,10,15,0,6,5,2] [] Required := by
  refine priced 9999 [(430,p 0x2141ac20d5906a86b5264b41ca9262913c618830c2),(215,p 0x8506b073565ca41c890628f2c518828c2),(538,p 0x6b5a21080c63091c318818c2),(860,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step111613 : Forces 17 181 16 [1,3,0,0,9,0,12,0,14,8,10,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3263164c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step89463 : Forces 17 181 15 [1,3,0,0,9,0,12,0,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111608⟩, step111609⟩, True.intro⟩, step111610⟩, True.intro⟩, step111611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111612⟩, step111613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89464 : Forces 17 181 15 [1,3,0,0,9,0,12,0,0,8,10,14,0,6,5,2] [] Required := by
  refine priced 5002 [(345,p 0x42835841ab1cd51964b41c990628f34618830c2),(172,p 0x1ad69544841c78c62891c318818c2),(345,p 0x26421018c61218c6)] ?_
  decide +kernel

theorem step89465 : Forces 17 181 15 [1,3,0,0,9,0,12,0,0,8,10,0,14,6,5,2] [] Required := by
  refine priced 10004 [(505,p 0x21418b1cc5195cb41ca90628f34618830c2),(152,p 0x21398b1ac5195cb41c990628f2c518828c2),(101,p 0x1f358b18c5175ca41c88e628d2c518828c2),(454,p 0x18c6154c841c78c628b1c318818c2),(101,p 0x18c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step71561 : Forces 17 181 14 [1,3,0,0,9,0,12,0,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89459⟩, step89460⟩, True.intro⟩, step89461⟩, True.intro⟩, step89462⟩, step89463⟩, True.intro⟩, True.intro⟩, step89464⟩, step89465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53220 : Forces 17 181 13 [1,3,0,0,9,0,12,0,0,8,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71561
  decide +kernel

end Pure17L181
