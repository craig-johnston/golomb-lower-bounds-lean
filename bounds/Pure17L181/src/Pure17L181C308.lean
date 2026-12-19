import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38270 : Forces 17 181 13 [1,3,0,0,0,6,0,0,8,0,11,10,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524cae51cc4cf34618830c2),(4,p 0x8506b083566cc524bae51cc44f34618830c2),(12,p 0x8506b073566cc524baa49cc44f34518828c2),(8,p 0x426b5864b524aa641cc3cb24418820c2),(4,p 0x6b5a5ca5248a239cc3491c318818c2),(2,p 0x6b5a294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step38271 : Forces 17 181 13 [1,3,12,0,0,6,0,0,8,0,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step38272 : Forces 17 181 13 [1,3,0,12,0,6,0,0,8,0,11,10,0,9,5,2] [] Required := by
  refine priced 9999 [(641,p 0x42835841ab36629265728e622394834618830c2),(128,p 0x42835841ab3662925d528e622394834618830c2),(257,p 0xa52889e39cc1c318818c2)] ?_
  decide +kernel

theorem step38273 : Forces 17 181 13 [1,3,0,0,12,6,0,0,8,0,11,10,0,9,5,2] [] Required := by
  refine priced 10003 [(247,p 0x42835841ab36629265728e612728f34618830c2),(494,p 0x42835841ab3662925d728e610728f34618830c2),(247,p 0x1ad69729492288e73091c318818c2),(123,p 0x1ad68a52888e73891c318818c2)] ?_
  decide +kernel

theorem step61123 : Forces 17 181 14 [1,3,0,0,0,6,12,0,8,0,11,10,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step61124 : Forces 17 181 14 [1,3,13,0,0,6,12,0,8,0,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step97321 : Forces 17 181 16 [1,3,0,13,0,6,12,0,8,0,11,10,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step97322 : Forces 17 181 16 [1,3,15,13,0,6,12,0,8,0,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step97323 : Forces 17 181 16 [1,3,0,13,15,6,12,0,8,0,11,10,0,9,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step97324 : Forces 17 181 16 [1,3,0,13,0,6,12,15,8,0,11,10,0,9,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10a0d6106acd98a48c5205a8e29462641483c618830c2),(483,p 0x42735835ab325a9229481e314824418820c2),(484,p 0x2135ac325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step97325 : Forces 17 181 16 [1,3,0,13,0,6,12,0,8,15,11,10,0,9,5,2] [] Required := by
  refine priced 5002 [(230,p 0x10a0d6106ac835439a932620e2d062641483c718838c2),(115,p 0x2139ac2a4a0e25061e314824418820c2),(172,p 0x1ad688420294a1c318818c2),(115,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step97326 : Forces 17 181 16 [1,3,0,13,0,6,12,0,8,0,11,10,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step77775 : Forces 17 181 15 [1,3,0,13,0,6,12,0,8,0,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step97321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97322⟩, True.intro⟩, step97323⟩, True.intro⟩, True.intro⟩, step97324⟩, True.intro⟩, step97325⟩, True.intro⟩, True.intro⟩, step97326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61125 : Forces 17 181 14 [1,3,0,13,0,6,12,0,8,0,11,10,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step77775
  decide +kernel

theorem step61126 : Forces 17 181 14 [1,3,0,0,13,6,12,0,8,0,11,10,0,9,5,2] [] Required := by
  refine priced 10001 [(81,p 0x2141ac20d5a13949325a0e29061482913c718838c2),(20,p 0x2141ac20d59b3149325a0e29061282913c718838c2),(296,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(21,p 0x2141ac20d59b31492e5a0e290612828f34618830c2),(289,p 0x2141ac20d59b31492e520e250612828f34618830c2),(404,p 0x6b5a5ca52489083891c318818c2)] ?_
  decide +kernel

theorem step61127 : Forces 17 181 14 [1,3,0,0,0,6,12,13,8,0,11,10,0,9,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step61128 : Forces 17 181 14 [1,3,0,0,0,6,12,0,8,13,11,10,0,9,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step61129 : Forces 17 181 14 [1,3,0,0,0,6,12,0,8,0,11,10,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step38274 : Forces 17 181 13 [1,3,0,0,0,6,12,0,8,0,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step61123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61124⟩, step61125⟩, step61126⟩, True.intro⟩, True.intro⟩, step61127⟩, True.intro⟩, step61128⟩, True.intro⟩, True.intro⟩, step61129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38275 : Forces 17 181 13 [1,3,0,0,0,6,0,12,8,0,11,10,0,9,5,2] [] Required := by
  refine priced 10002 [(602,p 0x42835841ab36629231482e51cc4cf34618830c2),(69,p 0x42835839ab325a9229482649cc3cd24418820c2),(232,p 0x2135ac325a9229482641cc3cb24418820c2),(23,p 0x6b5a5ca52439ce2c91c318818c2),(278,p 0x1ad68a52839ce2c91c318818c2),(23,p 0x35ad14a5091c318818c2)] ?_
  decide +kernel

theorem step38276 : Forces 17 181 13 [1,3,0,0,0,6,0,0,8,12,11,10,0,9,5,2] [] Required := by
  refine priced 9999 [(26,p 0x42835841ab20d5106a4cb261cc5513c718838c2),(208,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(235,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(208,p 0x2141ac20d58d6a8cae51cc44f34618830c2),(599,p 0xd6b489e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step38277 : Forces 17 181 13 [1,3,0,0,0,6,0,0,8,0,11,10,12,9,5,2] [] Required := by
  refine collision 10 12 12 14 21 ?_
  decide +kernel

theorem step19298 : Forces 17 181 12 [1,3,0,0,0,6,0,0,8,0,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38271⟩, step38272⟩, step38273⟩, True.intro⟩, step38274⟩, step38275⟩, True.intro⟩, step38276⟩, True.intro⟩, True.intro⟩, step38277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19299 : Forces 17 181 12 [1,3,0,0,0,6,0,0,8,0,0,10,11,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x216cc524cae51cc4cf34618830c2),(4,p 0x216cc524bae51cc44f34618830c2),(12,p 0x1d6cc524baa49cc44f34518828c2),(8,p 0x1964b524aa641cc3cb24418820c2),(4,p 0x195ca5248a239cc3491c318818c2),(2,p 0x17294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8072 : Forces 17 181 11 [1,3,0,0,0,6,0,0,8,0,0,0,10,9,5,2] [] Required := by
  refine priced 5001 [(18,p 0x86174d524cae51cc4cf34618830c2),(18,p 0x8616cc524cae51cc4cf34618830c2),(254,p 0x8616cc524bae51cc44f34618830c2),(18,p 0x8616cc524baa51cc3cd24418820c2),(163,p 0x7595cb524aa641cc3cd24418820c2),(145,p 0x6575ca52499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step3222 : Forces 17 181 10 [1,3,0,0,0,6,0,0,0,8,0,0,0,0,5,2] [9] Required := by
  refine priced 282 [(4,p 0x861861356a32cae51cc4cf34618830c2),(4,p 0x861861356a32bae51cc44f34618830c2),(12,p 0x86185d356a32baa49cc44f34518828c2),(8,p 0x8616d9316a2eaa641cc3cb24418820c2),(4,p 0x85b6592d6a2a8a239cc3491c318818c2),(2,p 0x85b64b5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8073 : Forces 17 181 11 [1,3,9,0,0,6,0,0,0,8,0,0,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430c309ab51965728e62678c41862083102),(4,p 0x430c309ab5195d728e62278c41862083102),(12,p 0x430c2e9ab5195d524e62278c41852082902),(8,p 0x430b6c98b51755320e61e58841842082102),(4,p 0x42db2c96b5154511ce61a2108),(2,p 0x42db25ad64d11ce7162108)] ?_
  decide +kernel

theorem step8074 : Forces 17 181 11 [1,3,9,10,0,6,0,0,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x218616cd5a8caea94730f18a40c51862883142),(1333,p 0x10b6cb25ad4551447398314a)] ?_
  decide +kernel

theorem step8075 : Forces 17 181 11 [1,3,9,0,10,6,0,0,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(44,p 0x218618505a8db2b96730a39489041882084102),(265,p 0x218617cd5a8caea94730939478c41862083102),(133,p 0x2186174d5a8caea94730939478c41862083102),(264,p 0x2186174d5a8caea92730839468c41862083102),(45,p 0x2185d6cc5a8baa990730839468a41852082902),(176,p 0x10b6cae5ad45513c73982108),(199,p 0x10b6c96b59344739c2108),(1015,p 0x75b64b5ac9a239ce)] ?_
  decide +kernel

theorem step19300 : Forces 17 181 12 [1,3,9,0,0,6,10,0,0,8,0,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x2186184d5a8cb25a0e29062678c41862083102),(4,p 0x2186184d5a8cae5a0e29062278c41862083102),(12,p 0x2186174d5a8cae520e25062278c41852082902),(8,p 0x2185b64c5a8baa4a0e21061e58841842082102),(4,p 0x10b6cb25ad455121071a2108),(2,p 0x10b6c96b5932108162108)] ?_
  decide +kernel

theorem step19301 : Forces 17 181 12 [1,3,9,11,0,6,10,0,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10004 [(86,p 0x10c30ba6ad46d92d0716831320a40e51872883942),(515,p 0x10c30ba6ad465729071283111ca40c51852882942),(86,p 0x10c30b66ad465729071283111ca40c51852882942),(257,p 0x85b6d92d6a2a9908388418314a),(515,p 0x42db2c96b51544841c314a),(258,p 0x42db25ad6548420294a),(43,p 0x42db25ad64c8420294a),(257,p 0x6d92d6b264210)] ?_
  decide +kernel

theorem step19302 : Forces 17 181 12 [1,3,9,0,11,6,10,0,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(183,p 0x10c30c26ad46d72d0714830a41488e41872083902),(184,p 0x10c30ba6ad46d72d0714830a41488e41872083902),(183,p 0x10c30ba6ad46572d0714830841478c41862083102),(918,p 0x42db2c96b51544841c2108),(459,p 0x42db25ad64c84202108)] ?_
  decide +kernel

theorem step19303 : Forces 17 181 12 [1,3,9,0,0,6,10,11,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(152,p 0x10c30c282d46cd4a0624e2d262a89041882084102),(151,p 0x10c30c282d46cc4a0624e2d262a89041882084102),(606,p 0x8616d9316a2a525025271e58841842082102),(152,p 0x42eb6c96b51525281a48841842082102),(303,p 0x42eb6c96b51525281a2108),(303,p 0x366318)] ?_
  decide +kernel

theorem step19304 : Forces 17 181 12 [1,3,9,0,0,6,10,0,11,8,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(244,p 0x10c30c27ad43569325a0e2d062a78e41872083902),(81,p 0x10c30ba6ad435692e520e29062678c41862083102),(244,p 0x10c30b66ad431692e520e29062278c41852082902),(163,p 0x10c2eb662d42d692a4a0e25061e58841842082102),(81,p 0x10c2db262d42d692a4a0e21061e58841842082102),(813,p 0x3edb25ad62108162108),(325,p 0x75b64b5ac2108)] ?_
  decide +kernel

theorem step19305 : Forces 17 181 12 [1,3,9,0,0,6,10,0,0,8,11,0,0,0,5,2] [] Required := by
  refine priced 9999 [(195,p 0x10c30a0c590628db2620e2d062a88e41872083902),(195,p 0x10c30a0c58e628db25a0e2d062688e41872083902),(98,p 0x10c2d9ac58c628baa4a0e21061e68841842082102),(390,p 0x10c2d9ac58c628baa420e21061e58841842082102),(98,p 0x10c2d98c58c628baa420e21061e58841842082102),(341,p 0x42d98c6132108162108)] ?_
  decide +kernel

theorem step77776 : Forces 17 181 15 [1,3,9,0,0,6,10,0,0,8,0,11,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step77777 : Forces 17 181 15 [1,3,9,14,0,6,10,0,0,8,0,11,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step77778 : Forces 17 181 15 [1,3,9,0,14,6,10,0,0,8,0,11,0,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x86141ac426ad46d9290714830941478e41872083902),(588,p 0x84d6b45ad64c84202108),(1177,p 0x3a6b5a2d6b264210)] ?_
  decide +kernel

theorem step97327 : Forces 17 181 16 [1,3,9,0,0,6,10,14,0,8,0,11,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step97328 : Forces 17 181 16 [1,3,9,15,0,6,10,14,0,8,0,11,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step97329 : Forces 17 181 16 [1,3,9,0,15,6,10,14,0,8,0,11,0,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0x430a0d621356a3262502d2714930949478c41862083102),(371,p 0x430a0d61b356a325a50292714930949478c41862083102),(370,p 0x2135ad16b5894a42108),(1111,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step97330 : Forces 17 181 16 [1,3,9,0,0,6,10,14,15,8,0,11,0,0,5,2] [] Required := by
  refine priced 99 [(3,p 0x430a0d6213d6a1ab48c5a062ce2d662a88e41872083902),(2,p 0x10c283586cd5a862d22d682278c41862083102),(3,p 0x42e9ad6192d6a1a48841842082102),(5,p 0x10b66b5864b5a86922106),(12,p 0x3a6b5a)] ?_
  decide +kernel

theorem step97331 : Forces 17 181 16 [1,3,9,0,0,6,10,14,0,8,15,11,0,0,5,2] [] Required := by
  refine priced 10008 [(455,p 0x430a0d6106ac83546cc4a0624e2d262688e41872083902),(454,p 0x42e9ad61525281a48841842082102),(455,p 0x10b66b5829291a2108)] ?_
  decide +kernel

theorem step97332 : Forces 17 181 16 [1,3,9,0,0,6,10,14,0,8,0,11,15,0,5,2] [] Required := by
  refine priced 10003 [(90,p 0x42839a41cc4282d46cc4a05a4e2d262a88e41872083902),(541,p 0x42839a41cc3a6ad464b4a0524e29262278c41862083102),(360,p 0x84f734c98b51525281e48841842082102),(180,p 0x39ce16b5894a4294a),(1261,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step97333 : Forces 17 181 16 [1,3,9,0,0,6,10,14,0,8,0,11,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step77779 : Forces 17 181 15 [1,3,9,0,0,6,10,14,0,8,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step97327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97328⟩, step97329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97330⟩, True.intro⟩, step97331⟩, True.intro⟩, step97332⟩, step97333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77780 : Forces 17 181 15 [1,3,9,0,0,6,10,0,14,8,0,11,0,0,5,2] [] Required := by
  refine priced 9999 [(94,p 0x86141ac4282d4356932620e2d062a88e41872083902),(94,p 0x86141ac4282d43569325a0e2d062688e41872083902),(469,p 0x86141ac3a6ad431692e520e29062278c41862083102),(423,p 0x84d6b45ad62108162108),(282,p 0x1d35ad16b5884202108),(938,p 0xe9ad68b5ac4210)] ?_
  decide +kernel

theorem step77781 : Forces 17 181 15 [1,3,9,0,0,6,10,0,0,8,14,11,0,0,5,2] [] Required := by
  refine priced 10003 [(460,p 0x86141ac20d5906a8db2620e2d062688e41872083902),(345,p 0x2174d6b0aa6420e21061a48841842082102),(229,p 0x42d9ad61544841c6922106),(230,p 0x42d9ad61521081a2108),(115,p 0x42d9ad6152108162108)] ?_
  decide +kernel

theorem step77782 : Forces 17 181 15 [1,3,9,0,0,6,10,0,0,8,0,11,14,0,5,2] [] Required := by
  refine priced 10003 [(119,p 0x85073483988505a8db25a0e2d062678e41872083902),(556,p 0x850734839874d5a8cae520e29062278c41862083102),(198,p 0x42839a64c5a8aa6420e21061e48841842082102),(79,p 0x10738b96b51521081a2108),(1231,p 0x739c2d6b264210)] ?_
  decide +kernel

theorem step77783 : Forces 17 181 15 [1,3,9,0,0,6,10,0,0,8,0,11,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step61130 : Forces 17 181 14 [1,3,9,0,0,6,10,0,0,8,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step77776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77777⟩, step77778⟩, True.intro⟩, True.intro⟩, step77779⟩, step77780⟩, True.intro⟩, step77781⟩, True.intro⟩, step77782⟩, step77783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38278 : Forces 17 181 13 [1,3,9,0,0,6,10,0,0,8,0,11,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step61130
  decide +kernel

theorem step19306 : Forces 17 181 12 [1,3,9,0,0,6,10,0,0,8,0,11,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38278
  decide +kernel

theorem step19307 : Forces 17 181 12 [1,3,9,0,0,6,10,0,0,8,0,0,11,0,5,2] [] Required := by
  refine priced 9998 [(200,p 0x10a0e6a18505a8db25a0e2d062a88e41872083902),(301,p 0x10a0e6a174d5a8cae520e29062278c41862083102),(341,p 0x10a0e69d6cc5a8baa4a0e21061e58841842082102),(100,p 0x10a0e69b64c5a8baa4a0e21061e58841842082102),(120,p 0x10a0e69b64b5a8aa6420e21061e48841842082102),(160,p 0x39ce325ad64c8420294a),(121,p 0x739c64b5ac4a52)] ?_
  decide +kernel

theorem step19308 : Forces 17 181 12 [1,3,9,0,0,6,10,0,0,8,0,0,0,11,5,2] [] Required := by
  refine collision 5 7 13 15 16 ?_
  decide +kernel

theorem step8076 : Forces 17 181 11 [1,3,9,0,0,6,10,0,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step19300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19301⟩, step19302⟩, True.intro⟩, True.intro⟩, step19303⟩, step19304⟩, True.intro⟩, step19305⟩, step19306⟩, step19307⟩, step19308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19309 : Forces 17 181 12 [1,3,9,0,0,6,0,10,0,8,0,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x2186184d5a8c98941728e62678c41862083102),(4,p 0x2186184d5a8c96941728e62278c41862083102),(12,p 0x2186174d5a8c96941524e62278c41852082902),(8,p 0x2185b64c5a8b94941320e61e58841842082102),(4,p 0x85b6592d6a1494911ce61a2108),(2,p 0x85b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step19310 : Forces 17 181 12 [1,3,9,11,0,6,0,10,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10c30b66ad464c4a0a9473111ca40c51862883142),(666,p 0x8616d92d6a2a4a50448398314a)] ?_
  decide +kernel

theorem step19311 : Forces 17 181 12 [1,3,9,0,11,6,0,10,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(462,p 0x10c30c26ad464c4a0b94730939478c41862083102),(307,p 0x10c30b66ad45cb4a0a92730839478c41862083102),(769,p 0xfb6c96b5894a439ce),(154,p 0xe9ad68b5ac39ce)] ?_
  decide +kernel

theorem step19312 : Forces 17 181 12 [1,3,9,0,0,6,11,10,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(152,p 0x10c30c282d46cd4a0624e2d262a89041882084102),(151,p 0x10c30c282d46cc4a0624e2d262a89041882084102),(606,p 0x8616d9316a2a525025271e58841842082102),(152,p 0x42eb6c96b51525281a48841842082102),(303,p 0x42eb6c96b51525281a2108),(303,p 0x366318)] ?_
  decide +kernel

theorem step19313 : Forces 17 181 12 [1,3,9,0,0,6,0,10,11,8,0,0,0,0,5,2] [] Required := by
  refine priced 10004 [(172,p 0x10c30c26ad4356918b41728e62668c41862083102),(518,p 0x10c30b66ad4316916b41528e62268c41862083102),(237,p 0x8616d9316a16b49320e61a48841842082102),(237,p 0x10badb25ad44473986922106),(280,p 0x42db2c96b5111ce61a2108),(22,p 0x42db25ad61ce71a2108),(215,p 0x6b5a)] ?_
  decide +kernel

theorem step77784 : Forces 17 181 15 [1,3,9,0,0,6,0,10,0,8,11,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941728e62678c41862083102),(4,p 0x10c30a0c58d628c96941728e62278c41862083102),(12,p 0x10c309cc58d628c96941524e62278c41852082902),(8,p 0x10c2d98c58c628b94941320e61e58841842082102),(4,p 0x216d9318b1494911ce61a2108),(2,p 0x216cc6304a521ce7162108)] ?_
  decide +kernel

theorem step77785 : Forces 17 181 15 [1,3,9,14,0,6,0,10,0,8,11,0,0,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x86185062c6b1464b4a0b9473111ca40c51862883142),(666,p 0x216d9318b2a4a50447398314a)] ?_
  decide +kernel

theorem step77786 : Forces 17 181 15 [1,3,9,0,14,6,0,10,0,8,11,0,0,0,5,2] [] Required := by
  refine priced 9998 [(36,p 0x86185062c731464c4a0b96730a39489041872083902),(180,p 0x86185062c6b1464c4a0b94730939478c41862083102),(539,p 0x86184e62c6b1464b4a0a94730839478c41862083102),(972,p 0x3ed98c6094a439ce),(36,p 0x1d6cc63039ce)] ?_
  decide +kernel

theorem step77787 : Forces 17 181 15 [1,3,9,0,0,6,14,10,0,8,11,0,0,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x86185062c83146cc4a05a4e2d262688e41872083902),(277,p 0x430b66316318a2e525025271e58841842082102),(278,p 0x2185b318b18c51729281e58841842082102),(139,p 0x42db2631629291a2108)] ?_
  decide +kernel

theorem step77788 : Forces 17 181 15 [1,3,9,0,0,6,0,10,14,8,11,0,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x86184e62c6b14318918c41728e62268c41862083102),(238,p 0x2185b318b18c51120e61a48841842082102),(238,p 0x42d98c6111ce61a2108),(239,p 0x42d98c60f1ce61a2108)] ?_
  decide +kernel

theorem step97334 : Forces 17 181 16 [1,3,9,0,0,6,0,10,0,8,11,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step97335 : Forces 17 181 16 [1,3,9,15,0,6,0,10,0,8,11,14,0,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0d6106ac6b5464b4a0b9473111ca40c51862883142),(666,p 0x85b35ac2a4a50447398314a)] ?_
  decide +kernel

theorem step97336 : Forces 17 181 16 [1,3,9,0,15,6,0,10,0,8,11,14,0,0,5,2] [] Required := by
  refine priced 9998 [(82,p 0x430a0d6106ac83546cc4a0b96730939488e41872083902),(137,p 0x430a0d6106ac735464c4a0b94730939478c41862083102),(289,p 0x430a0d6106ac6b5464c4a0b94730939478c41862083102),(137,p 0x430a0d6106ac6b5464c4a0a94730839478c41862083102),(68,p 0x430a0d60e6ac6b5464b4a0a92730839478c41862083102),(398,p 0x84d6b44a523c73982108)] ?_
  decide +kernel

theorem step97337 : Forces 17 181 16 [1,3,9,0,0,6,15,10,0,8,11,14,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step97338 : Forces 17 181 16 [1,3,9,0,0,6,0,10,15,8,11,14,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step97339 : Forces 17 181 16 [1,3,9,0,0,6,0,10,0,8,11,14,15,0,5,2] [] Required := by
  refine priced 10002 [(211,p 0x42839a41cc20e58e728d98941728e62678c41862083102),(105,p 0x42839a41cc20e58e728c98941728e62278c41862083102),(316,p 0x42839a41cc20e58e728c98941528e62278c41862083102),(105,p 0x2141cd20e61072cc98941528e62278c41862083102),(105,p 0x84f734a94941120e61a48841842082102)] ?_
  decide +kernel

theorem step97340 : Forces 17 181 16 [1,3,9,0,0,6,0,10,0,8,11,14,0,15,5,2] [] Required := by
  refine priced 137 [(8,p 0x2141ac20d58e6a8c98941728e62278c41862083102),(3,p 0x74d6b0b94941120e61a58841842082102),(2,p 0x74d6b0a92941120e61a48841842082102),(1,p 0xd6b4a9294111ce61a2108),(9,p 0x35ad12948f1ce61a2108)] ?_
  decide +kernel

theorem step77789 : Forces 17 181 15 [1,3,9,0,0,6,0,10,0,8,11,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step97334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97335⟩, step97336⟩, True.intro⟩, step97337⟩, True.intro⟩, step97338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97339⟩, step97340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97341 : Forces 17 181 16 [1,3,9,0,0,6,0,10,0,8,11,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step97342 : Forces 17 181 16 [1,3,9,15,0,6,0,10,0,8,11,0,14,0,5,2] [] Required := by
  refine priced 10005 [(118,p 0x42839a85062c73146cc4a0b96731320a41051872883942),(353,p 0x42839a85062c6b1464b4a0b9473111ca40c51862883142),(353,p 0x10a0e69b358b18c51729282641cc3c62902946),(352,p 0x850734d9ac58c628b94941120e61a2948)] ?_
  decide +kernel

theorem step122640 : Forces 17 181 17 [1,3,9,0,15,6,0,10,0,8,11,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step122641 : Forces 17 181 17 [1,3,9,16,15,6,0,10,0,8,11,0,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step122642 : Forces 17 181 17 [1,3,9,0,15,6,16,10,0,8,11,0,14,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x2141cd428316418a3662502d2716930a49489041872083902)] ?_
  decide +kernel

theorem step122643 : Forces 17 181 17 [1,3,9,0,15,6,0,10,16,8,11,0,14,0,5,2] [] Required := by
  refine priced 10002 [(62,p 0x2141cd428316398a1ac48c620b96730939488e41872083902),(267,p 0x2141cd428316398a1ac48c620b94730939478c41862083102),(369,p 0x10a0e6a1398b1ac50c624a94730839478c41862083102),(678,p 0x1073863183c73982108)] ?_
  decide +kernel

theorem step122644 : Forces 17 181 17 [1,3,9,0,15,6,0,10,0,8,11,16,14,0,5,2] [] Required := by
  refine priced 10005 [(93,p 0x2141cd20e61072c83946cc4a0b96730939488e41872083902),(370,p 0x2141cd20e61072c739464c4a0b94730939478c41862083102),(278,p 0x10a0e690730839664c4a0a94730839478c41862083102),(463,p 0xe73839ce)] ?_
  decide +kernel

theorem step122645 : Forces 17 181 17 [1,3,9,0,15,6,0,10,0,8,11,0,14,16,5,2] [] Required := by
  refine collision 4 6 13 15 21 ?_
  decide +kernel

theorem step97343 : Forces 17 181 16 [1,3,9,0,15,6,0,10,0,8,11,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step122640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122641⟩, True.intro⟩, True.intro⟩, step122642⟩, True.intro⟩, step122643⟩, True.intro⟩, True.intro⟩, step122644⟩, True.intro⟩, step122645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97344 : Forces 17 181 16 [1,3,9,0,0,6,15,10,0,8,11,0,14,0,5,2] [] Required := by
  refine priced 10003 [(159,p 0x42839a85062c83146cc4a05a4e2d262a88e41872083902),(238,p 0x42839a85062c83146cc4a05a4e2d262688e41872083902),(238,p 0x2141cd366b16318a2e525025271e58841842082102),(397,p 0x10a0e69b318b18c51729281e58841842082102),(79,p 0x10738631825291a2108)] ?_
  decide +kernel

theorem step97345 : Forces 17 181 16 [1,3,9,0,0,6,0,10,15,8,11,0,14,0,5,2] [] Required := by
  refine priced 10000 [(343,p 0x42839a85062c7314358918c4172ce62678e41862083102),(228,p 0x2141cd427316358a18c49528e62268c41862083102),(400,p 0x10a0e69b318b18c51120e61e58841842082102),(58,p 0x10a0e69b318b18c51120e61a58841842082102),(171,p 0x41ce18c60f1ce61a2108)] ?_
  decide +kernel

theorem step97346 : Forces 17 181 16 [1,3,9,0,0,6,0,10,0,8,11,15,14,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x42839a41cc20e590728d9a94172ce62a88e41872083902),(1,p 0x42839a41cc20e58e728c98941528e62278c41862083102),(2,p 0x850734b94941120e61e58841842082102)] ?_
  decide +kernel

theorem step97347 : Forces 17 181 16 [1,3,9,0,0,6,0,10,0,8,11,0,14,15,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xd9ac58c628b94941120e61e58841842082102),(1666,p 0xc6304a521ce71a2108)] ?_
  decide +kernel

theorem step77790 : Forces 17 181 15 [1,3,9,0,0,6,0,10,0,8,11,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step97341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97342⟩, step97343⟩, True.intro⟩, step97344⟩, True.intro⟩, step97345⟩, True.intro⟩, True.intro⟩, step97346⟩, True.intro⟩, step97347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77791 : Forces 17 181 15 [1,3,9,0,0,6,0,10,0,8,11,0,0,14,5,2] [] Required := by
  refine collision 9 11 13 15 19 ?_
  decide +kernel

theorem step61131 : Forces 17 181 14 [1,3,9,0,0,6,0,10,0,8,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step77784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77785⟩, step77786⟩, True.intro⟩, step77787⟩, True.intro⟩, step77788⟩, True.intro⟩, True.intro⟩, step77789⟩, step77790⟩, step77791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38279 : Forces 17 181 13 [1,3,9,0,0,6,0,10,0,8,11,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step61131
  decide +kernel

theorem step19314 : Forces 17 181 12 [1,3,9,0,0,6,0,10,0,8,11,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38279
  decide +kernel

end Pure17L181
