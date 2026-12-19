import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20383 : Forces 17 181 12 [1,3,0,0,8,0,6,0,9,0,0,10,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b10b6629264b41ca92628f34618830c2),(4,p 0x218506b10b662925cb41ca90628f34618830c2),(12,p 0x218506b0eb662925ca41c990628f34518828c2),(8,p 0x2184d6b0cb25a9254941c88e628b24418820c2),(4,p 0x84d6b4cae529244841c78c62891c318818c2),(2,p 0x2135ad2e529421080c63091c318818c2)] ?_
  decide +kernel

theorem step39675 : Forces 17 181 13 [1,3,11,0,8,0,6,0,9,0,0,10,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835885b3149325a0e54931478c41862083102),(4,p 0x10c2835885b31492e5a0e54831478c41862083102),(12,p 0x10c2835875b31492e520e4c831478c41852082902),(8,p 0x10c26b586592d492a4a0e44731458841842082102),(4,p 0x426b5a657294922420e3c63142108),(2,p 0x109ad697294a1084063182108)] ?_
  decide +kernel

theorem step39676 : Forces 17 181 13 [1,3,11,12,8,0,6,0,9,0,0,10,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86141ac42d98a4992d072a498a1cc40c61863083182),(4,p 0x86141ac42d98a4972d072a418a1cc40c61863083182),(12,p 0x218506b0eb662925ca41c99062873103186),(8,p 0x86135ac32c96a495250722398a),(4,p 0x2135ad32b94a49121071e318a),(2,p 0x84d6b4b94a508420318c)] ?_
  decide +kernel

theorem step39677 : Forces 17 181 13 [1,3,11,0,8,12,6,0,9,0,0,10,0,0,5,2] [] Required := by
  refine priced 10007 [(556,p 0x86141ac42d9aa4992d0714830a41488e41872083902),(555,p 0x2135ad2ea94a4884202108),(556,p 0x426b5a5ca5284210)] ?_
  decide +kernel

theorem step39678 : Forces 17 181 13 [1,3,11,0,8,0,6,12,9,0,0,10,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x86141ac36c98a48b520528e4c931478a41852082902),(1,p 0x1d35ad2e5294)] ?_
  decide +kernel

theorem step39679 : Forces 17 181 13 [1,3,11,0,8,0,6,0,9,12,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(97,p 0x86141ac4282d4356932620e54a31488e41872083902),(97,p 0x86141ac4282d4356932620e54a31478e41872083902),(97,p 0x86141ac4272d4356932620e54a31478e41872083902),(583,p 0x86141ac3662d431692a520e4c831468a41852082902),(582,p 0xe7385ad6)] ?_
  decide +kernel

theorem step39680 : Forces 17 181 13 [1,3,11,0,8,0,6,0,9,0,12,10,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x86141ac20d59d354932620e54931478e41872083902),(1,p 0x86141ac1cd59931492e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step39681 : Forces 17 181 13 [1,3,11,0,8,0,6,0,9,0,0,10,12,0,5,2] [] Required := by
  refine priced 9997 [(476,p 0x850734839875b31492e520e4c931478c41852082902),(476,p 0x850734839875b31492e520e4c831478a41852082902),(477,p 0x739c5ca528318c)] ?_
  decide +kernel

theorem step62213 : Forces 17 181 14 [1,3,11,0,8,0,6,0,9,0,0,10,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835885b3149325a0e54931478c41862083102),(4,p 0x42835885b31492e5a0e54831478c41862083102),(12,p 0x42835875b31492e520e4c831478c41852082902),(8,p 0x426b586592d492a4a0e44731458841842082102),(4,p 0x6b5a657294922420e3c63142108),(2,p 0x1ad697294a1084063182108)] ?_
  decide +kernel

theorem step62214 : Forces 17 181 14 [1,3,11,13,8,0,6,0,9,0,0,10,0,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac42d98a4992d072a498a1cc40c61863083182),(4,p 0x2141ac42d98a4972d072a418a1cc40c61863083182),(12,p 0x8506b0eb662925ca41c99062873103186),(8,p 0x2135ac32c96a495250722398a),(4,p 0x35ad32b94a49121071e318a),(2,p 0xd6b4b94a508420318c)] ?_
  decide +kernel

theorem step62215 : Forces 17 181 14 [1,3,11,0,8,13,6,0,9,0,0,10,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step62216 : Forces 17 181 14 [1,3,11,0,8,0,6,13,9,0,0,10,0,12,5,2] [] Required := by
  refine collision 6 8 13 16 19 ?_
  decide +kernel

theorem step62217 : Forces 17 181 14 [1,3,11,0,8,0,6,0,9,13,0,10,0,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d431692a520e4c831468a41852082902),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step125010 : Forces 17 181 17 [1,3,11,0,8,0,6,0,9,0,13,10,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step125011 : Forces 17 181 17 [1,3,11,16,8,0,6,0,9,0,13,10,0,12,5,2] [] Required := by
  refine priced 9997 [(769,p 0x42835839ab3662925ca41c99062873103186),(769,p 0x6cd6b0b94a49321071e318a)] ?_
  decide +kernel

theorem step125012 : Forces 17 181 17 [1,3,11,0,8,16,6,0,9,0,13,10,0,12,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106acd98a4972d0714830941478e41872083902),(3,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step125013 : Forces 17 181 17 [1,3,11,0,8,0,6,16,9,0,13,10,0,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d60d6acc98a48b520528e4c831468a41852082902)] ?_
  decide +kernel

theorem step171322 : Forces 17 181 19 [1,3,11,0,8,0,6,0,9,16,13,10,0,12,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step171323 : Forces 17 181 19 [1,3,11,18,8,0,6,0,9,16,13,10,0,12,5,2] [] Required := by
  refine collision 2 4 9 11 29 ?_
  decide +kernel

theorem step177741 : Forces 17 181 21 [1,3,11,0,8,18,6,0,9,16,13,10,0,12,5,2] [20] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d0714830941478c41862083102),(4,p 0x42835841ab1ad5172d0714830841478c41862083102),(12,p 0x42835839ab1ad517290712830841478c41852082902),(8,p 0x84d6b0a92838841858841842082102),(4,p 0x6b5a44841c2108),(2,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step177742 : Forces 17 181 21 [1,3,11,20,8,18,6,0,9,16,13,10,0,12,5,2] [] Required := by
  refine collision 2 5 9 12 39 ?_
  decide +kernel

theorem step177743 : Forces 17 181 21 [1,3,11,0,8,18,6,20,9,16,13,10,0,12,5,2] [] Required := by
  refine collision 7 9 9 11 29 ?_
  decide +kernel

theorem step177744 : Forces 17 181 21 [1,3,11,0,8,18,6,0,9,16,13,10,20,12,5,2] [] Required := by
  refine collision 9 12 12 16 39 ?_
  decide +kernel

theorem step176834 : Forces 17 181 20 [1,3,11,0,8,18,6,0,9,16,13,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step177741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171324 : Forces 17 181 19 [1,3,11,0,8,18,6,0,9,16,13,10,0,12,5,2] [] Required := by
  refine advance 13 16 ?_ step176834
  decide +kernel

theorem step171325 : Forces 17 181 19 [1,3,11,0,8,0,6,18,9,16,13,10,0,12,5,2] [] Required := by
  refine priced 10003 [(526,p 0x8506b073564c831478a41852082902),(527,p 0x8506b06b564c831468a41852082902)] ?_
  decide +kernel

theorem step171326 : Forces 17 181 19 [1,3,11,0,8,0,6,0,9,16,13,10,18,12,5,2] [] Required := by
  refine priced 8 [(1,p 0x2a4a0e44731458a41852082902),(2,p 0x8420318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step153170 : Forces 17 181 18 [1,3,11,0,8,0,6,0,9,16,13,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step171322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171323⟩, True.intro⟩, step171324⟩, True.intro⟩, step171325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125014 : Forces 17 181 17 [1,3,11,0,8,0,6,0,9,16,13,10,0,12,5,2] [] Required := by
  refine advance 13 15 ?_ step153170
  decide +kernel

theorem step125015 : Forces 17 181 17 [1,3,11,0,8,0,6,0,9,0,13,10,16,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e54931478c41862083102),(4,p 0x1b31492e5a0e54831478c41862083102),(12,p 0x1b31492e520e4c831478c41852082902),(8,p 0x192d492a4a0e44731458841842082102),(4,p 0x17294922420e3c63142108),(2,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step99249 : Forces 17 181 16 [1,3,11,0,8,0,6,0,9,0,13,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step125010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125011⟩, True.intro⟩, step125012⟩, True.intro⟩, step125013⟩, True.intro⟩, step125014⟩, True.intro⟩, True.intro⟩, step125015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79103 : Forces 17 181 15 [1,3,11,0,8,0,6,0,9,0,13,10,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step99249
  decide +kernel

theorem step62218 : Forces 17 181 14 [1,3,11,0,8,0,6,0,9,0,13,10,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step79103
  decide +kernel

theorem step62219 : Forces 17 181 14 [1,3,11,0,8,0,6,0,9,0,0,10,13,12,5,2] [] Required := by
  refine priced 9999 [(90,p 0x85d354932620e54931478e41872083902),(45,p 0x85d3549325a0e54931478e41872083902),(90,p 0x85b3549325a0e54931478e41862083102),(45,p 0x75b31492e520e4c831468a41852082902),(361,p 0x75b31492a520e4c831468a41852082902),(45,p 0x6db31492a520e4c831468a41852082902),(135,p 0x6d931492a520e4c831468a41852082902),(45,p 0x6d931492a520e4c731468a41852082902),(180,p 0x6d92d492a4a0e44731458841842082102)] ?_
  decide +kernel

theorem step39682 : Forces 17 181 13 [1,3,11,0,8,0,6,0,9,0,0,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step62213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62214⟩, True.intro⟩, step62215⟩, True.intro⟩, step62216⟩, True.intro⟩, step62217⟩, step62218⟩, True.intro⟩, step62219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20384 : Forces 17 181 12 [1,3,11,0,8,0,6,0,9,0,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step39675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39676⟩, True.intro⟩, step39677⟩, True.intro⟩, step39678⟩, True.intro⟩, step39679⟩, step39680⟩, True.intro⟩, step39681⟩, step39682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20385 : Forces 17 181 12 [1,3,0,11,8,0,6,0,9,0,0,10,0,0,5,2] [] Required := by
  refine priced 10004 [(39,p 0x10c2835885b314932620e54931441883c718838c2),(20,p 0x10c2835885b3149325a0e549314398834618830c2),(39,p 0x10c2835875b3149325a0e549314398834618830c2),(761,p 0x10c2835875b31492e520e4c8314398834518828c2),(39,p 0x10c283586d931492e520e4c8314398834518828c2),(79,p 0x426b5a6592d492a520e44731431882c518828c2)] ?_
  decide +kernel

theorem step20386 : Forces 17 181 12 [1,3,0,0,8,11,6,0,9,0,0,10,0,0,5,2] [] Required := by
  refine priced 10004 [(95,p 0x10c2835885b3549325a0e29061482913c718838c2),(143,p 0x10c2835885b3149325a0e290612828f34618830c2),(572,p 0x10c2835875b31492e520e250610828f34518828c2),(142,p 0x42d9ad6195ca52489083891c318818c2),(96,p 0x109ad6995ca52489083891c318818c2),(142,p 0x426b5a5d5294922420e1c318818c2)] ?_
  decide +kernel

theorem step20387 : Forces 17 181 12 [1,3,0,0,8,0,6,11,9,0,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(268,p 0x10c2835885b314918a40b51ca92628f34618830c2),(68,p 0x10c283587db314918a40b51ca92628f34518828c2),(67,p 0x10c2835875b314916a40b51ca92628f34518828c2),(67,p 0x10c2835875b314916a40a51c992628f34518828c2),(134,p 0x10c2835875b314916a40a51c990628f34518828c2),(67,p 0x10c2835875b314916a40a51c990628f2c518828c2),(134,p 0x10c283586d9314916a40a51c990628d2c518828c2),(67,p 0x10c273586d9314916a40a51c990628d2c518828c2),(336,p 0x109ad697294a0c63091c318818c2)] ?_
  decide +kernel

theorem step20388 : Forces 17 181 12 [1,3,0,0,8,0,6,0,9,11,0,10,0,0,5,2] [] Required := by
  refine priced 10005 [(230,p 0x10c283588505a872d264c41ca9462913c718838c2),(115,p 0x10c2835884e5a86ad264c41ca9462913c718838c2),(230,p 0x10c283586cc5a862d25ca41c990628d2c518828c2),(115,p 0x10c283586cc5a862d254a41c990628d2c518828c2),(115,p 0x10c283586cc5a862d254a41c88e628d2c518828c2),(689,p 0xe73818c6)] ?_
  decide +kernel

theorem step20389 : Forces 17 181 12 [1,3,0,0,8,0,6,0,9,0,11,10,0,0,5,2] [] Required := by
  refine priced 9999 [(289,p 0x10c2835841ab3a6a9264c41ca92628f3c718838c2),(108,p 0x10c2835841ab36629264b41ca92628f34618830c2),(36,p 0x10c2835841ab3662925cb41c990628f2c518828c2),(145,p 0x10c2835839ab3662925cb41c990628f2c518828c2),(36,p 0x10c2835839ab3662925ca41c990628f2c518828c2),(180,p 0x10c2835839ab3262925ca41c990628f2c518828c2),(794,p 0xe73818c6)] ?_
  decide +kernel

theorem step20390 : Forces 17 181 12 [1,3,0,0,8,0,6,0,9,0,0,10,11,0,5,2] [] Required := by
  refine priced 9999 [(49,p 0x10a0e6907310c282926cc41cb9462913c718838c2),(3,p 0x10a0e6907310ba6a9264b41ca94628f34618830c2),(41,p 0x10a0e6907310b6629264b41ca94628f34618830c2),(42,p 0x10a0e6907310b6629264b41ca92628f34618830c2),(3,p 0x10a0e6907310b662925cb41ca92628f34518828c2),(44,p 0x10a0e690730eb662925ca41ca92628f34518828c2),(631,p 0x10a0e690730eb662925ca41c990628f34518828c2),(47,p 0x10a0e690730eb662925ca41c990628f2c518828c2),(118,p 0x10a0e68e730cae52924c941c78e62891c318818c2)] ?_
  decide +kernel

theorem step39683 : Forces 17 181 13 [1,3,0,0,8,0,6,0,9,0,0,10,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b10b6629264b41ca92628f34618830c2),(4,p 0x8506b10b662925cb41ca90628f34618830c2),(12,p 0x8506b0eb662925ca41c990628f34518828c2),(8,p 0x84d6b0cb25a9254941c88e628b24418820c2),(4,p 0xd6b4cae529244841c78c62891c318818c2),(2,p 0x35ad2e529421080c63091c318818c2)] ?_
  decide +kernel

theorem step39684 : Forces 17 181 13 [1,3,12,0,8,0,6,0,9,0,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step39685 : Forces 17 181 13 [1,3,0,12,8,0,6,0,9,0,0,10,0,11,5,2] [] Required := by
  refine priced 10005 [(55,p 0x42835875b314932620e54931441883c718838c2),(765,p 0x42835875b31492e520e4c8314398834518828c2),(54,p 0x42835875931492e520e4c8314398834518828c2),(55,p 0x426b5865931492e520e4c831439882c518828c2),(55,p 0x3a6b5865931492a520e44731431882c518828c2)] ?_
  decide +kernel

theorem step39686 : Forces 17 181 13 [1,3,0,0,8,12,6,0,9,0,0,10,0,11,5,2] [] Required := by
  refine collision 5 7 13 16 18 ?_
  decide +kernel

theorem step39687 : Forces 17 181 13 [1,3,0,0,8,0,6,12,9,0,0,10,0,11,5,2] [] Required := by
  refine collision 6 8 13 16 18 ?_
  decide +kernel

theorem step39688 : Forces 17 181 13 [1,3,0,0,8,0,6,0,9,12,0,10,0,11,5,2] [] Required := by
  refine priced 10000 [(270,p 0x4283588505a872d264c41ca9462913c718838c2),(135,p 0x42835874d5a862d25ca41c990628f2c518828c2),(406,p 0x4283586cc5a862d25ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step39689 : Forces 17 181 13 [1,3,0,0,8,0,6,0,9,0,12,10,0,11,5,2] [] Required := by
  refine priced 10000 [(270,p 0x42835841ab426a9264c41ca9462913c718838c2),(541,p 0x42835839ab3262925ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step39690 : Forces 17 181 13 [1,3,0,0,8,0,6,0,9,0,0,10,12,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629264b41ca92628f34618830c2),(4,p 0x10b662925cb41ca90628f34618830c2),(12,p 0xeb662925ca41c990628f34518828c2),(8,p 0xcb25a9254941c88e628b24418820c2),(4,p 0xcae529244841c78c62891c318818c2),(2,p 0x2e529421080c63091c318818c2)] ?_
  decide +kernel

theorem step20391 : Forces 17 181 12 [1,3,0,0,8,0,6,0,9,0,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step39683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39684⟩, step39685⟩, True.intro⟩, step39686⟩, True.intro⟩, step39687⟩, True.intro⟩, step39688⟩, step39689⟩, True.intro⟩, step39690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8490 : Forces 17 181 11 [1,3,0,0,8,0,6,0,9,0,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step20383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20384⟩, step20385⟩, True.intro⟩, step20386⟩, True.intro⟩, step20387⟩, True.intro⟩, step20388⟩, step20389⟩, True.intro⟩, step20390⟩, step20391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8491 : Forces 17 181 11 [1,3,0,0,8,0,6,0,9,0,0,0,10,0,5,2] [] Required := by
  refine priced 9998 [(292,p 0x2141cd430b66a925cb41ca92628f3c618830c2),(117,p 0x2141cd42eb662925cb41c990628f2c518828c2),(59,p 0x2141cd42eb662925ca41c990628f2c518828c2),(292,p 0x2141cd42db662925ca41c990628f2c518828c2),(88,p 0x2141cd36cae5a924c941c78e628b24418820c2),(263,p 0x2141cd36cae5a924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step20392 : Forces 17 181 12 [1,3,0,0,8,0,6,0,9,0,0,0,0,10,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c30b6629264b41ca92628f34618830c2),(4,p 0x10c30b662925cb41ca90628f34618830c2),(12,p 0x10c2eb662925ca41c990628f34518828c2),(8,p 0x10b6cb25a9254941c88e628b24418820c2),(4,p 0xdb2cae529244841c78c62891c318818c2),(2,p 0x36cae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step20393 : Forces 17 181 12 [1,3,11,0,8,0,6,0,9,0,0,0,0,10,5,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step20394 : Forces 17 181 12 [1,3,0,11,8,0,6,0,9,0,0,0,0,10,5,2] [] Required := by
  refine priced 10005 [(13,p 0x8617db314932620e54a314498844718838c2),(39,p 0x8617db314932620e54a31449883c718838c2),(13,p 0x86175b31492e5a0e54931449883c718838c2),(749,p 0x86175b31492e520e4c8314398834518828c2),(13,p 0x8616d931492e520e4c8314398834518828c2),(155,p 0x85b65931492e520e44731439882c518828c2)] ?_
  decide +kernel

theorem step20395 : Forces 17 181 12 [1,3,0,0,8,11,6,0,9,0,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 13 16 17 ?_
  decide +kernel

theorem step20396 : Forces 17 181 12 [1,3,0,0,8,0,6,11,9,0,0,0,0,10,5,2] [] Required := by
  refine collision 6 8 13 16 17 ?_
  decide +kernel

theorem step39691 : Forces 17 181 13 [1,3,0,0,8,0,6,0,9,11,0,0,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41ca92628f34618830c2),(4,p 0x86184d5a862d25cb41ca90628f34618830c2),(12,p 0x86174d5a862d25ca41c990628f34518828c2),(8,p 0x85b64c5a85ad254941c88e628b24418820c2),(4,p 0x36cb25ad444841c78c62891c318818c2),(2,p 0xdb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step39692 : Forces 17 181 13 [1,3,12,0,8,0,6,0,9,11,0,0,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step39693 : Forces 17 181 13 [1,3,0,12,8,0,6,0,9,11,0,0,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step39694 : Forces 17 181 13 [1,3,0,0,8,12,6,0,9,11,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step39695 : Forces 17 181 13 [1,3,0,0,8,0,6,12,9,11,0,0,0,10,5,2] [] Required := by
  refine priced 9999 [(57,p 0x430ba6ad4316918b40b59ca94628f2c518828c2),(170,p 0x430ba6ad4316918b40b59ca92628f2c518828c2),(57,p 0x430b662d4316916b40b59ca92628f2c518828c2),(539,p 0x430b662d4316916b40b59c990628f2c518828c2),(56,p 0x2185b316a18b48b5a0990628f2c518828c2),(86,p 0x10bec98b50b5a488e628b24418820c2),(56,p 0x10b6c98b50b5a488e628b24418820c2),(85,p 0x10b6c98b50b5a488e628b1c318818c2),(327,p 0x6d92d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step62220 : Forces 17 181 14 [1,3,0,0,8,0,6,0,9,11,12,0,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step62221 : Forces 17 181 14 [1,3,13,0,8,0,6,0,9,11,12,0,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step62222 : Forces 17 181 14 [1,3,0,13,8,0,6,0,9,11,12,0,0,10,5,2] [] Required := by
  refine priced 9999 [(51,p 0x2185062c7314358932620e54a31441883c718838c2),(35,p 0x2184e62c6b1431892e5a0e4c8314398834518828c2),(719,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(34,p 0x216cc62c631431892e520e4c831439882c518828c2),(51,p 0x216cc62c631431892a520e4c831439882c518828c2),(18,p 0x10b66316318a2a520e4c831439882c518828c2),(51,p 0x10b66316318a2a520e44731439882c518828c2),(34,p 0x10b66316318a2a520e44731431882c518828c2)] ?_
  decide +kernel

theorem step62223 : Forces 17 181 14 [1,3,0,0,8,13,6,0,9,11,12,0,0,10,5,2] [] Required := by
  refine priced 9999 [(476,p 0x2185062c83143989325a0e2d061482913c718838c2),(476,p 0x74c630890838b1c318818c2),(477,p 0x6cc630890838b1c318818c2)] ?_
  decide +kernel

theorem step62224 : Forces 17 181 14 [1,3,0,0,8,0,6,13,9,11,12,0,0,10,5,2] [] Required := by
  refine priced 10003 [(135,p 0x2185062c8314358918c40c61cb9262913c718838c2),(62,p 0x2185062c7b14358918c40c61ca92628f3c718838c2),(37,p 0x861418b1ac50c624992628f3c518828c2),(160,p 0x8613d8b1ac50c624990628f34518828c2),(258,p 0x861358b18c50c624990628f2c518828c2),(61,p 0x42d9ac58c62888e628b2c418820c2),(62,p 0x42d98c58c62888e628b2c418820c2),(172,p 0x42d98c58c62888e628b24418820c2),(62,p 0x216cc62c78e628b24418820c2),(24,p 0x6d9318b0e63091c318818c2),(123,p 0x6cc630398c1c318818c2),(13,p 0x18c6)] ?_
  decide +kernel

theorem step79104 : Forces 17 181 15 [1,3,0,0,8,0,6,0,9,11,12,13,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step79105 : Forces 17 181 15 [1,3,14,0,8,0,6,0,9,11,12,13,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step79106 : Forces 17 181 15 [1,3,0,14,8,0,6,0,9,11,12,13,0,10,5,2] [] Required := by
  refine priced 10000 [(95,p 0x10a0d6106ac6b5435a932620e54a31441883c718838c2),(725,p 0x8506b0735635aa2e520e4c8314398834518828c2),(126,p 0x2135ac2e520e44731431882c518828c2),(63,p 0x1ad69121071e318a1c318818c2)] ?_
  decide +kernel

theorem step79107 : Forces 17 181 15 [1,3,0,0,8,14,6,0,9,11,12,13,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step79108 : Forces 17 181 15 [1,3,0,0,8,0,6,14,9,11,12,13,0,10,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step79109 : Forces 17 181 15 [1,3,0,0,8,0,6,0,9,11,12,13,14,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41ca92628f34618830c2),(4,p 0x5cb41ca90628f34618830c2),(12,p 0x5ca41c990628f34518828c2),(8,p 0x54941c88e628b24418820c2),(4,p 0x44841c78c62891c318818c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step62225 : Forces 17 181 14 [1,3,0,0,8,0,6,0,9,11,12,13,0,10,5,2] [] Required := by
  refine splitGap ?_ step79104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79105⟩, step79106⟩, True.intro⟩, step79107⟩, True.intro⟩, step79108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62226 : Forces 17 181 14 [1,3,0,0,8,0,6,0,9,11,12,0,13,10,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step39696 : Forces 17 181 13 [1,3,0,0,8,0,6,0,9,11,12,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step62220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62221⟩, step62222⟩, True.intro⟩, step62223⟩, True.intro⟩, step62224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62225⟩, step62226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62227 : Forces 17 181 14 [1,3,0,0,8,0,6,0,9,11,0,12,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step62228 : Forces 17 181 14 [1,3,13,0,8,0,6,0,9,11,0,12,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step62229 : Forces 17 181 14 [1,3,0,13,8,0,6,0,9,11,0,12,0,10,5,2] [] Required := by
  refine priced 10001 [(74,p 0x2141ac3a6ad4316932620e54a31441883c718838c2),(786,p 0x2141ac3a6ad431692e520e4c8314398834518828c2),(98,p 0x2135ac3262d431692e520e44731431882c518828c2),(49,p 0xd6b4c96b51121071e318a1c318818c2)] ?_
  decide +kernel

theorem step62230 : Forces 17 181 14 [1,3,0,0,8,13,6,0,9,11,0,12,0,10,5,2] [] Required := by
  refine priced 10004 [(410,p 0x2141ac4282d43569325a0e29061482913c718838c2),(82,p 0x2141ac3e6ad431692e520e290614829134618830c2),(164,p 0x2141ac3662d431692a520e250610828f2c418820c2),(574,p 0x6b5a2d6b1084091c318818c2),(245,p 0x4210)] ?_
  decide +kernel

theorem step62231 : Forces 17 181 14 [1,3,0,0,8,0,6,13,9,11,0,12,0,10,5,2] [] Required := by
  refine priced 10001 [(76,p 0x2141ac4272d4356918b40c59ca92628f34518828c2),(379,p 0x10a0d61d356a18b48b5a0a92628f34518828c2),(75,p 0x10a0d61d356a18b48b5a0990628f2c518828c2),(379,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(455,p 0x6b5a2d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step79110 : Forces 17 181 15 [1,3,0,0,8,0,6,0,9,11,13,12,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step79111 : Forces 17 181 15 [1,3,14,0,8,0,6,0,9,11,13,12,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step79112 : Forces 17 181 15 [1,3,0,14,8,0,6,0,9,11,13,12,0,10,5,2] [] Required := by
  refine priced 10000 [(95,p 0x10a0d6106ac6b5435a932620e54a31441883c718838c2),(725,p 0x8506b0735635aa2e520e4c8314398834518828c2),(126,p 0x2135ac2e520e44731431882c518828c2),(63,p 0x1ad69121071e318a1c318818c2)] ?_
  decide +kernel

theorem step79113 : Forces 17 181 15 [1,3,0,0,8,14,6,0,9,11,13,12,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step79114 : Forces 17 181 15 [1,3,0,0,8,0,6,14,9,11,13,12,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step79115 : Forces 17 181 15 [1,3,0,0,8,0,6,0,9,11,13,12,14,10,5,2] [] Required := by
  refine collision 9 11 12 14 24 ?_
  decide +kernel

theorem step62232 : Forces 17 181 14 [1,3,0,0,8,0,6,0,9,11,13,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step79110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79111⟩, step79112⟩, True.intro⟩, step79113⟩, True.intro⟩, step79114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62233 : Forces 17 181 14 [1,3,0,0,8,0,6,0,9,11,0,12,13,10,5,2] [] Required := by
  refine priced 80 [(1,p 0x84d5a862d264b41ca92628f34618830c2),(5,p 0x74d5a862d25ca41c990628f34518828c2),(2,p 0x64c5a85ad254941c88e628b24418820c2),(2,p 0x325ad444841c78c62891c318818c2)] ?_
  decide +kernel

theorem step39697 : Forces 17 181 13 [1,3,0,0,8,0,6,0,9,11,0,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step62227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62228⟩, step62229⟩, True.intro⟩, step62230⟩, True.intro⟩, step62231⟩, True.intro⟩, True.intro⟩, step62232⟩, True.intro⟩, step62233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39698 : Forces 17 181 13 [1,3,0,0,8,0,6,0,9,11,0,0,12,10,5,2] [] Required := by
  refine priced 9998 [(694,p 0x2174d5a862d25ca41c990628f34518828c2),(139,p 0x1f6cc5a85ad254a41c88e628d2c518828c2),(417,p 0x1b64b5a85ad24c941c78e628b1c318818c2),(139,p 0x195cb5a85ad24c841c78e628b1c318818c2),(139,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step20397 : Forces 17 181 12 [1,3,0,0,8,0,6,0,9,11,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step39691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39692⟩, step39693⟩, True.intro⟩, step39694⟩, True.intro⟩, step39695⟩, True.intro⟩, True.intro⟩, step39696⟩, step39697⟩, step39698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39699 : Forces 17 181 13 [1,3,0,0,8,0,6,0,9,0,11,0,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step39700 : Forces 17 181 13 [1,3,12,0,8,0,6,0,9,0,11,0,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step39701 : Forces 17 181 13 [1,3,0,12,8,0,6,0,9,0,11,0,0,10,5,2] [] Required := by
  refine priced 10001 [(55,p 0x430a0c59d354932620e5c931449883c718838c2),(125,p 0x4309cc59b31492e5a0e4c8314398834518828c2),(555,p 0x4309cc59b31492e520e4c8314398834518828c2),(125,p 0x42f9ac59931492e520e4c831439882c518828c2),(139,p 0x42d98c5992d492a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step39702 : Forces 17 181 13 [1,3,0,0,8,12,6,0,9,0,11,0,0,10,5,2] [] Required := by
  refine priced 10001 [(33,p 0x430a0c59d3549325a0e2d061482913c718838c2),(361,p 0x430a0c59d35492e5a0e2d061482913c718838c2),(33,p 0x430a0c59b31492e5a0e290612828f34618830c2),(197,p 0x430a0c59b31492e520e250612828f34518828c2),(131,p 0x10b663165ca524990838b1c318818c2),(230,p 0xdb263165ca52489083891c318818c2),(214,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step39703 : Forces 17 181 13 [1,3,0,0,8,0,6,12,9,0,11,0,0,10,5,2] [] Required := by
  refine priced 10006 [(50,p 0x430a0c599314916a40b51ca9262913c618830c2),(693,p 0x4309ec599314916a40b51c992628f2c518828c2),(247,p 0x216cc62cc96a48a52088e628b24418820c2),(248,p 0xdb263165ca52478c62891c318818c2),(297,p 0x366318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step62234 : Forces 17 181 14 [1,3,0,0,8,0,6,0,9,12,11,0,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step62235 : Forces 17 181 14 [1,3,13,0,8,0,6,0,9,12,11,0,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step62236 : Forces 17 181 14 [1,3,0,13,8,0,6,0,9,12,11,0,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step62237 : Forces 17 181 14 [1,3,0,0,8,13,6,0,9,12,11,0,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step62238 : Forces 17 181 14 [1,3,0,0,8,0,6,13,9,12,11,0,0,10,5,2] [] Required := by
  refine priced 10003 [(135,p 0x2185062c8314358918c40c61cb9262913c718838c2),(62,p 0x2185062c7b14358918c40c61ca92628f3c718838c2),(37,p 0x861418b1ac50c624992628f3c518828c2),(160,p 0x8613d8b1ac50c624990628f34518828c2),(258,p 0x861358b18c50c624990628f2c518828c2),(61,p 0x42d9ac58c62888e628b2c418820c2),(62,p 0x42d98c58c62888e628b2c418820c2),(172,p 0x42d98c58c62888e628b24418820c2),(62,p 0x216cc62c78e628b24418820c2),(24,p 0x6d9318b0e63091c318818c2),(123,p 0x6cc630398c1c318818c2),(13,p 0x18c6)] ?_
  decide +kernel

theorem step79116 : Forces 17 181 15 [1,3,0,0,8,0,6,0,9,12,11,13,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step79117 : Forces 17 181 15 [1,3,14,0,8,0,6,0,9,12,11,13,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step79118 : Forces 17 181 15 [1,3,0,14,8,0,6,0,9,12,11,13,0,10,5,2] [] Required := by
  refine priced 3333 [(44,p 0x10a0d6106ac735435a932620e54a31441883c718838c2),(221,p 0x8506b0735635aa2e520e4c8314398834518828c2),(44,p 0x2135ac2e520e44731431882c518828c2),(22,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step79119 : Forces 17 181 15 [1,3,0,0,8,14,6,0,9,12,11,13,0,10,5,2] [] Required := by
  refine priced 9999 [(476,p 0x10a0d6106ac835439a932620e2d061482933c718838c2),(476,p 0x35ad10840b1c318818c2),(477,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step79120 : Forces 17 181 15 [1,3,0,0,8,0,6,14,9,12,11,13,0,10,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step79121 : Forces 17 181 15 [1,3,0,0,8,0,6,0,9,12,11,13,14,10,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step62239 : Forces 17 181 14 [1,3,0,0,8,0,6,0,9,12,11,13,0,10,5,2] [] Required := by
  refine splitGap ?_ step79116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79117⟩, step79118⟩, True.intro⟩, step79119⟩, True.intro⟩, step79120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62240 : Forces 17 181 14 [1,3,0,0,8,0,6,0,9,12,11,0,13,10,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step39704 : Forces 17 181 13 [1,3,0,0,8,0,6,0,9,12,11,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step62234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62235⟩, step62236⟩, True.intro⟩, step62237⟩, True.intro⟩, step62238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62239⟩, step62240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62241 : Forces 17 181 14 [1,3,0,0,8,0,6,0,9,0,11,12,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step62242 : Forces 17 181 14 [1,3,13,0,8,0,6,0,9,0,11,12,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step62243 : Forces 17 181 14 [1,3,0,13,8,0,6,0,9,0,11,12,0,10,5,2] [] Required := by
  refine priced 84 [(1,p 0x2141ac20d59b314932620e54931441883c718838c2),(6,p 0x2141ac1cd59b31492e520e4c8314398834518828c2),(1,p 0x109ad61931492e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step62244 : Forces 17 181 14 [1,3,0,0,8,13,6,0,9,0,11,12,0,10,5,2] [] Required := by
  refine priced 9996 [(15,p 0x2141ac20d5a1394932620e2d061482913c718838c2),(46,p 0x2141ac20d5a13549325a0e29061282913c718838c2),(121,p 0x2141ac20d5a13549325a0e290612828f3c718838c2),(46,p 0x2141ac20d59b3149325a0e290612828f3c718838c2),(410,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(45,p 0x2141ac20d59b31492e5a0e290612828f34618830c2),(372,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step62245 : Forces 17 181 14 [1,3,0,0,8,0,6,13,9,0,11,12,0,10,5,2] [] Required := by
  refine priced 10001 [(411,p 0x2141ac20d59b314918a40b51ca92628f34618830c2),(29,p 0x2141ac20d59b314918a40b51c990628f34518828c2),(117,p 0x2141ac1cd59b314918a40b51c990628f34518828c2),(30,p 0x2141ac1cd59b314916a40b51c990628f34518828c2),(58,p 0x2141ac1cd59b314916a40a51c990628f34518828c2),(29,p 0x2141ac1cd59b314916a40a51c990628f2c518828c2),(118,p 0x2141ac1ad599314916a40a51c990628f2c518828c2),(29,p 0x2141ac1ad599314916a40a51c990628b2c518828c2),(381,p 0x6b5a294a0c63091c318818c2)] ?_
  decide +kernel

theorem step79122 : Forces 17 181 15 [1,3,0,0,8,0,6,0,9,13,11,12,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step79123 : Forces 17 181 15 [1,3,14,0,8,0,6,0,9,13,11,12,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step79124 : Forces 17 181 15 [1,3,0,14,8,0,6,0,9,13,11,12,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step79125 : Forces 17 181 15 [1,3,0,0,8,14,6,0,9,13,11,12,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step79126 : Forces 17 181 15 [1,3,0,0,8,0,6,14,9,13,11,12,0,10,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step79127 : Forces 17 181 15 [1,3,0,0,8,0,6,0,9,13,11,12,14,10,5,2] [] Required := by
  refine collision 9 11 12 14 24 ?_
  decide +kernel

theorem step62246 : Forces 17 181 14 [1,3,0,0,8,0,6,0,9,13,11,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step79122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79123⟩, step79124⟩, True.intro⟩, step79125⟩, True.intro⟩, step79126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62247 : Forces 17 181 14 [1,3,0,0,8,0,6,0,9,0,11,12,13,10,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step39705 : Forces 17 181 13 [1,3,0,0,8,0,6,0,9,0,11,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step62241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62242⟩, step62243⟩, True.intro⟩, step62244⟩, True.intro⟩, step62245⟩, True.intro⟩, step62246⟩, True.intro⟩, True.intro⟩, step62247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39706 : Forces 17 181 13 [1,3,0,0,8,0,6,0,9,0,11,0,12,10,5,2] [] Required := by
  refine priced 10000 [(714,p 0x21398b3662925ca41c990628f34518828c2),(119,p 0x1b318b2e5a924c941c78e628b2c518828c2),(596,p 0x1b318b2e5a924c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step20398 : Forces 17 181 12 [1,3,0,0,8,0,6,0,9,0,11,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step39699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39700⟩, step39701⟩, True.intro⟩, step39702⟩, True.intro⟩, step39703⟩, True.intro⟩, step39704⟩, True.intro⟩, step39705⟩, step39706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39707 : Forces 17 181 13 [1,3,0,0,8,0,6,0,9,0,0,11,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b10b6629264b41ca92628f34618830c2),(4,p 0x8506b10b662925cb41ca90628f34618830c2),(12,p 0x8506b0eb662925ca41c990628f34518828c2),(8,p 0x84d6b0cb25a9254941c88e628b24418820c2),(4,p 0xd6b4cae529244841c78c62891c318818c2),(2,p 0x35ad2e529421080c63091c318818c2)] ?_
  decide +kernel

theorem step39708 : Forces 17 181 13 [1,3,12,0,8,0,6,0,9,0,0,11,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step39709 : Forces 17 181 13 [1,3,0,12,8,0,6,0,9,0,0,11,0,10,5,2] [] Required := by
  refine priced 10005 [(55,p 0x42835875b314932620e54931441883c718838c2),(765,p 0x42835875b31492e520e4c8314398834518828c2),(54,p 0x42835875931492e520e4c8314398834518828c2),(55,p 0x426b5865931492e520e4c831439882c518828c2),(55,p 0x3a6b5865931492a520e44731431882c518828c2)] ?_
  decide +kernel

theorem step39710 : Forces 17 181 13 [1,3,0,0,8,12,6,0,9,0,0,11,0,10,5,2] [] Required := by
  refine priced 9998 [(247,p 0x42835885d3549325a0e29061482913c718838c2),(123,p 0x42835885b31492e5a0e290612828f3c618830c2),(247,p 0x42835875b31492e520e250610828f34518828c2),(618,p 0xe9ad6195ca524990838b1c318818c2),(123,p 0x6b5a5d529491084091c318818c2)] ?_
  decide +kernel

theorem step39711 : Forces 17 181 13 [1,3,0,0,8,0,6,12,9,0,0,11,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586d9314916a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step62248 : Forces 17 181 14 [1,3,0,0,8,0,6,0,9,12,0,11,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step62249 : Forces 17 181 14 [1,3,13,0,8,0,6,0,9,12,0,11,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step62250 : Forces 17 181 14 [1,3,0,13,8,0,6,0,9,12,0,11,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step62251 : Forces 17 181 14 [1,3,0,0,8,13,6,0,9,12,0,11,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step62252 : Forces 17 181 14 [1,3,0,0,8,0,6,13,9,12,0,11,0,10,5,2] [] Required := by
  refine priced 10001 [(76,p 0x2141ac4272d4356918b40c59ca92628f34518828c2),(379,p 0x10a0d61d356a18b48b5a0a92628f34518828c2),(75,p 0x10a0d61d356a18b48b5a0990628f2c518828c2),(379,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(455,p 0x6b5a2d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step62253 : Forces 17 181 14 [1,3,0,0,8,0,6,0,9,12,13,11,0,10,5,2] [] Required := by
  refine priced 10000 [(270,p 0x2141ac20d5906a8735264c41ca9462913c718838c2),(135,p 0x10a0d60e6ac6b545ca41c990628f2c518828c2),(406,p 0x8506b06b565ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step62254 : Forces 17 181 14 [1,3,0,0,8,0,6,0,9,12,0,11,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step39712 : Forces 17 181 13 [1,3,0,0,8,0,6,0,9,12,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step62248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62249⟩, step62250⟩, True.intro⟩, step62251⟩, True.intro⟩, step62252⟩, True.intro⟩, True.intro⟩, step62253⟩, True.intro⟩, step62254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62255 : Forces 17 181 14 [1,3,0,0,8,0,6,0,9,0,12,11,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step62256 : Forces 17 181 14 [1,3,13,0,8,0,6,0,9,0,12,11,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step62257 : Forces 17 181 14 [1,3,0,13,8,0,6,0,9,0,12,11,0,10,5,2] [] Required := by
  refine priced 84 [(1,p 0x2141ac20d59b314932620e54931441883c718838c2),(6,p 0x2141ac1cd59b31492e520e4c8314398834518828c2),(1,p 0x109ad61931492e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step62258 : Forces 17 181 14 [1,3,0,0,8,13,6,0,9,0,12,11,0,10,5,2] [] Required := by
  refine priced 9996 [(15,p 0x2141ac20d5a1394932620e2d061482913c718838c2),(46,p 0x2141ac20d5a13549325a0e29061282913c718838c2),(121,p 0x2141ac20d5a13549325a0e290612828f3c718838c2),(46,p 0x2141ac20d59b3149325a0e290612828f3c718838c2),(410,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(45,p 0x2141ac20d59b31492e5a0e290612828f34618830c2),(372,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step62259 : Forces 17 181 14 [1,3,0,0,8,0,6,13,9,0,12,11,0,10,5,2] [] Required := by
  refine priced 10001 [(411,p 0x2141ac20d59b314918a40b51ca92628f34618830c2),(29,p 0x2141ac20d59b314918a40b51c990628f34518828c2),(117,p 0x2141ac1cd59b314918a40b51c990628f34518828c2),(30,p 0x2141ac1cd59b314916a40b51c990628f34518828c2),(58,p 0x2141ac1cd59b314916a40a51c990628f34518828c2),(29,p 0x2141ac1cd59b314916a40a51c990628f2c518828c2),(118,p 0x2141ac1ad599314916a40a51c990628f2c518828c2),(29,p 0x2141ac1ad599314916a40a51c990628b2c518828c2),(381,p 0x6b5a294a0c63091c318818c2)] ?_
  decide +kernel

theorem step62260 : Forces 17 181 14 [1,3,0,0,8,0,6,0,9,13,12,11,0,10,5,2] [] Required := by
  refine priced 10000 [(270,p 0x2141ac20d5906a86b5264c41ca9462913c718838c2),(541,p 0x8506b073565ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step62261 : Forces 17 181 14 [1,3,0,0,8,0,6,0,9,0,12,11,13,10,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step39713 : Forces 17 181 13 [1,3,0,0,8,0,6,0,9,0,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step62255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62256⟩, step62257⟩, True.intro⟩, step62258⟩, True.intro⟩, step62259⟩, True.intro⟩, step62260⟩, True.intro⟩, True.intro⟩, step62261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39714 : Forces 17 181 13 [1,3,0,0,8,0,6,0,9,0,0,11,12,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629264b41ca92628f34618830c2),(4,p 0x10b662925cb41ca90628f34618830c2),(12,p 0xeb662925ca41c990628f34518828c2),(8,p 0xcb25a9254941c88e628b24418820c2),(4,p 0xcae529244841c78c62891c318818c2),(2,p 0x2e529421080c63091c318818c2)] ?_
  decide +kernel

theorem step20399 : Forces 17 181 12 [1,3,0,0,8,0,6,0,9,0,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step39707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39708⟩, step39709⟩, True.intro⟩, step39710⟩, True.intro⟩, step39711⟩, True.intro⟩, step39712⟩, step39713⟩, True.intro⟩, step39714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20400 : Forces 17 181 12 [1,3,0,0,8,0,6,0,9,0,0,0,11,10,5,2] [] Required := by
  refine priced 137 [(9,p 0x42eb662925ca41c990628f34518828c2),(1,p 0x42db25a9254a41c88e628d2c518828c2),(1,p 0x36cae5a924c941c78e628d2c418820c2),(1,p 0x36cae5a924c941c78e628b2c418820c2),(8,p 0x36cae5a924c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step8492 : Forces 17 181 11 [1,3,0,0,8,0,6,0,9,0,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step20392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20393⟩, step20394⟩, True.intro⟩, step20395⟩, True.intro⟩, step20396⟩, True.intro⟩, step20397⟩, step20398⟩, step20399⟩, step20400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8493 : Forces 17 181 11 [1,3,0,0,8,0,6,0,0,9,0,0,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430c309ab51964b41ca92628f34618830c2),(4,p 0x430c309ab5195cb41ca90628f34618830c2),(12,p 0x430c2e9ab5195ca41c990628f34518828c2),(8,p 0x430b6c98b51754941c88e628b24418820c2),(4,p 0x42db2c96b51544841c78c62891c318818c2),(2,p 0x10b6c96b59321080c63091c318818c2)] ?_
  decide +kernel

end Pure17L181
