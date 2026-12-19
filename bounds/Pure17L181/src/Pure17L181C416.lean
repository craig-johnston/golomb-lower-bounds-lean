import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20698 : Forces 17 181 12 [1,3,0,0,9,0,6,0,8,0,0,10,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b10b6629264b41ca92628f34618830c2),(4,p 0x218506b10b662925cb41ca90628f34618830c2),(12,p 0x218506b0eb662925ca41c990628f34518828c2),(8,p 0x2184d6b0cb25a9254941c88e628b24418820c2),(4,p 0x84d6b4cae529244841c78c62891c318818c2),(2,p 0x2135ad2e529421080c63091c318818c2)] ?_
  decide +kernel

theorem step40199 : Forces 17 181 13 [1,3,11,0,9,0,6,0,8,0,0,10,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835885b3149325a0e54931478c41862083102),(4,p 0x10c2835885b31492e5a0e54831478c41862083102),(12,p 0x10c2835875b31492e520e4c831478c41852082902),(8,p 0x10c26b586592d492a4a0e44731458841842082102),(4,p 0x426b5a657294922420e3c63142108),(2,p 0x109ad697294a1084063182108)] ?_
  decide +kernel

theorem step40200 : Forces 17 181 13 [1,3,11,12,9,0,6,0,8,0,0,10,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86141ac42d98a4992d072a498a1cc40c61863083182),(4,p 0x86141ac42d98a4972d072a418a1cc40c61863083182),(12,p 0x218506b0eb662925ca41c99062873103186),(8,p 0x86135ac32c96a495250722398a),(4,p 0x2135ad32b94a49121071e318a),(2,p 0x84d6b4b94a508420318c)] ?_
  decide +kernel

theorem step40201 : Forces 17 181 13 [1,3,11,0,9,12,6,0,8,0,0,10,0,0,5,2] [] Required := by
  refine priced 10007 [(556,p 0x86141ac42d9aa4992d0714830a41488e41872083902),(555,p 0x2135ad2ea94a4884202108),(556,p 0x426b5a5ca5284210)] ?_
  decide +kernel

theorem step40202 : Forces 17 181 13 [1,3,11,0,9,0,6,12,8,0,0,10,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x86141ac36c98a48b520528e4c931478a41852082902),(1,p 0x1d35ad2e5294)] ?_
  decide +kernel

theorem step40203 : Forces 17 181 13 [1,3,11,0,9,0,6,0,8,12,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(97,p 0x86141ac4282d4356932620e54a31488e41872083902),(97,p 0x86141ac4282d4356932620e54a31478e41872083902),(97,p 0x86141ac4272d4356932620e54a31478e41872083902),(583,p 0x86141ac3662d431692a520e4c831468a41852082902),(582,p 0xe7385ad6)] ?_
  decide +kernel

theorem step40204 : Forces 17 181 13 [1,3,11,0,9,0,6,0,8,0,12,10,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x86141ac20d59d354932620e54931478e41872083902),(1,p 0x86141ac1cd59931492e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step40205 : Forces 17 181 13 [1,3,11,0,9,0,6,0,8,0,0,10,12,0,5,2] [] Required := by
  refine priced 9997 [(476,p 0x850734839875b31492e520e4c931478c41852082902),(476,p 0x850734839875b31492e520e4c831478a41852082902),(477,p 0x739c5ca528318c)] ?_
  decide +kernel

theorem step62768 : Forces 17 181 14 [1,3,11,0,9,0,6,0,8,0,0,10,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835885b3149325a0e54931478c41862083102),(4,p 0x42835885b31492e5a0e54831478c41862083102),(12,p 0x42835875b31492e520e4c831478c41852082902),(8,p 0x426b586592d492a4a0e44731458841842082102),(4,p 0x6b5a657294922420e3c63142108),(2,p 0x1ad697294a1084063182108)] ?_
  decide +kernel

theorem step62769 : Forces 17 181 14 [1,3,11,13,9,0,6,0,8,0,0,10,0,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac42d98a4992d072a498a1cc40c61863083182),(4,p 0x2141ac42d98a4972d072a418a1cc40c61863083182),(12,p 0x8506b0eb662925ca41c99062873103186),(8,p 0x2135ac32c96a495250722398a),(4,p 0x35ad32b94a49121071e318a),(2,p 0xd6b4b94a508420318c)] ?_
  decide +kernel

theorem step62770 : Forces 17 181 14 [1,3,11,0,9,13,6,0,8,0,0,10,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step62771 : Forces 17 181 14 [1,3,11,0,9,0,6,13,8,0,0,10,0,12,5,2] [] Required := by
  refine collision 6 8 13 16 19 ?_
  decide +kernel

theorem step62772 : Forces 17 181 14 [1,3,11,0,9,0,6,0,8,13,0,10,0,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d431692a520e4c831468a41852082902),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step125576 : Forces 17 181 17 [1,3,11,0,9,0,6,0,8,0,13,10,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step125577 : Forces 17 181 17 [1,3,11,16,9,0,6,0,8,0,13,10,0,12,5,2] [] Required := by
  refine priced 9997 [(769,p 0x42835839ab3662925ca41c99062873103186),(769,p 0x6cd6b0b94a49321071e318a)] ?_
  decide +kernel

theorem step125578 : Forces 17 181 17 [1,3,11,0,9,16,6,0,8,0,13,10,0,12,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a495290712830841478a41852082902),(1,p 0xa5284210),(1,p 0x5294)] ?_
  decide +kernel

theorem step125579 : Forces 17 181 17 [1,3,11,0,9,0,6,16,8,0,13,10,0,12,5,2] [] Required := by
  refine priced 9997 [(345,p 0x10a0d60e6acc98a48b520528e4c931478a41852082902),(689,p 0x10a0d60d6acc98a48b520528e4c831468a41852082902),(345,p 0x35ad2a52923c63142108)] ?_
  decide +kernel

theorem step171458 : Forces 17 181 19 [1,3,11,0,9,0,6,0,8,16,13,10,0,12,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step171459 : Forces 17 181 19 [1,3,11,18,9,0,6,0,8,16,13,10,0,12,5,2] [] Required := by
  refine collision 2 4 9 11 29 ?_
  decide +kernel

theorem step171460 : Forces 17 181 19 [1,3,11,0,9,18,6,0,8,16,13,10,0,12,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step171461 : Forces 17 181 19 [1,3,11,0,9,0,6,18,8,16,13,10,0,12,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step171462 : Forces 17 181 19 [1,3,11,0,9,0,6,0,8,16,13,10,18,12,5,2] [] Required := by
  refine collision 8 11 12 16 37 ?_
  decide +kernel

theorem step153496 : Forces 17 181 18 [1,3,11,0,9,0,6,0,8,16,13,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step171458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171459⟩, True.intro⟩, step171460⟩, True.intro⟩, step171461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125580 : Forces 17 181 17 [1,3,11,0,9,0,6,0,8,16,13,10,0,12,5,2] [] Required := by
  refine advance 13 15 ?_ step153496
  decide +kernel

theorem step125581 : Forces 17 181 17 [1,3,11,0,9,0,6,0,8,0,13,10,16,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e54931478c41862083102),(4,p 0x1b31492e5a0e54831478c41862083102),(12,p 0x1b31492e520e4c831478c41852082902),(8,p 0x192d492a4a0e44731458841842082102),(4,p 0x17294922420e3c63142108),(2,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step99631 : Forces 17 181 16 [1,3,11,0,9,0,6,0,8,0,13,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step125576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125577⟩, True.intro⟩, step125578⟩, True.intro⟩, step125579⟩, True.intro⟩, step125580⟩, True.intro⟩, True.intro⟩, step125581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79361 : Forces 17 181 15 [1,3,11,0,9,0,6,0,8,0,13,10,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step99631
  decide +kernel

theorem step62773 : Forces 17 181 14 [1,3,11,0,9,0,6,0,8,0,13,10,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step79361
  decide +kernel

theorem step62774 : Forces 17 181 14 [1,3,11,0,9,0,6,0,8,0,0,10,13,12,5,2] [] Required := by
  refine priced 9999 [(90,p 0x85d354932620e54931478e41872083902),(45,p 0x85d3549325a0e54931478e41872083902),(90,p 0x85b3549325a0e54931478e41862083102),(45,p 0x75b31492e520e4c831468a41852082902),(361,p 0x75b31492a520e4c831468a41852082902),(45,p 0x6db31492a520e4c831468a41852082902),(135,p 0x6d931492a520e4c831468a41852082902),(45,p 0x6d931492a520e4c731468a41852082902),(180,p 0x6d92d492a4a0e44731458841842082102)] ?_
  decide +kernel

theorem step40206 : Forces 17 181 13 [1,3,11,0,9,0,6,0,8,0,0,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step62768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62769⟩, True.intro⟩, step62770⟩, True.intro⟩, step62771⟩, True.intro⟩, step62772⟩, step62773⟩, True.intro⟩, step62774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20699 : Forces 17 181 12 [1,3,11,0,9,0,6,0,8,0,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step40199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40200⟩, True.intro⟩, step40201⟩, True.intro⟩, step40202⟩, True.intro⟩, step40203⟩, step40204⟩, True.intro⟩, step40205⟩, step40206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20700 : Forces 17 181 12 [1,3,0,11,9,0,6,0,8,0,0,10,0,0,5,2] [] Required := by
  refine priced 10004 [(39,p 0x10c2835885b314932620e54931441883c718838c2),(20,p 0x10c2835885b3149325a0e549314398834618830c2),(39,p 0x10c2835875b3149325a0e549314398834618830c2),(761,p 0x10c2835875b31492e520e4c8314398834518828c2),(39,p 0x10c283586d931492e520e4c8314398834518828c2),(79,p 0x426b5a6592d492a520e44731431882c518828c2)] ?_
  decide +kernel

theorem step20701 : Forces 17 181 12 [1,3,0,0,9,11,6,0,8,0,0,10,0,0,5,2] [] Required := by
  refine priced 10003 [(296,p 0x10c2835885d3549325a0e29061482913c718838c2),(74,p 0x10c2835885b3149325a0e290612828f34618830c2),(297,p 0x10c2835885b31492e5a0e290610828f34618830c2),(148,p 0x42e9ad61754a52499083891c318818c2),(222,p 0x109ad69754a52442101c318818c2)] ?_
  decide +kernel

theorem step20702 : Forces 17 181 12 [1,3,0,0,9,0,6,11,8,0,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(268,p 0x10c2835885b314918a40b51ca92628f34618830c2),(68,p 0x10c283587db314918a40b51ca92628f34518828c2),(67,p 0x10c2835875b314916a40b51ca92628f34518828c2),(67,p 0x10c2835875b314916a40a51c992628f34518828c2),(134,p 0x10c2835875b314916a40a51c990628f34518828c2),(67,p 0x10c2835875b314916a40a51c990628f2c518828c2),(134,p 0x10c283586d9314916a40a51c990628d2c518828c2),(67,p 0x10c273586d9314916a40a51c990628d2c518828c2),(336,p 0x109ad697294a0c63091c318818c2)] ?_
  decide +kernel

theorem step20703 : Forces 17 181 12 [1,3,0,0,9,0,6,0,8,11,0,10,0,0,5,2] [] Required := by
  refine priced 10005 [(230,p 0x10c283588505a872d264c41ca9462913c718838c2),(115,p 0x10c2835884e5a86ad264c41ca9462913c718838c2),(230,p 0x10c283586cc5a862d25ca41c990628d2c518828c2),(115,p 0x10c283586cc5a862d254a41c990628d2c518828c2),(115,p 0x10c283586cc5a862d254a41c88e628d2c518828c2),(689,p 0xe73818c6)] ?_
  decide +kernel

theorem step20704 : Forces 17 181 12 [1,3,0,0,9,0,6,0,8,0,11,10,0,0,5,2] [] Required := by
  refine priced 9999 [(289,p 0x10c2835841ab3a6a9264c41ca92628f3c718838c2),(108,p 0x10c2835841ab36629264b41ca92628f34618830c2),(36,p 0x10c2835841ab3662925cb41c990628f2c518828c2),(145,p 0x10c2835839ab3662925cb41c990628f2c518828c2),(36,p 0x10c2835839ab3662925ca41c990628f2c518828c2),(180,p 0x10c2835839ab3262925ca41c990628f2c518828c2),(794,p 0xe73818c6)] ?_
  decide +kernel

theorem step20705 : Forces 17 181 12 [1,3,0,0,9,0,6,0,8,0,0,10,11,0,5,2] [] Required := by
  refine priced 9999 [(49,p 0x10a0e6907310c282926cc41cb9462913c718838c2),(3,p 0x10a0e6907310ba6a9264b41ca94628f34618830c2),(41,p 0x10a0e6907310b6629264b41ca94628f34618830c2),(42,p 0x10a0e6907310b6629264b41ca92628f34618830c2),(3,p 0x10a0e6907310b662925cb41ca92628f34518828c2),(44,p 0x10a0e690730eb662925ca41ca92628f34518828c2),(631,p 0x10a0e690730eb662925ca41c990628f34518828c2),(47,p 0x10a0e690730eb662925ca41c990628f2c518828c2),(118,p 0x10a0e68e730cae52924c941c78e62891c318818c2)] ?_
  decide +kernel

theorem step40207 : Forces 17 181 13 [1,3,0,0,9,0,6,0,8,0,0,10,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b10b6629264b41ca92628f34618830c2),(4,p 0x8506b10b662925cb41ca90628f34618830c2),(12,p 0x8506b0eb662925ca41c990628f34518828c2),(8,p 0x84d6b0cb25a9254941c88e628b24418820c2),(4,p 0xd6b4cae529244841c78c62891c318818c2),(2,p 0x35ad2e529421080c63091c318818c2)] ?_
  decide +kernel

theorem step40208 : Forces 17 181 13 [1,3,12,0,9,0,6,0,8,0,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step40209 : Forces 17 181 13 [1,3,0,12,9,0,6,0,8,0,0,10,0,11,5,2] [] Required := by
  refine priced 10005 [(55,p 0x42835875b314932620e54931441883c718838c2),(765,p 0x42835875b31492e520e4c8314398834518828c2),(54,p 0x42835875931492e520e4c8314398834518828c2),(55,p 0x426b5865931492e520e4c831439882c518828c2),(55,p 0x3a6b5865931492a520e44731431882c518828c2)] ?_
  decide +kernel

theorem step40210 : Forces 17 181 13 [1,3,0,0,9,12,6,0,8,0,0,10,0,11,5,2] [] Required := by
  refine collision 5 7 13 16 18 ?_
  decide +kernel

theorem step40211 : Forces 17 181 13 [1,3,0,0,9,0,6,12,8,0,0,10,0,11,5,2] [] Required := by
  refine collision 6 8 13 16 18 ?_
  decide +kernel

theorem step62775 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,12,0,10,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step62776 : Forces 17 181 14 [1,3,13,0,9,0,6,0,8,12,0,10,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step62777 : Forces 17 181 14 [1,3,0,13,9,0,6,0,8,12,0,10,0,11,5,2] [] Required := by
  refine priced 80 [(1,p 0x2141ac426ad43169325a0e549314398834618830c2),(5,p 0x2141ac3a6ad431692e520e4c8314398834518828c2),(2,p 0x2139ac3262d431692a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step62778 : Forces 17 181 14 [1,3,0,0,9,13,6,0,8,12,0,10,0,11,5,2] [] Required := by
  refine priced 10007 [(556,p 0x2141ac4272d43569325a0e29061482913c718838c2),(277,p 0x426b5864b5a899083891c318818c2),(278,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step62779 : Forces 17 181 14 [1,3,0,0,9,0,6,13,8,12,0,10,0,11,5,2] [] Required := by
  refine priced 10004 [(488,p 0x2141ac3a6ad4316916b40b59ca92628f2c518828c2),(488,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(244,p 0x6b5a2d6b0c63091c318818c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step62780 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,12,13,10,0,11,5,2] [] Required := by
  refine priced 101 [(3,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(1,p 0x10a0d60e6ac6b545cb41c990628f2c518828c2),(4,p 0x8506b06b565ca41c890628f2c518828c2),(11,p 0x18c6)] ?_
  decide +kernel

theorem step62781 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,12,0,10,13,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step40212 : Forces 17 181 13 [1,3,0,0,9,0,6,0,8,12,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step62775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62776⟩, step62777⟩, True.intro⟩, step62778⟩, True.intro⟩, step62779⟩, True.intro⟩, True.intro⟩, step62780⟩, True.intro⟩, step62781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62782 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,0,12,10,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step62783 : Forces 17 181 14 [1,3,13,0,9,0,6,0,8,0,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step62784 : Forces 17 181 14 [1,3,0,13,9,0,6,0,8,0,12,10,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step62785 : Forces 17 181 14 [1,3,0,0,9,13,6,0,8,0,12,10,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step62786 : Forces 17 181 14 [1,3,0,0,9,0,6,13,8,0,12,10,0,11,5,2] [] Required := by
  refine priced 10001 [(411,p 0x2141ac20d59b314918a40b51ca92628f34618830c2),(29,p 0x2141ac20d59b314918a40b51c990628f34518828c2),(117,p 0x2141ac1cd59b314918a40b51c990628f34518828c2),(30,p 0x2141ac1cd59b314916a40b51c990628f34518828c2),(58,p 0x2141ac1cd59b314916a40a51c990628f34518828c2),(29,p 0x2141ac1cd59b314916a40a51c990628f2c518828c2),(118,p 0x2141ac1ad599314916a40a51c990628f2c518828c2),(29,p 0x2141ac1ad599314916a40a51c990628b2c518828c2),(381,p 0x6b5a294a0c63091c318818c2)] ?_
  decide +kernel

theorem step62787 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,13,12,10,0,11,5,2] [] Required := by
  refine priced 10000 [(270,p 0x2141ac20d5906a8735264c41ca9462913c718838c2),(135,p 0x10a0d60e6ac6b545ca41c990628f2c518828c2),(406,p 0x8506b06b565ca41c990628f2c518828c2),(1081,p 0x18c6)] ?_
  decide +kernel

theorem step62788 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,0,12,10,13,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41ca92628f34618830c2),(4,p 0x3662925cb41ca90628f34618830c2),(12,p 0x3662925ca41c990628f34518828c2),(8,p 0x325a9254941c88e628b24418820c2),(4,p 0x2e529244841c78c62891c318818c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step40213 : Forces 17 181 13 [1,3,0,0,9,0,6,0,8,0,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step62782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62783⟩, step62784⟩, True.intro⟩, step62785⟩, True.intro⟩, step62786⟩, True.intro⟩, step62787⟩, True.intro⟩, True.intro⟩, step62788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40214 : Forces 17 181 13 [1,3,0,0,9,0,6,0,8,0,0,10,12,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629264b41ca92628f34618830c2),(4,p 0x10b662925cb41ca90628f34618830c2),(12,p 0xeb662925ca41c990628f34518828c2),(8,p 0xcb25a9254941c88e628b24418820c2),(4,p 0xcae529244841c78c62891c318818c2),(2,p 0x2e529421080c63091c318818c2)] ?_
  decide +kernel

theorem step20706 : Forces 17 181 12 [1,3,0,0,9,0,6,0,8,0,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step40207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40208⟩, step40209⟩, True.intro⟩, step40210⟩, True.intro⟩, step40211⟩, True.intro⟩, step40212⟩, step40213⟩, True.intro⟩, step40214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8610 : Forces 17 181 11 [1,3,0,0,9,0,6,0,8,0,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step20698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20699⟩, step20700⟩, True.intro⟩, step20701⟩, True.intro⟩, step20702⟩, True.intro⟩, step20703⟩, step20704⟩, True.intro⟩, step20705⟩, step20706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8611 : Forces 17 181 11 [1,3,0,0,9,0,6,0,8,0,0,0,10,0,5,2] [] Required := by
  refine priced 9998 [(292,p 0x2141cd430b66a925cb41ca92628f3c618830c2),(117,p 0x2141cd42eb662925cb41c990628f2c518828c2),(59,p 0x2141cd42eb662925ca41c990628f2c518828c2),(292,p 0x2141cd42db662925ca41c990628f2c518828c2),(88,p 0x2141cd36cae5a924c941c78e628b24418820c2),(263,p 0x2141cd36cae5a924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step20707 : Forces 17 181 12 [1,3,0,0,9,0,6,0,8,0,0,0,0,10,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c30b6629264b41ca92628f34618830c2),(4,p 0x10c30b662925cb41ca90628f34618830c2),(12,p 0x10c2eb662925ca41c990628f34518828c2),(8,p 0x10b6cb25a9254941c88e628b24418820c2),(4,p 0xdb2cae529244841c78c62891c318818c2),(2,p 0x36cae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step20708 : Forces 17 181 12 [1,3,11,0,9,0,6,0,8,0,0,0,0,10,5,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step20709 : Forces 17 181 12 [1,3,0,11,9,0,6,0,8,0,0,0,0,10,5,2] [] Required := by
  refine priced 10005 [(13,p 0x8617db314932620e54a314498844718838c2),(39,p 0x8617db314932620e54a31449883c718838c2),(13,p 0x86175b31492e5a0e54931449883c718838c2),(749,p 0x86175b31492e520e4c8314398834518828c2),(13,p 0x8616d931492e520e4c8314398834518828c2),(155,p 0x85b65931492e520e44731439882c518828c2)] ?_
  decide +kernel

theorem step20710 : Forces 17 181 12 [1,3,0,0,9,11,6,0,8,0,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 13 16 17 ?_
  decide +kernel

theorem step20711 : Forces 17 181 12 [1,3,0,0,9,0,6,11,8,0,0,0,0,10,5,2] [] Required := by
  refine collision 6 8 13 16 17 ?_
  decide +kernel

theorem step40215 : Forces 17 181 13 [1,3,0,0,9,0,6,0,8,11,0,0,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41ca92628f34618830c2),(4,p 0x86184d5a862d25cb41ca90628f34618830c2),(12,p 0x86174d5a862d25ca41c990628f34518828c2),(8,p 0x85b64c5a85ad254941c88e628b24418820c2),(4,p 0x36cb25ad444841c78c62891c318818c2),(2,p 0xdb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step40216 : Forces 17 181 13 [1,3,12,0,9,0,6,0,8,11,0,0,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step40217 : Forces 17 181 13 [1,3,0,12,9,0,6,0,8,11,0,0,0,10,5,2] [] Required := by
  refine priced 20 [(1,p 0x430ba6ad431692e520e4c8314398834518828c2),(1,p 0x430b662d431692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step40218 : Forces 17 181 13 [1,3,0,0,9,12,6,0,8,11,0,0,0,10,5,2] [] Required := by
  refine priced 9999 [(317,p 0x430c282d43569325a0e2d061482933c718838c2),(318,p 0x430ba6ad431692e520e250610828f34518828c2),(106,p 0x10b6b96b513250710830b1c318818c2),(582,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step40219 : Forces 17 181 13 [1,3,0,0,9,0,6,12,8,11,0,0,0,10,5,2] [] Required := by
  refine priced 9999 [(57,p 0x430ba6ad4316918b40b59ca94628f2c518828c2),(170,p 0x430ba6ad4316918b40b59ca92628f2c518828c2),(57,p 0x430b662d4316916b40b59ca92628f2c518828c2),(539,p 0x430b662d4316916b40b59c990628f2c518828c2),(56,p 0x2185b316a18b48b5a0990628f2c518828c2),(86,p 0x10bec98b50b5a488e628b24418820c2),(56,p 0x10b6c98b50b5a488e628b24418820c2),(85,p 0x10b6c98b50b5a488e628b1c318818c2),(327,p 0x6d92d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step62789 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,11,12,0,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step62790 : Forces 17 181 14 [1,3,13,0,9,0,6,0,8,11,12,0,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step62791 : Forces 17 181 14 [1,3,0,13,9,0,6,0,8,11,12,0,0,10,5,2] [] Required := by
  refine priced 9999 [(46,p 0x2185062c73143589325a0e5ca31449883c718838c2),(93,p 0x2184e62c6b1431892e5a0e4c8314398834518828c2),(600,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(92,p 0x2174d62c631431892e520e4c8314398834518828c2),(47,p 0x2174d62c631431892e520e44831439882c518828c2),(69,p 0x2174d62c631431892a520e44731439882c518828c2),(46,p 0x10b66316318a2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step62792 : Forces 17 181 14 [1,3,0,0,9,13,6,0,8,11,12,0,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step62793 : Forces 17 181 14 [1,3,0,0,9,0,6,13,8,11,12,0,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step79362 : Forces 17 181 15 [1,3,0,0,9,0,6,0,8,11,12,13,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step79363 : Forces 17 181 15 [1,3,14,0,9,0,6,0,8,11,12,13,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step79364 : Forces 17 181 15 [1,3,0,14,9,0,6,0,8,11,12,13,0,10,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step79365 : Forces 17 181 15 [1,3,0,0,9,14,6,0,8,11,12,13,0,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step79366 : Forces 17 181 15 [1,3,0,0,9,0,6,14,8,11,12,13,0,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step79367 : Forces 17 181 15 [1,3,0,0,9,0,6,0,8,11,12,13,14,10,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step62794 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,11,12,13,0,10,5,2] [] Required := by
  refine splitGap ?_ step79362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79363⟩, step79364⟩, True.intro⟩, step79365⟩, True.intro⟩, step79366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62795 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,11,12,0,13,10,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step40220 : Forces 17 181 13 [1,3,0,0,9,0,6,0,8,11,12,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step62789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62790⟩, step62791⟩, True.intro⟩, step62792⟩, True.intro⟩, step62793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62794⟩, step62795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62796 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,11,0,12,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step62797 : Forces 17 181 14 [1,3,13,0,9,0,6,0,8,11,0,12,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step62798 : Forces 17 181 14 [1,3,0,13,9,0,6,0,8,11,0,12,0,10,5,2] [] Required := by
  refine priced 80 [(1,p 0x2141ac426ad43169325a0e549314398834618830c2),(5,p 0x2141ac3a6ad431692e520e4c8314398834518828c2),(2,p 0x2139ac3262d431692a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step62799 : Forces 17 181 14 [1,3,0,0,9,13,6,0,8,11,0,12,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step62800 : Forces 17 181 14 [1,3,0,0,9,0,6,13,8,11,0,12,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step79368 : Forces 17 181 15 [1,3,0,0,9,0,6,0,8,11,13,12,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step79369 : Forces 17 181 15 [1,3,14,0,9,0,6,0,8,11,13,12,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step79370 : Forces 17 181 15 [1,3,0,14,9,0,6,0,8,11,13,12,0,10,5,2] [] Required := by
  refine priced 3333 [(44,p 0x10a0d6106ac735435a932620e54a31441883c718838c2),(221,p 0x8506b0735635aa2e520e4c8314398834518828c2),(44,p 0x2135ac2e520e44731431882c518828c2),(22,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step79371 : Forces 17 181 15 [1,3,0,0,9,14,6,0,8,11,13,12,0,10,5,2] [] Required := by
  refine priced 9999 [(476,p 0x10a0d6106ac835439a932620e2d061482933c718838c2),(476,p 0x35ad10840b1c318818c2),(477,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step79372 : Forces 17 181 15 [1,3,0,0,9,0,6,14,8,11,13,12,0,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step79373 : Forces 17 181 15 [1,3,0,0,9,0,6,0,8,11,13,12,14,10,5,2] [] Required := by
  refine collision 9 11 12 14 24 ?_
  decide +kernel

theorem step62801 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,11,13,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step79368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79369⟩, step79370⟩, True.intro⟩, step79371⟩, True.intro⟩, step79372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62802 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,11,0,12,13,10,5,2] [] Required := by
  refine priced 80 [(1,p 0x84d5a862d264b41ca92628f34618830c2),(5,p 0x74d5a862d25ca41c990628f34518828c2),(2,p 0x64c5a85ad254941c88e628b24418820c2),(2,p 0x325ad444841c78c62891c318818c2)] ?_
  decide +kernel

theorem step40221 : Forces 17 181 13 [1,3,0,0,9,0,6,0,8,11,0,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step62796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62797⟩, step62798⟩, True.intro⟩, step62799⟩, True.intro⟩, step62800⟩, True.intro⟩, True.intro⟩, step62801⟩, True.intro⟩, step62802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40222 : Forces 17 181 13 [1,3,0,0,9,0,6,0,8,11,0,0,12,10,5,2] [] Required := by
  refine priced 9998 [(694,p 0x2174d5a862d25ca41c990628f34518828c2),(139,p 0x1f6cc5a85ad254a41c88e628d2c518828c2),(417,p 0x1b64b5a85ad24c941c78e628b1c318818c2),(139,p 0x195cb5a85ad24c841c78e628b1c318818c2),(139,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step20712 : Forces 17 181 12 [1,3,0,0,9,0,6,0,8,11,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step40215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40216⟩, step40217⟩, True.intro⟩, step40218⟩, True.intro⟩, step40219⟩, True.intro⟩, True.intro⟩, step40220⟩, step40221⟩, step40222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40223 : Forces 17 181 13 [1,3,0,0,9,0,6,0,8,0,11,0,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step40224 : Forces 17 181 13 [1,3,12,0,9,0,6,0,8,0,11,0,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step40225 : Forces 17 181 13 [1,3,0,12,9,0,6,0,8,0,11,0,0,10,5,2] [] Required := by
  refine priced 10001 [(55,p 0x430a0c59d354932620e5c931449883c718838c2),(125,p 0x4309cc59b31492e5a0e4c8314398834518828c2),(555,p 0x4309cc59b31492e520e4c8314398834518828c2),(125,p 0x42f9ac59931492e520e4c831439882c518828c2),(139,p 0x42d98c5992d492a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step40226 : Forces 17 181 13 [1,3,0,0,9,12,6,0,8,0,11,0,0,10,5,2] [] Required := by
  refine priced 10001 [(33,p 0x430a0c59d3549325a0e2d061482913c718838c2),(361,p 0x430a0c59d35492e5a0e2d061482913c718838c2),(33,p 0x430a0c59b31492e5a0e290612828f34618830c2),(197,p 0x430a0c59b31492e520e250612828f34518828c2),(131,p 0x10b663165ca524990838b1c318818c2),(230,p 0xdb263165ca52489083891c318818c2),(214,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step40227 : Forces 17 181 13 [1,3,0,0,9,0,6,12,8,0,11,0,0,10,5,2] [] Required := by
  refine priced 10003 [(104,p 0x430a0c59b314918a40b51ca92628f34618830c2),(104,p 0x430a0c59b314916a40b51c992628f2c518828c2),(209,p 0x4309cc599314916a40b51c992628f2c518828c2),(104,p 0x4309cc599314916a40b51c990628f2c518828c2),(104,p 0x4309ac599314916a40b51c990628f2c518828c2),(208,p 0x4309ac5992d4916a40a51c990628f2c518828c2),(105,p 0x4309ac5992d4916a40a51c990628d2c518828c2),(208,p 0xdb263165ca52478c62891c318818c2),(208,p 0x366318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step62803 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,12,11,0,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step62804 : Forces 17 181 14 [1,3,13,0,9,0,6,0,8,12,11,0,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step62805 : Forces 17 181 14 [1,3,0,13,9,0,6,0,8,12,11,0,0,10,5,2] [] Required := by
  refine priced 9999 [(46,p 0x2185062c73143589325a0e5ca31449883c718838c2),(93,p 0x2184e62c6b1431892e5a0e4c8314398834518828c2),(600,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(92,p 0x2174d62c631431892e520e4c8314398834518828c2),(47,p 0x2174d62c631431892e520e44831439882c518828c2),(69,p 0x2174d62c631431892a520e44731439882c518828c2),(46,p 0x10b66316318a2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step62806 : Forces 17 181 14 [1,3,0,0,9,13,6,0,8,12,11,0,0,10,5,2] [] Required := by
  refine priced 9999 [(476,p 0x2185062c83143989325a0e2d061482913c718838c2),(476,p 0x74c630890838b1c318818c2),(477,p 0x6cc630890838b1c318818c2)] ?_
  decide +kernel

theorem step62807 : Forces 17 181 14 [1,3,0,0,9,0,6,13,8,12,11,0,0,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step79374 : Forces 17 181 15 [1,3,0,0,9,0,6,0,8,12,11,13,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step79375 : Forces 17 181 15 [1,3,14,0,9,0,6,0,8,12,11,13,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step79376 : Forces 17 181 15 [1,3,0,14,9,0,6,0,8,12,11,13,0,10,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step79377 : Forces 17 181 15 [1,3,0,0,9,14,6,0,8,12,11,13,0,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step79378 : Forces 17 181 15 [1,3,0,0,9,0,6,14,8,12,11,13,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step79379 : Forces 17 181 15 [1,3,0,0,9,0,6,0,8,12,11,13,14,10,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step62808 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,12,11,13,0,10,5,2] [] Required := by
  refine splitGap ?_ step79374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79375⟩, step79376⟩, True.intro⟩, step79377⟩, True.intro⟩, step79378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62809 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,12,11,0,13,10,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step40228 : Forces 17 181 13 [1,3,0,0,9,0,6,0,8,12,11,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step62803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62804⟩, step62805⟩, True.intro⟩, step62806⟩, True.intro⟩, step62807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62808⟩, step62809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62810 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,0,11,12,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step62811 : Forces 17 181 14 [1,3,13,0,9,0,6,0,8,0,11,12,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step62812 : Forces 17 181 14 [1,3,0,13,9,0,6,0,8,0,11,12,0,10,5,2] [] Required := by
  refine priced 10004 [(69,p 0x2141ac20d59b314932620e54931441883c718838c2),(690,p 0x2141ac1cd59b31492e520e4c8314398834518828c2),(207,p 0x2139ac1ad59931492e520e44831439882c518828c2),(68,p 0xd6b4b94a49121071e318a1c318818c2)] ?_
  decide +kernel

theorem step62813 : Forces 17 181 14 [1,3,0,0,9,13,6,0,8,0,11,12,0,10,5,2] [] Required := by
  refine priced 9996 [(15,p 0x2141ac20d5a1394932620e2d061482913c718838c2),(46,p 0x2141ac20d5a13549325a0e29061282913c718838c2),(121,p 0x2141ac20d5a13549325a0e290612828f3c718838c2),(46,p 0x2141ac20d59b3149325a0e290612828f3c718838c2),(410,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(45,p 0x2141ac20d59b31492e5a0e290612828f34618830c2),(372,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step62814 : Forces 17 181 14 [1,3,0,0,9,0,6,13,8,0,11,12,0,10,5,2] [] Required := by
  refine priced 10001 [(411,p 0x2141ac20d59b314918a40b51ca92628f34618830c2),(29,p 0x2141ac20d59b314918a40b51c990628f34518828c2),(117,p 0x2141ac1cd59b314918a40b51c990628f34518828c2),(30,p 0x2141ac1cd59b314916a40b51c990628f34518828c2),(58,p 0x2141ac1cd59b314916a40a51c990628f34518828c2),(29,p 0x2141ac1cd59b314916a40a51c990628f2c518828c2),(118,p 0x2141ac1ad599314916a40a51c990628f2c518828c2),(29,p 0x2141ac1ad599314916a40a51c990628b2c518828c2),(381,p 0x6b5a294a0c63091c318818c2)] ?_
  decide +kernel

theorem step79380 : Forces 17 181 15 [1,3,0,0,9,0,6,0,8,13,11,12,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step79381 : Forces 17 181 15 [1,3,14,0,9,0,6,0,8,13,11,12,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step79382 : Forces 17 181 15 [1,3,0,14,9,0,6,0,8,13,11,12,0,10,5,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step79383 : Forces 17 181 15 [1,3,0,0,9,14,6,0,8,13,11,12,0,10,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step79384 : Forces 17 181 15 [1,3,0,0,9,0,6,14,8,13,11,12,0,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step79385 : Forces 17 181 15 [1,3,0,0,9,0,6,0,8,13,11,12,14,10,5,2] [] Required := by
  refine collision 9 11 12 14 24 ?_
  decide +kernel

theorem step62815 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,13,11,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step79380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79381⟩, step79382⟩, True.intro⟩, step79383⟩, True.intro⟩, step79384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62816 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,0,11,12,13,10,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step40229 : Forces 17 181 13 [1,3,0,0,9,0,6,0,8,0,11,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step62810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62811⟩, step62812⟩, True.intro⟩, step62813⟩, True.intro⟩, step62814⟩, True.intro⟩, step62815⟩, True.intro⟩, True.intro⟩, step62816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40230 : Forces 17 181 13 [1,3,0,0,9,0,6,0,8,0,11,0,12,10,5,2] [] Required := by
  refine priced 10000 [(714,p 0x21398b3662925ca41c990628f34518828c2),(119,p 0x1b318b2e5a924c941c78e628b2c518828c2),(596,p 0x1b318b2e5a924c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step20713 : Forces 17 181 12 [1,3,0,0,9,0,6,0,8,0,11,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step40223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40224⟩, step40225⟩, True.intro⟩, step40226⟩, True.intro⟩, step40227⟩, True.intro⟩, step40228⟩, True.intro⟩, step40229⟩, step40230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40231 : Forces 17 181 13 [1,3,0,0,9,0,6,0,8,0,0,11,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b10b6629264b41ca92628f34618830c2),(4,p 0x8506b10b662925cb41ca90628f34618830c2),(12,p 0x8506b0eb662925ca41c990628f34518828c2),(8,p 0x84d6b0cb25a9254941c88e628b24418820c2),(4,p 0xd6b4cae529244841c78c62891c318818c2),(2,p 0x35ad2e529421080c63091c318818c2)] ?_
  decide +kernel

theorem step40232 : Forces 17 181 13 [1,3,12,0,9,0,6,0,8,0,0,11,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step40233 : Forces 17 181 13 [1,3,0,12,9,0,6,0,8,0,0,11,0,10,5,2] [] Required := by
  refine priced 10005 [(55,p 0x42835875b314932620e54931441883c718838c2),(765,p 0x42835875b31492e520e4c8314398834518828c2),(54,p 0x42835875931492e520e4c8314398834518828c2),(55,p 0x426b5865931492e520e4c831439882c518828c2),(55,p 0x3a6b5865931492a520e44731431882c518828c2)] ?_
  decide +kernel

theorem step40234 : Forces 17 181 13 [1,3,0,0,9,12,6,0,8,0,0,11,0,10,5,2] [] Required := by
  refine priced 9998 [(247,p 0x42835885d3549325a0e29061482913c718838c2),(123,p 0x42835885b31492e5a0e290612828f3c618830c2),(247,p 0x42835875b31492e520e250610828f34518828c2),(618,p 0xe9ad6195ca524990838b1c318818c2),(123,p 0x6b5a5d529491084091c318818c2)] ?_
  decide +kernel

theorem step40235 : Forces 17 181 13 [1,3,0,0,9,0,6,12,8,0,0,11,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586d9314916a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step62817 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,12,0,11,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step62818 : Forces 17 181 14 [1,3,13,0,9,0,6,0,8,12,0,11,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step62819 : Forces 17 181 14 [1,3,0,13,9,0,6,0,8,12,0,11,0,10,5,2] [] Required := by
  refine priced 80 [(1,p 0x2141ac426ad43169325a0e549314398834618830c2),(5,p 0x2141ac3a6ad431692e520e4c8314398834518828c2),(2,p 0x2139ac3262d431692a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step62820 : Forces 17 181 14 [1,3,0,0,9,13,6,0,8,12,0,11,0,10,5,2] [] Required := by
  refine priced 10007 [(556,p 0x2141ac4272d43569325a0e29061482913c718838c2),(277,p 0x426b5864b5a899083891c318818c2),(278,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step62821 : Forces 17 181 14 [1,3,0,0,9,0,6,13,8,12,0,11,0,10,5,2] [] Required := by
  refine priced 10004 [(488,p 0x2141ac3a6ad4316916b40b59ca92628f2c518828c2),(488,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(244,p 0x6b5a2d6b0c63091c318818c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step79386 : Forces 17 181 15 [1,3,0,0,9,0,6,0,8,12,13,11,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step79387 : Forces 17 181 15 [1,3,14,0,9,0,6,0,8,12,13,11,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step79388 : Forces 17 181 15 [1,3,0,14,9,0,6,0,8,12,13,11,0,10,5,2] [] Required := by
  refine priced 3333 [(44,p 0x10a0d6106ac735435a932620e54a31441883c718838c2),(221,p 0x8506b0735635aa2e520e4c8314398834518828c2),(44,p 0x2135ac2e520e44731431882c518828c2),(22,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step79389 : Forces 17 181 15 [1,3,0,0,9,14,6,0,8,12,13,11,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step79390 : Forces 17 181 15 [1,3,0,0,9,0,6,14,8,12,13,11,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step79391 : Forces 17 181 15 [1,3,0,0,9,0,6,0,8,12,13,11,14,10,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step62822 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,12,13,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step79386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79387⟩, step79388⟩, True.intro⟩, step79389⟩, True.intro⟩, step79390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62823 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,12,0,11,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step40236 : Forces 17 181 13 [1,3,0,0,9,0,6,0,8,12,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step62817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62818⟩, step62819⟩, True.intro⟩, step62820⟩, True.intro⟩, step62821⟩, True.intro⟩, True.intro⟩, step62822⟩, True.intro⟩, step62823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62824 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,0,12,11,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step62825 : Forces 17 181 14 [1,3,13,0,9,0,6,0,8,0,12,11,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step62826 : Forces 17 181 14 [1,3,0,13,9,0,6,0,8,0,12,11,0,10,5,2] [] Required := by
  refine priced 10004 [(69,p 0x2141ac20d59b314932620e54931441883c718838c2),(690,p 0x2141ac1cd59b31492e520e4c8314398834518828c2),(207,p 0x2139ac1ad59931492e520e44831439882c518828c2),(68,p 0xd6b4b94a49121071e318a1c318818c2)] ?_
  decide +kernel

theorem step62827 : Forces 17 181 14 [1,3,0,0,9,13,6,0,8,0,12,11,0,10,5,2] [] Required := by
  refine priced 9996 [(15,p 0x2141ac20d5a1394932620e2d061482913c718838c2),(46,p 0x2141ac20d5a13549325a0e29061282913c718838c2),(121,p 0x2141ac20d5a13549325a0e290612828f3c718838c2),(46,p 0x2141ac20d59b3149325a0e290612828f3c718838c2),(410,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(45,p 0x2141ac20d59b31492e5a0e290612828f34618830c2),(372,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step62828 : Forces 17 181 14 [1,3,0,0,9,0,6,13,8,0,12,11,0,10,5,2] [] Required := by
  refine priced 10001 [(411,p 0x2141ac20d59b314918a40b51ca92628f34618830c2),(29,p 0x2141ac20d59b314918a40b51c990628f34518828c2),(117,p 0x2141ac1cd59b314918a40b51c990628f34518828c2),(30,p 0x2141ac1cd59b314916a40b51c990628f34518828c2),(58,p 0x2141ac1cd59b314916a40a51c990628f34518828c2),(29,p 0x2141ac1cd59b314916a40a51c990628f2c518828c2),(118,p 0x2141ac1ad599314916a40a51c990628f2c518828c2),(29,p 0x2141ac1ad599314916a40a51c990628b2c518828c2),(381,p 0x6b5a294a0c63091c318818c2)] ?_
  decide +kernel

theorem step79392 : Forces 17 181 15 [1,3,0,0,9,0,6,0,8,13,12,11,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step79393 : Forces 17 181 15 [1,3,14,0,9,0,6,0,8,13,12,11,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step79394 : Forces 17 181 15 [1,3,0,14,9,0,6,0,8,13,12,11,0,10,5,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step79395 : Forces 17 181 15 [1,3,0,0,9,14,6,0,8,13,12,11,0,10,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step79396 : Forces 17 181 15 [1,3,0,0,9,0,6,14,8,13,12,11,0,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step79397 : Forces 17 181 15 [1,3,0,0,9,0,6,0,8,13,12,11,14,10,5,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step62829 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,13,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step79392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79393⟩, step79394⟩, True.intro⟩, step79395⟩, True.intro⟩, step79396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62830 : Forces 17 181 14 [1,3,0,0,9,0,6,0,8,0,12,11,13,10,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step40237 : Forces 17 181 13 [1,3,0,0,9,0,6,0,8,0,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step62824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62825⟩, step62826⟩, True.intro⟩, step62827⟩, True.intro⟩, step62828⟩, True.intro⟩, step62829⟩, True.intro⟩, True.intro⟩, step62830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40238 : Forces 17 181 13 [1,3,0,0,9,0,6,0,8,0,0,11,12,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629264b41ca92628f34618830c2),(4,p 0x10b662925cb41ca90628f34618830c2),(12,p 0xeb662925ca41c990628f34518828c2),(8,p 0xcb25a9254941c88e628b24418820c2),(4,p 0xcae529244841c78c62891c318818c2),(2,p 0x2e529421080c63091c318818c2)] ?_
  decide +kernel

theorem step20714 : Forces 17 181 12 [1,3,0,0,9,0,6,0,8,0,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step40231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40232⟩, step40233⟩, True.intro⟩, step40234⟩, True.intro⟩, step40235⟩, True.intro⟩, step40236⟩, step40237⟩, True.intro⟩, step40238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20715 : Forces 17 181 12 [1,3,0,0,9,0,6,0,8,0,0,0,11,10,5,2] [] Required := by
  refine priced 137 [(9,p 0x42eb662925ca41c990628f34518828c2),(1,p 0x42db25a9254a41c88e628d2c518828c2),(1,p 0x36cae5a924c941c78e628d2c418820c2),(1,p 0x36cae5a924c941c78e628b2c418820c2),(8,p 0x36cae5a924c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step8612 : Forces 17 181 11 [1,3,0,0,9,0,6,0,8,0,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step20707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20708⟩, step20709⟩, True.intro⟩, step20710⟩, True.intro⟩, step20711⟩, True.intro⟩, step20712⟩, step20713⟩, step20714⟩, step20715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
