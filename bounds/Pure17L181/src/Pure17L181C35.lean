import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5479 : Forces 17 181 11 [1,3,0,0,7,0,5,0,0,0,0,0,0,9,6,2] [10] Required := by
  refine priced 282 [(4,p 0x218616d964b41ca92628f34618830c2),(4,p 0x218616d95cb41ca90628f34618830c2),(12,p 0x2185d6d95ca41c990628f34518828c2),(8,p 0x216d965754941c88e628b24418820c2),(4,p 0x1b6595d544841c78c62891c318818c2),(2,p 0x1b65755321080c63091c318818c2)] ?_
  decide +kernel

theorem step5480 : Forces 17 181 11 [1,3,10,0,7,0,5,0,0,0,0,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0xdb2baa99084063182108)] ?_
  decide +kernel

theorem step5481 : Forces 17 181 11 [1,3,0,10,7,0,5,0,0,0,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 13 16 17 ?_
  decide +kernel

theorem step5482 : Forces 17 181 11 [1,3,0,0,7,10,5,0,0,0,0,0,0,9,6,2] [] Required := by
  refine collision 4 6 13 16 17 ?_
  decide +kernel

theorem step5483 : Forces 17 181 11 [1,3,0,0,7,0,5,10,0,0,0,0,0,9,6,2] [] Required := by
  refine collision 6 8 13 15 15 ?_
  decide +kernel

theorem step14882 : Forces 17 181 12 [1,3,0,0,7,0,5,0,10,0,0,0,0,9,6,2] [11] Required := by
  refine priced 282 [(4,p 0x10c30b6629264b41ca92628f34618830c2),(4,p 0x10c30b662925cb41ca90628f34618830c2),(12,p 0x10c2eb662925ca41c990628f34518828c2),(8,p 0x10b6cb25a9254941c88e628b24418820c2),(4,p 0xdb2cae529244841c78c62891c318818c2),(2,p 0x36cae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step14883 : Forces 17 181 12 [1,3,11,0,7,0,5,0,10,0,0,0,0,9,6,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step14884 : Forces 17 181 12 [1,3,0,11,7,0,5,0,10,0,0,0,0,9,6,2] [] Required := by
  refine priced 10000 [(35,p 0x86175b31492e5a0e4c931449883c718838c2),(36,p 0x86175b31492e5a0e4c8314398834518828c2),(780,p 0x86175b31492e520e4c8314398834518828c2),(36,p 0x85d65931492e520e4c8314398834518828c2),(35,p 0x85b65931492e520e4c831439882c518828c2),(35,p 0x85b6592d492e520e4c831439882c518828c2),(36,p 0x7596592d492a520e44731431882c518828c2)] ?_
  decide +kernel

theorem step14885 : Forces 17 181 12 [1,3,0,0,7,11,5,0,10,0,0,0,0,9,6,2] [] Required := by
  refine priced 10004 [(69,p 0x8618613949325a0e2d061482933c718838c2),(128,p 0x8618613949325a0e2d061482913c718838c2),(69,p 0x86185b3149325a0e29061482913c718838c2),(49,p 0x86185b3149325a0e290612828f34618830c2),(69,p 0x86185b31492e5a0e290612828f34618830c2),(118,p 0x86185b31492e5a0e290610828f34618830c2),(69,p 0x8616d931492e5a0e290610828f34618830c2),(98,p 0x8616d92d492a520e250610828f2c418820c2),(108,p 0x216d95ca524990838b1c318818c2),(448,p 0x1b657294a1084091c318818c2)] ?_
  decide +kernel

theorem step14886 : Forces 17 181 12 [1,3,0,0,7,0,5,11,10,0,0,0,0,9,6,2] [] Required := by
  refine priced 10004 [(145,p 0x86185b314918a40b51ca92628f34618830c2),(290,p 0x86175b314916a40b51ca92628f34518828c2),(145,p 0x86175b314916a40a51c990628f34518828c2),(290,p 0x8616d9314916a40a51c990628f2c518828c2),(72,p 0x85b65729490c63091c318818c2),(362,p 0x1b657294a0c63091c318818c2)] ?_
  decide +kernel

theorem step32173 : Forces 17 181 13 [1,3,0,0,7,0,5,0,10,11,0,0,0,9,6,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41ca92628f34618830c2),(4,p 0x86184d5a862d25cb41ca90628f34618830c2),(12,p 0x86174d5a862d25ca41c990628f34518828c2),(8,p 0x85b64c5a85ad254941c88e628b24418820c2),(4,p 0x36cb25ad444841c78c62891c318818c2),(2,p 0xdb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step32174 : Forces 17 181 13 [1,3,12,0,7,0,5,0,10,11,0,0,0,9,6,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step32175 : Forces 17 181 13 [1,3,0,12,7,0,5,0,10,11,0,0,0,9,6,2] [] Required := by
  refine priced 10000 [(833,p 0x430ba6ad431692e520e4c8314398834518828c2),(167,p 0x42db262d42d692a520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step32176 : Forces 17 181 13 [1,3,0,0,7,12,5,0,10,11,0,0,0,9,6,2] [] Required := by
  refine collision 5 7 13 16 17 ?_
  decide +kernel

theorem step32177 : Forces 17 181 13 [1,3,0,0,7,0,5,12,10,11,0,0,0,9,6,2] [] Required := by
  refine collision 6 8 13 16 17 ?_
  decide +kernel

theorem step57342 : Forces 17 181 14 [1,3,0,0,7,0,5,0,10,11,12,0,0,9,6,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step57343 : Forces 17 181 14 [1,3,13,0,7,0,5,0,10,11,12,0,0,9,6,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step57344 : Forces 17 181 14 [1,3,0,13,7,0,5,0,10,11,12,0,0,9,6,2] [] Required := by
  refine priced 100 [(1,p 0x2185062c6b143189325a0e549314398834618830c2),(7,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(2,p 0x10b66316318a2a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step57345 : Forces 17 181 14 [1,3,0,0,7,13,5,0,10,11,12,0,0,9,6,2] [] Required := by
  refine priced 9996 [(267,p 0x2185062c83143989325a0e2d061682933c718838c2),(266,p 0x2185062c731435892e5a0e2d061482913c718838c2),(667,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step57346 : Forces 17 181 14 [1,3,0,0,7,0,5,13,10,11,12,0,0,9,6,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step57347 : Forces 17 181 14 [1,3,0,0,7,0,5,0,10,11,12,13,0,9,6,2] [] Required := by
  refine priced 10003 [(256,p 0x2141ac20d5906a8735264c41ca9462913c718838c2),(129,p 0x2141ac20d58e6a86b5264c41ca9462913c718838c2),(384,p 0x8506b06b565ca41c890628d2c518828c2)] ?_
  decide +kernel

theorem step57348 : Forces 17 181 14 [1,3,0,0,7,0,5,0,10,11,12,0,13,9,6,2] [] Required := by
  refine priced 9998 [(312,p 0x10a0c58e6286b125cb41ca92628f3c618830c2),(313,p 0x109cc58d62863125cb41c990628f2c518828c2),(312,p 0x36631654941c78e628b2c418820c2),(313,p 0x3663164c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step32178 : Forces 17 181 13 [1,3,0,0,7,0,5,0,10,11,12,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step57342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57343⟩, step57344⟩, True.intro⟩, step57345⟩, True.intro⟩, step57346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step57347⟩, step57348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32179 : Forces 17 181 13 [1,3,0,0,7,0,5,0,10,11,0,12,0,9,6,2] [] Required := by
  refine priced 10002 [(190,p 0x4283588505a872d264c41ca9462913c718838c2),(96,p 0x42835884e5a86ad264c41ca9462913c718838c2),(571,p 0x4283586cc5a862d254a41c990628d2c518828c2),(572,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step32180 : Forces 17 181 13 [1,3,0,0,7,0,5,0,10,11,0,0,12,9,6,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step14887 : Forces 17 181 12 [1,3,0,0,7,0,5,0,10,11,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step32173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32174⟩, step32175⟩, True.intro⟩, step32176⟩, True.intro⟩, step32177⟩, True.intro⟩, True.intro⟩, step32178⟩, step32179⟩, step32180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32181 : Forces 17 181 13 [1,3,0,0,7,0,5,0,10,0,11,0,0,9,6,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step32182 : Forces 17 181 13 [1,3,12,0,7,0,5,0,10,0,11,0,0,9,6,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step32183 : Forces 17 181 13 [1,3,0,12,7,0,5,0,10,0,11,0,0,9,6,2] [] Required := by
  refine priced 9999 [(62,p 0x430a0c5a1354932620e5ca31449883c718838c2),(33,p 0x430a0c59d314932620e54931441883c618830c2),(106,p 0x4309cc59b31492e5a0e4c8314398834518828c2),(532,p 0x4309cc59b31492e520e4c8314398834518828c2),(44,p 0x42e9ac59931492e520e4c831439882c518828c2),(16,p 0x42e9ac59931492e520e44731439882c518828c2),(45,p 0x42e9ac5992d492e520e44731439882c518828c2),(86,p 0x42d98c5992d492a4a0e44731439882c518828c2),(60,p 0x42d98c5992d492a4a0e44731431882c518828c2)] ?_
  decide +kernel

theorem step32184 : Forces 17 181 13 [1,3,0,0,7,12,5,0,10,0,11,0,0,9,6,2] [] Required := by
  refine collision 5 7 13 16 17 ?_
  decide +kernel

theorem step32185 : Forces 17 181 13 [1,3,0,0,7,0,5,12,10,0,11,0,0,9,6,2] [] Required := by
  refine collision 6 8 13 16 17 ?_
  decide +kernel

theorem step57349 : Forces 17 181 14 [1,3,0,0,7,0,5,0,10,12,11,0,0,9,6,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step57350 : Forces 17 181 14 [1,3,13,0,7,0,5,0,10,12,11,0,0,9,6,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step57351 : Forces 17 181 14 [1,3,0,13,7,0,5,0,10,12,11,0,0,9,6,2] [] Required := by
  refine priced 100 [(1,p 0x2185062c6b143189325a0e549314398834618830c2),(7,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(2,p 0x10b66316318a2a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step57352 : Forces 17 181 14 [1,3,0,0,7,13,5,0,10,12,11,0,0,9,6,2] [] Required := by
  refine priced 9996 [(267,p 0x2185062c83143989325a0e2d061682933c718838c2),(266,p 0x2185062c731435892e5a0e2d061482913c718838c2),(667,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step57353 : Forces 17 181 14 [1,3,0,0,7,0,5,13,10,12,11,0,0,9,6,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step57354 : Forces 17 181 14 [1,3,0,0,7,0,5,0,10,12,11,13,0,9,6,2] [] Required := by
  refine priced 10003 [(256,p 0x2141ac20d5906a8735264c41ca9462913c718838c2),(129,p 0x2141ac20d58e6a86b5264c41ca9462913c718838c2),(384,p 0x8506b06b565ca41c890628d2c518828c2)] ?_
  decide +kernel

theorem step57355 : Forces 17 181 14 [1,3,0,0,7,0,5,0,10,12,11,0,13,9,6,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step32186 : Forces 17 181 13 [1,3,0,0,7,0,5,0,10,12,11,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step57349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57350⟩, step57351⟩, True.intro⟩, step57352⟩, True.intro⟩, step57353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step57354⟩, step57355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32187 : Forces 17 181 13 [1,3,0,0,7,0,5,0,10,0,11,12,0,9,6,2] [] Required := by
  refine priced 10000 [(180,p 0x42835841ab42729264c41ca9462913c718838c2),(90,p 0x42835841ab3a6a9264c41ca9462913c718838c2),(541,p 0x42835839ab3262925ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step32188 : Forces 17 181 13 [1,3,0,0,7,0,5,0,10,0,11,0,12,9,6,2] [] Required := by
  refine priced 10000 [(714,p 0x21398b3662925ca41c990628f34518828c2),(715,p 0x1b318b2e5a924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step14888 : Forces 17 181 12 [1,3,0,0,7,0,5,0,10,0,11,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step32181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32182⟩, step32183⟩, True.intro⟩, step32184⟩, True.intro⟩, step32185⟩, True.intro⟩, step32186⟩, True.intro⟩, step32187⟩, step32188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14889 : Forces 17 181 12 [1,3,0,0,7,0,5,0,10,0,0,11,0,9,6,2] [] Required := by
  refine priced 10000 [(177,p 0x8506b10c2729264c41cb9462913c718838c2),(177,p 0x8506b0eb662925ca41c992628f2c518828c2),(88,p 0x8506b0eb262925ca41c990628f2c518828c2),(354,p 0x8506b0db2629254a41c990628f2c518828c2),(89,p 0x8506b0db2629254a41c990628d2c518828c2),(177,p 0x2e52941c318818c2),(442,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step14890 : Forces 17 181 12 [1,3,0,0,7,0,5,0,10,0,0,0,11,9,6,2] [] Required := by
  refine priced 10003 [(82,p 0x430ba6a925cb41ca92628f3c718838c2),(682,p 0x42eb662925ca41c990628f34518828c2),(41,p 0x36cae5a9254941c88e628b2c418820c2),(27,p 0x36cae5a9254941c78e628b2c418820c2),(41,p 0x36cae5a9254941c78e628b24318818c2),(218,p 0x36cae5a9254941c78e628b1c318818c2),(69,p 0x36cae5a924c941c78e628b1c318818c2),(41,p 0x36bae52924c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step5484 : Forces 17 181 11 [1,3,0,0,7,0,5,0,10,0,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step14882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14883⟩, step14884⟩, True.intro⟩, step14885⟩, True.intro⟩, step14886⟩, True.intro⟩, step14887⟩, step14888⟩, step14889⟩, step14890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14891 : Forces 17 181 12 [1,3,0,0,7,0,5,0,0,10,0,0,0,9,6,2] [11] Required := by
  refine priced 282 [(4,p 0x10c309ab51964b41ca92628f34618830c2),(4,p 0x10c309ab5195cb41ca90628f34618830c2),(12,p 0x10c2e9ab5195ca41c990628f34518828c2),(8,p 0x10b6c98b51754941c88e628b24418820c2),(4,p 0xdb2c96b51544841c78c62891c318818c2),(2,p 0x36c96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step14892 : Forces 17 181 12 [1,3,11,0,7,0,5,0,0,10,0,0,0,9,6,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step14893 : Forces 17 181 12 [1,3,0,11,7,0,5,0,0,10,0,0,0,9,6,2] [] Required := by
  refine priced 10000 [(833,p 0x86174d5a8cae520e4c8314398834518828c2),(167,p 0x85b64c5a8baa520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step14894 : Forces 17 181 12 [1,3,0,0,7,11,5,0,0,10,0,0,0,9,6,2] [] Required := by
  refine priced 10004 [(189,p 0x8618505a8eb25a0e2d061482913c718838c2),(377,p 0x86174d5a8cae520e250610828f34518828c2),(189,p 0x8616cc5a8baa520e250610828f24418820c2),(566,p 0x1b6572d6a2a890838b1c318818c2),(188,p 0x1b64b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step14895 : Forces 17 181 12 [1,3,0,0,7,0,5,11,0,10,0,0,0,9,6,2] [] Required := by
  refine priced 10001 [(151,p 0x8618505a8d98940c49cb9462913c718838c2),(151,p 0x86174d5a8c96940b49c990628f34518828c2),(151,p 0x86174d5a8c96940a49c990628f2c518828c2),(415,p 0x8616cc5a8b96940a49c990628f2c518828c2),(113,p 0x36cb25ad425290c63091c318818c2),(264,p 0xdb2b96b5094a4318c1c318818c2)] ?_
  decide +kernel

theorem step32189 : Forces 17 181 13 [1,3,0,0,7,0,5,0,11,10,0,0,0,9,6,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41ca92628f34618830c2),(4,p 0x86184d5a862d25cb41ca90628f34618830c2),(12,p 0x86174d5a862d25ca41c990628f34518828c2),(8,p 0x85b64c5a85ad254941c88e628b24418820c2),(4,p 0x36cb25ad444841c78c62891c318818c2),(2,p 0xdb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step32190 : Forces 17 181 13 [1,3,12,0,7,0,5,0,11,10,0,0,0,9,6,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step32191 : Forces 17 181 13 [1,3,0,12,7,0,5,0,11,10,0,0,0,9,6,2] [] Required := by
  refine priced 10000 [(833,p 0x430ba6ad431692e520e4c8314398834518828c2),(167,p 0x42db262d42d692a520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step32192 : Forces 17 181 13 [1,3,0,0,7,12,5,0,11,10,0,0,0,9,6,2] [] Required := by
  refine collision 5 7 13 16 17 ?_
  decide +kernel

theorem step32193 : Forces 17 181 13 [1,3,0,0,7,0,5,12,11,10,0,0,0,9,6,2] [] Required := by
  refine collision 6 8 13 16 17 ?_
  decide +kernel

theorem step57356 : Forces 17 181 14 [1,3,0,0,7,0,5,0,11,10,12,0,0,9,6,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step57357 : Forces 17 181 14 [1,3,13,0,7,0,5,0,11,10,12,0,0,9,6,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step57358 : Forces 17 181 14 [1,3,0,13,7,0,5,0,11,10,12,0,0,9,6,2] [] Required := by
  refine priced 100 [(1,p 0x2185062c6b143189325a0e549314398834618830c2),(7,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(2,p 0x10b66316318a2a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step57359 : Forces 17 181 14 [1,3,0,0,7,13,5,0,11,10,12,0,0,9,6,2] [] Required := by
  refine priced 9996 [(267,p 0x2185062c83143989325a0e2d061682933c718838c2),(266,p 0x2185062c731435892e5a0e2d061482913c718838c2),(667,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step57360 : Forces 17 181 14 [1,3,0,0,7,0,5,13,11,10,12,0,0,9,6,2] [] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step57361 : Forces 17 181 14 [1,3,0,0,7,0,5,0,11,10,12,13,0,9,6,2] [] Required := by
  refine priced 10003 [(256,p 0x2141ac20d5906a8735264c41ca9462913c718838c2),(129,p 0x2141ac20d58e6a86b5264c41ca9462913c718838c2),(384,p 0x8506b06b565ca41c890628d2c518828c2)] ?_
  decide +kernel

theorem step57362 : Forces 17 181 14 [1,3,0,0,7,0,5,0,11,10,12,0,13,9,6,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step32194 : Forces 17 181 13 [1,3,0,0,7,0,5,0,11,10,12,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step57356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57357⟩, step57358⟩, True.intro⟩, step57359⟩, True.intro⟩, step57360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step57361⟩, step57362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32195 : Forces 17 181 13 [1,3,0,0,7,0,5,0,11,10,0,12,0,9,6,2] [] Required := by
  refine priced 10002 [(190,p 0x4283588505a872d264c41ca9462913c718838c2),(96,p 0x42835884e5a86ad264c41ca9462913c718838c2),(571,p 0x4283586cc5a862d254a41c990628d2c518828c2),(572,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step32196 : Forces 17 181 13 [1,3,0,0,7,0,5,0,11,10,0,0,12,9,6,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step14896 : Forces 17 181 12 [1,3,0,0,7,0,5,0,11,10,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step32189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32190⟩, step32191⟩, True.intro⟩, step32192⟩, True.intro⟩, step32193⟩, True.intro⟩, True.intro⟩, step32194⟩, step32195⟩, step32196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32197 : Forces 17 181 13 [1,3,0,0,7,0,5,0,0,10,11,0,0,9,6,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step32198 : Forces 17 181 13 [1,3,12,0,7,0,5,0,0,10,11,0,0,9,6,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step32199 : Forces 17 181 13 [1,3,0,12,7,0,5,0,0,10,11,0,0,9,6,2] [] Required := by
  refine priced 9998 [(833,p 0x4309cc58d628cae520e4c8314398834518828c2),(139,p 0x42d98c58c628bae520e4c831439882c518828c2),(139,p 0xdb2631655121071e318a1c318818c2)] ?_
  decide +kernel

theorem step32200 : Forces 17 181 13 [1,3,0,0,7,12,5,0,0,10,11,0,0,9,6,2] [] Required := by
  refine collision 5 7 13 16 17 ?_
  decide +kernel

theorem step32201 : Forces 17 181 13 [1,3,0,0,7,0,5,12,0,10,11,0,0,9,6,2] [] Required := by
  refine collision 6 8 13 16 17 ?_
  decide +kernel

theorem step57363 : Forces 17 181 14 [1,3,0,0,7,0,5,0,12,10,11,0,0,9,6,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step57364 : Forces 17 181 14 [1,3,13,0,7,0,5,0,12,10,11,0,0,9,6,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step57365 : Forces 17 181 14 [1,3,0,13,7,0,5,0,12,10,11,0,0,9,6,2] [] Required := by
  refine priced 100 [(1,p 0x2185062c6b143189325a0e549314398834618830c2),(7,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(2,p 0x10b66316318a2a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step57366 : Forces 17 181 14 [1,3,0,0,7,13,5,0,12,10,11,0,0,9,6,2] [] Required := by
  refine priced 9996 [(267,p 0x2185062c83143989325a0e2d061682933c718838c2),(266,p 0x2185062c731435892e5a0e2d061482913c718838c2),(667,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step57367 : Forces 17 181 14 [1,3,0,0,7,0,5,13,12,10,11,0,0,9,6,2] [] Required := by
  refine priced 10003 [(135,p 0x2185062c8314358918c40c61cb9262913c718838c2),(62,p 0x2185062c7b14358918c40c61ca92628f3c718838c2),(37,p 0x861418b1ac50c624992628f3c518828c2),(160,p 0x8613d8b1ac50c624990628f34518828c2),(258,p 0x861358b18c50c624990628f2c518828c2),(61,p 0x42d9ac58c62888e628b2c418820c2),(62,p 0x42d98c58c62888e628b2c418820c2),(172,p 0x42d98c58c62888e628b24418820c2),(62,p 0x216cc62c78e628b24418820c2),(24,p 0x6d9318b0e63091c318818c2),(123,p 0x6cc630398c1c318818c2),(13,p 0x18c6)] ?_
  decide +kernel

theorem step57368 : Forces 17 181 14 [1,3,0,0,7,0,5,0,12,10,11,13,0,9,6,2] [] Required := by
  refine priced 10003 [(256,p 0x2141ac20d5906a8735264c41ca9462913c718838c2),(129,p 0x2141ac20d58e6a86b5264c41ca9462913c718838c2),(384,p 0x8506b06b565ca41c890628d2c518828c2)] ?_
  decide +kernel

theorem step57369 : Forces 17 181 14 [1,3,0,0,7,0,5,0,12,10,11,0,13,9,6,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step32202 : Forces 17 181 13 [1,3,0,0,7,0,5,0,12,10,11,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step57363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57364⟩, step57365⟩, True.intro⟩, step57366⟩, True.intro⟩, step57367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step57368⟩, step57369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32203 : Forces 17 181 13 [1,3,0,0,7,0,5,0,0,10,11,12,0,9,6,2] [] Required := by
  refine priced 10001 [(284,p 0x42835841ab20d51b64c41ca9462913c718838c2),(142,p 0x42835839ab1ad51964b41c990628f34518828c2),(141,p 0x42835839ab1ad5195ca41c990628f34518828c2),(142,p 0x42835839ab1ad5195ca41c990628f2c518828c2),(71,p 0x2139ac1ad5995ca41c890628d2c518828c2)] ?_
  decide +kernel

theorem step32204 : Forces 17 181 13 [1,3,0,0,7,0,5,0,0,10,11,0,12,9,6,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step14897 : Forces 17 181 12 [1,3,0,0,7,0,5,0,0,10,11,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step32197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32198⟩, step32199⟩, True.intro⟩, step32200⟩, True.intro⟩, step32201⟩, step32202⟩, True.intro⟩, True.intro⟩, step32203⟩, step32204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14898 : Forces 17 181 12 [1,3,0,0,7,0,5,0,0,10,0,11,0,9,6,2] [] Required := by
  refine priced 10000 [(216,p 0x8506b10a0b51b64c41ca9462913c718838c2),(87,p 0x8506b0e9ab5195cb41c992628f2c518828c2),(87,p 0x8506b0d98b5195ca41c990628f2c518828c2),(476,p 0x8506b0d98b51954a41c890628d2c518828c2),(303,p 0xd6b4c96b51544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14899 : Forces 17 181 12 [1,3,0,0,7,0,5,0,0,10,0,0,11,9,6,2] [] Required := by
  refine priced 9999 [(816,p 0x42e9ab5195ca41c990628f34518828c2),(204,p 0x36c96b5174c941c78e628b1c318818c2),(204,p 0x32b96b5154c841c78e628b1c318818c2),(205,p 0xcae5ad44d121070c63091c318818c2)] ?_
  decide +kernel

theorem step5485 : Forces 17 181 11 [1,3,0,0,7,0,5,0,0,10,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step14891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14892⟩, step14893⟩, True.intro⟩, step14894⟩, True.intro⟩, step14895⟩, step14896⟩, True.intro⟩, step14897⟩, step14898⟩, step14899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14900 : Forces 17 181 12 [1,3,0,0,7,0,5,0,0,0,10,0,0,9,6,2] [11] Required := by
  refine priced 282 [(4,p 0x10c283166d964b41ca92628f34618830c2),(4,p 0x10c283166d95cb41ca90628f34618830c2),(12,p 0x10c273166d95ca41c990628f34518828c2),(8,p 0x10b6631665754941c88e628b24418820c2),(4,p 0xdb263165d544841c78c62891c318818c2),(2,p 0x36631855321080c63091c318818c2)] ?_
  decide +kernel

theorem step14901 : Forces 17 181 12 [1,3,11,0,7,0,5,0,0,0,10,0,0,9,6,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step14902 : Forces 17 181 12 [1,3,0,11,7,0,5,0,0,0,10,0,0,9,6,2] [] Required := by
  refine priced 10002 [(90,p 0x861418b36cb2620e54931441883c618830c2),(30,p 0x861398b36cae5a0e4c8314398834518828c2),(677,p 0x861398b36cae520e4c8314398834518828c2),(30,p 0x85b318b32cae520e44831439882c518828c2),(105,p 0x85b318b32baa4a0e44831439882c518828c2),(30,p 0x85b318b32baa4a0e44731431882c518828c2),(46,p 0x42d98c5995d5250722398a24418820c2)] ?_
  decide +kernel

theorem step14903 : Forces 17 181 12 [1,3,0,0,7,11,5,0,0,0,10,0,0,9,6,2] [] Required := by
  refine priced 10004 [(57,p 0x861418b3acb25a0e2d061482913c718838c2),(38,p 0x861418b3acae5a0e2d061482913c718838c2),(57,p 0x861418b36cae5a0e290612828f34618830c2),(549,p 0x861418b36cae5a0e290610828f34618830c2),(76,p 0x42c98c5975d3250710830b1c318818c2),(132,p 0x1d64c62cbaa89083891c318818c2),(95,p 0x1b64c62cbaa89083891c318818c2),(132,p 0x6cc630ba689083891c318818c2)] ?_
  decide +kernel

theorem step14904 : Forces 17 181 12 [1,3,0,0,7,0,5,11,0,0,10,0,0,9,6,2] [] Required := by
  refine priced 10002 [(145,p 0x861418b42d98940c49cb9462913c718838c2),(42,p 0x861418b42c98940c49ca9262913c718838c2),(51,p 0x861418b36c96940b49c992628f2c518828c2),(208,p 0x861398b36c96940b49c990628f2c518828c2),(373,p 0x861358b32b96940a49c990628f2c518828c2),(52,p 0xeb263165c94a478c62891c318818c2),(451,p 0xd98c61525290c63091c318818c2)] ?_
  decide +kernel

theorem step32205 : Forces 17 181 13 [1,3,0,0,7,0,5,0,11,0,10,0,0,9,6,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step32206 : Forces 17 181 13 [1,3,12,0,7,0,5,0,11,0,10,0,0,9,6,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step32207 : Forces 17 181 13 [1,3,0,12,7,0,5,0,11,0,10,0,0,9,6,2] [] Required := by
  refine priced 9999 [(62,p 0x430a0c5a1354932620e5ca31449883c718838c2),(33,p 0x430a0c59d314932620e54931441883c618830c2),(106,p 0x4309cc59b31492e5a0e4c8314398834518828c2),(532,p 0x4309cc59b31492e520e4c8314398834518828c2),(44,p 0x42e9ac59931492e520e4c831439882c518828c2),(16,p 0x42e9ac59931492e520e44731439882c518828c2),(45,p 0x42e9ac5992d492e520e44731439882c518828c2),(86,p 0x42d98c5992d492a4a0e44731439882c518828c2),(60,p 0x42d98c5992d492a4a0e44731431882c518828c2)] ?_
  decide +kernel

theorem step32208 : Forces 17 181 13 [1,3,0,0,7,12,5,0,11,0,10,0,0,9,6,2] [] Required := by
  refine collision 5 7 13 16 17 ?_
  decide +kernel

theorem step32209 : Forces 17 181 13 [1,3,0,0,7,0,5,12,11,0,10,0,0,9,6,2] [] Required := by
  refine collision 6 8 13 16 17 ?_
  decide +kernel

theorem step57370 : Forces 17 181 14 [1,3,0,0,7,0,5,0,11,12,10,0,0,9,6,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step57371 : Forces 17 181 14 [1,3,13,0,7,0,5,0,11,12,10,0,0,9,6,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step57372 : Forces 17 181 14 [1,3,0,13,7,0,5,0,11,12,10,0,0,9,6,2] [] Required := by
  refine priced 100 [(1,p 0x2185062c6b143189325a0e549314398834618830c2),(7,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(2,p 0x10b66316318a2a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step57373 : Forces 17 181 14 [1,3,0,0,7,13,5,0,11,12,10,0,0,9,6,2] [] Required := by
  refine priced 9996 [(267,p 0x2185062c83143989325a0e2d061682933c718838c2),(266,p 0x2185062c731435892e5a0e2d061482913c718838c2),(667,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step57374 : Forces 17 181 14 [1,3,0,0,7,0,5,13,11,12,10,0,0,9,6,2] [] Required := by
  refine priced 10003 [(135,p 0x2185062c8314358918c40c61cb9262913c718838c2),(62,p 0x2185062c7b14358918c40c61ca92628f3c718838c2),(37,p 0x861418b1ac50c624992628f3c518828c2),(160,p 0x8613d8b1ac50c624990628f34518828c2),(258,p 0x861358b18c50c624990628f2c518828c2),(61,p 0x42d9ac58c62888e628b2c418820c2),(62,p 0x42d98c58c62888e628b2c418820c2),(172,p 0x42d98c58c62888e628b24418820c2),(62,p 0x216cc62c78e628b24418820c2),(24,p 0x6d9318b0e63091c318818c2),(123,p 0x6cc630398c1c318818c2),(13,p 0x18c6)] ?_
  decide +kernel

theorem step57375 : Forces 17 181 14 [1,3,0,0,7,0,5,0,11,12,10,13,0,9,6,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step57376 : Forces 17 181 14 [1,3,0,0,7,0,5,0,11,12,10,0,13,9,6,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step32210 : Forces 17 181 13 [1,3,0,0,7,0,5,0,11,12,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step57370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57371⟩, step57372⟩, True.intro⟩, step57373⟩, True.intro⟩, step57374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step57375⟩, step57376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32211 : Forces 17 181 13 [1,3,0,0,7,0,5,0,11,0,10,12,0,9,6,2] [] Required := by
  refine priced 10000 [(180,p 0x42835841ab42729264c41ca9462913c718838c2),(90,p 0x42835841ab3a6a9264c41ca9462913c718838c2),(541,p 0x42835839ab3262925ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step32212 : Forces 17 181 13 [1,3,0,0,7,0,5,0,11,0,10,0,12,9,6,2] [] Required := by
  refine priced 10000 [(714,p 0x21398b3662925ca41c990628f34518828c2),(715,p 0x1b318b2e5a924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step14905 : Forces 17 181 12 [1,3,0,0,7,0,5,0,11,0,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step32205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32206⟩, step32207⟩, True.intro⟩, step32208⟩, True.intro⟩, step32209⟩, True.intro⟩, step32210⟩, True.intro⟩, step32211⟩, step32212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32213 : Forces 17 181 13 [1,3,0,0,7,0,5,0,0,11,10,0,0,9,6,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step32214 : Forces 17 181 13 [1,3,12,0,7,0,5,0,0,11,10,0,0,9,6,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step32215 : Forces 17 181 13 [1,3,0,12,7,0,5,0,0,11,10,0,0,9,6,2] [] Required := by
  refine priced 9998 [(833,p 0x4309cc58d628cae520e4c8314398834518828c2),(139,p 0x42d98c58c628bae520e4c831439882c518828c2),(139,p 0xdb2631655121071e318a1c318818c2)] ?_
  decide +kernel

theorem step32216 : Forces 17 181 13 [1,3,0,0,7,12,5,0,0,11,10,0,0,9,6,2] [] Required := by
  refine collision 5 7 13 16 17 ?_
  decide +kernel

theorem step32217 : Forces 17 181 13 [1,3,0,0,7,0,5,12,0,11,10,0,0,9,6,2] [] Required := by
  refine collision 6 8 13 16 17 ?_
  decide +kernel

theorem step57377 : Forces 17 181 14 [1,3,0,0,7,0,5,0,12,11,10,0,0,9,6,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step57378 : Forces 17 181 14 [1,3,13,0,7,0,5,0,12,11,10,0,0,9,6,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step57379 : Forces 17 181 14 [1,3,0,13,7,0,5,0,12,11,10,0,0,9,6,2] [] Required := by
  refine priced 100 [(1,p 0x2185062c6b143189325a0e549314398834618830c2),(7,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(2,p 0x10b66316318a2a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step57380 : Forces 17 181 14 [1,3,0,0,7,13,5,0,12,11,10,0,0,9,6,2] [] Required := by
  refine priced 9996 [(267,p 0x2185062c83143989325a0e2d061682933c718838c2),(266,p 0x2185062c731435892e5a0e2d061482913c718838c2),(667,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step57381 : Forces 17 181 14 [1,3,0,0,7,0,5,13,12,11,10,0,0,9,6,2] [] Required := by
  refine priced 10003 [(135,p 0x2185062c8314358918c40c61cb9262913c718838c2),(62,p 0x2185062c7b14358918c40c61ca92628f3c718838c2),(37,p 0x861418b1ac50c624992628f3c518828c2),(160,p 0x8613d8b1ac50c624990628f34518828c2),(258,p 0x861358b18c50c624990628f2c518828c2),(61,p 0x42d9ac58c62888e628b2c418820c2),(62,p 0x42d98c58c62888e628b2c418820c2),(172,p 0x42d98c58c62888e628b24418820c2),(62,p 0x216cc62c78e628b24418820c2),(24,p 0x6d9318b0e63091c318818c2),(123,p 0x6cc630398c1c318818c2),(13,p 0x18c6)] ?_
  decide +kernel

theorem step57382 : Forces 17 181 14 [1,3,0,0,7,0,5,0,12,11,10,13,0,9,6,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step57383 : Forces 17 181 14 [1,3,0,0,7,0,5,0,12,11,10,0,13,9,6,2] [] Required := by
  refine priced 9998 [(312,p 0x10a0c58e6286b125cb41ca92628f3c618830c2),(313,p 0x109cc58d62863125cb41c990628f2c518828c2),(312,p 0x36631654941c78e628b2c418820c2),(313,p 0x3663164c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step32218 : Forces 17 181 13 [1,3,0,0,7,0,5,0,12,11,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step57377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57378⟩, step57379⟩, True.intro⟩, step57380⟩, True.intro⟩, step57381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step57382⟩, step57383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32219 : Forces 17 181 13 [1,3,0,0,7,0,5,0,0,11,10,12,0,9,6,2] [] Required := by
  refine priced 10001 [(284,p 0x42835841ab20d51b64c41ca9462913c718838c2),(142,p 0x42835839ab1ad51964b41c990628f34518828c2),(141,p 0x42835839ab1ad5195ca41c990628f34518828c2),(142,p 0x42835839ab1ad5195ca41c990628f2c518828c2),(71,p 0x2139ac1ad5995ca41c890628d2c518828c2)] ?_
  decide +kernel

theorem step32220 : Forces 17 181 13 [1,3,0,0,7,0,5,0,0,11,10,0,12,9,6,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step14906 : Forces 17 181 12 [1,3,0,0,7,0,5,0,0,11,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step32213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32214⟩, step32215⟩, True.intro⟩, step32216⟩, True.intro⟩, step32217⟩, step32218⟩, True.intro⟩, True.intro⟩, step32219⟩, step32220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14907 : Forces 17 181 12 [1,3,0,0,7,0,5,0,0,0,10,11,0,9,6,2] [] Required := by
  refine priced 10000 [(270,p 0x8506b0835685b64c41ca9462913c718838c2),(60,p 0x8506b0735665964b41c990628f2c518828c2),(481,p 0x8506b0735665954a41c990628f2c518828c2),(360,p 0xaa642101c318818c2)] ?_
  decide +kernel

theorem step14908 : Forces 17 181 12 [1,3,0,0,7,0,5,0,0,0,10,0,11,9,6,2] [] Required := by
  refine priced 9997 [(13,p 0x42831675b5cb41ca9262913c718838c2),(106,p 0x4273166d95cb41c990628f34518828c2),(477,p 0x4273166d95ca41c990628f34518828c2),(106,p 0x4273166d95ca41c990628f2c518828c2),(119,p 0x3e6b166575ca41c890628f2c518828c2),(80,p 0x3663165d74c941c88e628b24318818c2),(119,p 0x3663165d74c941c78e628b24318818c2),(79,p 0x3663165d54c941c78e628b24318818c2),(278,p 0x3263165d544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step5486 : Forces 17 181 11 [1,3,0,0,7,0,5,0,0,0,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step14900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14901⟩, step14902⟩, True.intro⟩, step14903⟩, True.intro⟩, step14904⟩, step14905⟩, step14906⟩, True.intro⟩, step14907⟩, step14908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5487 : Forces 17 181 11 [1,3,0,0,7,0,5,0,0,0,0,10,0,9,6,2] [] Required := by
  refine priced 10002 [(215,p 0x10a0d62185b64c41ca9462913c718838c2),(43,p 0x10a0d61f6d95ca41c992628f34518828c2),(128,p 0x10a0d61d6d95ca41c992628f34518828c2),(172,p 0x10a0d61d6d95ca41c990628f34518828c2),(86,p 0x10a0d61d6595ca41c990628f2c518828c2),(129,p 0x10a0d61d65954a41c990628f2c518828c2),(42,p 0x10a0d61b65954a41c990628f2c518828c2),(344,p 0x2eaa642101c318818c2)] ?_
  decide +kernel

theorem step5488 : Forces 17 181 11 [1,3,0,0,7,0,5,0,0,0,0,0,10,9,6,2] [] Required := by
  refine priced 10001 [(455,p 0x85d6d95ca41c990628f34518828c2),(454,p 0x85d6575ca41c990628f2c518828c2),(455,p 0x6595d544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step2473 : Forces 17 181 10 [1,3,0,0,7,0,5,0,0,0,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step5479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5480⟩, step5481⟩, True.intro⟩, step5482⟩, True.intro⟩, step5483⟩, step5484⟩, step5485⟩, step5486⟩, step5487⟩, step5488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step954 : Forces 17 181 8 [1,3,0,0,0,7,5,0,0,0,0,0,0,0,6,2] [] Required := by
  refine priced 10006 [(426,p 0x86186175b64b41c5a0c4d13c718838c2),(283,p 0x86185b65754941c4a0c3cd24418820c2),(142,p 0x8616d965754941c420c3cb24418820c2),(355,p 0x10b6caeaa642102c91c318818c2)] ?_
  decide +kernel

theorem step955 : Forces 17 181 8 [1,3,0,0,0,0,5,7,0,0,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(107,p 0x8618617db312818939755144818840c2),(147,p 0x86185d6d92d2816939544f2c518828c2),(442,p 0x86185d6d72d2816939344f2c518828c2),(107,p 0x86185b6572d2814939344d2c518828c2),(54,p 0x8616d965529281293913cb24418820c2),(80,p 0x85d6d9655252812939134b24418820c2),(308,p 0x10b6cb2a92948f2c91c318818c2),(27,p 0x10b6caea92948d2c91c318818c2)] ?_
  decide +kernel

theorem step2474 : Forces 17 181 10 [1,3,0,0,0,0,5,0,7,0,0,0,0,0,6,2] [9] Required := by
  refine priced 282 [(4,p 0x8618616cc524c9683954cf34618830c2),(4,p 0x8618616cc524b96839544f34618830c2),(12,p 0x86185d6cc524b94839344f34518828c2),(8,p 0x8616d964b524a9283913cb24418820c2),(4,p 0x85b6595ca524890838f3491c318818c2),(2,p 0x85b657294a10840d2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
