import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18751 : Forces 17 181 12 [1,3,0,0,6,0,0,0,0,9,0,10,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32caea92628f34618830c2),(4,p 0x10a0d621356a32baea90628f34618830c2),(12,p 0x10a0d61d356a32baa990628f34518828c2),(8,p 0x109ad619316a2eaa688e628b24418820c2),(4,p 0x1ad6992d6a2a8a278c62891c318818c2),(2,p 0x1ad68b5ac9a278c63091c318818c2)] ?_
  decide +kernel

theorem step18752 : Forces 17 181 12 [1,3,11,0,6,0,0,0,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step18753 : Forces 17 181 12 [1,3,0,11,6,0,0,0,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(7,p 0x8506b109ab51965754a31449883c718838c2),(105,p 0x8506b109ab519657549314398834618830c2),(7,p 0x8506b0e9ab5195d5549314398834618830c2),(706,p 0x8506b0e9ab5195d54c8314398834518828c2),(7,p 0x8506b0c98b5195d54c8314398834518828c2),(85,p 0x84d6b0c98b5195d544731431882c518828c2),(218,p 0x6b5a64b5a8aa289e318a1c318818c2)] ?_
  decide +kernel

theorem step18754 : Forces 17 181 12 [1,3,0,0,6,11,0,0,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10004 [(187,p 0x8506b109eb51b65728e61472913c718838c2),(38,p 0x8506b109cb51b65728e612728f34618830c2),(37,p 0x8506b109cb51b65528e612728f34618830c2),(187,p 0x8506b109cb51965528e612728f34618830c2),(38,p 0x8506b109ab51965528e612728f34618830c2),(225,p 0x8506b0e9ab5195d528e612728f34618830c2),(299,p 0x1ad68b5ac9a239ce1c318818c2)] ?_
  decide +kernel

theorem step18755 : Forces 17 181 12 [1,3,0,0,6,0,11,0,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(323,p 0x8506b10a0b51b64c41ca9462913c718838c2),(143,p 0x8506b0d98b5195ca41c990628d2c518828c2),(358,p 0x8506b0d98b51954a41c890628d2c518828c2),(215,p 0x5ad64c8420318c1c318818c2)] ?_
  decide +kernel

theorem step18756 : Forces 17 181 12 [1,3,0,0,6,0,0,11,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10006 [(455,p 0x8506b109cb51931282ea92629134618830c2),(50,p 0x8506b0d98b5192d282a990628d2c518828c2),(177,p 0x8506b0d98b5192d282a890628d2c518828c2),(177,p 0x8506b0d98b51729282a890628d2c518828c2),(303,p 0x5ad625291e318c1c318818c2)] ?_
  decide +kernel

theorem step18757 : Forces 17 181 12 [1,3,0,0,6,0,0,0,11,9,0,10,0,8,5,2] [] Required := by
  refine priced 10005 [(137,p 0x8506b10a0b50e5a4cb2a9462913c718838c2),(85,p 0x8506b10a0b50d5a4caea9462913c718838c2),(86,p 0x8506b109cb50c5a4caea92628f34618830c2),(154,p 0x8506b0d98b50c5a4baa990628f2c518828c2),(359,p 0x8506b0d98b50c5a4baa890628d2c518828c2),(273,p 0x1ad68b5ac89e68c62891c318818c2),(68,p 0xb5ac89e68c62891c318818c2)] ?_
  decide +kernel

theorem step18758 : Forces 17 181 12 [1,3,0,0,6,0,0,0,0,9,11,10,0,8,5,2] [] Required := by
  refine priced 10001 [(41,p 0x8506b0835641aa36cb2a9462913c718838c2),(81,p 0x8506b0835641aa36cb2a9262913c618830c2),(245,p 0x8506b0835641aa32cb2a9262913c618830c2),(82,p 0x8506b0835641aa32cb2a92628f34618830c2),(245,p 0x8506b0735635aa32baa890628f2c518828c2),(245,p 0x2a89e68c628b1c318818c2),(408,p 0x9a278c63091c318818c2)] ?_
  decide +kernel

theorem step18759 : Forces 17 181 12 [1,3,0,0,6,0,0,0,0,9,0,10,11,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32caea92628f34618830c2),(4,p 0x21356a32baea90628f34618830c2),(12,p 0x1d356a32baa990628f34518828c2),(8,p 0x19316a2eaa688e628b24418820c2),(4,p 0x192d6a2a8a278c62891c318818c2),(2,p 0xb5ac9a278c63091c318818c2)] ?_
  decide +kernel

theorem step7811 : Forces 17 181 11 [1,3,0,0,6,0,0,0,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step18751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18752⟩, step18753⟩, True.intro⟩, step18754⟩, step18755⟩, step18756⟩, step18757⟩, True.intro⟩, step18758⟩, True.intro⟩, step18759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7812 : Forces 17 181 11 [1,3,0,0,6,0,0,0,0,9,0,0,10,8,5,2] [] Required := by
  refine priced 10001 [(794,p 0x85d356a32baa990628f34518828c2),(39,p 0x85b316a2ebaa890628d34518828c2),(80,p 0x6d92d6a2eaa678e628b1c318818c2),(79,p 0x6592d6a2aaa278e628b1c318818c2),(159,p 0x6592d6a2a9a278c628b1c318818c2),(159,p 0x6572d6a2a8a278c62891c318818c2),(79,p 0x6572d6a2a89e68c62891c318818c2)] ?_
  decide +kernel

theorem step7813 : Forces 17 181 11 [1,3,0,0,6,0,0,0,0,0,9,0,0,8,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2185062cdb2caea92628f34618830c2),(4,p 0x2185062cdb2baea90628f34618830c2),(12,p 0x2184e62cdb2baa990628f34518828c2),(8,p 0x216cc62ccaeaa688e628b24418820c2),(4,p 0x1b64c62cbaa8a278c62891c318818c2),(2,p 0x1b318c2a9a278c63091c318818c2)] ?_
  decide +kernel

theorem step7814 : Forces 17 181 11 [1,3,10,0,6,0,0,0,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 15 13 ?_
  decide +kernel

theorem step7815 : Forces 17 181 11 [1,3,0,10,6,0,0,0,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 61 [(1,p 0x10c283166d9657549314398834618830c2),(4,p 0x10c273166d95d54c8314398834518828c2),(1,p 0x10b263166575d344731439882c518828c2)] ?_
  decide +kernel

theorem step7816 : Forces 17 181 11 [1,3,0,0,6,10,0,0,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 99 [(1,p 0x10c2831685b6572ce61472913c718838c2),(2,p 0x10c283166d965728e612728f34618830c2),(1,p 0x10c283166d95d728e612728f34618830c2),(2,p 0x10c27b166d95d728e612728f34618830c2),(1,p 0x10c27b166d95d524e612728f34618830c2),(3,p 0x74c630ba688e73891c318818c2),(1,p 0x6cc630aa688e73891c318818c2)] ?_
  decide +kernel

theorem step18760 : Forces 17 181 12 [1,3,0,0,6,0,10,0,0,0,9,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c283166d964b41ca92628f34618830c2),(4,p 0x10c283166d95cb41ca90628f34618830c2),(12,p 0x10c273166d95ca41c990628f34518828c2),(8,p 0x10b6631665754941c88e628b24418820c2),(4,p 0xdb263165d544841c78c62891c318818c2),(2,p 0x36631855321080c63091c318818c2)] ?_
  decide +kernel

theorem step18761 : Forces 17 181 12 [1,3,11,0,6,0,10,0,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step18762 : Forces 17 181 12 [1,3,0,11,6,0,10,0,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 122 [(1,p 0x861418b36cb25a0e549314398834618830c2),(9,p 0x861398b36cae520e4c8314398834518828c2),(2,p 0x85b318b32bae520e448314398834518828c2)] ?_
  decide +kernel

theorem step18763 : Forces 17 181 12 [1,3,0,0,6,11,10,0,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 9998 [(274,p 0x861418b42db25a0e2d061482913c718838c2),(19,p 0x861418b3acb25a0e2d061482913c718838c2),(151,p 0x861418b3acae5a0e2d061482913c718838c2),(19,p 0x861418b36cae5a0e290612828f34618830c2),(142,p 0x861418b36bae520e250612828f34518828c2),(76,p 0x42d98c597553210710830b1c318818c2),(487,p 0x1b318c2a99084091c318818c2)] ?_
  decide +kernel

theorem step37587 : Forces 17 181 13 [1,3,0,0,6,0,10,11,0,0,9,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36c98940b49ca92628f34618830c2),(4,p 0x861418b36c96940b49ca90628f34618830c2),(12,p 0x861398b36c96940a49c990628f34518828c2),(8,p 0x85b318b32b94940949c88e628b24418820c2),(4,p 0xdb263165ca4a478c62891c318818c2),(2,p 0xd98c61525290c63091c318818c2)] ?_
  decide +kernel

theorem step37588 : Forces 17 181 13 [1,3,12,0,6,0,10,11,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step37589 : Forces 17 181 13 [1,3,0,12,6,0,10,11,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(39,p 0x430a0c59b64c4a0624e54931441883c718838c2),(39,p 0x4309cc59b64c4a05a4e4c9314418834618830c2),(136,p 0x4309cc59b64b4a05a4e4c8314398834518828c2),(545,p 0x4309cc59b64b4a0524e4c8314398834518828c2),(39,p 0x4309cc59964b4a0524e4c8314398834518828c2),(136,p 0x42e9ac59964b4a0524e44831439882c518828c2),(58,p 0x42c98c5975ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step37590 : Forces 17 181 13 [1,3,0,0,6,12,10,11,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(67,p 0x430a0c5a16cc4a05a4e2d2616929344818840c2),(38,p 0x430a0c5a164c4a05a4e2d2616929344818840c2),(67,p 0x430a0c5a164c4a05a4e2d261492913c718838c2),(20,p 0x430a0c5a164c4a05a4e29261492913c718838c2),(105,p 0x430a0c59d64c4a05a4e29261492913c718838c2),(278,p 0x430a0c59b64c4a05a4e292612928f34618830c2),(287,p 0x85b318b2ea92940b1c318818c2),(345,p 0x6cc630a9294891c318818c2)] ?_
  decide +kernel

theorem step37591 : Forces 17 181 13 [1,3,0,0,6,0,10,11,12,0,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(714,p 0x4309ec599314916a40b51c992628f2c518828c2),(238,p 0x42e9ac5992d4916a40a51c990628d2c518828c2),(238,p 0xdb263165ca52478c628b1c318818c2),(239,p 0x366318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step37592 : Forces 17 181 13 [1,3,0,0,6,0,10,11,0,12,9,0,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step37593 : Forces 17 181 13 [1,3,0,0,6,0,10,11,0,0,9,12,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step37594 : Forces 17 181 13 [1,3,0,0,6,0,10,11,0,0,9,0,12,8,5,2] [] Required := by
  refine priced 10000 [(476,p 0x21398b32b96940a49c992628f2c518828c2),(476,p 0x21398b32b96940a49c890628d2c518828c2),(477,p 0xd98c5975494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step18764 : Forces 17 181 12 [1,3,0,0,6,0,10,11,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37588⟩, step37589⟩, True.intro⟩, step37590⟩, True.intro⟩, True.intro⟩, step37591⟩, step37592⟩, True.intro⟩, step37593⟩, step37594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37595 : Forces 17 181 13 [1,3,0,0,6,0,10,0,11,0,9,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step37596 : Forces 17 181 13 [1,3,12,0,6,0,10,0,11,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step37597 : Forces 17 181 13 [1,3,0,12,6,0,10,0,11,0,9,0,0,8,5,2] [] Required := by
  refine priced 9997 [(89,p 0x430a0c59b3149325a0e54931441883c718838c2),(625,p 0x4309cc59b31492e520e4c8314398834518828c2),(268,p 0x42e9ac59931492e520e44831439882c518828c2)] ?_
  decide +kernel

theorem step37598 : Forces 17 181 13 [1,3,0,0,6,12,10,0,11,0,9,0,0,8,5,2] [] Required := by
  refine priced 10006 [(87,p 0x430a0c59b3149325a0e29061282913c718838c2),(259,p 0x430a0c59b3149325a0e290612828f34618830c2),(87,p 0x430a0c59b31492e5a0e290612828f34618830c2),(260,p 0x430a0c59b31492e5a0e250612828f34618830c2),(173,p 0x10b263165cb524990838b1c318818c2),(303,p 0xd98c61729491084091c318818c2)] ?_
  decide +kernel

theorem step37599 : Forces 17 181 13 [1,3,0,0,6,0,10,12,11,0,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(714,p 0x4309ec599314916a40b51c992628f2c518828c2),(238,p 0x42e9ac5992d4916a40a51c990628d2c518828c2),(238,p 0xdb263165ca52478c628b1c318818c2),(239,p 0x366318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step77098 : Forces 17 181 15 [1,3,0,0,6,0,10,0,11,12,9,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step77099 : Forces 17 181 15 [1,3,14,0,6,0,10,0,11,12,9,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step77100 : Forces 17 181 15 [1,3,0,14,6,0,10,0,11,12,9,0,0,8,5,2] [] Required := by
  refine priced 10006 [(90,p 0x2185062c8314358932620e5ca31449883c718838c2),(597,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(179,p 0x2174d62c631431892e520e44831439882c518828c2),(119,p 0x10b66316318a2a4a0e44731431882c518828c2)] ?_
  decide +kernel

theorem step77101 : Forces 17 181 15 [1,3,0,0,6,14,10,0,11,12,9,0,0,8,5,2] [] Required := by
  refine priced 10007 [(296,p 0x2185062c83143989325a0e2d061482933c718838c2),(148,p 0x2185062c7b143589325a0e2d061482913c718838c2),(75,p 0x2185062c731435892e5a0e29061482913c718838c2),(148,p 0x84c630990838b1c318818c2),(592,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step77102 : Forces 17 181 15 [1,3,0,0,6,0,10,14,11,12,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(222,p 0x861418b1ac50c624a92628f2c518828c2),(667,p 0x861358b18c50c624990628f2c518828c2),(444,p 0x1d64c62c78c628b1c318818c2),(223,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step77103 : Forces 17 181 15 [1,3,0,0,6,0,10,0,11,12,9,14,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step77104 : Forces 17 181 15 [1,3,0,0,6,0,10,0,11,12,9,0,14,8,5,2] [] Required := by
  refine priced 10001 [(111,p 0x10a0c5906286b1264b41cb9462913c718838c2),(222,p 0x10a0c58d62863125cb41c990628f34518828c2),(111,p 0x109cc58d62863125ca41c990628f34518828c2),(223,p 0x109cc58d62863125ca41c990628f2c518828c2),(111,p 0x3263164c841c78e628b24318818c2),(555,p 0x3263164c841c78c628b24318818c2),(111,p 0x63184c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step60563 : Forces 17 181 14 [1,3,0,0,6,0,10,0,11,12,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step77098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77099⟩, step77100⟩, True.intro⟩, step77101⟩, True.intro⟩, step77102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77103⟩, step77104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37600 : Forces 17 181 13 [1,3,0,0,6,0,10,0,11,12,9,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step60563
  decide +kernel

theorem step37601 : Forces 17 181 13 [1,3,0,0,6,0,10,0,11,0,9,12,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x42835841ab36629264b41c992628f34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step37602 : Forces 17 181 13 [1,3,0,0,6,0,10,0,11,0,9,0,12,8,5,2] [] Required := by
  refine priced 9998 [(142,p 0x21418b3662925cb41c990628f34518828c2),(425,p 0x21398b3662925ca41c990628f34518828c2),(142,p 0x21398b3662925ca41c990628f2c518828c2),(213,p 0x1b318b2e5a924c941c88e628b24418820c2),(213,p 0x1b318b2e5a924c941c78e628b24318818c2),(71,p 0x1b318b2e5a924c841c78e628b24318818c2),(212,p 0x19318b2e52924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step18765 : Forces 17 181 12 [1,3,0,0,6,0,10,0,11,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37596⟩, step37597⟩, True.intro⟩, step37598⟩, True.intro⟩, step37599⟩, True.intro⟩, step37600⟩, True.intro⟩, step37601⟩, step37602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37603 : Forces 17 181 13 [1,3,0,0,6,0,10,0,0,11,9,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step37604 : Forces 17 181 13 [1,3,12,0,6,0,10,0,0,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step37605 : Forces 17 181 13 [1,3,0,12,6,0,10,0,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 9998 [(14,p 0x430a0c58d628cb25a0e5ca31449883c718838c2),(29,p 0x430a0c58d628cb25a0e549314398834618830c2),(783,p 0x4309cc58d628cae520e4c8314398834518828c2),(145,p 0x42d98c58c628bae520e44831439882c518828c2),(101,p 0xdb2631655121071e318a1c318818c2)] ?_
  decide +kernel

theorem step37606 : Forces 17 181 13 [1,3,0,0,6,12,10,0,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(290,p 0x430a0c590628eb25a0e2d061482913c718838c2),(290,p 0x430a0c58d628cae5a0e290610828f34618830c2),(579,p 0x1b318c2a890838b1c318818c2),(145,p 0x6cc63099084091c318818c2)] ?_
  decide +kernel

theorem step77105 : Forces 17 181 15 [1,3,0,0,6,0,10,12,0,11,9,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step77106 : Forces 17 181 15 [1,3,14,0,6,0,10,12,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step77107 : Forces 17 181 15 [1,3,0,14,6,0,10,12,0,11,9,0,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step77108 : Forces 17 181 15 [1,3,0,0,6,14,10,12,0,11,9,0,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step77109 : Forces 17 181 15 [1,3,0,0,6,0,10,12,14,11,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step77110 : Forces 17 181 15 [1,3,0,0,6,0,10,12,0,11,9,14,0,8,5,2] [] Required := by
  refine priced 9999 [(392,p 0x2141ac20d58e6a8c98940b49ca92629134618830c2),(392,p 0x10a0d60e6acc96940a49c990628f2c518828c2),(589,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step77111 : Forces 17 181 15 [1,3,0,0,6,0,10,12,0,11,9,0,14,8,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step60564 : Forces 17 181 14 [1,3,0,0,6,0,10,12,0,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step77105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77106⟩, step77107⟩, True.intro⟩, step77108⟩, True.intro⟩, True.intro⟩, step77109⟩, True.intro⟩, True.intro⟩, step77110⟩, step77111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37607 : Forces 17 181 13 [1,3,0,0,6,0,10,12,0,11,9,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step60564
  decide +kernel

theorem step77112 : Forces 17 181 15 [1,3,0,0,6,0,10,0,12,11,9,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step77113 : Forces 17 181 15 [1,3,14,0,6,0,10,0,12,11,9,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step77114 : Forces 17 181 15 [1,3,0,14,6,0,10,0,12,11,9,0,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step77115 : Forces 17 181 15 [1,3,0,0,6,14,10,0,12,11,9,0,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step77116 : Forces 17 181 15 [1,3,0,0,6,0,10,14,12,11,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step77117 : Forces 17 181 15 [1,3,0,0,6,0,10,0,12,11,9,14,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step77118 : Forces 17 181 15 [1,3,0,0,6,0,10,0,12,11,9,0,14,8,5,2] [] Required := by
  refine priced 10001 [(111,p 0x10a0c5906286b1264b41cb9462913c718838c2),(222,p 0x10a0c58d62863125cb41c990628f34518828c2),(111,p 0x109cc58d62863125ca41c990628f34518828c2),(223,p 0x109cc58d62863125ca41c990628f2c518828c2),(111,p 0x3263164c841c78e628b24318818c2),(555,p 0x3263164c841c78c628b24318818c2),(111,p 0x63184c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step60565 : Forces 17 181 14 [1,3,0,0,6,0,10,0,12,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step77112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77113⟩, step77114⟩, True.intro⟩, step77115⟩, True.intro⟩, step77116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77117⟩, step77118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37608 : Forces 17 181 13 [1,3,0,0,6,0,10,0,12,11,9,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step60565
  decide +kernel

theorem step37609 : Forces 17 181 13 [1,3,0,0,6,0,10,0,0,11,9,12,0,8,5,2] [] Required := by
  refine priced 10004 [(244,p 0x42835841ab20d51b64c41ca9462913c718838c2),(488,p 0x42835839ab1ad5195ca41c890628f2c518828c2),(488,p 0x1ad69544841c78c628b1c318818c2),(487,p 0x4c842018c6)] ?_
  decide +kernel

theorem step37610 : Forces 17 181 13 [1,3,0,0,6,0,10,0,0,11,9,0,12,8,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step18766 : Forces 17 181 12 [1,3,0,0,6,0,10,0,0,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37604⟩, step37605⟩, True.intro⟩, step37606⟩, True.intro⟩, step37607⟩, step37608⟩, True.intro⟩, True.intro⟩, step37609⟩, step37610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18767 : Forces 17 181 12 [1,3,0,0,6,0,10,0,0,0,9,11,0,8,5,2] [] Required := by
  refine priced 9997 [(127,p 0x8506b0835675964b41ca92628f34618830c2),(379,p 0x8506b0835675964b41c992628f34618830c2),(127,p 0x8506b083566d964b41c992628f34618830c2),(126,p 0x8506b073566595ca41c990628f34518828c2),(254,p 0x5d321080c63091c318818c2),(126,p 0x55321080c63091c318818c2)] ?_
  decide +kernel

theorem step18768 : Forces 17 181 12 [1,3,0,0,6,0,10,0,0,0,9,0,11,8,5,2] [] Required := by
  refine priced 10003 [(750,p 0x4273166d95ca41c990628f34518828c2),(17,p 0x4273166d75ca41c890628b2c518828c2),(119,p 0x3a6b165d754941c78e628b24418820c2),(187,p 0x3663165d74c941c78e628b1c318818c2),(68,p 0x3263165d54c841c78e628b1c318818c2),(34,p 0x63185d34c841c78e628b1c318818c2),(188,p 0x63185d34c841c78c628b1c318818c2),(68,p 0x63185d344841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7817 : Forces 17 181 11 [1,3,0,0,6,0,10,0,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step18760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18761⟩, step18762⟩, True.intro⟩, step18763⟩, True.intro⟩, step18764⟩, step18765⟩, step18766⟩, True.intro⟩, step18767⟩, step18768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18769 : Forces 17 181 12 [1,3,0,0,6,0,0,10,0,0,9,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c283166d931282ea92628f34618830c2),(4,p 0x10c283166d92d282ea90628f34618830c2),(12,p 0x10c273166d92d282a990628f34518828c2),(8,p 0x10b6631665729282688e628b24418820c2),(4,p 0x36c98c59729292278c62891c318818c2),(2,p 0x3663185494a478c63091c318818c2)] ?_
  decide +kernel

theorem step18770 : Forces 17 181 12 [1,3,11,0,6,0,0,10,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step18771 : Forces 17 181 12 [1,3,0,11,6,0,0,10,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 122 [(1,p 0x861418b36c989417549314398834618830c2),(9,p 0x861398b36c9694154c8314398834518828c2),(2,p 0x85b318b32b969415448314398834518828c2)] ?_
  decide +kernel

theorem step18772 : Forces 17 181 12 [1,3,0,0,6,11,0,10,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(294,p 0x861418b3ac98941728e612729134618830c2),(83,p 0x861418b3ac96941728e612729134618830c2),(294,p 0x861418b36c96941728e612728f34618830c2),(21,p 0x85b318b2eb96941320e610728d2c518828c2),(42,p 0x859318b2ea92941120e60e728b1c318818c2),(84,p 0x3a63185d525280e738b1c318818c2),(377,p 0xd98c61525290e73891c318818c2),(84,p 0x1ad69525290e73891c318818c2)] ?_
  decide +kernel

theorem step37611 : Forces 17 181 13 [1,3,0,0,6,0,11,10,0,0,9,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36c98940b49ca92628f34618830c2),(4,p 0x861418b36c96940b49ca90628f34618830c2),(12,p 0x861398b36c96940a49c990628f34518828c2),(8,p 0x85b318b32b94940949c88e628b24418820c2),(4,p 0xdb263165ca4a478c62891c318818c2),(2,p 0xd98c61525290c63091c318818c2)] ?_
  decide +kernel

theorem step37612 : Forces 17 181 13 [1,3,12,0,6,0,11,10,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step37613 : Forces 17 181 13 [1,3,0,12,6,0,11,10,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(39,p 0x430a0c59b64c4a0624e54931441883c718838c2),(39,p 0x4309cc59b64c4a05a4e4c9314418834618830c2),(136,p 0x4309cc59b64b4a05a4e4c8314398834518828c2),(545,p 0x4309cc59b64b4a0524e4c8314398834518828c2),(39,p 0x4309cc59964b4a0524e4c8314398834518828c2),(136,p 0x42e9ac59964b4a0524e44831439882c518828c2),(58,p 0x42c98c5975ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step37614 : Forces 17 181 13 [1,3,0,0,6,12,11,10,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(67,p 0x430a0c5a16cc4a05a4e2d2616929344818840c2),(38,p 0x430a0c5a164c4a05a4e2d2616929344818840c2),(67,p 0x430a0c5a164c4a05a4e2d261492913c718838c2),(20,p 0x430a0c5a164c4a05a4e29261492913c718838c2),(105,p 0x430a0c59d64c4a05a4e29261492913c718838c2),(278,p 0x430a0c59b64c4a05a4e292612928f34618830c2),(287,p 0x85b318b2ea92940b1c318818c2),(345,p 0x6cc630a9294891c318818c2)] ?_
  decide +kernel

theorem step37615 : Forces 17 181 13 [1,3,0,0,6,0,11,10,12,0,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(714,p 0x4309ec599314916a40b51c992628f2c518828c2),(238,p 0x42e9ac5992d4916a40a51c990628d2c518828c2),(238,p 0xdb263165ca52478c628b1c318818c2),(239,p 0x366318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step37616 : Forces 17 181 13 [1,3,0,0,6,0,11,10,0,12,9,0,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step37617 : Forces 17 181 13 [1,3,0,0,6,0,11,10,0,0,9,12,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step37618 : Forces 17 181 13 [1,3,0,0,6,0,11,10,0,0,9,0,12,8,5,2] [] Required := by
  refine priced 10000 [(476,p 0x21398b32b96940a49c992628f2c518828c2),(476,p 0x21398b32b96940a49c890628d2c518828c2),(477,p 0xd98c5975494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step18773 : Forces 17 181 12 [1,3,0,0,6,0,11,10,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37612⟩, step37613⟩, True.intro⟩, step37614⟩, True.intro⟩, True.intro⟩, step37615⟩, step37616⟩, True.intro⟩, step37617⟩, step37618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18774 : Forces 17 181 12 [1,3,0,0,6,0,0,10,11,0,9,0,0,8,5,2] [] Required := by
  refine priced 10001 [(311,p 0x861418b36629231482ea92628f34618830c2),(169,p 0x861418b3262922d482e992628f34618830c2),(170,p 0x861398b3262922d482e990628d2c518828c2),(56,p 0x861398b325a922d482a990628d2c518828c2),(28,p 0x85d358b325a922d482a990628d2c518828c2),(57,p 0x85d358b325a922d482a890628d2c518828c2),(56,p 0x42c98c59729492278c628b1c318818c2),(368,p 0x3ac98c59729492268c628b1c318818c2),(56,p 0xe98c61729492268c628b1c318818c2)] ?_
  decide +kernel

theorem step37619 : Forces 17 181 13 [1,3,0,0,6,0,0,10,0,11,9,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282ea92628f34618830c2),(4,p 0x861418b1ac5192d282ea90628f34618830c2),(12,p 0x861398b1ac5192d282a990628f34518828c2),(8,p 0x85b318b18c51729282688e628b24418820c2),(4,p 0xdb2631629292278c62891c318818c2),(2,p 0xd98c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step37620 : Forces 17 181 13 [1,3,12,0,6,0,0,10,0,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step37621 : Forces 17 181 13 [1,3,0,12,6,0,0,10,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(121,p 0x4309cc58d628c989417549314418834618830c2),(727,p 0x4309cc58d628c9694154c8314398834518828c2),(122,p 0x42d98c58c628b96941544831431882c518828c2),(60,p 0x36631825291e318c1c318818c2)] ?_
  decide +kernel

theorem step37622 : Forces 17 181 13 [1,3,0,0,6,12,0,10,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(187,p 0x430a0c58f628c98941728e614729134618830c2),(62,p 0x430a0c58f628c98941728e612729134618830c2),(125,p 0x430a0c58e628c98941728e612729134618830c2),(62,p 0x430a0c58e628c96941728e612729134618830c2),(125,p 0x430a0c58d628c96941728e612728f34618830c2),(187,p 0x42e9ac58c628b96941520e610728d2c518828c2),(62,p 0x1098c615252810738b1c318818c2),(467,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step77119 : Forces 17 181 15 [1,3,0,0,6,0,12,10,0,11,9,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step77120 : Forces 17 181 15 [1,3,14,0,6,0,12,10,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step77121 : Forces 17 181 15 [1,3,0,14,6,0,12,10,0,11,9,0,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step77122 : Forces 17 181 15 [1,3,0,0,6,14,12,10,0,11,9,0,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step77123 : Forces 17 181 15 [1,3,0,0,6,0,12,10,14,11,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step77124 : Forces 17 181 15 [1,3,0,0,6,0,12,10,0,11,9,14,0,8,5,2] [] Required := by
  refine priced 10005 [(541,p 0x2141ac20d58e6a8c98940b49ca92629134618830c2),(270,p 0x10a0d60d6acc96940a49c890628d2c518828c2),(1081,p 0x18c6)] ?_
  decide +kernel

theorem step77125 : Forces 17 181 15 [1,3,0,0,6,0,12,10,0,11,9,0,14,8,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step60566 : Forces 17 181 14 [1,3,0,0,6,0,12,10,0,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step77119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77120⟩, step77121⟩, True.intro⟩, step77122⟩, True.intro⟩, True.intro⟩, step77123⟩, True.intro⟩, True.intro⟩, step77124⟩, step77125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37623 : Forces 17 181 13 [1,3,0,0,6,0,12,10,0,11,9,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step60566
  decide +kernel

theorem step37624 : Forces 17 181 13 [1,3,0,0,6,0,0,10,12,11,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(62,p 0x430a0c5906286b1231882ea94629134618830c2),(308,p 0x430a0c58e628631231882ea94629134618830c2),(371,p 0x2184d62c631431892a890628d2c518828c2),(185,p 0x859318b2268c628b1c318818c2),(555,p 0x1b318c2268c628b1c318818c2)] ?_
  decide +kernel

theorem step37625 : Forces 17 181 13 [1,3,0,0,6,0,0,10,0,11,9,12,0,8,5,2] [] Required := by
  refine priced 10001 [(111,p 0x42835841ab20d51b312832a9462913c718838c2),(333,p 0x42835841ab1ad51931282ea92628f34618830c2),(334,p 0x42835839ab1ad5192d282a890628d2c518828c2),(111,p 0x6b5a25292268c628b1c318818c2),(222,p 0x25292268c628b1c318818c2),(111,p 0x25292268c62891c318818c2)] ?_
  decide +kernel

theorem step37626 : Forces 17 181 13 [1,3,0,0,6,0,0,10,0,11,9,0,12,8,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step18775 : Forces 17 181 12 [1,3,0,0,6,0,0,10,0,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37620⟩, step37621⟩, True.intro⟩, step37622⟩, step37623⟩, True.intro⟩, step37624⟩, True.intro⟩, True.intro⟩, step37625⟩, step37626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18776 : Forces 17 181 12 [1,3,0,0,6,0,0,10,0,0,9,11,0,8,5,2] [] Required := by
  refine priced 10003 [(377,p 0x8506b083566d931282ea92628f34618830c2),(378,p 0x8506b083566d931282e990628f34618830c2),(188,p 0x6b5a5494a478c63091c318818c2),(378,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step18777 : Forces 17 181 12 [1,3,0,0,6,0,0,10,0,0,9,0,11,8,5,2] [] Required := by
  refine priced 10004 [(30,p 0x42831685b31282e992628f34618830c2),(389,p 0x4283166d92d282e992628f34618830c2),(30,p 0x4283166d92d282e992628f34518828c2),(270,p 0x4273166d92d282a990628f34518828c2),(30,p 0x4273166d92d282a990628d2c518828c2),(149,p 0x3263165d525282278c628b1c318818c2),(270,p 0x63185d525282268c628b1c318818c2),(149,p 0x18c61729292268c62891c318818c2)] ?_
  decide +kernel

theorem step7818 : Forces 17 181 11 [1,3,0,0,6,0,0,10,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step18769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18770⟩, step18771⟩, True.intro⟩, step18772⟩, step18773⟩, True.intro⟩, step18774⟩, step18775⟩, True.intro⟩, step18776⟩, step18777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18778 : Forces 17 181 12 [1,3,0,0,6,0,0,0,10,0,9,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c283166cc524caea92628f34618830c2),(4,p 0x10c283166cc524baea90628f34618830c2),(12,p 0x10c273166cc524baa990628f34518828c2),(8,p 0x10b6631664b524aa688e628b24418820c2),(4,p 0xdb263165ca5248a278c62891c318818c2),(2,p 0x366318294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step18779 : Forces 17 181 12 [1,3,11,0,6,0,0,0,10,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step18780 : Forces 17 181 12 [1,3,0,11,6,0,0,0,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 61 [(1,p 0x861418b366292657549314398834618830c2),(4,p 0x861398b3662925d54c8314398834518828c2),(1,p 0x859318b325a925d344731439882c518828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step18781 : Forces 17 181 12 [1,3,0,0,6,11,0,0,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(468,p 0x861418b36629265728e612728f34618830c2),(117,p 0x861418b3662925d524e612728f34618830c2),(117,p 0x861398b325a925d524e612728f34618830c2),(351,p 0x7d9318b2e5a924cf1ce60e728b1c318818c2),(117,p 0xd98c61729492278e73091c318818c2),(58,p 0xd98c60a52888e73891c318818c2)] ?_
  decide +kernel

theorem step37627 : Forces 17 181 13 [1,3,0,0,6,0,11,0,10,0,9,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step37628 : Forces 17 181 13 [1,3,12,0,6,0,11,0,10,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step37629 : Forces 17 181 13 [1,3,0,12,6,0,11,0,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 9997 [(89,p 0x430a0c59b3149325a0e54931441883c718838c2),(625,p 0x4309cc59b31492e520e4c8314398834518828c2),(268,p 0x42e9ac59931492e520e44831439882c518828c2)] ?_
  decide +kernel

theorem step37630 : Forces 17 181 13 [1,3,0,0,6,12,11,0,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 10006 [(87,p 0x430a0c59b3149325a0e29061282913c718838c2),(259,p 0x430a0c59b3149325a0e290612828f34618830c2),(87,p 0x430a0c59b31492e5a0e290612828f34618830c2),(260,p 0x430a0c59b31492e5a0e250612828f34618830c2),(173,p 0x10b263165cb524990838b1c318818c2),(303,p 0xd98c61729491084091c318818c2)] ?_
  decide +kernel

theorem step37631 : Forces 17 181 13 [1,3,0,0,6,0,11,12,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(714,p 0x4309ec599314916a40b51c992628f2c518828c2),(238,p 0x42e9ac5992d4916a40a51c990628d2c518828c2),(238,p 0xdb263165ca52478c628b1c318818c2),(239,p 0x366318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step77126 : Forces 17 181 15 [1,3,0,0,6,0,11,0,10,12,9,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step77127 : Forces 17 181 15 [1,3,14,0,6,0,11,0,10,12,9,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step77128 : Forces 17 181 15 [1,3,0,14,6,0,11,0,10,12,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(76,p 0x2185062c6b1431892e5a0e54931441883c718838c2),(76,p 0x2185062c6b1431892e5a0e4c9314418834618830c2),(454,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(379,p 0x217cd62c631431892e520e44831439882c518828c2)] ?_
  decide +kernel

theorem step77129 : Forces 17 181 15 [1,3,0,0,6,14,11,0,10,12,9,0,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step77130 : Forces 17 181 15 [1,3,0,0,6,0,11,14,10,12,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step77131 : Forces 17 181 15 [1,3,0,0,6,0,11,0,10,12,9,14,0,8,5,2] [] Required := by
  refine priced 10002 [(351,p 0x2141ac20d58e6a86b5264b41ca92628f34618830c2),(175,p 0x10a0d6106ac6b5464b41c992628f34618830c2),(176,p 0x8506b073565ca41c890628f2c518828c2),(526,p 0x1ad68942068c628b1c318818c2),(176,p 0x1ad68842068c628b1c318818c2)] ?_
  decide +kernel

theorem step77132 : Forces 17 181 15 [1,3,0,0,6,0,11,0,10,12,9,0,14,8,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step60567 : Forces 17 181 14 [1,3,0,0,6,0,11,0,10,12,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step77126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77127⟩, step77128⟩, True.intro⟩, step77129⟩, True.intro⟩, step77130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77131⟩, step77132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37632 : Forces 17 181 13 [1,3,0,0,6,0,11,0,10,12,9,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step60567
  decide +kernel

theorem step37633 : Forces 17 181 13 [1,3,0,0,6,0,11,0,10,0,9,12,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x42835841ab36629264b41c992628f34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step37634 : Forces 17 181 13 [1,3,0,0,6,0,11,0,10,0,9,0,12,8,5,2] [] Required := by
  refine priced 9998 [(142,p 0x21418b3662925cb41c990628f34518828c2),(425,p 0x21398b3662925ca41c990628f34518828c2),(142,p 0x21398b3662925ca41c990628f2c518828c2),(213,p 0x1b318b2e5a924c941c88e628b24418820c2),(213,p 0x1b318b2e5a924c941c78e628b24318818c2),(71,p 0x1b318b2e5a924c841c78e628b24318818c2),(212,p 0x19318b2e52924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step18782 : Forces 17 181 12 [1,3,0,0,6,0,11,0,10,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37628⟩, step37629⟩, True.intro⟩, step37630⟩, True.intro⟩, step37631⟩, True.intro⟩, step37632⟩, True.intro⟩, step37633⟩, step37634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18783 : Forces 17 181 12 [1,3,0,0,6,0,0,11,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 10001 [(311,p 0x861418b36629231482ea92628f34618830c2),(169,p 0x861418b3262922d482e992628f34618830c2),(170,p 0x861398b3262922d482e990628d2c518828c2),(56,p 0x861398b325a922d482a990628d2c518828c2),(28,p 0x85d358b325a922d482a990628d2c518828c2),(57,p 0x85d358b325a922d482a890628d2c518828c2),(56,p 0x42c98c59729492278c628b1c318818c2),(368,p 0x3ac98c59729492268c628b1c318818c2),(56,p 0xe98c61729492268c628b1c318818c2)] ?_
  decide +kernel

theorem step37635 : Forces 17 181 13 [1,3,0,0,6,0,0,0,10,11,9,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624caea92628f34618830c2),(4,p 0x861418b1ac50c624baea90628f34618830c2),(12,p 0x861398b1ac50c624baa990628f34518828c2),(8,p 0x42d98c58c628aa688e628b24418820c2),(4,p 0x1b64c62c8a278c62891c318818c2),(2,p 0x1b318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step37636 : Forces 17 181 13 [1,3,12,0,6,0,0,0,10,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step37637 : Forces 17 181 13 [1,3,0,12,6,0,0,0,10,11,9,0,0,8,5,2] [] Required := by
  refine priced 9996 [(88,p 0x430a0c58d6286312657549314398834618830c2),(89,p 0x4309cc58d62863125d74c8314398834618830c2),(619,p 0x4309cc58d62863125d54c8314398834518828c2),(89,p 0x42e9ac58c62863125d54c8314398834518828c2),(88,p 0x216cc62c63145d544731439882c518828c2)] ?_
  decide +kernel

theorem step37638 : Forces 17 181 13 [1,3,0,0,6,12,0,0,10,11,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x430a0c58d628631265728e612728f34618830c2),(666,p 0x1d318c2278e730b1c318818c2)] ?_
  decide +kernel

theorem step77133 : Forces 17 181 15 [1,3,0,0,6,0,12,0,10,11,9,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step77134 : Forces 17 181 15 [1,3,14,0,6,0,12,0,10,11,9,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step77135 : Forces 17 181 15 [1,3,0,14,6,0,12,0,10,11,9,0,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step77136 : Forces 17 181 15 [1,3,0,0,6,14,12,0,10,11,9,0,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step77137 : Forces 17 181 15 [1,3,0,0,6,0,12,14,10,11,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step77138 : Forces 17 181 15 [1,3,0,0,6,0,12,0,10,11,9,14,0,8,5,2] [] Required := by
  refine priced 10002 [(351,p 0x2141ac20d58e6a86b5264b41ca92628f34618830c2),(175,p 0x10a0d6106ac6b5464b41c992628f34618830c2),(176,p 0x8506b073565ca41c890628f2c518828c2),(526,p 0x1ad68942068c628b1c318818c2),(176,p 0x1ad68842068c628b1c318818c2)] ?_
  decide +kernel

theorem step77139 : Forces 17 181 15 [1,3,0,0,6,0,12,0,10,11,9,0,14,8,5,2] [] Required := by
  refine priced 10001 [(111,p 0x10a0c5906286b1264b41cb9462913c718838c2),(222,p 0x10a0c58d62863125cb41c990628f34518828c2),(111,p 0x109cc58d62863125ca41c990628f34518828c2),(223,p 0x109cc58d62863125ca41c990628f2c518828c2),(111,p 0x3263164c841c78e628b24318818c2),(555,p 0x3263164c841c78c628b24318818c2),(111,p 0x63184c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step60568 : Forces 17 181 14 [1,3,0,0,6,0,12,0,10,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step77133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77134⟩, step77135⟩, True.intro⟩, step77136⟩, True.intro⟩, step77137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77138⟩, step77139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37639 : Forces 17 181 13 [1,3,0,0,6,0,12,0,10,11,9,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step60568
  decide +kernel

theorem step37640 : Forces 17 181 13 [1,3,0,0,6,0,0,12,10,11,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(62,p 0x430a0c5906286b1231882ea94629134618830c2),(308,p 0x430a0c58e628631231882ea94629134618830c2),(371,p 0x2184d62c631431892a890628d2c518828c2),(185,p 0x859318b2268c628b1c318818c2),(555,p 0x1b318c2268c628b1c318818c2)] ?_
  decide +kernel

theorem step37641 : Forces 17 181 13 [1,3,0,0,6,0,0,0,10,11,9,12,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step37642 : Forces 17 181 13 [1,3,0,0,6,0,0,0,10,11,9,0,12,8,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step18784 : Forces 17 181 12 [1,3,0,0,6,0,0,0,10,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37636⟩, step37637⟩, True.intro⟩, step37638⟩, step37639⟩, step37640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37641⟩, step37642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18785 : Forces 17 181 12 [1,3,0,0,6,0,0,0,10,0,9,11,0,8,5,2] [] Required := by
  refine priced 80 [(5,p 0x8506b083566cc524cae992628f34618830c2),(1,p 0x8506b083566cc524cae990628f34518828c2),(2,p 0x6b5a5ca52489e68c628b1c318818c2),(1,p 0xa52889e318c1c318818c2),(1,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step18786 : Forces 17 181 12 [1,3,0,0,6,0,0,0,10,0,9,0,11,8,5,2] [] Required := by
  refine priced 10002 [(61,p 0x4283166cd524caea92628f34618830c2),(307,p 0x4283166cd524bae992628f34618830c2),(61,p 0x4283166cc524bae992628f34618830c2),(62,p 0x4283166cc524bae992628f34518828c2),(307,p 0x3a6b1664b524ba688e628d2c518828c2),(429,p 0x3663165cb5249a678e628b1c318818c2),(61,p 0x63185cb52499e68c628b1c318818c2)] ?_
  decide +kernel

theorem step7819 : Forces 17 181 11 [1,3,0,0,6,0,0,0,10,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step18778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18779⟩, step18780⟩, True.intro⟩, step18781⟩, step18782⟩, step18783⟩, True.intro⟩, step18784⟩, True.intro⟩, step18785⟩, step18786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
