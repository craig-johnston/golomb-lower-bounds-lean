import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2202 : Forces 16 158 11 [1,3,0,0,0,0,5,0,7,0,9,0,0,6,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b9683954cf34618830c2),(4,p 0xfbe7b166cc524b94839344f34518828c2),(4,p 0xfbe63165cb524a9283913cb24418820c2),(2,p 0x3e6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step5539 : Forces 16 158 12 [1,3,10,0,0,0,5,0,7,0,9,0,0,6,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41caa678c41862083102),(4,p 0x7df3d8b3662925ca41c9a278c41852082902),(4,p 0x7df318b2e5a9254941c89e58841842082102),(2,p 0x1f318c14a5084206962108)] ?_
  decide +kernel

theorem step5540 : Forces 16 158 12 [1,3,10,11,0,0,5,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 10002 [(120,p 0x3ef9ec59f3d4932620e5d524a40e51872883942),(60,p 0x3ef9ec59931492e5a0e54f1ca40c51852882942),(539,p 0x3ef9ec59931492e520e4cf1ca40c51852882942),(59,p 0x3ef9ec59931492e520e4cf1ca40a51852882942),(240,p 0x7df318b2e5a9254941c89e2948),(60,p 0x1f318c2e5a924c941c7962948)] ?_
  decide +kernel

theorem step5541 : Forces 16 158 12 [1,3,10,0,11,0,5,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x3ef9ec59931492e520e4c831478a41852082902),(1,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step5542 : Forces 16 158 12 [1,3,10,0,0,11,5,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 9998 [(298,p 0x3ef9ec59f3949325a0e2d062688e41872083902),(42,p 0x3ef9ec59f35492e5a0e29062678e41872083902),(128,p 0x3ef9ec59931492e520e25062278a41852082902),(362,p 0x3ef9ac5972d49264a0e21061e58841842082102),(191,p 0x3ee98c5972d49264a0e21061e58841842082102),(213,p 0x1f64c62cb94a49321071a2108)] ?_
  decide +kernel

theorem step5543 : Forces 16 158 12 [1,3,10,0,0,0,5,11,7,0,9,0,0,6,2] [] Required := by
  refine priced 10001 [(541,p 0x3ef9ec59b314916a40b51c9a278c41852082902),(270,p 0x3ef9ec599314916a40a51c9a278c41852082902),(90,p 0x1f7cf62cc96a48b52099e68a41842082102),(90,p 0xfb263165ca52479a2108),(360,p 0xf98c60b5287962108)] ?_
  decide +kernel

theorem step5544 : Forces 16 158 12 [1,3,10,0,0,0,5,0,7,11,9,0,0,6,2] [] Required := by
  refine priced 10001 [(351,p 0x3ef9ec58f6287b1264c41cba678e41872083902),(175,p 0x3ef9ec58d62863125ca41c99e68a41852082902),(527,p 0xfb6631654941c79e58841842082102),(175,p 0xf98c6084207962108),(351,p 0xd6b4294a)] ?_
  decide +kernel

theorem step5545 : Forces 16 158 12 [1,3,10,0,0,0,5,0,7,0,9,11,0,6,2] [] Required := by
  refine priced 84 [(1,p 0x3e7b583dab3e7a9264b41caaa88e41872083902),(1,p 0x3e7b583dab3e7a9264b41caa678e41872083902),(4,p 0x3e7b583dab32629254a41c9a268a41852082902),(3,p 0x1f3dac2e5a9254941c89e58841842082102)] ?_
  decide +kernel

theorem step5546 : Forces 16 158 12 [1,3,10,0,0,0,5,0,7,0,9,0,11,6,2] [] Required := by
  refine priced 16 [(2,p 0x1f358b2e5a924c941c89e58841842082102),(1,p 0x1b318b2e5a924c941c79e58841842082102),(1,p 0x318c2e529244841c7962108),(1,p 0xa528294a)] ?_
  decide +kernel

theorem step2203 : Forces 16 158 11 [1,3,10,0,0,0,5,0,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step5539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step5540⟩, step5541⟩, step5542⟩, True.intro⟩, step5543⟩, True.intro⟩, step5544⟩, True.intro⟩, step5545⟩, step5546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2204 : Forces 16 158 11 [1,3,0,10,0,0,5,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 10002 [(117,p 0x7df3d8b3e7a925cb41cba641483c718838c2),(57,p 0x7df3d8b3e62925cb41caa641483c718838c2),(47,p 0x7df3d8b3e62925cb41caa6394834618830c2),(57,p 0x7df3d8b3662925cb41caa6394834618830c2),(443,p 0x7df3d8b3262925ca41c99e39482c518828c2),(15,p 0x7df318b2e5a9254941c89e29482c418820c2),(326,p 0x7df318b2e5a9254941c89e294824418820c2),(16,p 0x1f318c2e5a924c941c79a294824418820c2)] ?_
  decide +kernel

theorem step2205 : Forces 16 158 11 [1,3,0,0,10,0,5,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 10001 [(213,p 0x7df3d8b3e6a925cb41ca92628f3c718838c2),(213,p 0x7df3d8b3662925cb41c992628f34518828c2),(212,p 0x7df3d8b3662925cb41c992628f2c518828c2),(213,p 0x7df3d8b3662925ca41c990628f2c518828c2),(851,p 0xd6b418c6)] ?_
  decide +kernel

theorem step2206 : Forces 16 158 11 [1,3,0,0,0,10,5,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 10004 [(110,p 0x7df3d8b3e7a9264b41c5a0c5513c718838c2),(204,p 0x7df3d8b3e7a9264b41c5a0c4d13c718838c2),(126,p 0x7df3d8b3262925ca41c4a0c4cf34518828c2),(31,p 0x7df3d8b325a9254941c4a0c3cd2c418820c2),(63,p 0x7df358b2e5a9254941c4a0c3cb24418820c2),(534,p 0x7df318b2e5a924c941c420c3cb24418820c2),(78,p 0x3e631854a5244a103491c318818c2)] ?_
  decide +kernel

theorem step2207 : Forces 16 158 11 [1,3,0,0,0,0,5,10,7,0,9,0,0,6,2] [] Required := by
  refine priced 10002 [(108,p 0x7df3d8b3e6292314816a3974d13c618830c2),(107,p 0x7df3d8b3662922d4816a39344f34518828c2),(538,p 0x7df3d8b3662922d4814a39344f34518828c2),(107,p 0x7df3d8b325a922d4814a39344d2c418820c2),(430,p 0x1f318c16a50f2c91c318818c2)] ?_
  decide +kernel

theorem step2208 : Forces 16 158 11 [1,3,0,0,0,0,5,0,7,10,9,0,0,6,2] [] Required := by
  refine priced 909 [(34,p 0x7df3d8b1ec50e624c9683974d13c718838c2),(28,p 0x7df3d8b1ac50c624b9683933cd2c518828c2),(10,p 0x1f64c62c992838f34b24418820c2),(8,p 0x1f64c62c990838f2c91c318818c2),(21,p 0x1f318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step2209 : Forces 16 158 11 [1,3,0,0,0,0,5,0,7,0,9,10,0,6,2] [] Required := by
  refine priced 10001 [(54,p 0x7cf6b07b567cf524d9883975513c718838c2),(70,p 0x7cf6b07b566cc524b9483934cf34518828c2),(643,p 0x7cf6b07b566cc524b94839344f34518828c2),(70,p 0x7cf6b07b566cc524a94839344b24418820c2),(7,p 0x7cf6b07b566cc524a9283933cb24418820c2),(70,p 0x7cf6b07b5664c524a9283933cb24418820c2),(101,p 0x3e7b585cb524a9283913cb24418820c2)] ?_
  decide +kernel

theorem step5547 : Forces 16 158 12 [1,3,0,0,0,0,5,0,7,0,9,0,10,6,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step5548 : Forces 16 158 12 [1,3,11,0,0,0,5,0,7,0,9,0,10,6,2] [] Required := by
  refine priced 33 [(3,p 0x1f358b2e5a924c941c89e58841842082102),(1,p 0x1f358b2e5a924c941c79e58841842082102),(2,p 0x1b318b2e5a924c941c79e58841842082102),(3,p 0x318c2e529244841c7962108)] ?_
  decide +kernel

theorem step5549 : Forces 16 158 12 [1,3,0,11,0,0,5,0,7,0,9,0,10,6,2] [] Required := by
  refine priced 9998 [(107,p 0x1f3d8b3e7a925cb41cba641483c718838c2),(197,p 0x1f3d8b3662925cb41c9a2394834518828c2),(53,p 0x1f3d8b3662925cb41c9a239482c518828c2),(197,p 0x1f3d8b3662925ca41c9a239482c518828c2),(35,p 0x1f3d8b325a925ca41c9a239482c518828c2),(250,p 0x1f3d8b325a925ca41c99e39482c518828c2),(268,p 0x1b318b2e5a924c941c79a294824418820c2)] ?_
  decide +kernel

theorem step11009 : Forces 16 158 13 [1,3,0,0,11,0,5,0,7,0,9,0,10,6,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step11010 : Forces 16 158 13 [1,3,12,0,11,0,5,0,7,0,9,0,10,6,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step11011 : Forces 16 158 13 [1,3,0,12,11,0,5,0,7,0,9,0,10,6,2] [] Required := by
  refine priced 10001 [(46,p 0xf9ec59f3d492e5a0e5ca31449883c718838c2),(737,p 0xf9ec59b31492e520e4c8314398834518828c2),(139,p 0xf98c5972d492e520e4c731439882c518828c2),(46,p 0xf98c5972d492a520e44731439882c518828c2),(46,p 0x7cc62cb96a495250722398a24418820c2)] ?_
  decide +kernel

theorem step11012 : Forces 16 158 13 [1,3,0,0,11,12,5,0,7,0,9,0,10,6,2] [] Required := by
  refine priced 10001 [(206,p 0xf9ec59f3d49325a0e2d061482913c718838c2),(309,p 0xf9ec59b31492e520e250612828f34518828c2),(310,p 0xf9ec59931492e520e250610828f2c518828c2),(1031,p 0x18c6)] ?_
  decide +kernel

theorem step11013 : Forces 16 158 13 [1,3,0,0,11,0,5,12,7,0,9,0,10,6,2] [] Required := by
  refine priced 10000 [(190,p 0xf9ec59f394916a40b51ca92628f3c618830c2),(126,p 0xf9ec599314916a40a51c992628f34518828c2),(570,p 0xf9ec599314916a40a51c990628f2c518828c2),(190,p 0x63185ca52478c62891c318818c2),(63,p 0x1529490c63091c318818c2)] ?_
  decide +kernel

theorem step11014 : Forces 16 158 13 [1,3,0,0,11,0,5,0,7,12,9,0,10,6,2] [] Required := by
  refine priced 9998 [(159,p 0xf9ec58f6287b1264b41cb9462913c718838c2),(120,p 0xf9ec58f6286b125cb41ca92628f3c718838c2),(478,p 0xf9ec58d62863125cb41c990628f2c518828c2),(119,p 0x3663164c941c78e628b24418820c2)] ?_
  decide +kernel

theorem step11015 : Forces 16 158 13 [1,3,0,0,11,0,5,0,7,0,9,12,10,6,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step5550 : Forces 16 158 12 [1,3,0,0,11,0,5,0,7,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step11009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11010⟩, step11011⟩, True.intro⟩, step11012⟩, True.intro⟩, step11013⟩, True.intro⟩, step11014⟩, True.intro⟩, step11015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5551 : Forces 16 158 12 [1,3,0,0,0,11,5,0,7,0,9,0,10,6,2] [] Required := by
  refine collision 5 7 12 14 16 ?_
  decide +kernel

theorem step5552 : Forces 16 158 12 [1,3,0,0,0,0,5,11,7,0,9,0,10,6,2] [] Required := by
  refine collision 7 9 12 15 18 ?_
  decide +kernel

theorem step5553 : Forces 16 158 12 [1,3,0,0,0,0,5,0,7,11,9,0,10,6,2] [] Required := by
  refine collision 8 10 12 15 18 ?_
  decide +kernel

theorem step5554 : Forces 16 158 12 [1,3,0,0,0,0,5,0,7,0,9,11,10,6,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step2210 : Forces 16 158 11 [1,3,0,0,0,0,5,0,7,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step5547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5548⟩, step5549⟩, step5550⟩, step5551⟩, True.intro⟩, step5552⟩, True.intro⟩, step5553⟩, True.intro⟩, step5554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step988 : Forces 16 158 10 [1,3,0,0,0,0,5,0,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step2202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2203⟩, step2204⟩, step2205⟩, step2206⟩, True.intro⟩, step2207⟩, True.intro⟩, step2208⟩, True.intro⟩, step2209⟩, step2210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step989 : Forces 16 158 10 [1,3,0,0,0,0,5,0,7,0,0,9,0,6,2] [] Required := by
  refine priced 1000000 [(2924,p 0xf9ed61f7cf524c9883975513c718838c2),(2924,p 0xf9ed61f7cf524c9883955513c718838c2),(8772,p 0xf9ed61f7cd524c9683955513c718838c2),(40936,p 0xf9ed61f6cc524a94839344f2c518828c2),(5848,p 0xf9ed61f64c524a94839344f2c518828c2),(8771,p 0xf9ed61f64c524a94839344d2c518828c2),(29240,p 0xf9ed61964b524a9283913cb24418820c2),(11696,p 0xf9ed61964a524a9283913cb24418820c2),(11696,p 0x35ad2e529421081e294a1c318818c2)] ?_
  decide +kernel

theorem step2211 : Forces 16 158 11 [1,3,0,0,0,0,5,0,7,0,0,0,9,6,2] [10] Required := by
  refine priced 118 [(4,p 0x7df7cc524b9683954cf34618830c2),(4,p 0x7df6cc524b94839344f34518828c2),(4,p 0x7d95cb524a9283913cb24418820c2),(2,p 0x657294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step2212 : Forces 16 158 11 [1,3,10,0,0,0,5,0,7,0,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x32b94a5084206962108)] ?_
  decide +kernel

theorem step2213 : Forces 16 158 11 [1,3,0,10,0,0,5,0,7,0,0,0,9,6,2] [] Required := by
  refine priced 10001 [(187,p 0x3efbe7a925cb41cba641483c718838c2),(97,p 0x3efb662925cb41caa239482c518828c2),(232,p 0x3efb262925ca41c99e39482c518828c2),(257,p 0x3eeb25a9254a41c99e39482c518828c2),(303,p 0x3ecae5a9254941c89e294824418820c2),(17,p 0x36cae5a924c941c79a294824418820c2)] ?_
  decide +kernel

theorem step5555 : Forces 16 158 12 [1,3,0,0,10,0,5,0,7,0,0,0,9,6,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41ca92628f34618830c2),(4,p 0x3efb662925ca41c990628f34518828c2),(4,p 0x3ecae5a9254941c88e628b24418820c2),(2,p 0xcae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step5556 : Forces 16 158 12 [1,3,11,0,10,0,5,0,7,0,0,0,9,6,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step5557 : Forces 16 158 12 [1,3,0,11,10,0,5,0,7,0,0,0,9,6,2] [] Required := by
  refine priced 10003 [(38,p 0x1f7db31492e5a0e54a31449883c718838c2),(787,p 0x1f7db31492e520e4c8314398834518828c2),(25,p 0x1f6572d492e520e4c831439882c518828c2),(64,p 0x1f6572d492a520e44831439882c518828c2),(38,p 0xfb2b96a495250722398a24418820c2),(25,p 0xeb2b96a495250722398a24418820c2),(64,p 0xdb2b96a495250722398a24418820c2)] ?_
  decide +kernel

theorem step5558 : Forces 16 158 12 [1,3,0,0,10,11,5,0,7,0,0,0,9,6,2] [] Required := by
  refine priced 10000 [(321,p 0x1f7df3d492e5a0e29061482913c718838c2),(161,p 0x1f7db31492e520e250612828f2c518828c2),(80,p 0x1f7db31492a520e250612828f2c518828c2),(161,p 0x1f7d92d492a520e250612828f2c518828c2),(241,p 0x6d754a52499083891c318818c2),(281,p 0x657294a1084091c318818c2)] ?_
  decide +kernel

theorem step5559 : Forces 16 158 12 [1,3,0,0,10,0,5,11,7,0,0,0,9,6,2] [] Required := by
  refine priced 10003 [(92,p 0x1f7df3d4918a40b51ca94629334618830c2),(336,p 0x1f7db314916a40a51c992628f34518828c2),(122,p 0x1f7d92d4916a40a51c992628d2c518828c2),(337,p 0x1f7d92d4916a40a51c990628d2c518828c2),(30,p 0xfb2b94a48a52078c628b24318818c2),(31,p 0xdaea94a48a52068c628b1c318818c2),(214,p 0xcaea94a48a52068c628b1c318818c2),(31,p 0x65754a52468c628b1c318818c2),(153,p 0x65754a52468c62891c318818c2)] ?_
  decide +kernel

theorem step11016 : Forces 16 158 13 [1,3,0,0,10,0,5,0,7,11,0,0,9,6,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step11017 : Forces 16 158 13 [1,3,12,0,10,0,5,0,7,11,0,0,9,6,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step11018 : Forces 16 158 13 [1,3,0,12,10,0,5,0,7,11,0,0,9,6,2] [] Required := by
  refine priced 10001 [(46,p 0xfbe7ad43d692e5a0e5ca31449883c718838c2),(737,p 0xfbe6ad431692e520e4c8314398834518828c2),(139,p 0xfb25ad42d692e520e4c731439882c518828c2),(46,p 0xfb25ad42d692a520e44731439882c518828c2),(46,p 0x7d92d6a16b495250722398a24418820c2)] ?_
  decide +kernel

theorem step11019 : Forces 16 158 13 [1,3,0,0,10,12,5,0,7,11,0,0,9,6,2] [] Required := by
  refine collision 5 7 12 15 17 ?_
  decide +kernel

theorem step11020 : Forces 16 158 13 [1,3,0,0,10,0,5,12,7,11,0,0,9,6,2] [] Required := by
  refine collision 6 8 12 15 17 ?_
  decide +kernel

theorem step11021 : Forces 16 158 13 [1,3,0,0,10,0,5,0,7,11,12,0,9,6,2] [] Required := by
  refine priced 10004 [(29,p 0xf9ec58f6287b125cb41ca9262913c718838c2),(145,p 0xf9ec58f6286b125cb41ca9262913c718838c2),(29,p 0xf9ec58f6286b125cb41ca92628f3c718838c2),(609,p 0xf9ec58d62863125cb41c990628f2c518828c2),(405,p 0x631821080e63091c318818c2),(87,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step11022 : Forces 16 158 13 [1,3,0,0,10,0,5,0,7,11,0,12,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(209,p 0x64b5a85ad254941c88e628b24418820c2),(208,p 0x325ad44c941c78e628b1c318818c2),(208,p 0x5ad644841c78c62891c318818c2)] ?_
  decide +kernel

theorem step5560 : Forces 16 158 12 [1,3,0,0,10,0,5,0,7,11,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step11016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11017⟩, step11018⟩, True.intro⟩, step11019⟩, True.intro⟩, step11020⟩, True.intro⟩, True.intro⟩, step11021⟩, step11022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11023 : Forces 16 158 13 [1,3,0,0,10,0,5,0,7,0,11,0,9,6,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step11024 : Forces 16 158 13 [1,3,12,0,10,0,5,0,7,0,11,0,9,6,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step11025 : Forces 16 158 13 [1,3,0,12,10,0,5,0,7,0,11,0,9,6,2] [] Required := by
  refine priced 10001 [(46,p 0xf9ec59f3d492e5a0e5ca31449883c718838c2),(737,p 0xf9ec59b31492e520e4c8314398834518828c2),(139,p 0xf98c5972d492e520e4c731439882c518828c2),(46,p 0xf98c5972d492a520e44731439882c518828c2),(46,p 0x7cc62cb96a495250722398a24418820c2)] ?_
  decide +kernel

theorem step11026 : Forces 16 158 13 [1,3,0,0,10,12,5,0,7,0,11,0,9,6,2] [] Required := by
  refine collision 5 7 12 15 17 ?_
  decide +kernel

theorem step11027 : Forces 16 158 13 [1,3,0,0,10,0,5,12,7,0,11,0,9,6,2] [] Required := by
  refine collision 6 8 12 15 17 ?_
  decide +kernel

theorem step11028 : Forces 16 158 13 [1,3,0,0,10,0,5,0,7,12,11,0,9,6,2] [] Required := by
  refine priced 10004 [(29,p 0xf9ec58f6287b125cb41ca9262913c718838c2),(145,p 0xf9ec58f6286b125cb41ca9262913c718838c2),(29,p 0xf9ec58f6286b125cb41ca92628f3c718838c2),(609,p 0xf9ec58d62863125cb41c990628f2c518828c2),(405,p 0x631821080e63091c318818c2),(87,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step11029 : Forces 16 158 13 [1,3,0,0,10,0,5,0,7,0,11,12,9,6,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step5561 : Forces 16 158 12 [1,3,0,0,10,0,5,0,7,0,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step11023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11024⟩, step11025⟩, True.intro⟩, step11026⟩, True.intro⟩, step11027⟩, True.intro⟩, step11028⟩, True.intro⟩, step11029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5562 : Forces 16 158 12 [1,3,0,0,10,0,5,0,7,0,0,11,9,6,2] [] Required := by
  refine priced 9999 [(784,p 0xfb6629254a41c990628f2c518828c2),(392,p 0xcae5a9254941c88e628b24418820c2),(197,p 0xcae52924c841c78e62891c318818c2)] ?_
  decide +kernel

theorem step2214 : Forces 16 158 11 [1,3,0,0,10,0,5,0,7,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step5555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5556⟩, step5557⟩, True.intro⟩, step5558⟩, True.intro⟩, step5559⟩, True.intro⟩, step5560⟩, step5561⟩, step5562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2215 : Forces 16 158 11 [1,3,0,0,0,10,5,0,7,0,0,0,9,6,2] [] Required := by
  refine collision 5 7 12 14 15 ?_
  decide +kernel

theorem step2216 : Forces 16 158 11 [1,3,0,0,0,0,5,10,7,0,0,0,9,6,2] [] Required := by
  refine collision 7 9 12 15 17 ?_
  decide +kernel

theorem step2217 : Forces 16 158 11 [1,3,0,0,0,0,5,0,7,10,0,0,9,6,2] [] Required := by
  refine collision 8 10 12 15 17 ?_
  decide +kernel

theorem step5563 : Forces 16 158 12 [1,3,0,0,0,0,5,0,7,0,10,0,9,6,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step5564 : Forces 16 158 12 [1,3,11,0,0,0,5,0,7,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step5565 : Forces 16 158 12 [1,3,0,11,0,0,5,0,7,0,10,0,9,6,2] [] Required := by
  refine priced 9998 [(107,p 0x1f3d8b3e7a925cb41cba641483c718838c2),(197,p 0x1f3d8b3662925cb41c9a2394834518828c2),(53,p 0x1f3d8b3662925cb41c9a239482c518828c2),(197,p 0x1f3d8b3662925ca41c9a239482c518828c2),(35,p 0x1f3d8b325a925ca41c9a239482c518828c2),(250,p 0x1f3d8b325a925ca41c99e39482c518828c2),(268,p 0x1b318b2e5a924c941c79a294824418820c2)] ?_
  decide +kernel

theorem step11030 : Forces 16 158 13 [1,3,0,0,11,0,5,0,7,0,10,0,9,6,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step11031 : Forces 16 158 13 [1,3,12,0,11,0,5,0,7,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step11032 : Forces 16 158 13 [1,3,0,12,11,0,5,0,7,0,10,0,9,6,2] [] Required := by
  refine priced 10001 [(46,p 0xf9ec59f3d492e5a0e5ca31449883c718838c2),(737,p 0xf9ec59b31492e520e4c8314398834518828c2),(139,p 0xf98c5972d492e520e4c731439882c518828c2),(46,p 0xf98c5972d492a520e44731439882c518828c2),(46,p 0x7cc62cb96a495250722398a24418820c2)] ?_
  decide +kernel

theorem step11033 : Forces 16 158 13 [1,3,0,0,11,12,5,0,7,0,10,0,9,6,2] [] Required := by
  refine collision 5 7 12 15 17 ?_
  decide +kernel

theorem step11034 : Forces 16 158 13 [1,3,0,0,11,0,5,12,7,0,10,0,9,6,2] [] Required := by
  refine collision 6 8 12 15 17 ?_
  decide +kernel

theorem step11035 : Forces 16 158 13 [1,3,0,0,11,0,5,0,7,12,10,0,9,6,2] [] Required := by
  refine priced 10004 [(29,p 0xf9ec58f6287b125cb41ca9262913c718838c2),(145,p 0xf9ec58f6286b125cb41ca9262913c718838c2),(29,p 0xf9ec58f6286b125cb41ca92628f3c718838c2),(609,p 0xf9ec58d62863125cb41c990628f2c518828c2),(405,p 0x631821080e63091c318818c2),(87,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step11036 : Forces 16 158 13 [1,3,0,0,11,0,5,0,7,0,10,12,9,6,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step5566 : Forces 16 158 12 [1,3,0,0,11,0,5,0,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step11030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11031⟩, step11032⟩, True.intro⟩, step11033⟩, True.intro⟩, step11034⟩, True.intro⟩, step11035⟩, True.intro⟩, step11036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5567 : Forces 16 158 12 [1,3,0,0,0,11,5,0,7,0,10,0,9,6,2] [] Required := by
  refine priced 10003 [(27,p 0x1f3d8b3e7a9264b41c5a0c5533c718838c2),(383,p 0x1f3d8b3e7a925cb41c5a0c4d13c718838c2),(492,p 0x1f358b2e5a924c941c4a0c3cb24418820c2),(82,p 0x1d318b2e5a924c941c420c3cb24418820c2),(136,p 0x18c615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step5568 : Forces 16 158 12 [1,3,0,0,0,0,5,11,7,0,10,0,9,6,2] [] Required := by
  refine priced 10000 [(614,p 0x1f3d8b3662922d4814a39344f2c518828c2),(273,p 0x1f3d8b325a92294814a39344f2c518828c2),(35,p 0x7cd62cb96a4913cb24418820c2),(34,p 0x7cc62cb96a48f3cb24318818c2),(409,p 0xc630b94a48f2c91c318818c2),(444,p 0x294a1e59218c6)] ?_
  decide +kernel

theorem step5569 : Forces 16 158 12 [1,3,0,0,0,0,5,0,7,11,10,0,9,6,2] [] Required := by
  refine priced 10008 [(50,p 0x1f3d8b1ec50f624c9683975533c718838c2),(249,p 0x1f3d8b1ec50f624b9683954cf3c718838c2),(398,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(149,p 0x6cc62c990838f34b24418820c2),(348,p 0xc630990838f2c91c318818c2)] ?_
  decide +kernel

theorem step5570 : Forces 16 158 12 [1,3,0,0,0,0,5,0,7,0,10,11,9,6,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step2218 : Forces 16 158 11 [1,3,0,0,0,0,5,0,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step5563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5564⟩, step5565⟩, step5566⟩, step5567⟩, True.intro⟩, step5568⟩, True.intro⟩, step5569⟩, True.intro⟩, step5570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2219 : Forces 16 158 11 [1,3,0,0,0,0,5,0,7,0,0,10,9,6,2] [] Required := by
  refine priced 10003 [(109,p 0x1f7cf524c96839554f3c718838c2),(543,p 0x1f6cc524b94839344f34518828c2),(435,p 0x195cb524a9283913cb24418820c2),(109,p 0x195ca524990838f3c91c318818c2)] ?_
  decide +kernel

theorem step990 : Forces 16 158 10 [1,3,0,0,0,0,5,0,7,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step2211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2212⟩, step2213⟩, step2214⟩, step2215⟩, True.intro⟩, step2216⟩, True.intro⟩, step2217⟩, step2218⟩, step2219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
