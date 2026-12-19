import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4326 : Forces 16 158 11 [1,3,0,0,0,0,9,0,0,6,0,0,8,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df3d6a32b9683954cf34618830c2),(4,p 0x7df356a32b94839344f34518828c2),(4,p 0x7d92d6a2ea9283913cb24418820c2),(2,p 0x64b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step4327 : Forces 16 158 11 [1,3,10,0,0,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 14 13 ?_
  decide +kernel

theorem step9335 : Forces 16 158 12 [1,3,0,10,0,0,9,0,0,6,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41caa6394834618830c2),(4,p 0x3ef9ab5195ca41c9a2394834518828c2),(4,p 0x3ec96b51754941c89e294824418820c2),(2,p 0xc96b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step9336 : Forces 16 158 12 [1,3,11,10,0,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step9337 : Forces 16 158 12 [1,3,0,10,11,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(77,p 0x1f7cf5a8dae5a0e54931441883c618830c2),(231,p 0x1f7cf5a8cae5a0e549314418834618830c2),(154,p 0x1f7ce5a8cae5a0e4c831439882c518828c2),(76,p 0x1f7cd5a8cae520e4c831439882c518828c2),(462,p 0x1f6cc5a8baa520e44731439882c518828c2)] ?_
  decide +kernel

theorem step9338 : Forces 16 158 12 [1,3,0,10,0,11,9,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0x1f7cf5a8cae5a0e290622394834618830c2),(555,p 0x1f64b5a8baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step15109 : Forces 16 158 13 [1,3,0,10,0,0,9,11,0,6,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8c96940b49caa6394834618830c2),(4,p 0x1f7cd5a8c96940a49c9a2394834518828c2),(4,p 0x1f64b5a8b94940949c89e294824418820c2),(2,p 0x325ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step15110 : Forces 16 158 13 [1,3,12,10,0,0,9,11,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step15111 : Forces 16 158 13 [1,3,0,10,12,0,9,11,0,6,0,0,8,5,2] [] Required := by
  refine priced 73 [(2,p 0xfbe7ad464b4a05a4e548314418834618830c2),(3,p 0xfbe6ad45cb4a0524e4c831439882c518828c2),(1,p 0xfb262d45cb4a0524e44731431882c518828c2),(1,p 0xfb262d45ca4a0524e44731431882c418820c2),(1,p 0xfb25ad45ca4a0524e447314318824418820c2)] ?_
  decide +kernel

theorem step15112 : Forces 16 158 13 [1,3,0,10,0,12,9,11,0,6,0,0,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0xfbe7ad464b4a05a4e292622414834618830c2),(555,p 0x7d92d6a2e525025271e294824418820c2)] ?_
  decide +kernel

theorem step15113 : Forces 16 158 13 [1,3,0,10,0,0,9,11,12,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(118,p 0xfbe7ad4316916b40b59caa2414834518828c2),(258,p 0xfbe7ad4316916b40b59caa239482c518828c2),(424,p 0x7db316a16b48b5a099e39482c518828c2),(424,p 0x3ec96b50b5a489e314824418820c2),(23,p 0x32b96b50b5a479a294824418820c2)] ?_
  decide +kernel

theorem step15114 : Forces 16 158 13 [1,3,0,10,0,0,9,11,0,6,12,0,8,5,2] [] Required := by
  refine priced 10004 [(233,p 0xf9ec58f628c96940b49caa2414834618830c2),(77,p 0xf9ec58f628c96940b49caa239482c518828c2),(310,p 0xf9ec58d628b96940b49c9a239482c518828c2),(233,p 0xf9ec58d628b96940a49c9a239482c518828c2),(542,p 0x631829291e294a1c318818c2)] ?_
  decide +kernel

theorem step15115 : Forces 16 158 13 [1,3,0,10,0,0,9,11,0,6,0,12,8,5,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step9339 : Forces 16 158 12 [1,3,0,10,0,0,9,11,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step15109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15110⟩, True.intro⟩, step15111⟩, step15112⟩, True.intro⟩, True.intro⟩, step15113⟩, True.intro⟩, step15114⟩, step15115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15116 : Forces 16 158 13 [1,3,0,10,0,0,9,0,11,6,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41caa6394834618830c2),(4,p 0x1f7cd5a862d25ca41c9a2394834518828c2),(4,p 0x1f64b5a85ad254941c89e294824418820c2),(2,p 0x325ad621081a294a1c318818c2)] ?_
  decide +kernel

theorem step15117 : Forces 16 158 13 [1,3,12,10,0,0,9,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step15118 : Forces 16 158 13 [1,3,0,10,12,0,9,0,11,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(333,p 0xfbe7ad435692e5a0e549314418834618830c2),(167,p 0xfbe6ad431692e520e4c831439882c518828c2),(167,p 0xfb662d42d692e520e44731439882c518828c2),(333,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step21011 : Forces 16 158 15 [1,3,0,10,0,12,9,0,11,6,0,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e290626394834618830c2),(4,p 0xfbe6ad431692e520e250622394834518828c2),(4,p 0xfb25ad42d692a4a0e21061e294824418820c2),(2,p 0xc96b588420294a1c318818c2)] ?_
  decide +kernel

theorem step21012 : Forces 16 158 15 [1,3,14,10,0,12,9,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step21013 : Forces 16 158 15 [1,3,0,10,14,12,9,0,11,6,0,0,8,5,2] [] Required := by
  refine priced 10003 [(256,p 0x7df3d6a1eb4972d0714830941442083c718838c2),(257,p 0x3ef9eb50c5a4b96838a4184a0a34618830c2),(513,p 0x1f64b5a85ad254941c420c24418820c2)] ?_
  decide +kernel

theorem step21014 : Forces 16 158 15 [1,3,0,10,0,12,9,14,11,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(417,p 0xfb662d42d691e394824418820c2),(416,p 0xfb662d42d691e314824418820c2),(417,p 0xfb25ad42d691e314824418820c2),(417,p 0xfb25ad42d691e294824418820c2),(1666,p 0xb5ac294a)] ?_
  decide +kernel

theorem step21015 : Forces 16 158 15 [1,3,0,10,0,12,9,0,11,6,14,0,8,5,2] [] Required := by
  refine priced 10000 [(308,p 0x7cf62c7b143d89325a0e2d062a41483c718838c2),(307,p 0x7cf62c7b1431892e5a0e290622394834518828c2),(770,p 0x18c608420294a1c318818c2),(307,p 0x4210)] ?_
  decide +kernel

theorem step21016 : Forces 16 158 15 [1,3,0,10,0,12,9,0,11,6,0,14,8,5,2] [] Required := by
  refine priced 40 [(1,p 0x3e6ad431692a520e25061e39482c518828c2),(1,p 0x3e6ad431692a520e25061e39482c418820c2),(4,p 0x365ad42d692a4a0e21061e314824418820c2),(4,p 0x294a)] ?_
  decide +kernel

theorem step18933 : Forces 16 158 14 [1,3,0,10,0,12,9,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21012⟩, True.intro⟩, step21013⟩, True.intro⟩, True.intro⟩, step21014⟩, True.intro⟩, True.intro⟩, step21015⟩, step21016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15119 : Forces 16 158 13 [1,3,0,10,0,12,9,0,11,6,0,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18933
  decide +kernel

theorem step15120 : Forces 16 158 13 [1,3,0,10,0,0,9,12,11,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(118,p 0xfbe7ad4316916b40b59caa2414834518828c2),(258,p 0xfbe7ad4316916b40b59caa239482c518828c2),(424,p 0x7db316a16b48b5a099e39482c518828c2),(424,p 0x3ec96b50b5a489e314824418820c2),(23,p 0x32b96b50b5a479a294824418820c2)] ?_
  decide +kernel

theorem step15121 : Forces 16 158 13 [1,3,0,10,0,0,9,0,11,6,12,0,8,5,2] [] Required := by
  refine priced 10005 [(597,p 0xf9ec58f6286b125cb41caa2394834618830c2),(75,p 0xf9ec58f62863125cb41caa239482c518828c2),(224,p 0x36631654941c79a294824418820c2),(820,p 0x421034529418c6)] ?_
  decide +kernel

theorem step15122 : Forces 16 158 13 [1,3,0,10,0,0,9,0,11,6,0,12,8,5,2] [] Required := by
  refine priced 9998 [(217,p 0x7cf5a862d25ca41caa2394834518828c2),(218,p 0x7cd5a862d254a41c89e39482c518828c2),(652,p 0x6cc5a85ad254a41c89e39482c418820c2),(217,p 0x64c5a85ad254a41c89e314824418820c2)] ?_
  decide +kernel

theorem step9340 : Forces 16 158 12 [1,3,0,10,0,0,9,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step15116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15117⟩, True.intro⟩, step15118⟩, step15119⟩, True.intro⟩, step15120⟩, True.intro⟩, True.intro⟩, step15121⟩, step15122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9341 : Forces 16 158 12 [1,3,0,10,0,0,9,0,0,6,11,0,8,5,2] [] Required := by
  refine priced 9998 [(611,p 0x1f3d8b1ec5195cb41caa2394834618830c2),(152,p 0x1f3d8b1cc5195cb41caa2394834518828c2),(153,p 0x18c61754841c796294824418820c2),(76,p 0x18c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step9342 : Forces 16 158 12 [1,3,0,10,0,0,9,0,0,6,0,11,8,5,2] [] Required := by
  refine priced 6 [(1,p 0xd98b51754941c89e314824418820c2)] ?_
  decide +kernel

theorem step4328 : Forces 16 158 11 [1,3,0,10,0,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step9335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9336⟩, True.intro⟩, step9337⟩, step9338⟩, True.intro⟩, step9339⟩, step9340⟩, True.intro⟩, step9341⟩, step9342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9343 : Forces 16 158 12 [1,3,0,0,10,0,9,0,0,6,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41ca92628f34618830c2),(4,p 0x3ef9ab5195ca41c990628f34518828c2),(4,p 0x3ec96b51754941c88e628b24418820c2),(2,p 0xc96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step9344 : Forces 16 158 12 [1,3,11,0,10,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step9345 : Forces 16 158 12 [1,3,0,11,10,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(77,p 0x1f7cf5a8dae5a0e54931441883c618830c2),(231,p 0x1f7cf5a8cae5a0e549314418834618830c2),(154,p 0x1f7ce5a8cae5a0e4c831439882c518828c2),(76,p 0x1f7cd5a8cae520e4c831439882c518828c2),(462,p 0x1f6cc5a8baa520e44731439882c518828c2)] ?_
  decide +kernel

theorem step9346 : Forces 16 158 12 [1,3,0,0,10,11,9,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 9996 [(214,p 0x1f7cf5a8dae5a0e29061482913c718838c2),(72,p 0x1f7cf5a8dae5a0e29061482913c618830c2),(285,p 0x1f7cf5a8dae5a0e29061282913c618830c2),(286,p 0x7d72d6a2a990838b1c318818c2),(429,p 0x6d72d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step9347 : Forces 16 158 12 [1,3,0,0,10,0,9,11,0,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f7cd5a8b96940a49c990628f2c518828c2),(834,p 0xdae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step15123 : Forces 16 158 13 [1,3,0,0,10,0,9,0,11,6,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step15124 : Forces 16 158 13 [1,3,12,0,10,0,9,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step21017 : Forces 16 158 15 [1,3,0,12,10,0,9,0,11,6,0,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e549314398834618830c2),(4,p 0xfbe6ad431692e520e4c8314398834518828c2),(4,p 0x7d92d6a16b495250722398a24418820c2),(2,p 0xc96b588420318c1c318818c2)] ?_
  decide +kernel

theorem step21018 : Forces 16 158 15 [1,3,14,12,10,0,9,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step21019 : Forces 16 158 15 [1,3,0,12,10,14,9,0,11,6,0,0,8,5,2] [] Required := by
  refine priced 80 [(4,p 0x7df3d6a1eb4972d0714830a4144a083c718838c2),(1,p 0x1f64b5a85ad254941c420c2c418820c2),(1,p 0xfb25ad42d692a4a0e2c418820c2),(1,p 0xfb25ad42d692a4a0e24418820c2)] ?_
  decide +kernel

theorem step21020 : Forces 16 158 15 [1,3,0,12,10,0,9,14,11,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(270,p 0x7df3d6a1ab48b5a05ace549314418834618830c2),(361,p 0x3ef9ab50b5a45ad04c831439882c518828c2),(180,p 0x3ed98b50b5a45ad044731431882c518828c2),(270,p 0x1f64b5a85ad244731431882c418820c2)] ?_
  decide +kernel

theorem step21021 : Forces 16 158 15 [1,3,0,12,10,0,9,0,11,6,14,0,8,5,2] [] Required := by
  refine priced 10000 [(339,p 0x7cf62c7b1435892e5a0e549314418834618830c2),(339,p 0x7cf62c7b1431892e5a0e548314398834518828c2),(847,p 0x18c608420318c1c318818c2),(339,p 0x8420318c)] ?_
  decide +kernel

theorem step21022 : Forces 16 158 15 [1,3,0,12,10,0,9,0,11,6,0,14,8,5,2] [] Required := by
  refine collision 3 5 11 13 22 ?_
  decide +kernel

theorem step18934 : Forces 16 158 14 [1,3,0,12,10,0,9,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21018⟩, True.intro⟩, True.intro⟩, step21019⟩, True.intro⟩, step21020⟩, True.intro⟩, True.intro⟩, step21021⟩, step21022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15125 : Forces 16 158 13 [1,3,0,12,10,0,9,0,11,6,0,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18934
  decide +kernel

theorem step15126 : Forces 16 158 13 [1,3,0,0,10,12,9,0,11,6,0,0,8,5,2] [] Required := by
  refine priced 9996 [(175,p 0xfbe7ad43d69325a0e2d061482913c718838c2),(351,p 0xfbe7ad439692e5a0e29061482913c718838c2),(351,p 0x1f5cb5a8a90838b1c318818c2),(351,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step15127 : Forces 16 158 13 [1,3,0,0,10,0,9,12,11,6,0,0,8,5,2] [] Required := by
  refine priced 125 [(2,p 0xfbe7ad4396918b40b59ca94629134618830c2),(4,p 0x7df356a18b48b5a0990628f2c518828c2),(3,p 0x7db316a16b48b5a0890628d2c518828c2),(2,p 0x3ec98b50b5a488e628d2c418820c2),(8,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step15128 : Forces 16 158 13 [1,3,0,0,10,0,9,0,11,6,12,0,8,5,2] [] Required := by
  refine priced 5002 [(207,p 0xf9ec58f6287b125cb41ca92628f34618830c2),(69,p 0xf9ec58d62863125cb41c990628f2c518828c2),(69,p 0xf9ec58d62863125ca41c98e628f2c518828c2),(172,p 0x631821080c63091c318818c2),(759,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step15129 : Forces 16 158 13 [1,3,0,0,10,0,9,0,11,6,0,12,8,5,2] [] Required := by
  refine priced 10004 [(273,p 0x7cf5a87ad264b41ca9462913c718838c2),(28,p 0x7cf5a86ad25cb41ca90628f2c518828c2),(409,p 0x6cc5a85ad254a41c88e628d2c418820c2),(356,p 0x64c5a85ad254941c78e628b24418820c2),(218,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step9348 : Forces 16 158 12 [1,3,0,0,10,0,9,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step15123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15124⟩, step15125⟩, True.intro⟩, step15126⟩, True.intro⟩, step15127⟩, True.intro⟩, True.intro⟩, step15128⟩, step15129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9349 : Forces 16 158 12 [1,3,0,0,10,0,9,0,0,6,11,0,8,5,2] [] Required := by
  refine priced 9999 [(606,p 0x1f3d8b1ec5195cb41ca92628f34618830c2),(121,p 0x1f3d8b1ec5195cb41c890628f2c518828c2),(364,p 0x631855121070c630b1c318818c2),(182,p 0x18c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step9350 : Forces 16 158 12 [1,3,0,0,10,0,9,0,0,6,0,11,8,5,2] [] Required := by
  refine priced 10002 [(108,p 0xf9eb5195ca41c990628f2c518828c2),(430,p 0xf9ab51954a41c990628f2c518828c2),(107,p 0xf9ab51954a41c990628d2c518828c2),(36,p 0xd98b51754a41c88e628d2c518828c2),(287,p 0xd98b51754a41c88e628d2c418820c2),(36,p 0xd98b51754941c88e628d2c418820c2),(537,p 0xb96b5154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step4329 : Forces 16 158 11 [1,3,0,0,10,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step9343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9344⟩, step9345⟩, True.intro⟩, step9346⟩, True.intro⟩, step9347⟩, step9348⟩, True.intro⟩, step9349⟩, step9350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9351 : Forces 16 158 12 [1,3,0,0,0,10,9,0,0,6,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41c520c4cf34618830c2),(4,p 0x3ef9ab5195ca41c4a0c44f34518828c2),(4,p 0x3ec96b51754941c420c3cb24418820c2),(2,p 0x192d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step9352 : Forces 16 158 12 [1,3,11,0,0,10,9,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step9353 : Forces 16 158 12 [1,3,0,11,0,10,9,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0x1f7cf5a8cae5a0e290622394834618830c2),(555,p 0x1f64b5a8baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9354 : Forces 16 158 12 [1,3,0,0,11,10,9,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 9996 [(214,p 0x1f7cf5a8dae5a0e29061482913c718838c2),(72,p 0x1f7cf5a8dae5a0e29061482913c618830c2),(285,p 0x1f7cf5a8dae5a0e29061282913c618830c2),(286,p 0x7d72d6a2a990838b1c318818c2),(429,p 0x6d72d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step9355 : Forces 16 158 12 [1,3,0,0,0,10,9,11,0,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(180,p 0x1f7cf5a8c96940b49c524c4d134618830c2),(90,p 0x1f7cf5a8c96940b49c524c45134618830c2),(271,p 0x1f7ce5a8b96940a49c524c44f2c518828c2),(450,p 0xfb262d45ca4a04a4e3cd24418820c2),(90,p 0xfb25ad454a4a04a4e3cb24418820c2),(360,p 0x195cb5a852523491c318818c2)] ?_
  decide +kernel

theorem step9356 : Forces 16 158 12 [1,3,0,0,0,10,9,0,11,6,0,0,8,5,2] [] Required := by
  refine priced 9996 [(333,p 0x1f7cf5a87ad264b41c5a0c5513c718838c2),(667,p 0x1f64c5a85ad254941c420c3cd24418820c2),(333,p 0x64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step9357 : Forces 16 158 12 [1,3,0,0,0,10,9,0,0,6,11,0,8,5,2] [] Required := by
  refine priced 10004 [(541,p 0x1f3d8b1ec5195cb41c520c4cf34618830c2),(180,p 0x1f3d8b1ec5195cb41c520c44f2c518828c2),(180,p 0xc630aa2420e2c91c318818c2),(450,p 0x318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step9358 : Forces 16 158 12 [1,3,0,0,0,10,9,0,0,6,0,11,8,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step4330 : Forces 16 158 11 [1,3,0,0,0,10,9,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step9351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9352⟩, step9353⟩, step9354⟩, True.intro⟩, True.intro⟩, step9355⟩, step9356⟩, True.intro⟩, step9357⟩, step9358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9359 : Forces 16 158 12 [1,3,0,0,0,0,9,10,0,6,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d281693954cf34618830c2),(4,p 0x3ef9ab5192d2814939344f34518828c2),(4,p 0x3ec96b51729281293913cb24418820c2),(2,p 0x192d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step9360 : Forces 16 158 12 [1,3,11,0,0,0,9,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step9361 : Forces 16 158 12 [1,3,0,11,0,0,9,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(278,p 0x1f7cf5a8c96940b49caa2414834618830c2),(416,p 0x1f7cd5a8b96940a49c9a239482c518828c2),(417,p 0x1f64b5a8b94940949c89e294824418820c2),(139,p 0xcae5ad45494a079629481c318818c2)] ?_
  decide +kernel

theorem step9362 : Forces 16 158 12 [1,3,0,0,11,0,9,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f7cd5a8b96940a49c990628f2c518828c2),(834,p 0xdae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step9363 : Forces 16 158 12 [1,3,0,0,0,11,9,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(345,p 0x1f7cf5a8c96940b49c524c4d134618830c2),(287,p 0x1f7ce5a8b96940a49c524c44f2c518828c2),(230,p 0xfb25ad45ca4a04a4e3cb24418820c2),(172,p 0xfb25ad454a4a04a4e3cb24418820c2),(58,p 0x6d72d6a2a4a503491c318818c2),(230,p 0x195cb5a84a522c91c318818c2)] ?_
  decide +kernel

theorem step9364 : Forces 16 158 12 [1,3,0,0,0,0,9,10,11,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(71,p 0x1f7cf5a86ad2316816b3954cf34618830c2),(286,p 0x1f7cf5a862d22d6816b3954cf34618830c2),(72,p 0x1f7cf5a862d22d6816b39544f2c518828c2),(785,p 0x7d92d6a16b4913cb24418820c2),(357,p 0x6572d6a1a59618c6)] ?_
  decide +kernel

theorem step9365 : Forces 16 158 12 [1,3,0,0,0,0,9,10,0,6,11,0,8,5,2] [] Required := by
  refine priced 10004 [(541,p 0x1f3d8b1ec5192d281693954cf34618830c2),(180,p 0x1f3d8b1ec5192d2816939544f2c518828c2),(90,p 0xc630a92940d2c91c318818c2),(540,p 0x318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step9366 : Forces 16 158 12 [1,3,0,0,0,0,9,10,0,6,0,11,8,5,2] [] Required := by
  refine collision 6 8 11 13 19 ?_
  decide +kernel

theorem step4331 : Forces 16 158 11 [1,3,0,0,0,0,9,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step9359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9360⟩, step9361⟩, step9362⟩, step9363⟩, True.intro⟩, True.intro⟩, step9364⟩, True.intro⟩, step9365⟩, step9366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9367 : Forces 16 158 12 [1,3,0,0,0,0,9,0,10,6,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4b9683954cf34618830c2),(4,p 0x3ef9ab50c5a4b94839344f34518828c2),(4,p 0x3ec96b50b5a4a9283913cb24418820c2),(2,p 0x192d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step9368 : Forces 16 158 12 [1,3,11,0,0,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step15130 : Forces 16 158 13 [1,3,0,11,0,0,9,0,10,6,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41caa6394834618830c2),(4,p 0x1f7cd5a862d25ca41c9a2394834518828c2),(4,p 0x1f64b5a85ad254941c89e294824418820c2),(2,p 0x325ad621081a294a1c318818c2)] ?_
  decide +kernel

theorem step15131 : Forces 16 158 13 [1,3,12,11,0,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step21023 : Forces 16 158 15 [1,3,0,11,12,0,9,0,10,6,0,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e549314398834618830c2),(4,p 0xfbe6ad431692e520e4c8314398834518828c2),(4,p 0x7d92d6a16b495250722398a24418820c2),(2,p 0xc96b588420318c1c318818c2)] ?_
  decide +kernel

theorem step21024 : Forces 16 158 15 [1,3,14,11,12,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7df3d6a1ab4992d072a498a20c40e61873083982),(28,p 0x7df3d6a18b4992d072a498a1cc40e61873083982),(15,p 0x7df3d6a18b4972d072a498a1cc40e61873083982),(36,p 0x7df3d6a18b4972d072a498a1cc40c61863083182),(12,p 0x7df3d6a18b4972d072a418a1cc40c61863083182),(43,p 0x7df356a18b4972d072a418a1cc40c61863083182),(130,p 0x7df356a18b497290726418a1cc40c61863083182),(24,p 0x7df356a18b497290726418a18c40c61863083182),(131,p 0x1f7cd5a862d25ca41c99062863103186),(185,p 0x7db316a16b495250722398a),(130,p 0x7d9316a16b495250722398a),(24,p 0x6d9316a16b495250722398a),(131,p 0x6d92d6a16b495250722398a),(370,p 0x36c96b51321071e318a),(1103,p 0xc96b588420318c)] ?_
  decide +kernel

theorem step21025 : Forces 16 158 15 [1,3,0,11,12,14,9,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step21026 : Forces 16 158 15 [1,3,0,11,12,0,9,14,10,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step21027 : Forces 16 158 15 [1,3,0,11,12,0,9,0,10,6,14,0,8,5,2] [] Required := by
  refine priced 10000 [(339,p 0x7cf62c7b1435892e5a0e549314418834618830c2),(339,p 0x7cf62c7b1431892e5a0e548314398834518828c2),(847,p 0x18c608420318c1c318818c2),(339,p 0x8420318c)] ?_
  decide +kernel

theorem step21028 : Forces 16 158 15 [1,3,0,11,12,0,9,0,10,6,0,14,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3e6ad431692a520e4c831439882c518828c2),(417,p 0x192d6a16b495250722398a24418820c2)] ?_
  decide +kernel

theorem step18935 : Forces 16 158 14 [1,3,0,11,12,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21024⟩, True.intro⟩, True.intro⟩, step21025⟩, True.intro⟩, step21026⟩, True.intro⟩, True.intro⟩, step21027⟩, step21028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15132 : Forces 16 158 13 [1,3,0,11,12,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18935
  decide +kernel

theorem step15133 : Forces 16 158 13 [1,3,0,11,0,12,9,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 10007 [(109,p 0xfbe7ad43d69325a0e2d062a41483c718838c2),(31,p 0xfbe7ad439692e5a0e29062641483c718838c2),(310,p 0xfbe7ad435692e5a0e290622394834618830c2),(651,p 0xfb25ad42d692a4a0e21061e314824418820c2),(93,p 0x32b96b508420294a1c318818c2)] ?_
  decide +kernel

theorem step15134 : Forces 16 158 13 [1,3,0,11,0,0,9,12,10,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(118,p 0xfbe7ad4316916b40b59caa2414834518828c2),(258,p 0xfbe7ad4316916b40b59caa239482c518828c2),(424,p 0x7db316a16b48b5a099e39482c518828c2),(424,p 0x3ec96b50b5a489e314824418820c2),(23,p 0x32b96b50b5a479a294824418820c2)] ?_
  decide +kernel

theorem step15135 : Forces 16 158 13 [1,3,0,11,0,0,9,0,10,6,12,0,8,5,2] [] Required := by
  refine priced 10005 [(597,p 0xf9ec58f6286b125cb41caa2394834618830c2),(75,p 0xf9ec58f62863125cb41caa239482c518828c2),(224,p 0x36631654941c79a294824418820c2),(820,p 0x421034529418c6)] ?_
  decide +kernel

theorem step15136 : Forces 16 158 13 [1,3,0,11,0,0,9,0,10,6,0,12,8,5,2] [] Required := by
  refine priced 9998 [(217,p 0x7cf5a862d25ca41caa2394834518828c2),(218,p 0x7cd5a862d254a41c89e39482c518828c2),(652,p 0x6cc5a85ad254a41c89e39482c418820c2),(217,p 0x64c5a85ad254a41c89e314824418820c2)] ?_
  decide +kernel

theorem step9369 : Forces 16 158 12 [1,3,0,11,0,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step15130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15131⟩, True.intro⟩, step15132⟩, step15133⟩, True.intro⟩, step15134⟩, True.intro⟩, True.intro⟩, step15135⟩, step15136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15137 : Forces 16 158 13 [1,3,0,0,11,0,9,0,10,6,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step15138 : Forces 16 158 13 [1,3,12,0,11,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step21029 : Forces 16 158 15 [1,3,0,12,11,0,9,0,10,6,0,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e549314398834618830c2),(4,p 0xfbe6ad431692e520e4c8314398834518828c2),(4,p 0x7d92d6a16b495250722398a24418820c2),(2,p 0xc96b588420318c1c318818c2)] ?_
  decide +kernel

theorem step21030 : Forces 16 158 15 [1,3,14,12,11,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7df3d6a1ab4992d072a498a20c40e61873083982),(28,p 0x7df3d6a18b4992d072a498a1cc40e61873083982),(15,p 0x7df3d6a18b4972d072a498a1cc40e61873083982),(36,p 0x7df3d6a18b4972d072a498a1cc40c61863083182),(12,p 0x7df3d6a18b4972d072a418a1cc40c61863083182),(43,p 0x7df356a18b4972d072a418a1cc40c61863083182),(130,p 0x7df356a18b497290726418a1cc40c61863083182),(24,p 0x7df356a18b497290726418a18c40c61863083182),(131,p 0x1f7cd5a862d25ca41c99062863103186),(185,p 0x7db316a16b495250722398a),(130,p 0x7d9316a16b495250722398a),(24,p 0x6d9316a16b495250722398a),(131,p 0x6d92d6a16b495250722398a),(370,p 0x36c96b51321071e318a),(1103,p 0xc96b588420318c)] ?_
  decide +kernel

theorem step21031 : Forces 16 158 15 [1,3,0,12,11,14,9,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step21032 : Forces 16 158 15 [1,3,0,12,11,0,9,14,10,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step21033 : Forces 16 158 15 [1,3,0,12,11,0,9,0,10,6,14,0,8,5,2] [] Required := by
  refine priced 10000 [(339,p 0x7cf62c7b1435892e5a0e549314418834618830c2),(339,p 0x7cf62c7b1431892e5a0e548314398834518828c2),(847,p 0x18c608420318c1c318818c2),(339,p 0x8420318c)] ?_
  decide +kernel

theorem step21034 : Forces 16 158 15 [1,3,0,12,11,0,9,0,10,6,0,14,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3e6ad431692a520e4c831439882c518828c2),(417,p 0x192d6a16b495250722398a24418820c2)] ?_
  decide +kernel

theorem step18936 : Forces 16 158 14 [1,3,0,12,11,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21030⟩, True.intro⟩, True.intro⟩, step21031⟩, True.intro⟩, step21032⟩, True.intro⟩, True.intro⟩, step21033⟩, step21034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15139 : Forces 16 158 13 [1,3,0,12,11,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18936
  decide +kernel

theorem step15140 : Forces 16 158 13 [1,3,0,0,11,12,9,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 10006 [(455,p 0xfbe7ad43d692e5a0e29061482913c618830c2),(454,p 0x7d92d6a16b495250710830d24418820c2),(455,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step15141 : Forces 16 158 13 [1,3,0,0,11,0,9,12,10,6,0,0,8,5,2] [] Required := by
  refine priced 125 [(2,p 0xfbe7ad4396918b40b59ca94629134618830c2),(4,p 0x7df356a18b48b5a0990628f2c518828c2),(3,p 0x7db316a16b48b5a0890628d2c518828c2),(2,p 0x3ec98b50b5a488e628d2c418820c2),(8,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step15142 : Forces 16 158 13 [1,3,0,0,11,0,9,0,10,6,12,0,8,5,2] [] Required := by
  refine priced 5002 [(207,p 0xf9ec58f6287b125cb41ca92628f34618830c2),(69,p 0xf9ec58d62863125cb41c990628f2c518828c2),(69,p 0xf9ec58d62863125ca41c98e628f2c518828c2),(172,p 0x631821080c63091c318818c2),(759,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step15143 : Forces 16 158 13 [1,3,0,0,11,0,9,0,10,6,0,12,8,5,2] [] Required := by
  refine priced 10004 [(273,p 0x7cf5a87ad264b41ca9462913c718838c2),(28,p 0x7cf5a86ad25cb41ca90628f2c518828c2),(409,p 0x6cc5a85ad254a41c88e628d2c418820c2),(356,p 0x64c5a85ad254941c78e628b24418820c2),(218,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step9370 : Forces 16 158 12 [1,3,0,0,11,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step15137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15138⟩, step15139⟩, True.intro⟩, step15140⟩, True.intro⟩, step15141⟩, True.intro⟩, True.intro⟩, step15142⟩, step15143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9371 : Forces 16 158 12 [1,3,0,0,0,11,9,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 10003 [(513,p 0x1f7cf5a86ad25cb41c520c4cf34618830c2),(513,p 0x1f64b5a85ad254941c420c3cd24418820c2),(256,p 0x64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step9372 : Forces 16 158 12 [1,3,0,0,0,0,9,11,10,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(71,p 0x1f7cf5a86ad2316816b3954cf34618830c2),(286,p 0x1f7cf5a862d22d6816b3954cf34618830c2),(72,p 0x1f7cf5a862d22d6816b39544f2c518828c2),(785,p 0x7d92d6a16b4913cb24418820c2),(357,p 0x6572d6a1a59618c6)] ?_
  decide +kernel

theorem step9373 : Forces 16 158 12 [1,3,0,0,0,0,9,0,10,6,11,0,8,5,2] [] Required := by
  refine priced 9997 [(357,p 0x1f3d8b1ec50f624b9683954cf34618830c2),(357,p 0x1f3d8b1ac50c624b9683933cf2c518828c2),(357,p 0x318c10840f2c91c318818c2),(1429,p 0x21081a59218c6)] ?_
  decide +kernel

theorem step9374 : Forces 16 158 12 [1,3,0,0,0,0,9,0,10,6,0,11,8,5,2] [] Required := by
  refine priced 10002 [(294,p 0xf9eb50f5a4c96839554f3c618830c2),(441,p 0xc98b50b5a4a9283913cd24418820c2),(147,p 0xc98b50b5a4a92838f3cd24418820c2),(442,p 0xc96b50b5a4a92838f3cb24418820c2),(147,p 0x6962108)] ?_
  decide +kernel

theorem step4332 : Forces 16 158 11 [1,3,0,0,0,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step9367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9368⟩, step9369⟩, step9370⟩, step9371⟩, True.intro⟩, step9372⟩, True.intro⟩, True.intro⟩, step9373⟩, step9374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4333 : Forces 16 158 11 [1,3,0,0,0,0,9,0,0,6,10,0,8,5,2] [] Required := by
  refine priced 10001 [(482,p 0x3e7b163d8a32b9683954cf34618830c2),(241,p 0x3e7b163d8a32b96839544f2c518828c2),(602,p 0xc630990840d2c91c318818c2),(241,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step4334 : Forces 16 158 11 [1,3,0,0,0,0,9,0,0,6,0,10,8,5,2] [] Required := by
  refine priced 10003 [(233,p 0x1f3d6a32b94839544f2c518828c2),(465,p 0x1b316a2ea9483913cd2c418820c2),(116,p 0x1b316a2ea9283913cd2c418820c2),(465,p 0x1b316a2ea9283913cd24418820c2),(349,p 0x172d6a2a890838f3cb1c318818c2)] ?_
  decide +kernel

theorem step1664 : Forces 16 158 10 [1,3,0,0,0,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step4326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4327⟩, step4328⟩, step4329⟩, step4330⟩, True.intro⟩, step4331⟩, step4332⟩, True.intro⟩, step4333⟩, step4334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
