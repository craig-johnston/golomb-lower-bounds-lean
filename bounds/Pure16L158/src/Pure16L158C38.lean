import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2778 : Forces 16 158 11 [1,3,0,0,6,0,8,0,0,0,0,0,9,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df7d95cb41ca92628f34618830c2),(4,p 0x7df6d95ca41c990628f34518828c2),(4,p 0x7d95d754941c88e628b24418820c2),(2,p 0x65755321080c63091c318818c2)] ?_
  decide +kernel

theorem step2779 : Forces 16 158 11 [1,3,10,0,6,0,8,0,0,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 14 14 ?_
  decide +kernel

theorem step2780 : Forces 16 158 11 [1,3,0,10,6,0,8,0,0,0,0,0,9,5,2] [] Required := by
  refine collision 3 5 12 15 16 ?_
  decide +kernel

theorem step2781 : Forces 16 158 11 [1,3,0,0,6,10,8,0,0,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 12 15 16 ?_
  decide +kernel

theorem step2782 : Forces 16 158 11 [1,3,0,0,6,0,8,10,0,0,0,0,9,5,2] [] Required := by
  refine priced 9999 [(476,p 0x3efb6b96940a49c990628f2c518828c2),(476,p 0x3efb2b96940a49c990628f2c518828c2),(477,p 0x1b5d75494a078c62891c318818c2)] ?_
  decide +kernel

theorem step6282 : Forces 16 158 12 [1,3,0,0,6,0,8,0,10,0,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41ca92628f34618830c2),(4,p 0x3efb662925ca41c990628f34518828c2),(4,p 0x3ecae5a9254941c88e628b24418820c2),(2,p 0xcae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step6283 : Forces 16 158 12 [1,3,11,0,6,0,8,0,10,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step6284 : Forces 16 158 12 [1,3,0,11,6,0,8,0,10,0,0,0,9,5,2] [] Required := by
  refine priced 49 [(4,p 0x1f7db31492e520e4c8314398834518828c2),(1,p 0x1f6572d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step6285 : Forces 16 158 12 [1,3,0,0,6,11,8,0,10,0,0,0,9,5,2] [] Required := by
  refine priced 10000 [(110,p 0x1f7df3d492e5a0e29061482913c718838c2),(110,p 0x1f7df35492e5a0e290612828f3c618830c2),(55,p 0x1f7db31492e520e250612828f34618830c2),(494,p 0x1f7db31492e520e250612828f34518828c2),(220,p 0x1b5d529491284091c318818c2),(220,p 0x195d529491284091c318818c2)] ?_
  decide +kernel

theorem step6286 : Forces 16 158 12 [1,3,0,0,6,0,8,11,10,0,0,0,9,5,2] [] Required := by
  refine priced 10001 [(286,p 0x1f7db314916a40a51c992628f2c518828c2),(381,p 0x1f7d92d4916a40a51c992628f2c518828c2),(285,p 0x1f7d92d4916a40a51c990628d2c518828c2),(96,p 0xfb2b94a48a52078c628b1c318818c2),(190,p 0x6575ca52478c628b1c318818c2),(191,p 0x657294a0c63091c318818c2)] ?_
  decide +kernel

theorem step11692 : Forces 16 158 13 [1,3,0,0,6,0,8,0,10,11,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step11693 : Forces 16 158 13 [1,3,12,0,6,0,8,0,10,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step11694 : Forces 16 158 13 [1,3,0,12,6,0,8,0,10,11,0,0,9,5,2] [] Required := by
  refine priced 10001 [(286,p 0xfbe7ad435692e5a0e549314418834618830c2),(143,p 0xfbe6ad431692e520e4c8314398834518828c2),(142,p 0xfbe6ad42d692e520e4c831439882c518828c2),(143,p 0xfb662d42d692e520e44731439882c518828c2),(286,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step11695 : Forces 16 158 13 [1,3,0,0,6,12,8,0,10,11,0,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0xfbe7ad431692e5a0e290612828f34618830c2),(666,p 0x1b2d6b12840b1c318818c2)] ?_
  decide +kernel

theorem step11696 : Forces 16 158 13 [1,3,0,0,6,0,8,12,10,11,0,0,9,5,2] [] Required := by
  refine priced 10002 [(541,p 0x7df356a18b48b5a0992628f2c518828c2),(360,p 0x7df316a16b48b5a0990628f2c518828c2),(180,p 0x1b5cb5a878c628b1c318818c2),(180,p 0x64b5ac78c628b1c318818c2),(271,p 0x192d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step17102 : Forces 16 158 14 [1,3,0,0,6,0,8,0,10,11,12,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17103 : Forces 16 158 14 [1,3,13,0,6,0,8,0,10,11,12,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17104 : Forces 16 158 14 [1,3,0,13,6,0,8,0,10,11,12,0,9,5,2] [] Required := by
  refine priced 10003 [(64,p 0x7cf62c7b143d89325a0e54a31449883c718838c2),(509,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(191,p 0x3e7b16318a2e520e4c831439882c518828c2),(319,p 0x1f318b2a4a0e44731431882c418820c2)] ?_
  decide +kernel

theorem step17105 : Forces 16 158 14 [1,3,0,0,6,13,8,0,10,11,12,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step17106 : Forces 16 158 14 [1,3,0,0,6,0,8,13,10,11,12,0,9,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step17107 : Forces 16 158 14 [1,3,0,0,6,0,8,0,10,11,12,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x5cb41ca92628f34618830c2),(4,p 0x5ca41c990628f34518828c2),(4,p 0x54941c88e628b24418820c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step11697 : Forces 16 158 13 [1,3,0,0,6,0,8,0,10,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step17102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17103⟩, step17104⟩, True.intro⟩, step17105⟩, True.intro⟩, step17106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11698 : Forces 16 158 13 [1,3,0,0,6,0,8,0,10,11,0,12,9,5,2] [] Required := by
  refine collision 8 10 11 13 21 ?_
  decide +kernel

theorem step6287 : Forces 16 158 12 [1,3,0,0,6,0,8,0,10,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step11692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11693⟩, step11694⟩, True.intro⟩, step11695⟩, True.intro⟩, step11696⟩, True.intro⟩, True.intro⟩, step11697⟩, step11698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11699 : Forces 16 158 13 [1,3,0,0,6,0,8,0,10,0,11,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step11700 : Forces 16 158 13 [1,3,12,0,6,0,8,0,10,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step11701 : Forces 16 158 13 [1,3,0,12,6,0,8,0,10,0,11,0,9,5,2] [] Required := by
  refine priced 9999 [(56,p 0xf9ec59f35492e5a0e54931441883c718838c2),(509,p 0xf9ec59b31492e520e4c8314398834518828c2),(339,p 0xf9ec5992d492e520e4c831439882c518828c2),(113,p 0xf98c5972d492a4a0e44731439882c518828c2),(56,p 0x14a508420318c)] ?_
  decide +kernel

theorem step11702 : Forces 16 158 13 [1,3,0,0,6,12,8,0,10,0,11,0,9,5,2] [] Required := by
  refine priced 49 [(1,p 0xf9ec59f35492e5a0e290612828f3c618830c2),(3,p 0xf9ec59b31492e520e250612828f34518828c2),(1,p 0x18c61529491284091c318818c2),(1,p 0x18c61529491084091c318818c2)] ?_
  decide +kernel

theorem step11703 : Forces 16 158 13 [1,3,0,0,6,0,8,12,10,0,11,0,9,5,2] [] Required := by
  refine priced 10005 [(163,p 0xf9ec59f354916a40b51c992628f2c518828c2),(406,p 0xf9ec5992d4916a40b51c992628f2c518828c2),(244,p 0xf9ec5992d4916a40a51c990628f2c518828c2),(163,p 0xf9ec5992d4916a40a51c990628d2c518828c2),(203,p 0x63185ca52478c628b1c318818c2),(203,p 0x18c60a528318c1c318818c2)] ?_
  decide +kernel

theorem step17108 : Forces 16 158 14 [1,3,0,0,6,0,8,0,10,12,11,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17109 : Forces 16 158 14 [1,3,13,0,6,0,8,0,10,12,11,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17110 : Forces 16 158 14 [1,3,0,13,6,0,8,0,10,12,11,0,9,5,2] [] Required := by
  refine priced 10003 [(64,p 0x7cf62c7b143d89325a0e54a31449883c718838c2),(509,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(191,p 0x3e7b16318a2e520e4c831439882c518828c2),(319,p 0x1f318b2a4a0e44731431882c418820c2)] ?_
  decide +kernel

theorem step17111 : Forces 16 158 14 [1,3,0,0,6,13,8,0,10,12,11,0,9,5,2] [] Required := by
  refine priced 10000 [(323,p 0x7cf62c7b1435892e5a0e290612829134618830c2),(322,p 0x7cf62c6b1431892e520e250612828f34518828c2),(968,p 0x358c12840b1c318818c2)] ?_
  decide +kernel

theorem step17112 : Forces 16 158 14 [1,3,0,0,6,0,8,13,10,12,11,0,9,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step17113 : Forces 16 158 14 [1,3,0,0,6,0,8,0,10,12,11,13,9,5,2] [] Required := by
  refine collision 8 10 11 13 22 ?_
  decide +kernel

theorem step11704 : Forces 16 158 13 [1,3,0,0,6,0,8,0,10,12,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step17108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17109⟩, step17110⟩, True.intro⟩, step17111⟩, True.intro⟩, step17112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11705 : Forces 16 158 13 [1,3,0,0,6,0,8,0,10,0,11,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step6288 : Forces 16 158 12 [1,3,0,0,6,0,8,0,10,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step11699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11700⟩, step11701⟩, True.intro⟩, step11702⟩, True.intro⟩, step11703⟩, True.intro⟩, step11704⟩, True.intro⟩, step11705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6289 : Forces 16 158 12 [1,3,0,0,6,0,8,0,10,0,0,11,9,5,2] [] Required := by
  refine priced 10000 [(787,p 0xfb662925ca41c990628f34518828c2),(158,p 0xcae5a9254941c88e628b24418820c2),(157,p 0xcae52924c941c78e628b1c318818c2),(158,p 0xbaa52924c841c78e62891c318818c2),(79,p 0x2e529421080c63091c318818c2)] ?_
  decide +kernel

theorem step2783 : Forces 16 158 11 [1,3,0,0,6,0,8,0,10,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step6282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6283⟩, step6284⟩, True.intro⟩, step6285⟩, True.intro⟩, step6286⟩, True.intro⟩, step6287⟩, step6288⟩, step6289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6290 : Forces 16 158 12 [1,3,0,0,6,0,8,0,0,10,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41ca92628f34618830c2),(4,p 0x3ef9ab5195ca41c990628f34518828c2),(4,p 0x3ec96b51754941c88e628b24418820c2),(2,p 0xc96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step6291 : Forces 16 158 12 [1,3,11,0,6,0,8,0,0,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step6292 : Forces 16 158 12 [1,3,0,11,6,0,8,0,0,10,0,0,9,5,2] [] Required := by
  refine priced 9999 [(208,p 0x1f7cf5a8dae5a0e549314418834618830c2),(417,p 0x1f7cd5a8cae520e4c8314398834518828c2),(69,p 0x1f6cc5a8bae520e44831439882c518828c2),(209,p 0x1f6cc5a8baa520e44831439882c518828c2),(69,p 0x1f6cc5a8baa520e44731431882c518828c2),(70,p 0x32b96b51544841c318c1c318818c2)] ?_
  decide +kernel

theorem step6293 : Forces 16 158 12 [1,3,0,0,6,11,8,0,0,10,0,0,9,5,2] [] Required := by
  refine priced 10004 [(165,p 0x1f7cf5a8fb25a0e29061482913c718838c2),(236,p 0x1f7cf5a8cae5a0e29061482913c718838c2),(189,p 0x1f7cf5a8cae5a0e290612828f34618830c2),(94,p 0xfae5ad4555210710830b24318818c2),(200,p 0x7d72d6a2a89083891c318818c2),(248,p 0x6d72d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step6294 : Forces 16 158 12 [1,3,0,0,6,0,8,11,0,10,0,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f7cd5a8b96940a49c990628f2c518828c2),(834,p 0xdae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step11706 : Forces 16 158 13 [1,3,0,0,6,0,8,0,11,10,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step11707 : Forces 16 158 13 [1,3,12,0,6,0,8,0,11,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step11708 : Forces 16 158 13 [1,3,0,12,6,0,8,0,11,10,0,0,9,5,2] [] Required := by
  refine priced 10001 [(286,p 0xfbe7ad435692e5a0e549314418834618830c2),(143,p 0xfbe6ad431692e520e4c8314398834518828c2),(142,p 0xfbe6ad42d692e520e4c831439882c518828c2),(143,p 0xfb662d42d692e520e44731439882c518828c2),(286,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step11709 : Forces 16 158 13 [1,3,0,0,6,12,8,0,11,10,0,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0xfbe7ad431692e5a0e290612828f34618830c2),(666,p 0x1b2d6b12840b1c318818c2)] ?_
  decide +kernel

theorem step11710 : Forces 16 158 13 [1,3,0,0,6,0,8,12,11,10,0,0,9,5,2] [] Required := by
  refine priced 10002 [(541,p 0x7df356a18b48b5a0992628f2c518828c2),(360,p 0x7df316a16b48b5a0990628f2c518828c2),(180,p 0x1b5cb5a878c628b1c318818c2),(180,p 0x64b5ac78c628b1c318818c2),(271,p 0x192d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step11711 : Forces 16 158 13 [1,3,0,0,6,0,8,0,11,10,12,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0xf9ec58d62863125ca41c990628f2c518828c2),(834,p 0x631844841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step11712 : Forces 16 158 13 [1,3,0,0,6,0,8,0,11,10,0,12,9,5,2] [] Required := by
  refine collision 8 10 11 13 21 ?_
  decide +kernel

theorem step6295 : Forces 16 158 12 [1,3,0,0,6,0,8,0,11,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step11706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11707⟩, step11708⟩, True.intro⟩, step11709⟩, True.intro⟩, step11710⟩, True.intro⟩, True.intro⟩, step11711⟩, step11712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6296 : Forces 16 158 12 [1,3,0,0,6,0,8,0,0,10,11,0,9,5,2] [] Required := by
  refine priced 9999 [(357,p 0x1f3d8b1ec5195cb41c992628f34618830c2),(357,p 0x1f3d8b1ec5195cb41c990628f34518828c2),(357,p 0x18c6154c841c78c628b1c318818c2),(358,p 0x18c61544841c68c628b1c318818c2)] ?_
  decide +kernel

theorem step6297 : Forces 16 158 12 [1,3,0,0,6,0,8,0,0,10,0,11,9,5,2] [] Required := by
  refine priced 10001 [(526,p 0xf9cb51954a41c990628f2c518828c2),(527,p 0xd98b51754a41c88e628d2c418820c2),(526,p 0xb96b5154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step2784 : Forces 16 158 11 [1,3,0,0,6,0,8,0,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step6290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6291⟩, step6292⟩, True.intro⟩, step6293⟩, True.intro⟩, step6294⟩, step6295⟩, True.intro⟩, step6296⟩, step6297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6298 : Forces 16 158 12 [1,3,0,0,6,0,8,0,0,0,10,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167d95cb41ca92628f34618830c2),(4,p 0x3e7b166d95ca41c990628f34518828c2),(4,p 0x3e63165d754941c88e628b24418820c2),(2,p 0x631855321080c63091c318818c2)] ?_
  decide +kernel

theorem step6299 : Forces 16 158 12 [1,3,11,0,6,0,8,0,0,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step6300 : Forces 16 158 12 [1,3,0,11,6,0,8,0,0,0,10,0,9,5,2] [] Required := by
  refine priced 3333 [(22,p 0x1f3d8b36cae5a0e4c931441883c618830c2),(243,p 0x1f3d8b36cae520e4c8314398834518828c2),(22,p 0x1f3d8b32bae520e4c8314398834518828c2),(44,p 0x1f318b2ebae520e44831439882c518828c2)] ?_
  decide +kernel

theorem step6301 : Forces 16 158 12 [1,3,0,0,6,11,8,0,0,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(398,p 0x1f3d8b3ecae5a0e290612828f34618830c2),(80,p 0x1f3d8b36cae520e250612828f34518828c2),(239,p 0x1f3d8b36cae520e250610828f34518828c2),(80,p 0x1f3d8b32bae520e250610828f2c518828c2),(79,p 0xd98c597553250710830b1c318818c2),(359,p 0x318c2a99084091c318818c2)] ?_
  decide +kernel

theorem step6302 : Forces 16 158 12 [1,3,0,0,6,0,8,11,0,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(114,p 0x1f3d8b3ec96940b49c992628f34518828c2),(795,p 0x1f3d8b36b96940a49c990628f2c518828c2),(284,p 0x18c6175494a078c628b1c318818c2),(227,p 0x63185c94a478c62891c318818c2),(57,p 0x63185494a4318c1c318818c2)] ?_
  decide +kernel

theorem step11713 : Forces 16 158 13 [1,3,0,0,6,0,8,0,11,0,10,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step11714 : Forces 16 158 13 [1,3,12,0,6,0,8,0,11,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step11715 : Forces 16 158 13 [1,3,0,12,6,0,8,0,11,0,10,0,9,5,2] [] Required := by
  refine priced 9999 [(56,p 0xf9ec59f35492e5a0e54931441883c718838c2),(509,p 0xf9ec59b31492e520e4c8314398834518828c2),(339,p 0xf9ec5992d492e520e4c831439882c518828c2),(113,p 0xf98c5972d492a4a0e44731439882c518828c2),(56,p 0x14a508420318c)] ?_
  decide +kernel

theorem step11716 : Forces 16 158 13 [1,3,0,0,6,12,8,0,11,0,10,0,9,5,2] [] Required := by
  refine priced 49 [(1,p 0xf9ec59f35492e5a0e290612828f3c618830c2),(3,p 0xf9ec59b31492e520e250612828f34518828c2),(1,p 0x18c61529491284091c318818c2),(1,p 0x18c61529491084091c318818c2)] ?_
  decide +kernel

theorem step11717 : Forces 16 158 13 [1,3,0,0,6,0,8,12,11,0,10,0,9,5,2] [] Required := by
  refine priced 10005 [(163,p 0xf9ec59f354916a40b51c992628f2c518828c2),(406,p 0xf9ec5992d4916a40b51c992628f2c518828c2),(244,p 0xf9ec5992d4916a40a51c990628f2c518828c2),(163,p 0xf9ec5992d4916a40a51c990628d2c518828c2),(203,p 0x63185ca52478c628b1c318818c2),(203,p 0x18c60a528318c1c318818c2)] ?_
  decide +kernel

theorem step11718 : Forces 16 158 13 [1,3,0,0,6,0,8,0,11,12,10,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0xf9ec58d62863125ca41c990628f2c518828c2),(834,p 0x631844841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step11719 : Forces 16 158 13 [1,3,0,0,6,0,8,0,11,0,10,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step6303 : Forces 16 158 12 [1,3,0,0,6,0,8,0,11,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step11713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11714⟩, step11715⟩, True.intro⟩, step11716⟩, True.intro⟩, step11717⟩, True.intro⟩, step11718⟩, True.intro⟩, step11719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6304 : Forces 16 158 12 [1,3,0,0,6,0,8,0,0,11,10,0,9,5,2] [] Required := by
  refine priced 9999 [(357,p 0x1f3d8b1ec5195cb41c992628f34618830c2),(357,p 0x1f3d8b1ec5195cb41c990628f34518828c2),(357,p 0x18c6154c841c78c628b1c318818c2),(358,p 0x18c61544841c68c628b1c318818c2)] ?_
  decide +kernel

theorem step6305 : Forces 16 158 12 [1,3,0,0,6,0,8,0,0,0,10,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7d95cb41ca92628f34618830c2),(4,p 0x6d95ca41c990628f34518828c2),(4,p 0x5d754941c88e628b24418820c2),(2,p 0x55321080c63091c318818c2)] ?_
  decide +kernel

theorem step2785 : Forces 16 158 11 [1,3,0,0,6,0,8,0,0,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step6298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6299⟩, step6300⟩, True.intro⟩, step6301⟩, True.intro⟩, step6302⟩, step6303⟩, step6304⟩, True.intro⟩, step6305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2786 : Forces 16 158 11 [1,3,0,0,6,0,8,0,0,0,0,10,9,5,2] [] Required := by
  refine priced 10004 [(66,p 0x1f7df64b41ca92628f2c518828c2),(854,p 0x1f6d754a41c990628f2c518828c2),(32,p 0x1b5d554941c88e628b1c318818c2),(197,p 0x195d54c841c88e628b1c318818c2),(33,p 0x195d54c841c78e62891c318818c2),(312,p 0x1755321080c63091c318818c2)] ?_
  decide +kernel

theorem step1238 : Forces 16 158 10 [1,3,0,0,6,0,8,0,0,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step2778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2779⟩, step2780⟩, True.intro⟩, step2781⟩, True.intro⟩, step2782⟩, step2783⟩, step2784⟩, step2785⟩, step2786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1239 : Forces 16 158 10 [1,3,0,0,6,0,0,8,0,0,0,0,0,5,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df7d92d282ea92628f34618830c2),(4,p 0x1f7df6d92d282a990628f34518828c2),(4,p 0x1f7d95d729282688e628b24418820c2),(2,p 0x1f6575494a478c63091c318818c2)] ?_
  decide +kernel

theorem step1240 : Forces 16 158 10 [1,3,9,0,6,0,0,8,0,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(165,p 0xfbefbec9694154c931478c41862083102),(248,p 0xfbefb6b9694154c831468c41852082902),(166,p 0xfbeeb2b9694154c831468c41852082902),(413,p 0xfbedb2b96941544831468a41852082902),(82,p 0x1f6575494a479a318a),(1075,p 0x6d95d525291e318c)] ?_
  decide +kernel

theorem step1241 : Forces 16 158 10 [1,3,0,9,6,0,0,8,0,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(74,p 0xfbefbec96941754a31441883c618830c2),(74,p 0xfbefbec969417549314398834618830c2),(74,p 0xfbefbec969415549314398834618830c2),(148,p 0xfbefbec9694154c9314398834618830c2),(519,p 0xfbefb2b9694154c831431882c518828c2),(74,p 0x7df65754a4a099e398a24318818c2),(148,p 0x7d95d55494a089a318a1c318818c2),(74,p 0xa52818c6)] ?_
  decide +kernel

theorem step1242 : Forces 16 158 10 [1,3,0,0,6,9,0,8,0,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(485,p 0xfbefbec96941728e612728f34618830c2),(242,p 0xfbefb6c96941528e612728f34618830c2),(121,p 0xfbecaaa9294111ce60e728b1c318818c2),(304,p 0x7d95d525290e73891c318818c2),(121,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step1243 : Forces 16 158 10 [1,3,0,0,6,0,9,8,0,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(221,p 0xfbefbec96940b49ca94629134618830c2),(664,p 0xfbefb2b96940a49c990628d2c518828c2),(88,p 0xfbefb2b94940a49c890628d2c518828c2),(45,p 0xfbecaea94940949c88e628b24318818c2),(88,p 0x7d95d525291e318a1c318818c2),(44,p 0xd98c60a528318c1c318818c2)] ?_
  decide +kernel

theorem step1244 : Forces 16 158 10 [1,3,0,0,6,0,0,8,9,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(101,p 0xfbefbe6a9231482ea94629134618830c2),(152,p 0xfbefb662922d482aa92628f34618830c2),(202,p 0xfbefb662922d482a992628d2c518828c2),(252,p 0xfbefb262922d482a990628d2c518828c2),(202,p 0xfbeeb25a922d482a990628d2c518828c2),(101,p 0x7db5d529492278c628b1c318818c2),(253,p 0x7d95d529491e68c628b1c318818c2)] ?_
  decide +kernel

theorem step2787 : Forces 16 158 11 [1,3,0,0,6,0,0,8,0,9,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5192d282ea92628f34618830c2),(4,p 0xfbef9ab5192d282a990628f34518828c2),(4,p 0xfbec96b51729282688e628b24418820c2),(2,p 0x3ec96b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step2788 : Forces 16 158 11 [1,3,10,0,6,0,0,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x7df7ce5a8c96941554931478c41862083102),(3,p 0x7df74c5a8b96941544831468a41852082902),(1,p 0x3ac96b5894a479a318a),(3,p 0xdb25ad625291e318c)] ?_
  decide +kernel

theorem step2789 : Forces 16 158 11 [1,3,0,10,6,0,0,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 82 [(1,p 0x7df7cd5a8c9694154c8314398834618830c2),(6,p 0x7df7cd5a8c9694154c8314398834518828c2),(1,p 0x7df64b5a8b9694154c8314398834518828c2)] ?_
  decide +kernel

theorem step2790 : Forces 16 158 11 [1,3,0,0,6,10,0,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(10,p 0x7df7cf5a8c98941728e614729134618830c2),(179,p 0x7df7cf5a8c96941728e612729134618830c2),(325,p 0x7df7cf5a8c96941528e612729134618830c2),(199,p 0x7df7cf5a8c96941528e612728f34618830c2),(10,p 0x7df7cd5a8c96941528e612728f34618830c2),(42,p 0x7df64b5a8a92941120e60e728b1c318818c2),(294,p 0xfb25ad65494a039ce1c318818c2),(105,p 0xe98c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step2791 : Forces 16 158 11 [1,3,0,0,6,0,10,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(157,p 0x7df7cf5a8c98940b49ca94629134618830c2),(92,p 0x7df7cf5a8c96940b49ca94629134618830c2),(435,p 0x7df7cd5a8b96940a49c990628d2c518828c2),(270,p 0x7df6cc5a8b94940a49c890628d2c518828c2),(36,p 0x7df64b5a8a94940949c88e628b1c318818c2),(93,p 0x3ecae5ad45494a078c62891c318818c2),(92,p 0xfb25ad625291a318a1c318818c2)] ?_
  decide +kernel

theorem step2792 : Forces 16 158 11 [1,3,0,0,6,0,0,8,10,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(256,p 0x7df7cf5a86ad231682ea94628f34618830c2),(65,p 0x7df7cf5a862d231682aa92628f34618830c2),(32,p 0x7df7cc5a862d22d682a990628d2c518828c2),(544,p 0x7df74c5a85ad22d682a990628d2c518828c2),(129,p 0x7dd2d6b2268c628b1c318818c2),(192,p 0x7d92d6b1e68c628b1c318818c2)] ?_
  decide +kernel

theorem step2793 : Forces 16 158 11 [1,3,0,0,6,0,0,8,0,9,10,0,0,5,2] [] Required := by
  refine priced 10002 [(45,p 0x7df3d8b1ec51931282ea92628f34618830c2),(535,p 0x7df3d8b1ec5192d282ea92628f34618830c2),(45,p 0x7df3d8b1ac5172d282e890628d2c518828c2),(134,p 0x7df3d8b1ac5172d282a890628d2c518828c2),(45,p 0x7df358b18c5172d282a890628d2c518828c2),(134,p 0x3e63185494a088c630b1c318818c2),(178,p 0xf98c6094a488c63091c318818c2)] ?_
  decide +kernel

theorem step2794 : Forces 16 158 11 [1,3,0,0,6,0,0,8,0,9,0,10,0,5,2] [] Required := by
  refine priced 10001 [(19,p 0x7cf6b0f9eb51931282ea94629134618830c2),(340,p 0x7cf6b0f9eb51931282aa92628f34618830c2),(62,p 0x7cf6b0f9ab5192d282a990628d2c518828c2),(235,p 0x7cf6b0f9ab5172d282a990628d2c518828c2),(239,p 0x7cf6b0d98b51729282a890628d2c518828c2),(163,p 0x7cf6b0c96b51529282688e628b24318818c2),(72,p 0x6b5a25291e318c1c318818c2)] ?_
  decide +kernel

theorem step6306 : Forces 16 158 12 [1,3,0,0,6,0,0,8,0,9,0,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282ea92628f34618830c2),(4,p 0x3ef9ab5192d282a990628f34518828c2),(4,p 0x3ec96b51729282688e628b24418820c2),(2,p 0xc96b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step6307 : Forces 16 158 12 [1,3,11,0,6,0,0,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step6308 : Forces 16 158 12 [1,3,0,11,6,0,0,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 3 5 12 15 17 ?_
  decide +kernel

theorem step6309 : Forces 16 158 12 [1,3,0,0,6,11,0,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 4 6 12 15 17 ?_
  decide +kernel

theorem step6310 : Forces 16 158 12 [1,3,0,0,6,0,11,8,0,9,0,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f7cd5a8b96940a49c990628f2c518828c2),(834,p 0xdae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step6311 : Forces 16 158 12 [1,3,0,0,6,0,0,8,11,9,0,0,10,5,2] [] Required := by
  refine priced 10000 [(280,p 0x1f7cf5a86ad231682ea94629134618830c2),(187,p 0x1f7cd5a862d22d682a990628f34518828c2),(187,p 0x1f74c5a85ad22d682a990628d2c518828c2),(94,p 0x1f64b5a85ad22d682a890628d2c518828c2),(747,p 0x6d72d6a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step6312 : Forces 16 158 12 [1,3,0,0,6,0,0,8,0,9,11,0,10,5,2] [] Required := by
  refine priced 10001 [(556,p 0x1f3d8b1ec5192d282ea92628f34618830c2),(277,p 0x1f3d8b18c5172d282a890628d2c518828c2),(139,p 0x63185494a088c63091c318818c2),(139,p 0x18c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step6313 : Forces 16 158 12 [1,3,0,0,6,0,0,8,0,9,0,11,10,5,2] [] Required := by
  refine priced 10003 [(278,p 0xf9eb5192d282aa92629134618830c2),(278,p 0xf9ab51729282a990628d2c518828c2),(277,p 0xf98b51729282a890628d2c518828c2),(186,p 0xc96b51529282288e628b1c318818c2),(370,p 0xc96b51529282268c628b1c318818c2)] ?_
  decide +kernel

theorem step2795 : Forces 16 158 11 [1,3,0,0,6,0,0,8,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step6306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6307⟩, step6308⟩, True.intro⟩, step6309⟩, step6310⟩, True.intro⟩, step6311⟩, True.intro⟩, step6312⟩, step6313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1245 : Forces 16 158 10 [1,3,0,0,6,0,0,8,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step2787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2788⟩, step2789⟩, True.intro⟩, step2790⟩, step2791⟩, True.intro⟩, step2792⟩, True.intro⟩, step2793⟩, step2794⟩, step2795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1246 : Forces 16 158 10 [1,3,0,0,6,0,0,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(532,p 0xfbe7b167d92d282e992628f34618830c2),(106,p 0xfbe7b166d92d282e992628f34518828c2),(213,p 0xfbe7b166572d282a990628d2c518828c2),(213,p 0x1ed69525291e318c1c318818c2),(213,p 0x94a439ce)] ?_
  decide +kernel

theorem step1247 : Forces 16 158 10 [1,3,0,0,6,0,0,8,0,0,0,9,0,5,2] [] Required := by
  refine priced 10002 [(354,p 0xf9ed61f7d931282aa92628f34618830c2),(105,p 0xf9ed61f6d92d282a992628d2c518828c2),(17,p 0xf9ed61f6d92d282a990628d2c518828c2),(64,p 0xf9ed61f6592d282a990628d2c518828c2),(40,p 0xf9ed61f65729282a990628d2c518828c2),(320,p 0xf9ed61d65729282a890628d2c518828c2),(17,p 0xf9ed619655292826890628b24318818c2),(145,p 0xf9ed6195d529282688e628b24318818c2),(64,p 0x1ad69525291e318c1c318818c2)] ?_
  decide +kernel

theorem step1248 : Forces 16 158 10 [1,3,0,0,6,0,0,8,0,0,0,0,9,5,2] [] Required := by
  refine priced 10000 [(278,p 0x7df7d92d282aa92629134618830c2),(555,p 0x7df6d72d282a990628d2c518828c2),(278,p 0x6d75d525282278c628b1c318818c2),(278,p 0x65755525282268c628b1c318818c2)] ?_
  decide +kernel

theorem step750 : Forces 16 158 9 [1,3,0,0,6,0,0,8,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step1239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1240⟩, step1241⟩, True.intro⟩, step1242⟩, step1243⟩, True.intro⟩, step1244⟩, step1245⟩, step1246⟩, step1247⟩, step1248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1249 : Forces 16 158 10 [1,3,0,0,6,0,0,0,8,0,0,0,0,5,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df7cc524baea92628f34618830c2),(4,p 0x1f7df6cc524baa990628f34518828c2),(4,p 0x1f7d95cb524aa688e628b24418820c2),(2,p 0x1f657294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step1250 : Forces 16 158 10 [1,3,9,0,6,0,0,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(288,p 0xfbefb662925d74c931478c41862083102),(97,p 0xfbefb262925d54c831468c41852082902),(192,p 0xfbedb25a9255544731468a41852082902),(385,p 0xfbedb25a9255344731468a41852082902),(96,p 0xfb2bae52924cf3463142108),(96,p 0x1b65754a52489e318c),(1634,p 0x6d95ca52889e318c),(193,p 0x6b5a5ca52839ce)] ?_
  decide +kernel

theorem step1251 : Forces 16 158 10 [1,3,0,9,6,0,0,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(228,p 0xfbefbe62925d7549314398834618830c2),(589,p 0xfbefb662925d54c8314398834518828c2),(20,p 0xfbebae5a9255544731431882c518828c2),(114,p 0xfbebae529255344731431882c518828c2),(19,p 0xfb2bae529255344731431882c518828c2)] ?_
  decide +kernel

theorem step1252 : Forces 16 158 10 [1,3,0,0,6,9,0,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(485,p 0xfbefbe62925d728e612728f34618830c2),(242,p 0xfbefb662925d528e612728f34618830c2),(121,p 0xfbecaa52924d11ce60e728b1c318818c2),(304,p 0x7d95ca52888e73891c318818c2),(121,p 0x6cc6304210)] ?_
  decide +kernel

theorem step2796 : Forces 16 158 11 [1,3,0,0,6,0,9,0,8,0,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925cb41ca92628f34618830c2),(4,p 0xfbefb662925ca41c990628f34518828c2),(4,p 0xfbecae5a9254941c88e628b24418820c2),(2,p 0x3ecae529421080c63091c318818c2)] ?_
  decide +kernel

end Pure16L158
