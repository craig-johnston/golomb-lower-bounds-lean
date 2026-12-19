import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1001 : Forces 16 158 10 [1,3,0,0,0,0,5,0,0,0,7,0,0,6,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7cf62cfb2b9683954cf34618830c2),(4,p 0x1f7cf62cdb2b94839344f34518828c2),(4,p 0x1f7cc62cbaea9283913cb24418820c2),(2,p 0x1f318c2a990840d2c91c318818c2)] ?_
  decide +kernel

theorem step2247 : Forces 16 158 11 [1,3,9,0,0,0,5,0,0,0,7,0,0,6,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167d95cb41caa678c41862083102),(4,p 0xfbe7b166d95ca41c9a278c41852082902),(4,p 0xfbe63165d754941c89e58841842082102),(2,p 0xf98c6154c84206962108)] ?_
  decide +kernel

theorem step2248 : Forces 16 158 11 [1,3,9,10,0,0,5,0,0,0,7,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x7df3d8b36cae520e4d11ca40c51852882942),(1,p 0x3ec98c59755321071e314a)] ?_
  decide +kernel

theorem step2249 : Forces 16 158 11 [1,3,9,0,10,0,5,0,0,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(141,p 0x7df3d8b3ecae5a0e54931478c41862083102),(141,p 0x7df3d8b36cae5a0e4c931478c41852082902),(563,p 0x7df3d8b36cae520e4c831478c41852082902),(423,p 0x7cc630ba689083873182108)] ?_
  decide +kernel

theorem step2250 : Forces 16 158 11 [1,3,9,0,0,10,5,0,0,0,7,0,0,6,2] [] Required := by
  refine priced 10003 [(296,p 0x7df3d8b3edb25a0e2d062678e41872083902),(295,p 0x7df3d8b36cae520e25062278c41852082902),(197,p 0x7df358b32ba64a0e21061e58841842082102),(99,p 0x7db318b2eba64a0e21061e48841842082102),(147,p 0xf98c6154d12107162108),(345,p 0xe98c6154d12107162108),(148,p 0x3a63185532108162108)] ?_
  decide +kernel

theorem step2251 : Forces 16 158 11 [1,3,9,0,0,0,5,10,0,0,7,0,0,6,2] [] Required := by
  refine priced 10002 [(211,p 0x7df3d8b3ec96940b49caa678e41862083102),(421,p 0x7df3d8b36c96940b49c9a278c41852082902),(105,p 0x7df3d8b32c96940a49c9a278a41852082902),(105,p 0x7df358b32b92940949c89e58841842082102),(105,p 0x7df318b2eb92940949c89e58841842082102),(211,p 0x3e63185c94a47962108),(105,p 0x3e63185494a47962108)] ?_
  decide +kernel

theorem step5603 : Forces 16 158 12 [1,3,9,0,0,0,5,0,10,0,7,0,0,6,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41caa678c41862083102),(4,p 0x7df3d8b3662925ca41c9a278c41852082902),(4,p 0x7df318b2e5a9254941c89e58841842082102),(2,p 0x1f318c14a5084206962108)] ?_
  decide +kernel

theorem step5604 : Forces 16 158 12 [1,3,9,11,0,0,5,0,10,0,7,0,0,6,2] [] Required := by
  refine priced 9999 [(96,p 0x3ef9ec59f31492e5a0e5d320a40e51862883142),(160,p 0x3ef9ec59b31492e5a0e4d11ca40c51852882942),(417,p 0x3ef9ec59b31492e520e4d11ca40c51852882942),(160,p 0x3ef9ec59b31492e520e4d11ca40a51852882942),(129,p 0x7db318b2e5a924c941c89a2948),(128,p 0x1f64c62cb96a49321071e294a),(384,p 0xd6b4318c)] ?_
  decide +kernel

theorem step5605 : Forces 16 158 12 [1,3,9,0,11,0,5,0,10,0,7,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x3ef9ec59931492e520e4c831478a41852082902),(1,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step5606 : Forces 16 158 12 [1,3,9,0,0,11,5,0,10,0,7,0,0,6,2] [] Required := by
  refine priced 9998 [(298,p 0x3ef9ec59f3949325a0e2d062688e41872083902),(42,p 0x3ef9ec59f35492e5a0e29062678e41872083902),(128,p 0x3ef9ec59931492e520e25062278a41852082902),(362,p 0x3ef9ac5972d49264a0e21061e58841842082102),(191,p 0x3ee98c5972d49264a0e21061e58841842082102),(213,p 0x1f64c62cb94a49321071a2108)] ?_
  decide +kernel

theorem step5607 : Forces 16 158 12 [1,3,9,0,0,0,5,11,10,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(541,p 0x3ef9ec59b314916a40b51c9a278c41852082902),(270,p 0x3ef9ec599314916a40a51c9a278c41852082902),(90,p 0x1f7cf62cc96a48b52099e68a41842082102),(90,p 0xfb263165ca52479a2108),(360,p 0xf98c60b5287962108)] ?_
  decide +kernel

theorem step5608 : Forces 16 158 12 [1,3,9,0,0,0,5,0,10,11,7,0,0,6,2] [] Required := by
  refine priced 10001 [(351,p 0x3ef9ec58f6287b1264c41cba678e41872083902),(175,p 0x3ef9ec58d62863125ca41c99e68a41852082902),(527,p 0xfb6631654941c79e58841842082102),(175,p 0xf98c6084207962108),(351,p 0xd6b4294a)] ?_
  decide +kernel

theorem step5609 : Forces 16 158 12 [1,3,9,0,0,0,5,0,10,0,7,11,0,6,2] [] Required := by
  refine priced 10002 [(37,p 0x3e7b583dab3e729264c41cba688e41872083902),(748,p 0x3e7b583dab3662925ca41c9a278c41852082902),(94,p 0x3e7b583dab3662925ca41c9a258a41842082102),(18,p 0x3e7b583dab3262925ca41c9a258a41842082102),(94,p 0x3e7b583dab32629254941c99e58841842082102),(56,p 0x35ad14a51121071e294a)] ?_
  decide +kernel

theorem step5610 : Forces 16 158 12 [1,3,9,0,0,0,5,0,10,0,7,0,11,6,2] [] Required := by
  refine priced 33 [(3,p 0x1f358b2e5a924c941c89e58841842082102),(1,p 0x1f358b2e5a924c941c79e58841842082102),(2,p 0x1b318b2e5a924c941c79e58841842082102),(3,p 0x318c2e529244841c7962108)] ?_
  decide +kernel

theorem step2252 : Forces 16 158 11 [1,3,9,0,0,0,5,0,10,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step5603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step5604⟩, step5605⟩, step5606⟩, True.intro⟩, step5607⟩, True.intro⟩, step5608⟩, True.intro⟩, step5609⟩, step5610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2253 : Forces 16 158 11 [1,3,9,0,0,0,5,0,0,10,7,0,0,6,2] [] Required := by
  refine priced 25 [(1,p 0x7df3d8b1ec5195cb41caa278e41862083102),(1,p 0x7df3d8b1ac5195cb41c9a278a41852082902),(1,p 0xf98c61544841c7962108)] ?_
  decide +kernel

theorem step2254 : Forces 16 158 11 [1,3,9,0,0,0,5,0,0,0,7,10,0,6,2] [] Required := by
  refine priced 10002 [(211,p 0x7cf6b07b567d95cb41caa678e41862083102),(421,p 0x7cf6b07b566d95cb41c9a278c41852082902),(105,p 0x7cf6b07b566595ca41c9a278a41852082902),(105,p 0x7cf6b06b566574c941c89e58841842082102),(105,p 0x3e7b585d74c941c89e58841842082102),(211,p 0x7b5a5d344841c7962108),(105,p 0x1ed6954c84207962108)] ?_
  decide +kernel

theorem step2255 : Forces 16 158 11 [1,3,9,0,0,0,5,0,0,0,7,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x18c6154c84206962108)] ?_
  decide +kernel

theorem step1002 : Forces 16 158 10 [1,3,9,0,0,0,5,0,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step2247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step2248⟩, step2249⟩, step2250⟩, True.intro⟩, step2251⟩, step2252⟩, step2253⟩, True.intro⟩, step2254⟩, step2255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1003 : Forces 16 158 10 [1,3,0,9,0,0,5,0,0,0,7,0,0,6,2] [] Required := by
  refine priced 10002 [(345,p 0xfbe7b167d95cb41caa2394834618830c2),(575,p 0xfbe7b166575ca41c99e39482c518828c2),(114,p 0xfb663165d74c941c89a294824418820c2),(115,p 0x1cd6954c8420318c)] ?_
  decide +kernel

theorem step1004 : Forces 16 158 10 [1,3,0,0,9,0,5,0,0,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(253,p 0xfbe7b166d95cb41c992628f34518828c2),(633,p 0xfbe7b166d95ca41c990628f34518828c2),(253,p 0x3e63185d544841c78c62891c318818c2),(127,p 0x1ed6954c8420318c1c318818c2)] ?_
  decide +kernel

theorem step1005 : Forces 16 158 10 [1,3,0,0,0,9,5,0,0,0,7,0,0,6,2] [] Required := by
  refine priced 10003 [(85,p 0xfbe7b167dd64b41c5a0c4d13c718838c2),(327,p 0xfbe7b167db5cb41c5a0c4d13c718838c2),(351,p 0xfbe7b1665754941c4a0c3cd24418820c2),(37,p 0xfb663165d74c941c420c3cb24418820c2),(109,p 0xfb663165d54c841c420c34924418820c2),(193,p 0x7d9318b2eaa6420e3491c318818c2),(79,p 0x7cc630aa642102c91c318818c2),(24,p 0x94a418c6)] ?_
  decide +kernel

theorem step1006 : Forces 16 158 10 [1,3,0,0,0,0,5,9,0,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(163,p 0xfbe7b167d931281693954d13c618830c2),(93,p 0xfbe7b166d92d2816939544f2c518828c2),(139,p 0xfbe7b166d72d2814939344f2c518828c2),(163,p 0xfbe7b166572d2814939344f2c518828c2),(140,p 0xfbe7b166572d2814939344d2c518828c2),(69,p 0xfbe73166572d2814939344d2c518828c2),(140,p 0xfbe6316657292814939144b24418820c2),(163,p 0xfbe631665529281293913cb24418820c2),(209,p 0x7cc630b92948f2c91c318818c2)] ?_
  decide +kernel

theorem step2256 : Forces 16 158 11 [1,3,0,0,0,0,5,0,9,0,7,0,0,6,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b9683954cf34618830c2),(4,p 0xfbe7b166cc524b94839344f34518828c2),(4,p 0xfbe63165cb524a9283913cb24418820c2),(2,p 0x3e6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step5611 : Forces 16 158 12 [1,3,10,0,0,0,5,0,9,0,7,0,0,6,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41caa678c41862083102),(4,p 0x7df3d8b3662925ca41c9a278c41852082902),(4,p 0x7df318b2e5a9254941c89e58841842082102),(2,p 0x1f318c14a5084206962108)] ?_
  decide +kernel

theorem step5612 : Forces 16 158 12 [1,3,10,11,0,0,5,0,9,0,7,0,0,6,2] [] Required := by
  refine priced 9999 [(96,p 0x3ef9ec59f31492e5a0e5d320a40e51862883142),(160,p 0x3ef9ec59b31492e5a0e4d11ca40c51852882942),(417,p 0x3ef9ec59b31492e520e4d11ca40c51852882942),(160,p 0x3ef9ec59b31492e520e4d11ca40a51852882942),(129,p 0x7db318b2e5a924c941c89a2948),(128,p 0x1f64c62cb96a49321071e294a),(384,p 0xd6b4318c)] ?_
  decide +kernel

theorem step5613 : Forces 16 158 12 [1,3,10,0,11,0,5,0,9,0,7,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x3ef9ec59931492e520e4c831478a41852082902),(1,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step5614 : Forces 16 158 12 [1,3,10,0,0,11,5,0,9,0,7,0,0,6,2] [] Required := by
  refine priced 9998 [(298,p 0x3ef9ec59f3949325a0e2d062688e41872083902),(42,p 0x3ef9ec59f35492e5a0e29062678e41872083902),(128,p 0x3ef9ec59931492e520e25062278a41852082902),(362,p 0x3ef9ac5972d49264a0e21061e58841842082102),(191,p 0x3ee98c5972d49264a0e21061e58841842082102),(213,p 0x1f64c62cb94a49321071a2108)] ?_
  decide +kernel

theorem step5615 : Forces 16 158 12 [1,3,10,0,0,0,5,11,9,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(541,p 0x3ef9ec59b314916a40b51c9a278c41852082902),(270,p 0x3ef9ec599314916a40a51c9a278c41852082902),(90,p 0x1f7cf62cc96a48b52099e68a41842082102),(90,p 0xfb263165ca52479a2108),(360,p 0xf98c60b5287962108)] ?_
  decide +kernel

theorem step5616 : Forces 16 158 12 [1,3,10,0,0,0,5,0,9,11,7,0,0,6,2] [] Required := by
  refine priced 10001 [(351,p 0x3ef9ec58f6287b1264c41cba678e41872083902),(175,p 0x3ef9ec58d62863125ca41c99e68a41852082902),(527,p 0xfb6631654941c79e58841842082102),(175,p 0xf98c6084207962108),(351,p 0xd6b4294a)] ?_
  decide +kernel

theorem step5617 : Forces 16 158 12 [1,3,10,0,0,0,5,0,9,0,7,11,0,6,2] [] Required := by
  refine priced 10002 [(37,p 0x3e7b583dab3e729264c41cba688e41872083902),(748,p 0x3e7b583dab3662925ca41c9a278c41852082902),(94,p 0x3e7b583dab3662925ca41c9a258a41842082102),(18,p 0x3e7b583dab3262925ca41c9a258a41842082102),(94,p 0x3e7b583dab32629254941c99e58841842082102),(56,p 0x35ad14a51121071e294a)] ?_
  decide +kernel

theorem step5618 : Forces 16 158 12 [1,3,10,0,0,0,5,0,9,0,7,0,11,6,2] [] Required := by
  refine priced 9998 [(357,p 0x1f3d8b3662925cb41c9a278a41852082902),(357,p 0x1f3d8b3662925ca41c9a278a41852082902),(357,p 0x1b318b2e5a924c941c79e58841842082102),(1072,p 0x318c14a5084207962108)] ?_
  decide +kernel

theorem step2257 : Forces 16 158 11 [1,3,10,0,0,0,5,0,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step5611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step5612⟩, step5613⟩, step5614⟩, True.intro⟩, step5615⟩, True.intro⟩, step5616⟩, True.intro⟩, step5617⟩, step5618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2258 : Forces 16 158 11 [1,3,0,10,0,0,5,0,9,0,7,0,0,6,2] [] Required := by
  refine priced 10003 [(111,p 0x7df3d8b3e72925cb41cba641483c718838c2),(22,p 0x7df3d8b3e62925cb41cba641483c618830c2),(132,p 0x7df3d8b3e62925cb41caa239483c518828c2),(89,p 0x7df3d8b3e62925cb41caa2394834518828c2),(442,p 0x7df3d8b325a925ca41c99e39482c518828c2),(45,p 0x7df3d8b325a9254941c99e39482c418820c2),(177,p 0x7dd318b2e5a924c941c89e294824418820c2),(88,p 0x1f318c16a51121071e294a24318818c2)] ?_
  decide +kernel

theorem step2259 : Forces 16 158 11 [1,3,0,0,10,0,5,0,9,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(213,p 0x7df3d8b3e6a925cb41ca92628f3c718838c2),(213,p 0x7df3d8b3662925cb41c992628f34518828c2),(212,p 0x7df3d8b3662925cb41c992628f2c518828c2),(213,p 0x7df3d8b3662925ca41c990628f2c518828c2),(851,p 0xd6b418c6)] ?_
  decide +kernel

theorem step2260 : Forces 16 158 11 [1,3,0,0,0,10,5,0,9,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(147,p 0x7df3d8b3e7a9264c41c5a0c5513c718838c2),(221,p 0x7df3d8b3e6a925cb41c5a0c4d13c718838c2),(73,p 0x7df3d8b3662925cb41c520c4cf2c518828c2),(539,p 0x7df358b2e5a924c941c420c3cb24418820c2),(49,p 0x7db318b2e5a924c941c420c3cb24418820c2),(74,p 0x3e63182d4a22420e2c91c318818c2)] ?_
  decide +kernel

theorem step2261 : Forces 16 158 11 [1,3,0,0,0,0,5,10,9,0,7,0,0,6,2] [] Required := by
  refine priced 10002 [(108,p 0x7df3d8b3e6292314816a3974d13c618830c2),(107,p 0x7df3d8b3662922d4816a39344f34518828c2),(538,p 0x7df3d8b3662922d4814a39344f34518828c2),(107,p 0x7df3d8b325a922d4814a39344d2c418820c2),(430,p 0x1f318c16a50f2c91c318818c2)] ?_
  decide +kernel

theorem step2262 : Forces 16 158 11 [1,3,0,0,0,0,5,0,9,10,7,0,0,6,2] [] Required := by
  refine priced 909 [(34,p 0x7df3d8b1ec50e624c9683974d13c718838c2),(28,p 0x7df3d8b1ac50c624b9683933cd2c518828c2),(10,p 0x1f64c62c992838f34b24418820c2),(8,p 0x1f64c62c990838f2c91c318818c2),(21,p 0x1f318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step2263 : Forces 16 158 11 [1,3,0,0,0,0,5,0,9,0,7,10,0,6,2] [] Required := by
  refine priced 10001 [(54,p 0x7cf6b07b567cf524d9883975513c718838c2),(70,p 0x7cf6b07b566cc524b9483934cf34518828c2),(643,p 0x7cf6b07b566cc524b94839344f34518828c2),(70,p 0x7cf6b07b566cc524a94839344b24418820c2),(7,p 0x7cf6b07b566cc524a9283933cb24418820c2),(70,p 0x7cf6b07b5664c524a9283933cb24418820c2),(101,p 0x3e7b585cb524a9283913cb24418820c2)] ?_
  decide +kernel

theorem step5619 : Forces 16 158 12 [1,3,0,0,0,0,5,0,9,0,7,0,10,6,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step5620 : Forces 16 158 12 [1,3,11,0,0,0,5,0,9,0,7,0,10,6,2] [] Required := by
  refine priced 9998 [(357,p 0x1f3d8b3662925cb41c9a278a41852082902),(357,p 0x1f3d8b3662925ca41c9a278a41852082902),(357,p 0x1b318b2e5a924c941c79e58841842082102),(1072,p 0x318c14a5084207962108)] ?_
  decide +kernel

theorem step5621 : Forces 16 158 12 [1,3,0,11,0,0,5,0,9,0,7,0,10,6,2] [] Required := by
  refine priced 9998 [(107,p 0x1f3d8b3e7a925cb41cba641483c718838c2),(197,p 0x1f3d8b3662925cb41c9a2394834518828c2),(53,p 0x1f3d8b3662925cb41c9a239482c518828c2),(197,p 0x1f3d8b3662925ca41c9a239482c518828c2),(35,p 0x1f3d8b325a925ca41c9a239482c518828c2),(250,p 0x1f3d8b325a925ca41c99e39482c518828c2),(268,p 0x1b318b2e5a924c941c79a294824418820c2)] ?_
  decide +kernel

theorem step5622 : Forces 16 158 12 [1,3,0,0,11,0,5,0,9,0,7,0,10,6,2] [] Required := by
  refine priced 9998 [(156,p 0x1f3d8b3e6a925cb41ca92628f3c718838c2),(391,p 0x1f3d8b3662925cb41c992628f34518828c2),(312,p 0x1f3d8b3662925ca41c990628f2c518828c2),(79,p 0x318c2e529244841c78c62891c318818c2)] ?_
  decide +kernel

theorem step5623 : Forces 16 158 12 [1,3,0,0,0,11,5,0,9,0,7,0,10,6,2] [] Required := by
  refine collision 5 7 12 14 16 ?_
  decide +kernel

theorem step5624 : Forces 16 158 12 [1,3,0,0,0,0,5,11,9,0,7,0,10,6,2] [] Required := by
  refine collision 6 8 12 14 16 ?_
  decide +kernel

theorem step5625 : Forces 16 158 12 [1,3,0,0,0,0,5,0,9,11,7,0,10,6,2] [] Required := by
  refine collision 9 11 12 15 18 ?_
  decide +kernel

theorem step5626 : Forces 16 158 12 [1,3,0,0,0,0,5,0,9,0,7,11,10,6,2] [] Required := by
  refine collision 10 12 12 15 18 ?_
  decide +kernel

theorem step2264 : Forces 16 158 11 [1,3,0,0,0,0,5,0,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step5619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5620⟩, step5621⟩, step5622⟩, step5623⟩, True.intro⟩, step5624⟩, True.intro⟩, step5625⟩, True.intro⟩, step5626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1007 : Forces 16 158 10 [1,3,0,0,0,0,5,0,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step2256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2257⟩, step2258⟩, step2259⟩, step2260⟩, True.intro⟩, step2261⟩, True.intro⟩, step2262⟩, True.intro⟩, step2263⟩, step2264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1008 : Forces 16 158 10 [1,3,0,0,0,0,5,0,0,9,7,0,0,6,2] [] Required := by
  refine priced 10000 [(104,p 0xfbe7b163d8a3ec9683974d13c718838c2),(261,p 0xfbe7b163d8a32b9683954cf34618830c2),(260,p 0xfbe7b163d8a32b96839544f34518828c2),(156,p 0xfbe6b16318a2eb9483913cd2c518828c2),(209,p 0x1f318c26890838f2c924318818c2),(156,p 0x7cc630990840d2c91c318818c2)] ?_
  decide +kernel

theorem step1009 : Forces 16 158 10 [1,3,0,0,0,0,5,0,0,0,7,9,0,6,2] [] Required := by
  refine priced 10000 [(76,p 0xf9ed60f6acfb2b9483934cf34518828c2),(764,p 0xf9ed60f6acdb2b94839344f34518828c2),(76,p 0xf9ed60f6acdb2b94839344b24418820c2),(76,p 0xf9ed60f6accb2b9283933cb24418820c2),(77,p 0x5494a4318c1c318818c2)] ?_
  decide +kernel

theorem step1010 : Forces 16 158 10 [1,3,0,0,0,0,5,0,0,0,7,0,9,6,2] [] Required := by
  refine priced 9997 [(133,p 0x7cf62cfb6b9683974d13c718838c2),(267,p 0x7cf62cdb2b96839344f2c518828c2),(400,p 0x7cf62cdb2b94839344f2c518828c2),(133,p 0x7cd62cbae99283913cb24418820c2),(400,p 0x2a990840f2c91c318818c2)] ?_
  decide +kernel

theorem step653 : Forces 16 158 9 [1,3,0,0,0,0,5,0,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step1001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1002⟩, step1003⟩, step1004⟩, step1005⟩, True.intro⟩, step1006⟩, step1007⟩, step1008⟩, True.intro⟩, step1009⟩, step1010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431 : Forces 16 158 8 [1,3,0,0,0,0,5,0,0,0,7,0,0,6,2] [] Required := by
  refine advance 13 15 ?_ step653
  decide +kernel

theorem step432 : Forces 16 158 8 [1,3,0,0,0,0,5,0,0,0,0,7,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x1f3dac3efb2b9483954cf34618830c2),(371,p 0x1f3dac3ecb2a94839344d2c518828c2),(370,p 0x1f3dac32caea9283913cb24418820c2)] ?_
  decide +kernel

end Pure16L158
