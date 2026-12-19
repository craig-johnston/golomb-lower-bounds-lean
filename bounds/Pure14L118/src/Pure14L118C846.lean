import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38971 : Forces 14 118 11 [1,7,0,0,9,4,0,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step74207 : Forces 14 118 12 [1,7,10,0,9,4,0,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step74208 : Forces 14 118 12 [1,7,10,11,9,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step121614 : Forces 14 118 13 [1,7,10,0,9,4,11,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step121615 : Forces 14 118 13 [1,7,10,12,9,4,11,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step170781 : Forces 14 118 15 [1,7,10,0,9,4,11,12,0,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step170782 : Forces 14 118 15 [1,7,10,14,9,4,11,12,0,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step184142 : Forces 14 118 17 [1,7,10,0,9,4,11,12,14,6,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184143 : Forces 14 118 17 [1,7,10,16,9,4,11,12,14,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step184144 : Forces 14 118 17 [1,7,10,0,9,4,11,12,14,6,16,3,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step179316 : Forces 14 118 16 [1,7,10,0,9,4,11,12,14,6,0,3,2] [] Required := by
  refine splitGap ?_ step184142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170783 : Forces 14 118 15 [1,7,10,0,9,4,11,12,14,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step179316
  decide +kernel

theorem step170784 : Forces 14 118 15 [1,7,10,0,9,4,11,12,0,6,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step154926 : Forces 14 118 14 [1,7,10,0,9,4,11,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step170781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170783⟩, True.intro⟩, step170784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121616 : Forces 14 118 13 [1,7,10,0,9,4,11,12,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step154926
  decide +kernel

theorem step121617 : Forces 14 118 13 [1,7,10,0,9,4,11,0,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step121618 : Forces 14 118 13 [1,7,10,0,9,4,11,0,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74209 : Forces 14 118 12 [1,7,10,0,9,4,11,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121616⟩, step121617⟩, True.intro⟩, step121618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121619 : Forces 14 118 13 [1,7,10,0,9,4,0,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step121620 : Forces 14 118 13 [1,7,10,12,9,4,0,11,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step170785 : Forces 14 118 15 [1,7,10,0,9,4,12,11,0,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step170786 : Forces 14 118 15 [1,7,10,14,9,4,12,11,0,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step170787 : Forces 14 118 15 [1,7,10,0,9,4,12,11,14,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step170788 : Forces 14 118 15 [1,7,10,0,9,4,12,11,0,6,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step154927 : Forces 14 118 14 [1,7,10,0,9,4,12,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step170785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170787⟩, True.intro⟩, step170788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121621 : Forces 14 118 13 [1,7,10,0,9,4,12,11,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step154927
  decide +kernel

theorem step121622 : Forces 14 118 13 [1,7,10,0,9,4,0,11,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step121623 : Forces 14 118 13 [1,7,10,0,9,4,0,11,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74210 : Forces 14 118 12 [1,7,10,0,9,4,0,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121620⟩, True.intro⟩, True.intro⟩, step121621⟩, True.intro⟩, step121622⟩, True.intro⟩, step121623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74211 : Forces 14 118 12 [1,7,10,0,9,4,0,0,11,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step74212 : Forces 14 118 12 [1,7,10,0,9,4,0,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step38972 : Forces 14 118 11 [1,7,10,0,9,4,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74208⟩, True.intro⟩, True.intro⟩, step74209⟩, step74210⟩, step74211⟩, True.intro⟩, step74212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38973 : Forces 14 118 11 [1,7,0,10,9,4,0,0,0,6,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x6cd5a8db6a94730939441c834618830c2),(278,p 0x6cd5a8daea92730839441c834618830c2),(185,p 0x6cd5a8daa992730839439c834518828c2),(185,p 0x366ad455344839839ca24318818c2),(185,p 0x366ad455344739839ca24318818c2)] ?_
  decide +kernel

theorem step74213 : Forces 14 118 12 [1,7,0,0,9,4,10,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step121624 : Forces 14 118 13 [1,7,11,0,9,4,10,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step121625 : Forces 14 118 13 [1,7,11,12,9,4,10,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step179317 : Forces 14 118 16 [1,7,11,0,9,4,10,12,0,6,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step179318 : Forces 14 118 16 [1,7,11,15,9,4,10,12,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step184145 : Forces 14 118 17 [1,7,11,0,9,4,10,12,15,6,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184146 : Forces 14 118 17 [1,7,11,16,9,4,10,12,15,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 27 ?_
  decide +kernel

theorem step184147 : Forces 14 118 17 [1,7,11,0,9,4,10,12,15,6,16,3,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step179319 : Forces 14 118 16 [1,7,11,0,9,4,10,12,15,6,0,3,2] [] Required := by
  refine splitGap ?_ step184145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179320 : Forces 14 118 16 [1,7,11,0,9,4,10,12,0,6,15,3,2] [] Required := by
  refine collision 1 3 10 12 18 ?_
  decide +kernel

theorem step170789 : Forces 14 118 15 [1,7,11,0,9,4,10,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step179317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179319⟩, True.intro⟩, step179320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154928 : Forces 14 118 14 [1,7,11,0,9,4,10,12,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step170789
  decide +kernel

theorem step121626 : Forces 14 118 13 [1,7,11,0,9,4,10,12,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step154928
  decide +kernel

theorem step121627 : Forces 14 118 13 [1,7,11,0,9,4,10,0,12,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step121628 : Forces 14 118 13 [1,7,11,0,9,4,10,0,0,6,12,3,2] [] Required := by
  refine collision 4 7 9 13 23 ?_
  decide +kernel

theorem step74214 : Forces 14 118 12 [1,7,11,0,9,4,10,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121626⟩, step121627⟩, True.intro⟩, step121628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74215 : Forces 14 118 12 [1,7,0,11,9,4,10,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x366ad46d7290714830941442083c618830c2),(133,p 0x1b356a36a928389418420a34518828c2),(267,p 0x1b356a36a928389418420a2c418820c2),(400,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step74216 : Forces 14 118 12 [1,7,0,0,9,4,10,11,0,6,0,3,2] [] Required := by
  refine priced 9996 [(370,p 0x366ad46cd4a0524e29261492913c618830c2),(371,p 0xd9ab515292812938d24418820c2),(555,p 0x6cd5a8a94940d24318818c2)] ?_
  decide +kernel

theorem step121629 : Forces 14 118 13 [1,7,0,0,9,4,10,0,11,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step179321 : Forces 14 118 16 [1,7,12,0,9,4,10,0,11,6,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step179322 : Forces 14 118 16 [1,7,12,15,9,4,10,0,11,6,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a9483894184a0a)] ?_
  decide +kernel

theorem step184148 : Forces 14 118 17 [1,7,12,0,9,4,10,15,11,6,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184149 : Forces 14 118 17 [1,7,12,16,9,4,10,15,11,6,0,3,2] [] Required := by
  refine collision 0 4 6 9 36 ?_
  decide +kernel

theorem step184150 : Forces 14 118 17 [1,7,12,0,9,4,10,15,11,6,16,3,2] [] Required := by
  refine collision 1 3 10 12 19 ?_
  decide +kernel

theorem step179323 : Forces 14 118 16 [1,7,12,0,9,4,10,15,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step184148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179324 : Forces 14 118 16 [1,7,12,0,9,4,10,0,11,6,15,3,2] [] Required := by
  refine collision 0 3 10 13 20 ?_
  decide +kernel

theorem step170790 : Forces 14 118 15 [1,7,12,0,9,4,10,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step179321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179323⟩, True.intro⟩, True.intro⟩, step179324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154929 : Forces 14 118 14 [1,7,12,0,9,4,10,0,11,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step170790
  decide +kernel

theorem step121630 : Forces 14 118 13 [1,7,12,0,9,4,10,0,11,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step154929
  decide +kernel

theorem step121631 : Forces 14 118 13 [1,7,0,12,9,4,10,0,11,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a34418820c2)] ?_
  decide +kernel

theorem step121632 : Forces 14 118 13 [1,7,0,0,9,4,10,12,11,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step121633 : Forces 14 118 13 [1,7,0,0,9,4,10,0,11,6,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step74217 : Forces 14 118 12 [1,7,0,0,9,4,10,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step121629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121630⟩, step121631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121632⟩, True.intro⟩, True.intro⟩, step121633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74218 : Forces 14 118 12 [1,7,0,0,9,4,10,0,0,6,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38974 : Forces 14 118 11 [1,7,0,0,9,4,10,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74214⟩, step74215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74216⟩, step74217⟩, True.intro⟩, step74218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74219 : Forces 14 118 12 [1,7,0,0,9,4,0,10,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step121634 : Forces 14 118 13 [1,7,11,0,9,4,0,10,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step121635 : Forces 14 118 13 [1,7,11,12,9,4,0,10,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step121636 : Forces 14 118 13 [1,7,11,0,9,4,12,10,0,6,0,3,2] [] Required := by
  refine priced 10005 [(227,p 0x1b356a366a50292714930a49488e41862083102),(228,p 0x1b356a366250292714930949488e41862083102),(795,p 0xd9ab51529281a2106)] ?_
  decide +kernel

theorem step121637 : Forces 14 118 13 [1,7,11,0,9,4,0,10,12,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step121638 : Forces 14 118 13 [1,7,11,0,9,4,0,10,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step74220 : Forces 14 118 12 [1,7,11,0,9,4,0,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121635⟩, True.intro⟩, True.intro⟩, step121636⟩, True.intro⟩, step121637⟩, True.intro⟩, step121638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74221 : Forces 14 118 12 [1,7,0,11,9,4,0,10,0,6,0,3,2] [] Required := by
  refine priced 102 [(2,p 0x366ad46cd4a0a94730939441c83c618830c2),(3,p 0x366ad46cd4a0a94730939441c834618830c2),(6,p 0x1b356a2a525044839839ca24418820c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step74222 : Forces 14 118 12 [1,7,0,0,9,4,11,10,0,6,0,3,2] [] Required := by
  refine priced 9996 [(370,p 0x366ad46cd4a0524e29261492913c618830c2),(371,p 0xd9ab515292812938d24418820c2),(555,p 0x6cd5a8a94940d24318818c2)] ?_
  decide +kernel

theorem step74223 : Forces 14 118 12 [1,7,0,0,9,4,0,10,11,6,0,3,2] [] Required := by
  refine priced 10004 [(278,p 0x366ad435691ab41528e61272913c618830c2),(278,p 0x366ad435691ab41528e612728f34618830c2),(555,p 0xd9ab51120e60e728d24318818c2)] ?_
  decide +kernel

theorem step74224 : Forces 14 118 12 [1,7,0,0,9,4,0,10,0,6,11,3,2] [] Required := by
  refine priced 5 [(1,p 0xa94941120e60e728d24318818c2),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step38975 : Forces 14 118 11 [1,7,0,0,9,4,0,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74220⟩, step74221⟩, True.intro⟩, True.intro⟩, step74222⟩, True.intro⟩, step74223⟩, True.intro⟩, step74224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74225 : Forces 14 118 12 [1,7,0,0,9,4,0,0,10,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step121639 : Forces 14 118 13 [1,7,11,0,9,4,0,0,10,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step121640 : Forces 14 118 13 [1,7,11,12,9,4,0,0,10,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step121641 : Forces 14 118 13 [1,7,11,0,9,4,12,0,10,6,0,3,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step121642 : Forces 14 118 13 [1,7,11,0,9,4,0,12,10,6,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a2241cc1ce5162106)] ?_
  decide +kernel

theorem step121643 : Forces 14 118 13 [1,7,11,0,9,4,0,0,10,6,12,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step74226 : Forces 14 118 12 [1,7,11,0,9,4,0,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step121639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121640⟩, True.intro⟩, True.intro⟩, step121641⟩, step121642⟩, True.intro⟩, True.intro⟩, step121643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74227 : Forces 14 118 12 [1,7,0,11,9,4,0,0,10,6,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step121644 : Forces 14 118 13 [1,7,0,0,9,4,11,0,10,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step170791 : Forces 14 118 15 [1,7,12,0,9,4,11,0,10,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step170792 : Forces 14 118 15 [1,7,12,14,9,4,11,0,10,6,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a9483894184a0a)] ?_
  decide +kernel

theorem step170793 : Forces 14 118 15 [1,7,12,0,9,4,11,14,10,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step170794 : Forces 14 118 15 [1,7,12,0,9,4,11,0,10,6,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step154930 : Forces 14 118 14 [1,7,12,0,9,4,11,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step170791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170793⟩, True.intro⟩, True.intro⟩, step170794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121645 : Forces 14 118 13 [1,7,12,0,9,4,11,0,10,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step154930
  decide +kernel

theorem step121646 : Forces 14 118 13 [1,7,0,12,9,4,11,0,10,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a34418820c2)] ?_
  decide +kernel

theorem step121647 : Forces 14 118 13 [1,7,0,0,9,4,11,12,10,6,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x366ad435691ab4113c618830c2),(555,p 0xd9ab50d1c318818c2)] ?_
  decide +kernel

theorem step121648 : Forces 14 118 13 [1,7,0,0,9,4,11,0,10,6,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step74228 : Forces 14 118 12 [1,7,0,0,9,4,11,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step121644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121645⟩, step121646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121647⟩, True.intro⟩, True.intro⟩, step121648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74229 : Forces 14 118 12 [1,7,0,0,9,4,0,11,10,6,0,3,2] [] Required := by
  refine priced 10004 [(278,p 0x366ad435691ab41528e61272913c618830c2),(278,p 0x366ad435691ab41528e612728f34618830c2),(555,p 0xd9ab51120e60e728d24318818c2)] ?_
  decide +kernel

theorem step74230 : Forces 14 118 12 [1,7,0,0,9,4,0,0,10,6,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step38976 : Forces 14 118 11 [1,7,0,0,9,4,0,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step74225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74226⟩, step74227⟩, True.intro⟩, True.intro⟩, step74228⟩, step74229⟩, True.intro⟩, True.intro⟩, step74230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38977 : Forces 14 118 11 [1,7,0,0,9,4,0,0,0,6,10,3,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step20991 : Forces 14 118 10 [1,7,0,0,9,4,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step38971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38972⟩, step38973⟩, True.intro⟩, True.intro⟩, step38974⟩, step38975⟩, step38976⟩, True.intro⟩, step38977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38978 : Forces 14 118 11 [1,7,0,0,0,4,9,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step74231 : Forces 14 118 12 [1,7,10,0,0,4,9,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step121649 : Forces 14 118 13 [1,7,10,11,0,4,9,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step121650 : Forces 14 118 13 [1,7,10,11,12,4,9,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step121651 : Forces 14 118 13 [1,7,10,11,0,4,9,12,0,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step121652 : Forces 14 118 13 [1,7,10,11,0,4,9,0,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step121653 : Forces 14 118 13 [1,7,10,11,0,4,9,0,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74232 : Forces 14 118 12 [1,7,10,11,0,4,9,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121650⟩, True.intro⟩, True.intro⟩, step121651⟩, step121652⟩, True.intro⟩, step121653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121654 : Forces 14 118 13 [1,7,10,0,11,4,9,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step121655 : Forces 14 118 13 [1,7,10,12,11,4,9,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step170795 : Forces 14 118 15 [1,7,10,0,11,4,9,12,0,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step170796 : Forces 14 118 15 [1,7,10,14,11,4,9,12,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step184151 : Forces 14 118 17 [1,7,10,0,11,4,9,12,14,6,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184152 : Forces 14 118 17 [1,7,10,16,11,4,9,12,14,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step184153 : Forces 14 118 17 [1,7,10,0,11,4,9,12,14,6,16,3,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step179325 : Forces 14 118 16 [1,7,10,0,11,4,9,12,14,6,0,3,2] [] Required := by
  refine splitGap ?_ step184151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170797 : Forces 14 118 15 [1,7,10,0,11,4,9,12,14,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step179325
  decide +kernel

theorem step170798 : Forces 14 118 15 [1,7,10,0,11,4,9,12,0,6,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step154931 : Forces 14 118 14 [1,7,10,0,11,4,9,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step170795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170797⟩, True.intro⟩, step170798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121656 : Forces 14 118 13 [1,7,10,0,11,4,9,12,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154931
  decide +kernel

theorem step121657 : Forces 14 118 13 [1,7,10,0,11,4,9,0,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step121658 : Forces 14 118 13 [1,7,10,0,11,4,9,0,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74233 : Forces 14 118 12 [1,7,10,0,11,4,9,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121656⟩, step121657⟩, True.intro⟩, step121658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121659 : Forces 14 118 13 [1,7,10,0,0,4,9,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step121660 : Forces 14 118 13 [1,7,10,12,0,4,9,11,0,6,0,3,2] [] Required := by
  refine priced 5001 [(111,p 0x1b356a365250292714931120a40e51862883142),(667,p 0x1b356a2a525025271e3148),(444,p 0x4a52)] ?_
  decide +kernel

theorem step170799 : Forces 14 118 15 [1,7,10,0,12,4,9,11,0,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step170800 : Forces 14 118 15 [1,7,10,14,12,4,9,11,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step170801 : Forces 14 118 15 [1,7,10,0,12,4,9,11,14,6,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step170802 : Forces 14 118 15 [1,7,10,0,12,4,9,11,0,6,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step154932 : Forces 14 118 14 [1,7,10,0,12,4,9,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step170799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170801⟩, True.intro⟩, step170802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121661 : Forces 14 118 13 [1,7,10,0,12,4,9,11,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154932
  decide +kernel

theorem step121662 : Forces 14 118 13 [1,7,10,0,0,4,9,11,12,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step121663 : Forces 14 118 13 [1,7,10,0,0,4,9,11,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74234 : Forces 14 118 12 [1,7,10,0,0,4,9,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121660⟩, step121661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121662⟩, True.intro⟩, step121663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74235 : Forces 14 118 12 [1,7,10,0,0,4,9,0,11,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step74236 : Forces 14 118 12 [1,7,10,0,0,4,9,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step38979 : Forces 14 118 11 [1,7,10,0,0,4,9,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74232⟩, step74233⟩, True.intro⟩, True.intro⟩, step74234⟩, step74235⟩, True.intro⟩, step74236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74237 : Forces 14 118 12 [1,7,0,10,0,4,9,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step74238 : Forces 14 118 12 [1,7,11,10,0,4,9,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(541,p 0x366ad46d529071483111ca40c51852882942),(270,p 0x6cd5a8baa4a0e21061e3148),(270,p 0x6cd5a8aaa4a0e21061e3148),(270,p 0x6cd5a8aaa420e21061e3148)] ?_
  decide +kernel

theorem step74239 : Forces 14 118 12 [1,7,0,10,11,4,9,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x366ad46d7290714830941442083c618830c2),(133,p 0x1b356a36a928389418420a34518828c2),(267,p 0x1b356a36a928389418420a2c418820c2),(400,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step74240 : Forces 14 118 12 [1,7,0,10,0,4,9,11,0,6,0,3,2] [] Required := by
  refine priced 10001 [(238,p 0x366ad46cd4a0524e29262641483c618830c2),(159,p 0x366ad46ca4a0524e292622394834418820c2),(913,p 0x1b356a2a525025271e314824418820c2),(39,p 0xd9ab51525281e314824318818c2)] ?_
  decide +kernel

theorem step74241 : Forces 14 118 12 [1,7,0,10,0,4,9,0,11,6,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad435692a520e290622394834518828c2),(278,p 0x366ad435692a520e290622394834418820c2),(555,p 0x366ad435692a520e25061e394834418820c2)] ?_
  decide +kernel

theorem step74242 : Forces 14 118 12 [1,7,0,10,0,4,9,0,0,6,11,3,2] [] Required := by
  refine priced 10001 [(423,p 0xdaa4a0e25062239482c418820c2),(140,p 0xdaa4a0e21061e394824418820c2),(282,p 0xbaa4a0e21061e314824418820c2),(282,p 0xaaa4a0e21061e314824418820c2),(141,p 0xaa64a0e21061e314824418820c2),(281,p 0xaa6420e21061e314824318818c2),(282,p 0x1544841c394a1c318818c2)] ?_
  decide +kernel

theorem step38980 : Forces 14 118 11 [1,7,0,10,0,4,9,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74238⟩, True.intro⟩, step74239⟩, True.intro⟩, True.intro⟩, step74240⟩, step74241⟩, True.intro⟩, step74242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74243 : Forces 14 118 12 [1,7,0,0,10,4,9,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step121664 : Forces 14 118 13 [1,7,11,0,10,4,9,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step121665 : Forces 14 118 13 [1,7,11,12,10,4,9,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step179326 : Forces 14 118 16 [1,7,11,0,10,4,9,12,0,6,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step179327 : Forces 14 118 16 [1,7,11,15,10,4,9,12,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step179328 : Forces 14 118 16 [1,7,11,0,10,4,9,12,15,6,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step179329 : Forces 14 118 16 [1,7,11,0,10,4,9,12,0,6,15,3,2] [] Required := by
  refine collision 1 3 10 12 18 ?_
  decide +kernel

theorem step170803 : Forces 14 118 15 [1,7,11,0,10,4,9,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step179326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179328⟩, True.intro⟩, step179329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154933 : Forces 14 118 14 [1,7,11,0,10,4,9,12,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170803
  decide +kernel

theorem step121666 : Forces 14 118 13 [1,7,11,0,10,4,9,12,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step154933
  decide +kernel

theorem step121667 : Forces 14 118 13 [1,7,11,0,10,4,9,0,12,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step121668 : Forces 14 118 13 [1,7,11,0,10,4,9,0,0,6,12,3,2] [] Required := by
  refine collision 4 7 9 13 23 ?_
  decide +kernel

theorem step74244 : Forces 14 118 12 [1,7,11,0,10,4,9,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121666⟩, step121667⟩, True.intro⟩, step121668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74245 : Forces 14 118 12 [1,7,0,11,10,4,9,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x366ad46d7290714830941442083c618830c2),(133,p 0x1b356a36a928389418420a34518828c2),(267,p 0x1b356a36a928389418420a2c418820c2),(400,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step74246 : Forces 14 118 12 [1,7,0,0,10,4,9,11,0,6,0,3,2] [] Required := by
  refine priced 84 [(4,p 0x366ad46cd4a0524e29261492913c618830c2),(1,p 0xd9ab515292812938d24318818c2),(5,p 0x6cd5a8a92940d24318818c2)] ?_
  decide +kernel

theorem step74247 : Forces 14 118 12 [1,7,0,0,10,4,9,0,11,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e250610828f34418820c2)] ?_
  decide +kernel

theorem step74248 : Forces 14 118 12 [1,7,0,0,10,4,9,0,0,6,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38981 : Forces 14 118 11 [1,7,0,0,10,4,9,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74244⟩, step74245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74246⟩, step74247⟩, True.intro⟩, step74248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74249 : Forces 14 118 12 [1,7,0,0,0,4,9,10,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step74250 : Forces 14 118 12 [1,7,11,0,0,4,9,10,0,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step74251 : Forces 14 118 12 [1,7,0,11,0,4,9,10,0,6,0,3,2] [] Required := by
  refine priced 10001 [(238,p 0x366ad46cd4a0524e29262641483c618830c2),(159,p 0x366ad46ca4a0524e292622394834418820c2),(913,p 0x1b356a2a525025271e314824418820c2),(39,p 0xd9ab51525281e314824318818c2)] ?_
  decide +kernel

theorem step121669 : Forces 14 118 13 [1,7,0,0,11,4,9,10,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step121670 : Forces 14 118 13 [1,7,12,0,11,4,9,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step121671 : Forces 14 118 13 [1,7,0,12,11,4,9,10,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step121672 : Forces 14 118 13 [1,7,0,0,11,4,9,10,12,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step121673 : Forces 14 118 13 [1,7,0,0,11,4,9,10,0,6,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step74252 : Forces 14 118 12 [1,7,0,0,11,4,9,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step121669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121670⟩, step121671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121672⟩, True.intro⟩, step121673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74253 : Forces 14 118 12 [1,7,0,0,0,4,9,10,11,6,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x6cd5a86ad24cf34418820c2),(555,p 0x6cd5a86ad23cf2c418820c2),(556,p 0x529418c6)] ?_
  decide +kernel

theorem step74254 : Forces 14 118 12 [1,7,0,0,0,4,9,10,0,6,11,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x264a503491c318818c2),(3334,p 0x2529162108)] ?_
  decide +kernel

theorem step38982 : Forces 14 118 11 [1,7,0,0,0,4,9,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step74249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74250⟩, step74251⟩, step74252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74253⟩, True.intro⟩, step74254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38983 : Forces 14 118 11 [1,7,0,0,0,4,9,0,10,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c44f34418820c2)] ?_
  decide +kernel

theorem step38984 : Forces 14 118 11 [1,7,0,0,0,4,9,0,0,6,10,3,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step20992 : Forces 14 118 10 [1,7,0,0,0,4,9,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step38978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38979⟩, step38980⟩, step38981⟩, True.intro⟩, True.intro⟩, step38982⟩, step38983⟩, True.intro⟩, step38984⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
