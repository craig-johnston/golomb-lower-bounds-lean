import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38485 : Forces 14 118 11 [1,6,0,0,8,4,0,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step72993 : Forces 14 118 12 [1,6,10,0,8,4,0,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step72994 : Forces 14 118 12 [1,6,10,11,8,4,0,0,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step72995 : Forces 14 118 12 [1,6,10,0,8,4,11,0,0,9,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step154034 : Forces 14 118 14 [1,6,10,0,8,4,0,11,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step154035 : Forces 14 118 14 [1,6,10,13,8,4,0,11,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step154036 : Forces 14 118 14 [1,6,10,0,8,4,13,11,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step170270 : Forces 14 118 15 [1,6,10,0,8,4,0,11,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170271 : Forces 14 118 15 [1,6,10,14,8,4,0,11,13,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step178982 : Forces 14 118 16 [1,6,10,0,8,4,14,11,13,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178983 : Forces 14 118 16 [1,6,10,15,8,4,14,11,13,9,0,3,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step178984 : Forces 14 118 16 [1,6,10,0,8,4,14,11,13,9,15,3,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step170272 : Forces 14 118 15 [1,6,10,0,8,4,14,11,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step178982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170273 : Forces 14 118 15 [1,6,10,0,8,4,0,11,13,9,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154037 : Forces 14 118 14 [1,6,10,0,8,4,0,11,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step170270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170271⟩, True.intro⟩, True.intro⟩, step170272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154038 : Forces 14 118 14 [1,6,10,0,8,4,0,11,0,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120100 : Forces 14 118 13 [1,6,10,0,8,4,0,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step154034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154035⟩, True.intro⟩, True.intro⟩, step154036⟩, True.intro⟩, step154037⟩, True.intro⟩, step154038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72996 : Forces 14 118 12 [1,6,10,0,8,4,0,11,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120100
  decide +kernel

theorem step154039 : Forces 14 118 14 [1,6,10,0,8,4,0,0,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step154040 : Forces 14 118 14 [1,6,10,13,8,4,0,0,11,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step154041 : Forces 14 118 14 [1,6,10,0,8,4,13,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step170274 : Forces 14 118 15 [1,6,10,0,8,4,0,13,11,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170275 : Forces 14 118 15 [1,6,10,14,8,4,0,13,11,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step178985 : Forces 14 118 16 [1,6,10,0,8,4,14,13,11,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178986 : Forces 14 118 16 [1,6,10,15,8,4,14,13,11,9,0,3,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step178987 : Forces 14 118 16 [1,6,10,0,8,4,14,13,11,9,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170276 : Forces 14 118 15 [1,6,10,0,8,4,14,13,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step178985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170277 : Forces 14 118 15 [1,6,10,0,8,4,0,13,11,9,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154042 : Forces 14 118 14 [1,6,10,0,8,4,0,13,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step170274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170275⟩, True.intro⟩, True.intro⟩, step170276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154043 : Forces 14 118 14 [1,6,10,0,8,4,0,0,11,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120101 : Forces 14 118 13 [1,6,10,0,8,4,0,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step154039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154040⟩, True.intro⟩, True.intro⟩, step154041⟩, step154042⟩, True.intro⟩, True.intro⟩, step154043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72997 : Forces 14 118 12 [1,6,10,0,8,4,0,0,11,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120101
  decide +kernel

theorem step72998 : Forces 14 118 12 [1,6,10,0,8,4,0,0,0,9,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38486 : Forces 14 118 11 [1,6,10,0,8,4,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step72993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72994⟩, True.intro⟩, True.intro⟩, step72995⟩, step72996⟩, step72997⟩, True.intro⟩, step72998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38487 : Forces 14 118 11 [1,6,0,10,8,4,0,0,0,9,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x6cd5a8db6a94730939441c834618830c2),(278,p 0x6cd5a8daea92730839441c834618830c2),(185,p 0x6cd5a8daa992730839439c834518828c2),(185,p 0x366ad455344839839ca24318818c2),(185,p 0x366ad455344739839ca24318818c2)] ?_
  decide +kernel

theorem step72999 : Forces 14 118 12 [1,6,0,0,8,4,10,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step154044 : Forces 14 118 14 [1,6,11,0,8,4,10,0,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step154045 : Forces 14 118 14 [1,6,11,13,8,4,10,0,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step154046 : Forces 14 118 14 [1,6,11,0,8,4,10,13,0,9,0,3,2] [] Required := by
  refine priced 3334 [(139,p 0x1b356a365250292714930949478e41862083102),(347,p 0xd9ab51525281a2106),(625,p 0x4a52)] ?_
  decide +kernel

theorem step154047 : Forces 14 118 14 [1,6,11,0,8,4,10,0,13,9,0,3,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step154048 : Forces 14 118 14 [1,6,11,0,8,4,10,0,0,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120102 : Forces 14 118 13 [1,6,11,0,8,4,10,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step154044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154046⟩, step154047⟩, True.intro⟩, step154048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73000 : Forces 14 118 12 [1,6,11,0,8,4,10,0,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120102
  decide +kernel

theorem step73001 : Forces 14 118 12 [1,6,0,11,8,4,10,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x366ad46d7290714830941442083c618830c2),(133,p 0x1b356a36a928389418420a34518828c2),(267,p 0x1b356a36a928389418420a2c418820c2),(400,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step154049 : Forces 14 118 14 [1,6,0,0,8,4,10,11,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step154050 : Forces 14 118 14 [1,6,13,0,8,4,10,11,0,9,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x1b356a365a50292714930949488e41862083102),(5,p 0xd9ab51525281a2106),(9,p 0x4a52)] ?_
  decide +kernel

theorem step154051 : Forces 14 118 14 [1,6,0,13,8,4,10,11,0,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step154052 : Forces 14 118 14 [1,6,0,0,8,4,10,11,13,9,0,3,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step154053 : Forces 14 118 14 [1,6,0,0,8,4,10,11,0,9,13,3,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step120103 : Forces 14 118 13 [1,6,0,0,8,4,10,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step154049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154050⟩, step154051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154052⟩, True.intro⟩, step154053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73002 : Forces 14 118 12 [1,6,0,0,8,4,10,11,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120103
  decide +kernel

theorem step154054 : Forces 14 118 14 [1,6,0,0,8,4,10,0,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step154055 : Forces 14 118 14 [1,6,13,0,8,4,10,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step154056 : Forces 14 118 14 [1,6,0,13,8,4,10,0,11,9,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1b356a1ab499290714830941442083c618830c2),(66,p 0xd9ab50d5a4a928389418420a34618830c2),(724,p 0xd9ab50d5a4a928389418420a34418820c2)] ?_
  decide +kernel

theorem step154057 : Forces 14 118 14 [1,6,0,0,8,4,10,13,11,9,0,3,2] [] Required := by
  refine priced 9997 [(588,p 0x366ad435691ab4113c618830c2),(588,p 0xd98b50b1c318818c2),(589,p 0x18c6)] ?_
  decide +kernel

theorem step154058 : Forces 14 118 14 [1,6,0,0,8,4,10,0,11,9,13,3,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step120104 : Forces 14 118 13 [1,6,0,0,8,4,10,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step154054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154055⟩, step154056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154057⟩, True.intro⟩, True.intro⟩, step154058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73003 : Forces 14 118 12 [1,6,0,0,8,4,10,0,11,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120104
  decide +kernel

theorem step73004 : Forces 14 118 12 [1,6,0,0,8,4,10,0,0,9,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38488 : Forces 14 118 11 [1,6,0,0,8,4,10,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step72999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73000⟩, step73001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73002⟩, step73003⟩, True.intro⟩, step73004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73005 : Forces 14 118 12 [1,6,0,0,8,4,0,10,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step154059 : Forces 14 118 14 [1,6,11,0,8,4,0,10,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step154060 : Forces 14 118 14 [1,6,11,13,8,4,0,10,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step154061 : Forces 14 118 14 [1,6,11,0,8,4,13,10,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step170278 : Forces 14 118 15 [1,6,11,0,8,4,0,10,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170279 : Forces 14 118 15 [1,6,11,14,8,4,0,10,13,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step170280 : Forces 14 118 15 [1,6,11,0,8,4,14,10,13,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step170281 : Forces 14 118 15 [1,6,11,0,8,4,0,10,13,9,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step154062 : Forces 14 118 14 [1,6,11,0,8,4,0,10,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step170278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170279⟩, True.intro⟩, True.intro⟩, step170280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154063 : Forces 14 118 14 [1,6,11,0,8,4,0,10,0,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120105 : Forces 14 118 13 [1,6,11,0,8,4,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step154059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154060⟩, True.intro⟩, True.intro⟩, step154061⟩, True.intro⟩, step154062⟩, True.intro⟩, step154063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73006 : Forces 14 118 12 [1,6,11,0,8,4,0,10,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120105
  decide +kernel

theorem step73007 : Forces 14 118 12 [1,6,0,11,8,4,0,10,0,9,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x366ad46cd4a0a94730939441c834618830c2),(555,p 0x1b356a2a4a5044839839ca24418820c2)] ?_
  decide +kernel

theorem step154064 : Forces 14 118 14 [1,6,0,0,8,4,11,10,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step170282 : Forces 14 118 15 [1,6,13,0,8,4,11,10,0,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step170283 : Forces 14 118 15 [1,6,13,14,8,4,11,10,0,9,0,3,2] [] Required := by
  refine collision 1 4 4 8 33 ?_
  decide +kernel

theorem step170284 : Forces 14 118 15 [1,6,13,0,8,4,11,10,14,9,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step170285 : Forces 14 118 15 [1,6,13,0,8,4,11,10,0,9,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step154065 : Forces 14 118 14 [1,6,13,0,8,4,11,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step170282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170284⟩, True.intro⟩, step170285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154066 : Forces 14 118 14 [1,6,0,13,8,4,11,10,0,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step154067 : Forces 14 118 14 [1,6,0,0,8,4,11,10,13,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step154068 : Forces 14 118 14 [1,6,0,0,8,4,11,10,0,9,13,3,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step120106 : Forces 14 118 13 [1,6,0,0,8,4,11,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step154064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154065⟩, step154066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154067⟩, True.intro⟩, step154068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73008 : Forces 14 118 12 [1,6,0,0,8,4,11,10,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120106
  decide +kernel

theorem step73009 : Forces 14 118 12 [1,6,0,0,8,4,0,10,11,9,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step73010 : Forces 14 118 12 [1,6,0,0,8,4,0,10,0,9,11,3,2] [] Required := by
  refine priced 10002 [(435,p 0xd9a941524e612728f34618830c2),(869,p 0xa9294111ce60e728d24318818c2),(435,p 0xa9294111ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step38489 : Forces 14 118 11 [1,6,0,0,8,4,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step73005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73006⟩, step73007⟩, True.intro⟩, True.intro⟩, step73008⟩, True.intro⟩, step73009⟩, True.intro⟩, step73010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73011 : Forces 14 118 12 [1,6,0,0,8,4,0,0,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step154069 : Forces 14 118 14 [1,6,11,0,8,4,0,0,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step154070 : Forces 14 118 14 [1,6,11,13,8,4,0,0,10,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step154071 : Forces 14 118 14 [1,6,11,0,8,4,13,0,10,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step170286 : Forces 14 118 15 [1,6,11,0,8,4,0,13,10,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170287 : Forces 14 118 15 [1,6,11,14,8,4,0,13,10,9,0,3,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step170288 : Forces 14 118 15 [1,6,11,0,8,4,14,13,10,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step170289 : Forces 14 118 15 [1,6,11,0,8,4,0,13,10,9,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step154072 : Forces 14 118 14 [1,6,11,0,8,4,0,13,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step170286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170287⟩, True.intro⟩, True.intro⟩, step170288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154073 : Forces 14 118 14 [1,6,11,0,8,4,0,0,10,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120107 : Forces 14 118 13 [1,6,11,0,8,4,0,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step154069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154070⟩, True.intro⟩, True.intro⟩, step154071⟩, step154072⟩, True.intro⟩, True.intro⟩, step154073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73012 : Forces 14 118 12 [1,6,11,0,8,4,0,0,10,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120107
  decide +kernel

theorem step73013 : Forces 14 118 12 [1,6,0,11,8,4,0,0,10,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step154074 : Forces 14 118 14 [1,6,0,0,8,4,11,0,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step154075 : Forces 14 118 14 [1,6,13,0,8,4,11,0,10,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step154076 : Forces 14 118 14 [1,6,0,13,8,4,11,0,10,9,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1b356a1ab499290714830941442083c618830c2),(66,p 0xd9ab50d5a4a928389418420a34618830c2),(724,p 0xd9ab50d5a4a928389418420a34418820c2)] ?_
  decide +kernel

theorem step154077 : Forces 14 118 14 [1,6,0,0,8,4,11,13,10,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step154078 : Forces 14 118 14 [1,6,0,0,8,4,11,0,10,9,13,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x13210710830d24318818c2),(1428,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step120108 : Forces 14 118 13 [1,6,0,0,8,4,11,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step154074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154075⟩, step154076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154077⟩, True.intro⟩, True.intro⟩, step154078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73014 : Forces 14 118 12 [1,6,0,0,8,4,11,0,10,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120108
  decide +kernel

theorem step73015 : Forces 14 118 12 [1,6,0,0,8,4,0,11,10,9,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step73016 : Forces 14 118 12 [1,6,0,0,8,4,0,0,10,9,11,3,2] [] Required := by
  refine priced 20 [(1,p 0x6d524e612728f34618830c2),(1,p 0x4d120e60e728d2c318818c2),(1,p 0x4d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step38490 : Forces 14 118 11 [1,6,0,0,8,4,0,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step73011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73012⟩, step73013⟩, True.intro⟩, True.intro⟩, step73014⟩, step73015⟩, True.intro⟩, True.intro⟩, step73016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38491 : Forces 14 118 11 [1,6,0,0,8,4,0,0,0,9,10,3,2] [] Required := by
  refine priced 9998 [(270,p 0x1b55320e610728f34518828c2),(811,p 0x195511ce60e728d24318818c2),(270,p 0x154d11ce60e728d1c318818c2),(811,p 0x154511ce60e728d1c318818c2),(270,p 0x2a88e738b1c318818c2)] ?_
  decide +kernel

theorem step20719 : Forces 14 118 10 [1,6,0,0,8,4,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step38485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38486⟩, step38487⟩, True.intro⟩, True.intro⟩, step38488⟩, step38489⟩, step38490⟩, True.intro⟩, step38491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20720 : Forces 14 118 10 [1,6,0,0,8,4,0,0,0,0,9,3,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step20721 : Forces 14 118 10 [1,6,0,0,0,4,8,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step38492 : Forces 14 118 11 [1,6,9,0,0,4,8,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e25062278c41852082902),(2,p 0xdb6aaa4a0e21061e68841842082102),(2,p 0x6d54d321071a2108)] ?_
  decide +kernel

theorem step38493 : Forces 14 118 11 [1,6,9,10,0,4,8,0,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xdb2aa6420e21061e3148),(1,p 0xdaaaa6420e21061a2948),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step38494 : Forces 14 118 11 [1,6,9,0,10,4,8,0,0,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6db6d5290712830941478e41862083102),(1,p 0x1b55344841c2908),(4,p 0x2eaa64210)] ?_
  decide +kernel

theorem step38495 : Forces 14 118 11 [1,6,9,0,0,4,8,10,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e25262268841842082102)] ?_
  decide +kernel

theorem step73017 : Forces 14 118 12 [1,6,9,0,0,4,8,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step154079 : Forces 14 118 14 [1,6,9,11,0,4,8,0,10,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step154080 : Forces 14 118 14 [1,6,9,11,13,4,8,0,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step154081 : Forces 14 118 14 [1,6,9,11,0,4,8,13,10,0,0,3,2] [] Required := by
  refine priced 10000 [(1333,p 0xdb6529229481e3148),(667,p 0x6d529491e3148)] ?_
  decide +kernel

theorem step170290 : Forces 14 118 15 [1,6,9,11,0,4,8,0,10,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170291 : Forces 14 118 15 [1,6,9,11,14,4,8,0,10,13,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step170292 : Forces 14 118 15 [1,6,9,11,0,4,8,14,10,13,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step170293 : Forces 14 118 15 [1,6,9,11,0,4,8,0,10,13,14,3,2] [] Required := by
  refine collision 0 4 9 11 27 ?_
  decide +kernel

theorem step154082 : Forces 14 118 14 [1,6,9,11,0,4,8,0,10,13,0,3,2] [] Required := by
  refine splitGap ?_ step170290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170291⟩, True.intro⟩, True.intro⟩, step170292⟩, True.intro⟩, True.intro⟩, step170293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154083 : Forces 14 118 14 [1,6,9,11,0,4,8,0,10,0,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120109 : Forces 14 118 13 [1,6,9,11,0,4,8,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step154079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154080⟩, True.intro⟩, True.intro⟩, step154081⟩, True.intro⟩, step154082⟩, step154083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73018 : Forces 14 118 12 [1,6,9,11,0,4,8,0,10,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120109
  decide +kernel

theorem step73019 : Forces 14 118 12 [1,6,9,0,11,4,8,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step73020 : Forces 14 118 12 [1,6,9,0,0,4,8,11,10,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x1b54a5246922106),(3334,p 0x294a162108)] ?_
  decide +kernel

theorem step154084 : Forces 14 118 14 [1,6,9,0,0,4,8,0,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step170294 : Forces 14 118 15 [1,6,9,13,0,4,8,0,10,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170295 : Forces 14 118 15 [1,6,9,13,14,4,8,0,10,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step170296 : Forces 14 118 15 [1,6,9,13,0,4,8,14,10,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step170297 : Forces 14 118 15 [1,6,9,13,0,4,8,0,10,11,14,3,2] [] Required := by
  refine collision 1 4 9 12 28 ?_
  decide +kernel

theorem step154085 : Forces 14 118 14 [1,6,9,13,0,4,8,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step170294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170295⟩, True.intro⟩, True.intro⟩, step170296⟩, True.intro⟩, True.intro⟩, step170297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154086 : Forces 14 118 14 [1,6,9,0,13,4,8,0,10,11,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step154087 : Forces 14 118 14 [1,6,9,0,0,4,8,13,10,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step154088 : Forces 14 118 14 [1,6,9,0,0,4,8,0,10,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120110 : Forces 14 118 13 [1,6,9,0,0,4,8,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step154084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154085⟩, step154086⟩, True.intro⟩, True.intro⟩, step154087⟩, True.intro⟩, True.intro⟩, step154088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73021 : Forces 14 118 12 [1,6,9,0,0,4,8,0,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120110
  decide +kernel

theorem step73022 : Forces 14 118 12 [1,6,9,0,0,4,8,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38496 : Forces 14 118 11 [1,6,9,0,0,4,8,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step73017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73018⟩, step73019⟩, True.intro⟩, True.intro⟩, step73020⟩, True.intro⟩, step73021⟩, step73022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73023 : Forces 14 118 12 [1,6,9,0,0,4,8,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step73024 : Forces 14 118 12 [1,6,9,11,0,4,8,0,0,10,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8aaa4a0e21061e3148),(834,p 0x6cd5a8aa6420e21061e3148),(1666,p 0x4c8420294a),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step73025 : Forces 14 118 12 [1,6,9,0,11,4,8,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step154089 : Forces 14 118 14 [1,6,9,0,0,4,8,11,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step154090 : Forces 14 118 14 [1,6,9,13,0,4,8,11,0,10,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step154091 : Forces 14 118 14 [1,6,9,0,13,4,8,11,0,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step154092 : Forces 14 118 14 [1,6,9,0,0,4,8,11,13,10,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step154093 : Forces 14 118 14 [1,6,9,0,0,4,8,11,0,10,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120111 : Forces 14 118 13 [1,6,9,0,0,4,8,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step154089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154090⟩, step154091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154092⟩, True.intro⟩, step154093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73026 : Forces 14 118 12 [1,6,9,0,0,4,8,11,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120111
  decide +kernel

theorem step154094 : Forces 14 118 14 [1,6,9,0,0,4,8,0,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step170298 : Forces 14 118 15 [1,6,9,13,0,4,8,0,11,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170299 : Forces 14 118 15 [1,6,9,13,14,4,8,0,11,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step170300 : Forces 14 118 15 [1,6,9,13,0,4,8,14,11,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step170301 : Forces 14 118 15 [1,6,9,13,0,4,8,0,11,10,14,3,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step154095 : Forces 14 118 14 [1,6,9,13,0,4,8,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step170298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170299⟩, True.intro⟩, True.intro⟩, step170300⟩, True.intro⟩, True.intro⟩, step170301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154096 : Forces 14 118 14 [1,6,9,0,13,4,8,0,11,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step154097 : Forces 14 118 14 [1,6,9,0,0,4,8,13,11,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step154098 : Forces 14 118 14 [1,6,9,0,0,4,8,0,11,10,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120112 : Forces 14 118 13 [1,6,9,0,0,4,8,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step154094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154095⟩, step154096⟩, True.intro⟩, True.intro⟩, step154097⟩, True.intro⟩, True.intro⟩, step154098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73027 : Forces 14 118 12 [1,6,9,0,0,4,8,0,11,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120112
  decide +kernel

theorem step73028 : Forces 14 118 12 [1,6,9,0,0,4,8,0,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38497 : Forces 14 118 11 [1,6,9,0,0,4,8,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step73023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73024⟩, step73025⟩, True.intro⟩, True.intro⟩, step73026⟩, step73027⟩, True.intro⟩, step73028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38498 : Forces 14 118 11 [1,6,9,0,0,4,8,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step20722 : Forces 14 118 10 [1,6,9,0,0,4,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38493⟩, step38494⟩, True.intro⟩, True.intro⟩, step38495⟩, step38496⟩, step38497⟩, step38498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38499 : Forces 14 118 11 [1,6,0,9,0,4,8,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step38500 : Forces 14 118 11 [1,6,10,9,0,4,8,0,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xdb2aa6420e21061e3148),(1,p 0xdaaaa6420e21061a2948),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step38501 : Forces 14 118 11 [1,6,0,9,10,4,8,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(877,p 0x6db6d52907128308414420834518828c2),(176,p 0x1b6d54c941c420c2c418820c2),(351,p 0x36aa64210)] ?_
  decide +kernel

theorem step38502 : Forces 14 118 11 [1,6,0,9,0,4,8,10,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6db5ca4a04a4e25262239482c418820c2),(1,p 0x6db54a4a04a4e252622394824418820c2),(2,p 0x6db54a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step73029 : Forces 14 118 12 [1,6,0,9,0,4,8,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step154099 : Forces 14 118 14 [1,6,11,9,0,4,8,0,10,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step154100 : Forces 14 118 14 [1,6,11,9,13,4,8,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step154101 : Forces 14 118 14 [1,6,11,9,0,4,8,13,10,0,0,3,2] [] Required := by
  refine priced 10000 [(1333,p 0xdb6529229481e3148),(667,p 0x6d529491e3148)] ?_
  decide +kernel

theorem step170302 : Forces 14 118 15 [1,6,11,9,0,4,8,0,10,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170303 : Forces 14 118 15 [1,6,11,9,14,4,8,0,10,13,0,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step170304 : Forces 14 118 15 [1,6,11,9,0,4,8,14,10,13,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step170305 : Forces 14 118 15 [1,6,11,9,0,4,8,0,10,13,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step154102 : Forces 14 118 14 [1,6,11,9,0,4,8,0,10,13,0,3,2] [] Required := by
  refine splitGap ?_ step170302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170303⟩, True.intro⟩, True.intro⟩, step170304⟩, True.intro⟩, True.intro⟩, step170305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154103 : Forces 14 118 14 [1,6,11,9,0,4,8,0,10,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120113 : Forces 14 118 13 [1,6,11,9,0,4,8,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step154099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154100⟩, True.intro⟩, True.intro⟩, step154101⟩, True.intro⟩, step154102⟩, step154103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73030 : Forces 14 118 12 [1,6,11,9,0,4,8,0,10,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120113
  decide +kernel

theorem step73031 : Forces 14 118 12 [1,6,0,9,11,4,8,0,10,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x1b6cc524a928389418420a34418820c2)] ?_
  decide +kernel

theorem step73032 : Forces 14 118 12 [1,6,0,9,0,4,8,11,10,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xdb6529229481e394824418820c2)] ?_
  decide +kernel

theorem step154104 : Forces 14 118 14 [1,6,0,9,0,4,8,0,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step170306 : Forces 14 118 15 [1,6,13,9,0,4,8,0,10,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170307 : Forces 14 118 15 [1,6,13,9,14,4,8,0,10,11,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a4a948389418420a),(834,p 0x356b26420e)] ?_
  decide +kernel

theorem step170308 : Forces 14 118 15 [1,6,13,9,0,4,8,14,10,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step170309 : Forces 14 118 15 [1,6,13,9,0,4,8,0,10,11,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step154105 : Forces 14 118 14 [1,6,13,9,0,4,8,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step170306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170307⟩, True.intro⟩, True.intro⟩, step170308⟩, True.intro⟩, True.intro⟩, step170309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154106 : Forces 14 118 14 [1,6,0,9,13,4,8,0,10,11,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1b356a1ab499290714830941442083c618830c2),(66,p 0xd9ab50d5a4a928389418420a34618830c2),(724,p 0xd9ab50d5a4a928389418420a34418820c2)] ?_
  decide +kernel

theorem step154107 : Forces 14 118 14 [1,6,0,9,0,4,8,13,10,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step154108 : Forces 14 118 14 [1,6,0,9,0,4,8,0,10,11,13,3,2] [] Required := by
  refine priced 10001 [(526,p 0x2a4a0e25061e39482c418820c2),(527,p 0x2a4a0e25061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step120114 : Forces 14 118 13 [1,6,0,9,0,4,8,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step154104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154105⟩, True.intro⟩, step154106⟩, True.intro⟩, True.intro⟩, step154107⟩, True.intro⟩, True.intro⟩, step154108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73033 : Forces 14 118 12 [1,6,0,9,0,4,8,0,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120114
  decide +kernel

theorem step73034 : Forces 14 118 12 [1,6,0,9,0,4,8,0,10,0,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step38503 : Forces 14 118 11 [1,6,0,9,0,4,8,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step73029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73030⟩, True.intro⟩, step73031⟩, True.intro⟩, True.intro⟩, step73032⟩, True.intro⟩, step73033⟩, step73034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73035 : Forces 14 118 12 [1,6,0,9,0,4,8,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step73036 : Forces 14 118 12 [1,6,11,9,0,4,8,0,0,10,0,3,2] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071283111ca40e51862883142),(641,p 0x6cd5a8aaa4a0e21061e3148),(513,p 0x4a52)] ?_
  decide +kernel

theorem step73037 : Forces 14 118 12 [1,6,0,9,11,4,8,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x366ad46d7290714830941442083c618830c2),(133,p 0x1b356a36a928389418420a34518828c2),(267,p 0x1b356a36a928389418420a2c418820c2),(400,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step73038 : Forces 14 118 12 [1,6,0,9,0,4,8,11,0,10,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a04a4e252622394824418820c2),(834,p 0x366ad454a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step154109 : Forces 14 118 14 [1,6,0,9,0,4,8,0,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step170310 : Forces 14 118 15 [1,6,13,9,0,4,8,0,11,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170311 : Forces 14 118 15 [1,6,13,9,14,4,8,0,11,10,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a4a948389418420a),(834,p 0x356b26420e)] ?_
  decide +kernel

theorem step170312 : Forces 14 118 15 [1,6,13,9,0,4,8,14,11,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step170313 : Forces 14 118 15 [1,6,13,9,0,4,8,0,11,10,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step154110 : Forces 14 118 14 [1,6,13,9,0,4,8,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step170310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170311⟩, True.intro⟩, True.intro⟩, step170312⟩, True.intro⟩, True.intro⟩, step170313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154111 : Forces 14 118 14 [1,6,0,9,13,4,8,0,11,10,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1b356a1ab499290714830941442083c618830c2),(66,p 0xd9ab50d5a4a928389418420a34618830c2),(724,p 0xd9ab50d5a4a928389418420a34418820c2)] ?_
  decide +kernel

theorem step154112 : Forces 14 118 14 [1,6,0,9,0,4,8,13,11,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step154113 : Forces 14 118 14 [1,6,0,9,0,4,8,0,11,10,13,3,2] [] Required := by
  refine priced 10001 [(526,p 0x2a4a0e25061e39482c418820c2),(527,p 0x2a4a0e25061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step120115 : Forces 14 118 13 [1,6,0,9,0,4,8,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step154109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154110⟩, True.intro⟩, step154111⟩, True.intro⟩, True.intro⟩, step154112⟩, True.intro⟩, True.intro⟩, step154113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73039 : Forces 14 118 12 [1,6,0,9,0,4,8,0,11,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120115
  decide +kernel

theorem step73040 : Forces 14 118 12 [1,6,0,9,0,4,8,0,0,10,11,3,2] [] Required := by
  refine priced 10002 [(208,p 0xdaa520e250622394824418820c2),(625,p 0xcaa4a0e21061e394824418820c2),(209,p 0xaaa4a0e21061e314824418820c2),(625,p 0xaa6420e21061e314824418820c2),(625,p 0x4c8420294a)] ?_
  decide +kernel

theorem step38504 : Forces 14 118 11 [1,6,0,9,0,4,8,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step73035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73036⟩, True.intro⟩, step73037⟩, True.intro⟩, True.intro⟩, step73038⟩, step73039⟩, True.intro⟩, step73040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38505 : Forces 14 118 11 [1,6,0,9,0,4,8,0,0,0,10,3,2] [] Required := by
  refine priced 9999 [(769,p 0x36ba64a0e25061e394824418820c2),(769,p 0x36aa64a0e21061e314824418820c2),(770,p 0x2a990840629418c6),(769,p 0xaa64210)] ?_
  decide +kernel

theorem step20723 : Forces 14 118 10 [1,6,0,9,0,4,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38500⟩, True.intro⟩, step38501⟩, True.intro⟩, True.intro⟩, step38502⟩, step38503⟩, step38504⟩, step38505⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
