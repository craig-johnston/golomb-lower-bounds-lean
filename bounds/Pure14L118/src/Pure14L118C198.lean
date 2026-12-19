import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27458 : Forces 14 118 11 [1,3,0,0,5,7,0,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step27459 : Forces 14 118 11 [1,3,10,0,5,7,0,9,0,0,0,6,2] [] Required := by
  refine priced 10004 [(667,p 0x6db5ca4a0992730839478c41862083102),(1333,p 0xbaa4a524473982108),(4000,p 0xbaa4a52)] ?_
  decide +kernel

theorem step27460 : Forces 14 118 11 [1,3,0,10,5,7,0,9,0,0,0,6,2] [] Required := by
  refine priced 87 [(1,p 0x6db6cc4a0a92730939441c834618830c2),(2,p 0x6db6cc4a0a92730839441c834618830c2),(1,p 0x6db6cb4a0a92730839441c834618830c2),(3,p 0x6db6cb4a0a92730839441c834518828c2),(1,p 0x6db5ca4a0990730839441c82c518828c2)] ?_
  decide +kernel

theorem step27461 : Forces 14 118 11 [1,3,0,0,5,7,10,9,0,0,0,6,2] [] Required := by
  refine priced 9999 [(345,p 0x6db6cb4a0524e292612929134618830c2),(172,p 0x6db6ca4a0524e252612929134618830c2),(173,p 0xdb2a92940d24318818c2),(1034,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step50644 : Forces 14 118 12 [1,3,0,0,5,7,0,9,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step50645 : Forces 14 118 12 [1,3,11,0,5,7,0,9,10,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x36d9aa48b520992730939478c41862083102),(2308,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step50646 : Forces 14 118 12 [1,3,0,11,5,7,0,9,10,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step50647 : Forces 14 118 12 [1,3,0,0,5,7,11,9,10,0,0,6,2] [] Required := by
  refine priced 10003 [(145,p 0x36d9aa48c520528e294614a29134618830c2),(145,p 0x1b6cd5245a90294714a31134618830c2),(145,p 0xdb66a922d4814a39134618830c2),(145,p 0xdb66a922d4814a38f34618830c2),(1014,p 0x36b94a48b1c318818c2)] ?_
  decide +kernel

theorem step50648 : Forces 14 118 12 [1,3,0,0,5,7,0,9,10,11,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step50649 : Forces 14 118 12 [1,3,0,0,5,7,0,9,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step27462 : Forces 14 118 11 [1,3,0,0,5,7,0,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step50644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50645⟩, step50646⟩, True.intro⟩, True.intro⟩, step50647⟩, True.intro⟩, True.intro⟩, step50648⟩, step50649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50650 : Forces 14 118 12 [1,3,0,0,5,7,0,9,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step50651 : Forces 14 118 12 [1,3,11,0,5,7,0,9,0,10,0,6,2] [] Required := by
  refine priced 10002 [(455,p 0x366ad46cb4a0a92730839478c41862083102),(454,p 0x366ad45ca4a0990730839468a41852082902),(2273,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step50652 : Forces 14 118 12 [1,3,0,11,5,7,0,9,0,10,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cc4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step134039 : Forces 14 118 14 [1,3,0,0,5,7,11,9,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step161221 : Forces 14 118 15 [1,3,13,0,5,7,11,9,0,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step161222 : Forces 14 118 15 [1,3,13,14,5,7,11,9,0,10,0,6,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step161223 : Forces 14 118 15 [1,3,13,0,5,7,11,9,14,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step161224 : Forces 14 118 15 [1,3,13,0,5,7,11,9,0,10,14,6,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step134040 : Forces 14 118 14 [1,3,13,0,5,7,11,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step161221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161223⟩, True.intro⟩, step161224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134041 : Forces 14 118 14 [1,3,0,13,5,7,11,9,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step134042 : Forces 14 118 14 [1,3,0,0,5,7,11,9,13,10,0,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step134043 : Forces 14 118 14 [1,3,0,0,5,7,11,9,0,10,13,6,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step89268 : Forces 14 118 13 [1,3,0,0,5,7,11,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step134039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134040⟩, step134041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134042⟩, True.intro⟩, step134043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50653 : Forces 14 118 12 [1,3,0,0,5,7,11,9,0,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step89268
  decide +kernel

theorem step50654 : Forces 14 118 12 [1,3,0,0,5,7,0,9,11,10,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step134044 : Forces 14 118 14 [1,3,0,0,5,7,0,9,0,10,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step134045 : Forces 14 118 14 [1,3,13,0,5,7,0,9,0,10,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step134046 : Forces 14 118 14 [1,3,0,13,5,7,0,9,0,10,11,6,2] [] Required := by
  refine priced 51 [(1,p 0x6cd4a0a94730939441c834618830c2),(3,p 0x6cb4a0a92730839441c834618830c2),(1,p 0x2a4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step134047 : Forces 14 118 14 [1,3,0,0,5,7,13,9,0,10,11,6,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step161225 : Forces 14 118 15 [1,3,0,0,5,7,0,9,13,10,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step161226 : Forces 14 118 15 [1,3,14,0,5,7,0,9,13,10,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step161227 : Forces 14 118 15 [1,3,0,14,5,7,0,9,13,10,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step161228 : Forces 14 118 15 [1,3,0,0,5,7,14,9,13,10,11,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step134048 : Forces 14 118 14 [1,3,0,0,5,7,0,9,13,10,11,6,2] [] Required := by
  refine splitGap ?_ step161225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161226⟩, step161227⟩, True.intro⟩, True.intro⟩, step161228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89269 : Forces 14 118 13 [1,3,0,0,5,7,0,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step134044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134045⟩, step134046⟩, True.intro⟩, True.intro⟩, step134047⟩, True.intro⟩, step134048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50655 : Forces 14 118 12 [1,3,0,0,5,7,0,9,0,10,11,6,2] [] Required := by
  refine advance 4 6 ?_ step89269
  decide +kernel

theorem step27463 : Forces 14 118 11 [1,3,0,0,5,7,0,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step50650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50651⟩, step50652⟩, True.intro⟩, True.intro⟩, step50653⟩, True.intro⟩, step50654⟩, True.intro⟩, step50655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50656 : Forces 14 118 12 [1,3,0,0,5,7,0,9,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step50657 : Forces 14 118 12 [1,3,11,0,5,7,0,9,0,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step50658 : Forces 14 118 12 [1,3,0,11,5,7,0,9,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step50659 : Forces 14 118 12 [1,3,0,0,5,7,11,9,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step134049 : Forces 14 118 14 [1,3,0,0,5,7,0,9,11,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step134050 : Forces 14 118 14 [1,3,13,0,5,7,0,9,11,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step134051 : Forces 14 118 14 [1,3,0,13,5,7,0,9,11,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step134052 : Forces 14 118 14 [1,3,0,0,5,7,13,9,11,0,10,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step161229 : Forces 14 118 15 [1,3,0,0,5,7,0,9,11,13,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step161230 : Forces 14 118 15 [1,3,14,0,5,7,0,9,11,13,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step161231 : Forces 14 118 15 [1,3,0,14,5,7,0,9,11,13,10,6,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step161232 : Forces 14 118 15 [1,3,0,0,5,7,14,9,11,13,10,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step134053 : Forces 14 118 14 [1,3,0,0,5,7,0,9,11,13,10,6,2] [] Required := by
  refine splitGap ?_ step161229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161230⟩, step161231⟩, True.intro⟩, True.intro⟩, step161232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89270 : Forces 14 118 13 [1,3,0,0,5,7,0,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step134049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134050⟩, step134051⟩, True.intro⟩, True.intro⟩, step134052⟩, True.intro⟩, True.intro⟩, step134053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50660 : Forces 14 118 12 [1,3,0,0,5,7,0,9,11,0,10,6,2] [] Required := by
  refine advance 4 6 ?_ step89270
  decide +kernel

theorem step134054 : Forces 14 118 14 [1,3,0,0,5,7,0,9,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step134055 : Forces 14 118 14 [1,3,13,0,5,7,0,9,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step134056 : Forces 14 118 14 [1,3,0,13,5,7,0,9,0,11,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step134057 : Forces 14 118 14 [1,3,0,0,5,7,13,9,0,11,10,6,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step161233 : Forces 14 118 15 [1,3,0,0,5,7,0,9,13,11,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step161234 : Forces 14 118 15 [1,3,14,0,5,7,0,9,13,11,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step161235 : Forces 14 118 15 [1,3,0,14,5,7,0,9,13,11,10,6,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step161236 : Forces 14 118 15 [1,3,0,0,5,7,14,9,13,11,10,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step134058 : Forces 14 118 14 [1,3,0,0,5,7,0,9,13,11,10,6,2] [] Required := by
  refine splitGap ?_ step161233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161234⟩, step161235⟩, True.intro⟩, True.intro⟩, step161236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89271 : Forces 14 118 13 [1,3,0,0,5,7,0,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step134054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134055⟩, step134056⟩, True.intro⟩, True.intro⟩, step134057⟩, True.intro⟩, step134058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50661 : Forces 14 118 12 [1,3,0,0,5,7,0,9,0,11,10,6,2] [] Required := by
  refine advance 4 6 ?_ step89271
  decide +kernel

theorem step27464 : Forces 14 118 11 [1,3,0,0,5,7,0,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step50656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50657⟩, step50658⟩, True.intro⟩, True.intro⟩, step50659⟩, True.intro⟩, step50660⟩, step50661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14427 : Forces 14 118 10 [1,3,0,0,5,7,0,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step27458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27459⟩, step27460⟩, True.intro⟩, True.intro⟩, step27461⟩, True.intro⟩, step27462⟩, step27463⟩, step27464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27465 : Forces 14 118 11 [1,3,0,0,5,7,0,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step27466 : Forces 14 118 11 [1,3,10,0,5,7,0,0,9,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x6db35492ea92730939478c41862083102),(769,p 0x19294a2239ce),(770,p 0x17294a2239ce)] ?_
  decide +kernel

theorem step27467 : Forces 14 118 11 [1,3,0,10,5,7,0,0,9,0,0,6,2] [] Required := by
  refine priced 10006 [(313,p 0x6db354932a92730939441c834618830c2),(312,p 0x6db35492ea92730939439c834518828c2),(313,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step50662 : Forces 14 118 12 [1,3,0,0,5,7,10,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step50663 : Forces 14 118 12 [1,3,11,0,5,7,10,0,9,0,0,6,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa495290712830941478e41862083102),(666,p 0xc94a5084202108),(2667,p 0x5ca5284210)] ?_
  decide +kernel

theorem step50664 : Forces 14 118 12 [1,3,0,11,5,7,10,0,9,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step50665 : Forces 14 118 12 [1,3,0,0,5,7,10,11,9,0,0,6,2] [] Required := by
  refine priced 10003 [(145,p 0x36d9aa48c520528e294614a29134618830c2),(145,p 0x1b6cd5245a90294714a31134618830c2),(145,p 0xdb66a922d4814a39134618830c2),(145,p 0xdb66a922d4814a38f34618830c2),(1014,p 0x36b94a48b1c318818c2)] ?_
  decide +kernel

theorem step134059 : Forces 14 118 14 [1,3,0,0,5,7,10,0,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step134060 : Forces 14 118 14 [1,3,13,0,5,7,10,0,9,11,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step134061 : Forces 14 118 14 [1,3,0,13,5,7,10,0,9,11,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab49b290714830941442083c618830c2),(214,p 0xd9ab50d5a4a928389418420a34518828c2),(171,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step134062 : Forces 14 118 14 [1,3,0,0,5,7,10,13,9,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step161237 : Forces 14 118 15 [1,3,0,0,5,7,10,0,9,11,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step161238 : Forces 14 118 15 [1,3,14,0,5,7,10,0,9,11,13,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step161239 : Forces 14 118 15 [1,3,0,14,5,7,10,0,9,11,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step161240 : Forces 14 118 15 [1,3,0,0,5,7,10,14,9,11,13,6,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step134063 : Forces 14 118 14 [1,3,0,0,5,7,10,0,9,11,13,6,2] [] Required := by
  refine splitGap ?_ step161237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161238⟩, step161239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89272 : Forces 14 118 13 [1,3,0,0,5,7,10,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step134059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134060⟩, step134061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134062⟩, True.intro⟩, True.intro⟩, step134063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50666 : Forces 14 118 12 [1,3,0,0,5,7,10,0,9,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step89272
  decide +kernel

theorem step50667 : Forces 14 118 12 [1,3,0,0,5,7,10,0,9,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step27468 : Forces 14 118 11 [1,3,0,0,5,7,10,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step50662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50663⟩, step50664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50665⟩, True.intro⟩, step50666⟩, step50667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50668 : Forces 14 118 12 [1,3,0,0,5,7,0,10,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step50669 : Forces 14 118 12 [1,3,11,0,5,7,0,10,9,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x36d9aa48b520992730939478c41862083102),(2308,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step50670 : Forces 14 118 12 [1,3,0,11,5,7,0,10,9,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step50671 : Forces 14 118 12 [1,3,0,0,5,7,11,10,9,0,0,6,2] [] Required := by
  refine priced 10006 [(278,p 0x36d9aa48d520528e294614a29134618830c2),(278,p 0x1b6cd5246290294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2),(277,p 0x5ad6)] ?_
  decide +kernel

theorem step50672 : Forces 14 118 12 [1,3,0,0,5,7,0,10,9,11,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step50673 : Forces 14 118 12 [1,3,0,0,5,7,0,10,9,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step27469 : Forces 14 118 11 [1,3,0,0,5,7,0,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step50668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50669⟩, step50670⟩, True.intro⟩, True.intro⟩, step50671⟩, True.intro⟩, True.intro⟩, step50672⟩, step50673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50674 : Forces 14 118 12 [1,3,0,0,5,7,0,0,9,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step50675 : Forces 14 118 12 [1,3,11,0,5,7,0,0,9,10,0,6,2] [] Required := by
  refine priced 9998 [(571,p 0x366ad435692ea92730939478c41862083102),(286,p 0x366ad435692a990730839468a41852082902),(1714,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step50676 : Forces 14 118 12 [1,3,0,11,5,7,0,0,9,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step134064 : Forces 14 118 14 [1,3,0,0,5,7,11,0,9,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step134065 : Forces 14 118 14 [1,3,13,0,5,7,11,0,9,10,0,6,2] [] Required := by
  refine priced 9999 [(312,p 0x1b356a1ab497290714830941478c41862083102),(313,p 0x1b356a1ab497290712830941478c41862083102),(937,p 0x365ad44c841c2908)] ?_
  decide +kernel

theorem step134066 : Forces 14 118 14 [1,3,0,13,5,7,11,0,9,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step134067 : Forces 14 118 14 [1,3,0,0,5,7,11,13,9,10,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad4356918b40f34618830c2),(666,p 0xd96b50b1c318818c2)] ?_
  decide +kernel

theorem step134068 : Forces 14 118 14 [1,3,0,0,5,7,11,0,9,10,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step89273 : Forces 14 118 13 [1,3,0,0,5,7,11,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step134064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134065⟩, step134066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134067⟩, True.intro⟩, True.intro⟩, step134068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50677 : Forces 14 118 12 [1,3,0,0,5,7,11,0,9,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step89273
  decide +kernel

theorem step50678 : Forces 14 118 12 [1,3,0,0,5,7,0,11,9,10,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step50679 : Forces 14 118 12 [1,3,0,0,5,7,0,0,9,10,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step27470 : Forces 14 118 11 [1,3,0,0,5,7,0,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step50674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50675⟩, step50676⟩, True.intro⟩, True.intro⟩, step50677⟩, step50678⟩, True.intro⟩, True.intro⟩, step50679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50680 : Forces 14 118 12 [1,3,0,0,5,7,0,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step50681 : Forces 14 118 12 [1,3,11,0,5,7,0,0,9,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step50682 : Forces 14 118 12 [1,3,0,11,5,7,0,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step50683 : Forces 14 118 12 [1,3,0,0,5,7,11,0,9,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step134069 : Forces 14 118 14 [1,3,0,0,5,7,0,11,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step134070 : Forces 14 118 14 [1,3,13,0,5,7,0,11,9,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step134071 : Forces 14 118 14 [1,3,0,13,5,7,0,11,9,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step134072 : Forces 14 118 14 [1,3,0,0,5,7,13,11,9,0,10,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step161241 : Forces 14 118 15 [1,3,0,0,5,7,0,11,9,13,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step161242 : Forces 14 118 15 [1,3,14,0,5,7,0,11,9,13,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step161243 : Forces 14 118 15 [1,3,0,14,5,7,0,11,9,13,10,6,2] [] Required := by
  refine priced 9999 [(769,p 0xa92730939439c834618830c2),(257,p 0x39ce1c318818c2)] ?_
  decide +kernel

theorem step161244 : Forces 14 118 15 [1,3,0,0,5,7,14,11,9,13,10,6,2] [] Required := by
  refine collision 5 8 8 11 32 ?_
  decide +kernel

theorem step134073 : Forces 14 118 14 [1,3,0,0,5,7,0,11,9,13,10,6,2] [] Required := by
  refine splitGap ?_ step161241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161242⟩, step161243⟩, True.intro⟩, True.intro⟩, step161244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89274 : Forces 14 118 13 [1,3,0,0,5,7,0,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step134069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134070⟩, step134071⟩, True.intro⟩, True.intro⟩, step134072⟩, True.intro⟩, True.intro⟩, step134073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50684 : Forces 14 118 12 [1,3,0,0,5,7,0,11,9,0,10,6,2] [] Required := by
  refine advance 4 6 ?_ step89274
  decide +kernel

theorem step50685 : Forces 14 118 12 [1,3,0,0,5,7,0,0,9,11,10,6,2] [] Required := by
  refine priced 10000 [(476,p 0x6d524e612728f34618830c2),(953,p 0x4d11ce60e728d1c318818c2),(476,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step27471 : Forces 14 118 11 [1,3,0,0,5,7,0,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step50680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50681⟩, step50682⟩, True.intro⟩, True.intro⟩, step50683⟩, step50684⟩, True.intro⟩, step50685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14428 : Forces 14 118 10 [1,3,0,0,5,7,0,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step27465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27466⟩, step27467⟩, True.intro⟩, True.intro⟩, step27468⟩, step27469⟩, True.intro⟩, step27470⟩, step27471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27472 : Forces 14 118 11 [1,3,0,0,5,7,0,0,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step27473 : Forces 14 118 11 [1,3,10,0,5,7,0,0,0,9,0,6,2] [] Required := by
  refine priced 9998 [(256,p 0x6cd5a8daaa92730939478c41862083102),(513,p 0x6cd5a8daa990730839478c41862083102),(3077,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step27474 : Forces 14 118 11 [1,3,0,10,5,7,0,0,0,9,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a8daea92730839441c834618830c2),(454,p 0x6cd5a8daea92730839439c834518828c2),(455,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step50686 : Forces 14 118 12 [1,3,0,0,5,7,10,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step50687 : Forces 14 118 12 [1,3,11,0,5,7,10,0,0,9,0,6,2] [] Required := by
  refine priced 10002 [(455,p 0x366ad46d7290712830841478c41862083102),(454,p 0x366ad45d5250710830841468a41852082902),(2273,p 0x2d6b264210)] ?_
  decide +kernel

theorem step50688 : Forces 14 118 12 [1,3,0,11,5,7,10,0,0,9,0,6,2] [] Required := by
  refine priced 10005 [(435,p 0x366ad46d7290712830941442083c618830c2),(435,p 0x1b356a36b948389418420a34518828c2),(434,p 0xb5ac4210)] ?_
  decide +kernel

theorem step134074 : Forces 14 118 14 [1,3,0,0,5,7,10,11,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step134075 : Forces 14 118 14 [1,3,13,0,5,7,10,11,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step134076 : Forces 14 118 14 [1,3,0,13,5,7,10,11,0,9,0,6,2] [] Required := by
  refine priced 9999 [(667,p 0xd9ab51b2d2814938a4984a4a34618830c2),(166,p 0x6cd5a8b94940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step134077 : Forces 14 118 14 [1,3,0,0,5,7,10,11,13,9,0,6,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step134078 : Forces 14 118 14 [1,3,0,0,5,7,10,11,0,9,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step89275 : Forces 14 118 13 [1,3,0,0,5,7,10,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step134074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134075⟩, step134076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134077⟩, True.intro⟩, step134078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50689 : Forces 14 118 12 [1,3,0,0,5,7,10,11,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step89275
  decide +kernel

theorem step134079 : Forces 14 118 14 [1,3,0,0,5,7,10,0,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step134080 : Forces 14 118 14 [1,3,13,0,5,7,10,0,11,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step134081 : Forces 14 118 14 [1,3,0,13,5,7,10,0,11,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step161245 : Forces 14 118 15 [1,3,0,0,5,7,10,13,11,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step161246 : Forces 14 118 15 [1,3,14,0,5,7,10,13,11,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step161247 : Forces 14 118 15 [1,3,0,14,5,7,10,13,11,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step161248 : Forces 14 118 15 [1,3,0,0,5,7,10,13,11,9,14,6,2] [] Required := by
  refine collision 4 7 10 13 22 ?_
  decide +kernel

theorem step134082 : Forces 14 118 14 [1,3,0,0,5,7,10,13,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step161245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161246⟩, step161247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134083 : Forces 14 118 14 [1,3,0,0,5,7,10,0,11,9,13,6,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step89276 : Forces 14 118 13 [1,3,0,0,5,7,10,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step134079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134080⟩, step134081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134082⟩, True.intro⟩, True.intro⟩, step134083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50690 : Forces 14 118 12 [1,3,0,0,5,7,10,0,11,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step89276
  decide +kernel

theorem step50691 : Forces 14 118 12 [1,3,0,0,5,7,10,0,0,9,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step27475 : Forces 14 118 11 [1,3,0,0,5,7,10,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step50686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50687⟩, step50688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50689⟩, step50690⟩, True.intro⟩, step50691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50692 : Forces 14 118 12 [1,3,0,0,5,7,0,10,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step50693 : Forces 14 118 12 [1,3,11,0,5,7,0,10,0,9,0,6,2] [] Required := by
  refine priced 10002 [(455,p 0x366ad46cb4a0a92730839478c41862083102),(454,p 0x366ad45ca4a0990730839468a41852082902),(2273,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step50694 : Forces 14 118 12 [1,3,0,11,5,7,0,10,0,9,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cc4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step134084 : Forces 14 118 14 [1,3,0,0,5,7,11,10,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step161249 : Forces 14 118 15 [1,3,13,0,5,7,11,10,0,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step161250 : Forces 14 118 15 [1,3,13,14,5,7,11,10,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step161251 : Forces 14 118 15 [1,3,13,0,5,7,11,10,14,9,0,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step161252 : Forces 14 118 15 [1,3,13,0,5,7,11,10,0,9,14,6,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step134085 : Forces 14 118 14 [1,3,13,0,5,7,11,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step161249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161251⟩, True.intro⟩, step161252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134086 : Forces 14 118 14 [1,3,0,13,5,7,11,10,0,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step134087 : Forces 14 118 14 [1,3,0,0,5,7,11,10,13,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step134088 : Forces 14 118 14 [1,3,0,0,5,7,11,10,0,9,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step89277 : Forces 14 118 13 [1,3,0,0,5,7,11,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step134084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134085⟩, step134086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134087⟩, True.intro⟩, step134088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50695 : Forces 14 118 12 [1,3,0,0,5,7,11,10,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step89277
  decide +kernel

theorem step50696 : Forces 14 118 12 [1,3,0,0,5,7,0,10,11,9,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step134089 : Forces 14 118 14 [1,3,0,0,5,7,0,10,0,9,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step134090 : Forces 14 118 14 [1,3,13,0,5,7,0,10,0,9,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step134091 : Forces 14 118 14 [1,3,0,13,5,7,0,10,0,9,11,6,2] [] Required := by
  refine priced 51 [(1,p 0x6cd4a0a94730939441c834618830c2),(3,p 0x6cb4a0a92730839441c834618830c2),(1,p 0x2a4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step134092 : Forces 14 118 14 [1,3,0,0,5,7,13,10,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step161253 : Forces 14 118 15 [1,3,0,0,5,7,0,10,13,9,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step161254 : Forces 14 118 15 [1,3,14,0,5,7,0,10,13,9,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step161255 : Forces 14 118 15 [1,3,0,14,5,7,0,10,13,9,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step161256 : Forces 14 118 15 [1,3,0,0,5,7,14,10,13,9,11,6,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step134093 : Forces 14 118 14 [1,3,0,0,5,7,0,10,13,9,11,6,2] [] Required := by
  refine splitGap ?_ step161253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161254⟩, step161255⟩, True.intro⟩, True.intro⟩, step161256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89278 : Forces 14 118 13 [1,3,0,0,5,7,0,10,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step134089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134090⟩, step134091⟩, True.intro⟩, True.intro⟩, step134092⟩, True.intro⟩, step134093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50697 : Forces 14 118 12 [1,3,0,0,5,7,0,10,0,9,11,6,2] [] Required := by
  refine advance 4 6 ?_ step89278
  decide +kernel

theorem step27476 : Forces 14 118 11 [1,3,0,0,5,7,0,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step50692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50693⟩, step50694⟩, True.intro⟩, True.intro⟩, step50695⟩, True.intro⟩, step50696⟩, True.intro⟩, step50697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50698 : Forces 14 118 12 [1,3,0,0,5,7,0,0,10,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step50699 : Forces 14 118 12 [1,3,11,0,5,7,0,0,10,9,0,6,2] [] Required := by
  refine priced 9998 [(571,p 0x366ad435692ea92730939478c41862083102),(286,p 0x366ad435692a990730839468a41852082902),(1714,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step50700 : Forces 14 118 12 [1,3,0,11,5,7,0,0,10,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step134094 : Forces 14 118 14 [1,3,0,0,5,7,11,0,10,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step161257 : Forces 14 118 15 [1,3,13,0,5,7,11,0,10,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step161258 : Forces 14 118 15 [1,3,13,14,5,7,11,0,10,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step161259 : Forces 14 118 15 [1,3,13,0,5,7,11,14,10,9,0,6,2] [] Required := by
  refine priced 9999 [(625,p 0x1b356a1ab48b5a078c41862083102),(937,p 0x6cb5a82908)] ?_
  decide +kernel

theorem step161260 : Forces 14 118 15 [1,3,13,0,5,7,11,0,10,9,14,6,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step134095 : Forces 14 118 14 [1,3,13,0,5,7,11,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step161257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161259⟩, True.intro⟩, True.intro⟩, step161260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134096 : Forces 14 118 14 [1,3,0,13,5,7,11,0,10,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step134097 : Forces 14 118 14 [1,3,0,0,5,7,11,13,10,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step134098 : Forces 14 118 14 [1,3,0,0,5,7,11,0,10,9,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step89279 : Forces 14 118 13 [1,3,0,0,5,7,11,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step134094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134095⟩, step134096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134097⟩, True.intro⟩, True.intro⟩, step134098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50701 : Forces 14 118 12 [1,3,0,0,5,7,11,0,10,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step89279
  decide +kernel

theorem step50702 : Forces 14 118 12 [1,3,0,0,5,7,0,11,10,9,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step50703 : Forces 14 118 12 [1,3,0,0,5,7,0,0,10,9,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step27477 : Forces 14 118 11 [1,3,0,0,5,7,0,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step50698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50699⟩, step50700⟩, True.intro⟩, True.intro⟩, step50701⟩, step50702⟩, True.intro⟩, True.intro⟩, step50703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27478 : Forces 14 118 11 [1,3,0,0,5,7,0,0,0,9,10,6,2] [] Required := by
  refine priced 10000 [(267,p 0x1b6d524e610728f34618830c2),(133,p 0x1b5d324e610728f34618830c2),(1333,p 0x154d11ce60e728d1c318818c2),(400,p 0xaa678e730b1c318818c2),(800,p 0x4210)] ?_
  decide +kernel

theorem step14429 : Forces 14 118 10 [1,3,0,0,5,7,0,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step27472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27473⟩, step27474⟩, True.intro⟩, True.intro⟩, step27475⟩, step27476⟩, step27477⟩, True.intro⟩, step27478⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
