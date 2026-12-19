import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33156 : Forces 14 118 11 [1,3,0,0,0,8,0,9,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step63366 : Forces 14 118 12 [1,3,10,0,0,8,0,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step63367 : Forces 14 118 12 [1,3,10,11,0,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94941120e61a3148),(3333,p 0x12948739c294a)] ?_
  decide +kernel

theorem step110107 : Forces 14 118 13 [1,3,10,0,11,8,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step110108 : Forces 14 118 13 [1,3,10,12,11,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step177264 : Forces 14 118 16 [1,3,10,0,11,8,12,9,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177265 : Forces 14 118 16 [1,3,10,15,11,8,12,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step177266 : Forces 14 118 16 [1,3,10,0,11,8,12,9,15,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step177267 : Forces 14 118 16 [1,3,10,0,11,8,12,9,0,6,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step167489 : Forces 14 118 15 [1,3,10,0,11,8,12,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177266⟩, True.intro⟩, step177267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148942 : Forces 14 118 14 [1,3,10,0,11,8,12,9,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167489
  decide +kernel

theorem step110109 : Forces 14 118 13 [1,3,10,0,11,8,12,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148942
  decide +kernel

theorem step177268 : Forces 14 118 16 [1,3,10,0,11,8,0,9,12,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step183038 : Forces 14 118 17 [1,3,10,15,11,8,0,9,12,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step183039 : Forces 14 118 17 [1,3,10,15,11,8,16,9,12,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step183040 : Forces 14 118 17 [1,3,10,15,11,8,0,9,12,6,16,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step177269 : Forces 14 118 16 [1,3,10,15,11,8,0,9,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step183038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183041 : Forces 14 118 17 [1,3,10,0,11,8,15,9,12,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183042 : Forces 14 118 17 [1,3,10,16,11,8,15,9,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 10 27 ?_
  decide +kernel

theorem step183043 : Forces 14 118 17 [1,3,10,0,11,8,15,9,12,6,16,5,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step177270 : Forces 14 118 16 [1,3,10,0,11,8,15,9,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step183041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177271 : Forces 14 118 16 [1,3,10,0,11,8,0,9,12,6,15,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step167490 : Forces 14 118 15 [1,3,10,0,11,8,0,9,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step177268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177269⟩, True.intro⟩, True.intro⟩, step177270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148943 : Forces 14 118 14 [1,3,10,0,11,8,0,9,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167490
  decide +kernel

theorem step110110 : Forces 14 118 13 [1,3,10,0,11,8,0,9,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148943
  decide +kernel

theorem step110111 : Forces 14 118 13 [1,3,10,0,11,8,0,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63368 : Forces 14 118 12 [1,3,10,0,11,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110108⟩, True.intro⟩, True.intro⟩, step110109⟩, True.intro⟩, step110110⟩, True.intro⟩, step110111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110112 : Forces 14 118 13 [1,3,10,0,0,8,11,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step110113 : Forces 14 118 13 [1,3,10,12,0,8,11,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step110114 : Forces 14 118 13 [1,3,10,0,12,8,11,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step177272 : Forces 14 118 16 [1,3,10,0,0,8,11,9,12,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step177273 : Forces 14 118 16 [1,3,10,15,0,8,11,9,12,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step183044 : Forces 14 118 17 [1,3,10,0,15,8,11,9,12,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185659 : Forces 14 118 18 [1,3,10,16,15,8,11,9,12,6,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad0),(2,p 0x366ad4),(2,p 0x6ad6)] ?_
  decide +kernel

theorem step185660 : Forces 14 118 18 [1,3,10,16,15,8,11,9,12,6,17,5,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step183045 : Forces 14 118 17 [1,3,10,16,15,8,11,9,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step185659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183046 : Forces 14 118 17 [1,3,10,0,15,8,11,9,12,6,16,5,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step177274 : Forces 14 118 16 [1,3,10,0,15,8,11,9,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step183044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177275 : Forces 14 118 16 [1,3,10,0,0,8,11,9,12,6,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step167491 : Forces 14 118 15 [1,3,10,0,0,8,11,9,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step177272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177273⟩, step177274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148944 : Forces 14 118 14 [1,3,10,0,0,8,11,9,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167491
  decide +kernel

theorem step110115 : Forces 14 118 13 [1,3,10,0,0,8,11,9,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148944
  decide +kernel

theorem step110116 : Forces 14 118 13 [1,3,10,0,0,8,11,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63369 : Forces 14 118 12 [1,3,10,0,0,8,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110113⟩, step110114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110115⟩, True.intro⟩, step110116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110117 : Forces 14 118 13 [1,3,10,0,0,8,0,9,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step110118 : Forces 14 118 13 [1,3,10,12,0,8,0,9,11,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step110119 : Forces 14 118 13 [1,3,10,0,12,8,0,9,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step110120 : Forces 14 118 13 [1,3,10,0,0,8,12,9,11,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step110121 : Forces 14 118 13 [1,3,10,0,0,8,0,9,11,6,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step63370 : Forces 14 118 12 [1,3,10,0,0,8,0,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step110117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110118⟩, step110119⟩, True.intro⟩, step110120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63371 : Forces 14 118 12 [1,3,10,0,0,8,0,9,0,6,11,5,2] [] Required := by
  refine priced 10001 [(833,p 0xb94941320e61e68841842082102),(834,p 0xa9494111ce61a58841842082102),(833,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step33157 : Forces 14 118 11 [1,3,10,0,0,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63367⟩, step63368⟩, True.intro⟩, step63369⟩, True.intro⟩, step63370⟩, True.intro⟩, step63371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63372 : Forces 14 118 12 [1,3,0,10,0,8,0,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step110122 : Forces 14 118 13 [1,3,11,10,0,8,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step110123 : Forces 14 118 13 [1,3,11,10,12,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step110124 : Forces 14 118 13 [1,3,11,10,0,8,12,9,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step110125 : Forces 14 118 13 [1,3,11,10,0,8,0,9,12,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step110126 : Forces 14 118 13 [1,3,11,10,0,8,0,9,0,6,12,5,2] [] Required := by
  refine collision 0 4 9 13 25 ?_
  decide +kernel

theorem step63373 : Forces 14 118 12 [1,3,11,10,0,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110123⟩, True.intro⟩, step110124⟩, True.intro⟩, step110125⟩, True.intro⟩, step110126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110127 : Forces 14 118 13 [1,3,0,10,11,8,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step110128 : Forces 14 118 13 [1,3,12,10,11,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step110129 : Forces 14 118 13 [1,3,0,10,11,8,12,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step110130 : Forces 14 118 13 [1,3,0,10,11,8,0,9,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step110131 : Forces 14 118 13 [1,3,0,10,11,8,0,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63374 : Forces 14 118 12 [1,3,0,10,11,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110129⟩, True.intro⟩, step110130⟩, True.intro⟩, step110131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110132 : Forces 14 118 13 [1,3,0,10,0,8,11,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step148945 : Forces 14 118 14 [1,3,12,10,0,8,11,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step148946 : Forces 14 118 14 [1,3,12,10,13,8,11,9,0,6,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x6cd5a8d96940a49c524c),(909,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step148947 : Forces 14 118 14 [1,3,12,10,0,8,11,9,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step148948 : Forces 14 118 14 [1,3,12,10,0,8,11,9,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110133 : Forces 14 118 13 [1,3,12,10,0,8,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148947⟩, True.intro⟩, step148948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110134 : Forces 14 118 13 [1,3,0,10,12,8,11,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step148949 : Forces 14 118 14 [1,3,0,10,0,8,11,9,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148950 : Forces 14 118 14 [1,3,13,10,0,8,11,9,12,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step148951 : Forces 14 118 14 [1,3,0,10,13,8,11,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step148952 : Forces 14 118 14 [1,3,0,10,0,8,11,9,12,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110135 : Forces 14 118 13 [1,3,0,10,0,8,11,9,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step148949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148950⟩, True.intro⟩, step148951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110136 : Forces 14 118 13 [1,3,0,10,0,8,11,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63375 : Forces 14 118 12 [1,3,0,10,0,8,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110133⟩, True.intro⟩, step110134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110135⟩, True.intro⟩, step110136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110137 : Forces 14 118 13 [1,3,0,10,0,8,0,9,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step110138 : Forces 14 118 13 [1,3,12,10,0,8,0,9,11,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step110139 : Forces 14 118 13 [1,3,0,10,12,8,0,9,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step110140 : Forces 14 118 13 [1,3,0,10,0,8,12,9,11,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step110141 : Forces 14 118 13 [1,3,0,10,0,8,0,9,11,6,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step63376 : Forces 14 118 12 [1,3,0,10,0,8,0,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step110137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110138⟩, True.intro⟩, step110139⟩, True.intro⟩, step110140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63377 : Forces 14 118 12 [1,3,0,10,0,8,0,9,0,6,11,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xb94941120e61e314824418820c2),(1666,p 0x12948739c294a)] ?_
  decide +kernel

theorem step33158 : Forces 14 118 11 [1,3,0,10,0,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63373⟩, True.intro⟩, step63374⟩, True.intro⟩, step63375⟩, True.intro⟩, step63376⟩, True.intro⟩, step63377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63378 : Forces 14 118 12 [1,3,0,0,10,8,0,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step110142 : Forces 14 118 13 [1,3,11,0,10,8,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step110143 : Forces 14 118 13 [1,3,11,12,10,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step148953 : Forces 14 118 14 [1,3,11,0,10,8,12,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148954 : Forces 14 118 14 [1,3,11,13,10,8,12,9,0,6,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x6cd5a8d96940a49c524c),(909,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step183047 : Forces 14 118 17 [1,3,11,0,10,8,12,9,13,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183048 : Forces 14 118 17 [1,3,11,16,10,8,12,9,13,6,0,5,2] [] Required := by
  refine collision 1 5 6 10 40 ?_
  decide +kernel

theorem step183049 : Forces 14 118 17 [1,3,11,0,10,8,12,9,13,6,16,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step177276 : Forces 14 118 16 [1,3,11,0,10,8,12,9,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step183047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167492 : Forces 14 118 15 [1,3,11,0,10,8,12,9,13,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step177276
  decide +kernel

theorem step148955 : Forces 14 118 14 [1,3,11,0,10,8,12,9,13,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167492
  decide +kernel

theorem step148956 : Forces 14 118 14 [1,3,11,0,10,8,12,9,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110144 : Forces 14 118 13 [1,3,11,0,10,8,12,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148955⟩, True.intro⟩, step148956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110145 : Forces 14 118 13 [1,3,11,0,10,8,0,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step110146 : Forces 14 118 13 [1,3,11,0,10,8,0,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step63379 : Forces 14 118 12 [1,3,11,0,10,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110143⟩, True.intro⟩, True.intro⟩, step110144⟩, True.intro⟩, step110145⟩, True.intro⟩, step110146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110147 : Forces 14 118 13 [1,3,0,11,10,8,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step110148 : Forces 14 118 13 [1,3,12,11,10,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step110149 : Forces 14 118 13 [1,3,0,11,10,8,12,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step110150 : Forces 14 118 13 [1,3,0,11,10,8,0,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step110151 : Forces 14 118 13 [1,3,0,11,10,8,0,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step63380 : Forces 14 118 12 [1,3,0,11,10,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110149⟩, True.intro⟩, step110150⟩, True.intro⟩, step110151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110152 : Forces 14 118 13 [1,3,0,0,10,8,11,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step148957 : Forces 14 118 14 [1,3,12,0,10,8,11,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148958 : Forces 14 118 14 [1,3,12,13,10,8,11,9,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step148959 : Forces 14 118 14 [1,3,12,0,10,8,11,9,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step148960 : Forces 14 118 14 [1,3,12,0,10,8,11,9,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110153 : Forces 14 118 13 [1,3,12,0,10,8,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148959⟩, True.intro⟩, step148960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148961 : Forces 14 118 14 [1,3,0,12,10,8,11,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148962 : Forces 14 118 14 [1,3,13,12,10,8,11,9,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step148963 : Forces 14 118 14 [1,3,0,12,10,8,11,9,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step148964 : Forces 14 118 14 [1,3,0,12,10,8,11,9,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110154 : Forces 14 118 13 [1,3,0,12,10,8,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148963⟩, True.intro⟩, step148964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110155 : Forces 14 118 13 [1,3,0,0,10,8,11,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step110156 : Forces 14 118 13 [1,3,0,0,10,8,11,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63381 : Forces 14 118 12 [1,3,0,0,10,8,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110153⟩, step110154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110155⟩, True.intro⟩, step110156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110157 : Forces 14 118 13 [1,3,0,0,10,8,0,9,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step148965 : Forces 14 118 14 [1,3,12,0,10,8,0,9,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step148966 : Forces 14 118 14 [1,3,12,13,10,8,0,9,11,6,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a94730939439c8)] ?_
  decide +kernel

theorem step167493 : Forces 14 118 15 [1,3,12,0,10,8,13,9,11,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step167494 : Forces 14 118 15 [1,3,12,14,10,8,13,9,11,6,0,5,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step167495 : Forces 14 118 15 [1,3,12,0,10,8,13,9,11,6,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step148967 : Forces 14 118 14 [1,3,12,0,10,8,13,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step167493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148968 : Forces 14 118 14 [1,3,12,0,10,8,0,9,11,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step110158 : Forces 14 118 13 [1,3,12,0,10,8,0,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148966⟩, True.intro⟩, True.intro⟩, step148967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110159 : Forces 14 118 13 [1,3,0,12,10,8,0,9,11,6,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step110160 : Forces 14 118 13 [1,3,0,0,10,8,12,9,11,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step110161 : Forces 14 118 13 [1,3,0,0,10,8,0,9,11,6,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step63382 : Forces 14 118 12 [1,3,0,0,10,8,0,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step110157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110158⟩, step110159⟩, True.intro⟩, True.intro⟩, step110160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63383 : Forces 14 118 12 [1,3,0,0,10,8,0,9,0,6,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step33159 : Forces 14 118 11 [1,3,0,0,10,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63379⟩, step63380⟩, True.intro⟩, True.intro⟩, step63381⟩, True.intro⟩, step63382⟩, True.intro⟩, step63383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63384 : Forces 14 118 12 [1,3,0,0,0,8,10,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step110162 : Forces 14 118 13 [1,3,11,0,0,8,10,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step110163 : Forces 14 118 13 [1,3,11,12,0,8,10,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step148969 : Forces 14 118 14 [1,3,11,0,12,8,10,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148970 : Forces 14 118 14 [1,3,11,13,12,8,10,9,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step148971 : Forces 14 118 14 [1,3,11,0,12,8,10,9,13,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step148972 : Forces 14 118 14 [1,3,11,0,12,8,10,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step110164 : Forces 14 118 13 [1,3,11,0,12,8,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148971⟩, True.intro⟩, step148972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110165 : Forces 14 118 13 [1,3,11,0,0,8,10,9,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step110166 : Forces 14 118 13 [1,3,11,0,0,8,10,9,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63385 : Forces 14 118 12 [1,3,11,0,0,8,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110163⟩, step110164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110165⟩, True.intro⟩, step110166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110167 : Forces 14 118 13 [1,3,0,11,0,8,10,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step110168 : Forces 14 118 13 [1,3,12,11,0,8,10,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step148973 : Forces 14 118 14 [1,3,0,11,12,8,10,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148974 : Forces 14 118 14 [1,3,13,11,12,8,10,9,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step148975 : Forces 14 118 14 [1,3,0,11,12,8,10,9,13,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step148976 : Forces 14 118 14 [1,3,0,11,12,8,10,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step110169 : Forces 14 118 13 [1,3,0,11,12,8,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148975⟩, True.intro⟩, step148976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110170 : Forces 14 118 13 [1,3,0,11,0,8,10,9,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step110171 : Forces 14 118 13 [1,3,0,11,0,8,10,9,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63386 : Forces 14 118 12 [1,3,0,11,0,8,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110168⟩, True.intro⟩, step110169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110170⟩, True.intro⟩, step110171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63387 : Forces 14 118 12 [1,3,0,0,11,8,10,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step110172 : Forces 14 118 13 [1,3,0,0,0,8,10,9,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step148977 : Forces 14 118 14 [1,3,12,0,0,8,10,9,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step167496 : Forces 14 118 15 [1,3,12,13,0,8,10,9,11,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step167497 : Forces 14 118 15 [1,3,12,13,14,8,10,9,11,6,0,5,2] [] Required := by
  refine collision 3 5 5 8 27 ?_
  decide +kernel

theorem step167498 : Forces 14 118 15 [1,3,12,13,0,8,10,9,11,6,14,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step148978 : Forces 14 118 14 [1,3,12,13,0,8,10,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step167496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167499 : Forces 14 118 15 [1,3,12,0,13,8,10,9,11,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step167500 : Forces 14 118 15 [1,3,12,14,13,8,10,9,11,6,0,5,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step167501 : Forces 14 118 15 [1,3,12,0,13,8,10,9,11,6,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step148979 : Forces 14 118 14 [1,3,12,0,13,8,10,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step167499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148980 : Forces 14 118 14 [1,3,12,0,0,8,10,9,11,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step110173 : Forces 14 118 13 [1,3,12,0,0,8,10,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148978⟩, step148979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148981 : Forces 14 118 14 [1,3,0,12,0,8,10,9,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148982 : Forces 14 118 14 [1,3,13,12,0,8,10,9,11,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step148983 : Forces 14 118 14 [1,3,0,12,13,8,10,9,11,6,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step148984 : Forces 14 118 14 [1,3,0,12,0,8,10,9,11,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step110174 : Forces 14 118 13 [1,3,0,12,0,8,10,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148982⟩, True.intro⟩, step148983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110175 : Forces 14 118 13 [1,3,0,0,12,8,10,9,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step110176 : Forces 14 118 13 [1,3,0,0,0,8,10,9,11,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63388 : Forces 14 118 12 [1,3,0,0,0,8,10,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step110172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110173⟩, step110174⟩, step110175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63389 : Forces 14 118 12 [1,3,0,0,0,8,10,9,0,6,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step33160 : Forces 14 118 11 [1,3,0,0,0,8,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63385⟩, step63386⟩, step63387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63388⟩, True.intro⟩, step63389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63390 : Forces 14 118 12 [1,3,0,0,0,8,0,9,10,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step110177 : Forces 14 118 13 [1,3,11,0,0,8,0,9,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step148985 : Forces 14 118 14 [1,3,11,12,0,8,0,9,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step148986 : Forces 14 118 14 [1,3,11,12,13,8,0,9,10,6,0,5,2] [] Required := by
  refine collision 3 5 7 10 25 ?_
  decide +kernel

theorem step148987 : Forces 14 118 14 [1,3,11,12,0,8,13,9,10,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a1a2948),(5000,p 0x294a)] ?_
  decide +kernel

theorem step148988 : Forces 14 118 14 [1,3,11,12,0,8,0,9,10,6,13,5,2] [] Required := by
  refine collision 1 4 9 13 26 ?_
  decide +kernel

theorem step110178 : Forces 14 118 13 [1,3,11,12,0,8,0,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148986⟩, True.intro⟩, step148987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148989 : Forces 14 118 14 [1,3,11,0,12,8,0,9,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step148990 : Forces 14 118 14 [1,3,11,13,12,8,0,9,10,6,0,5,2] [] Required := by
  refine collision 3 5 7 10 25 ?_
  decide +kernel

theorem step185661 : Forces 14 118 18 [1,3,11,0,12,8,13,9,10,6,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185662 : Forces 14 118 18 [1,3,11,17,12,8,13,9,10,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step185663 : Forces 14 118 18 [1,3,11,0,12,8,13,9,10,6,17,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step183050 : Forces 14 118 17 [1,3,11,0,12,8,13,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step185661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177277 : Forces 14 118 16 [1,3,11,0,12,8,13,9,10,6,0,5,2] [] Required := by
  refine advance 8 10 ?_ step183050
  decide +kernel

theorem step167502 : Forces 14 118 15 [1,3,11,0,12,8,13,9,10,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step177277
  decide +kernel

theorem step148991 : Forces 14 118 14 [1,3,11,0,12,8,13,9,10,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167502
  decide +kernel

theorem step148992 : Forces 14 118 14 [1,3,11,0,12,8,0,9,10,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step110179 : Forces 14 118 13 [1,3,11,0,12,8,0,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148990⟩, True.intro⟩, True.intro⟩, step148991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148993 : Forces 14 118 14 [1,3,11,0,0,8,12,9,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step148994 : Forces 14 118 14 [1,3,11,13,0,8,12,9,10,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a1a2948),(5000,p 0x294a)] ?_
  decide +kernel

theorem step148995 : Forces 14 118 14 [1,3,11,0,13,8,12,9,10,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step148996 : Forces 14 118 14 [1,3,11,0,0,8,12,9,10,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110180 : Forces 14 118 13 [1,3,11,0,0,8,12,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148994⟩, step148995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110181 : Forces 14 118 13 [1,3,11,0,0,8,0,9,10,6,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step63391 : Forces 14 118 12 [1,3,11,0,0,8,0,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110178⟩, step110179⟩, True.intro⟩, step110180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110182 : Forces 14 118 13 [1,3,0,11,0,8,0,9,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step110183 : Forces 14 118 13 [1,3,12,11,0,8,0,9,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step110184 : Forces 14 118 13 [1,3,0,11,12,8,0,9,10,6,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step148997 : Forces 14 118 14 [1,3,0,11,0,8,12,9,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148998 : Forces 14 118 14 [1,3,13,11,0,8,12,9,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step148999 : Forces 14 118 14 [1,3,0,11,13,8,12,9,10,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step149000 : Forces 14 118 14 [1,3,0,11,0,8,12,9,10,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110185 : Forces 14 118 13 [1,3,0,11,0,8,12,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148998⟩, True.intro⟩, step148999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110186 : Forces 14 118 13 [1,3,0,11,0,8,0,9,10,6,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step63392 : Forces 14 118 12 [1,3,0,11,0,8,0,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110183⟩, True.intro⟩, step110184⟩, True.intro⟩, step110185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63393 : Forces 14 118 12 [1,3,0,0,11,8,0,9,10,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step63394 : Forces 14 118 12 [1,3,0,0,0,8,11,9,10,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step63395 : Forces 14 118 12 [1,3,0,0,0,8,0,9,10,6,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step33161 : Forces 14 118 11 [1,3,0,0,0,8,0,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step63390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63391⟩, step63392⟩, step63393⟩, True.intro⟩, step63394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33162 : Forces 14 118 11 [1,3,0,0,0,8,0,9,0,6,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x1729282641cc3cd24418820c2),(1,p 0x1525282239cc34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step17613 : Forces 14 118 10 [1,3,0,0,0,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33157⟩, step33158⟩, step33159⟩, True.intro⟩, step33160⟩, True.intro⟩, step33161⟩, True.intro⟩, step33162⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
