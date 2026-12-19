import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33233 : Forces 14 118 11 [1,3,0,0,0,9,0,8,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step63630 : Forces 14 118 12 [1,3,10,0,0,9,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step63631 : Forces 14 118 12 [1,3,10,11,0,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0990730f18a40a51852882942),(1053,p 0x6cd5a8a94941120e61a2948),(2632,p 0x12948739c294a)] ?_
  decide +kernel

theorem step110613 : Forces 14 118 13 [1,3,10,0,11,9,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step110614 : Forces 14 118 13 [1,3,10,12,11,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step110615 : Forces 14 118 13 [1,3,10,0,11,9,12,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step110616 : Forces 14 118 13 [1,3,10,0,11,9,0,8,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step110617 : Forces 14 118 13 [1,3,10,0,11,9,0,8,0,6,12,5,2] [] Required := by
  refine priced 20 [(3,p 0x5ca4a0890730739468841842082102),(1,p 0x2a4a504473982108),(1,p 0x264a503c73982108)] ?_
  decide +kernel

theorem step63632 : Forces 14 118 12 [1,3,10,0,11,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110614⟩, True.intro⟩, True.intro⟩, step110615⟩, True.intro⟩, step110616⟩, True.intro⟩, step110617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110618 : Forces 14 118 13 [1,3,10,0,0,9,11,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step110619 : Forces 14 118 13 [1,3,10,12,0,9,11,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step177368 : Forces 14 118 16 [1,3,10,0,12,9,11,8,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177369 : Forces 14 118 16 [1,3,10,15,12,9,11,8,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step177370 : Forces 14 118 16 [1,3,10,0,12,9,11,8,15,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step177371 : Forces 14 118 16 [1,3,10,0,12,9,11,8,0,6,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step167583 : Forces 14 118 15 [1,3,10,0,12,9,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177370⟩, True.intro⟩, step177371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149335 : Forces 14 118 14 [1,3,10,0,12,9,11,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167583
  decide +kernel

theorem step110620 : Forces 14 118 13 [1,3,10,0,12,9,11,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step149335
  decide +kernel

theorem step110621 : Forces 14 118 13 [1,3,10,0,0,9,11,8,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step110622 : Forces 14 118 13 [1,3,10,0,0,9,11,8,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63633 : Forces 14 118 12 [1,3,10,0,0,9,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110619⟩, step110620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110621⟩, True.intro⟩, step110622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110623 : Forces 14 118 13 [1,3,10,0,0,9,0,8,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step110624 : Forces 14 118 13 [1,3,10,12,0,9,0,8,11,6,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step177372 : Forces 14 118 16 [1,3,10,0,12,9,0,8,11,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step177373 : Forces 14 118 16 [1,3,10,15,12,9,0,8,11,6,0,5,2] [] Required := by
  refine collision 2 4 7 10 25 ?_
  decide +kernel

theorem step183087 : Forces 14 118 17 [1,3,10,0,12,9,15,8,11,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186571 : Forces 14 118 19 [1,3,10,16,12,9,15,8,11,6,0,5,2] [18] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad0),(2,p 0x366ad4),(2,p 0x6ad6)] ?_
  decide +kernel

theorem step186572 : Forces 14 118 19 [1,3,10,16,12,9,15,8,11,6,18,5,2] [] Required := by
  refine collision 7 10 10 13 25 ?_
  decide +kernel

theorem step185664 : Forces 14 118 18 [1,3,10,16,12,9,15,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step186571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183088 : Forces 14 118 17 [1,3,10,16,12,9,15,8,11,6,0,5,2] [] Required := by
  refine advance 8 10 ?_ step185664
  decide +kernel

theorem step183089 : Forces 14 118 17 [1,3,10,0,12,9,15,8,11,6,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step177374 : Forces 14 118 16 [1,3,10,0,12,9,15,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step183087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177375 : Forces 14 118 16 [1,3,10,0,12,9,0,8,11,6,15,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step167584 : Forces 14 118 15 [1,3,10,0,12,9,0,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step177372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177373⟩, True.intro⟩, True.intro⟩, step177374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149336 : Forces 14 118 14 [1,3,10,0,12,9,0,8,11,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167584
  decide +kernel

theorem step110625 : Forces 14 118 13 [1,3,10,0,12,9,0,8,11,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step149336
  decide +kernel

theorem step110626 : Forces 14 118 13 [1,3,10,0,0,9,12,8,11,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a1a58841842082102),(1666,p 0x162108),(3334,p 0x294a)] ?_
  decide +kernel

theorem step110627 : Forces 14 118 13 [1,3,10,0,0,9,0,8,11,6,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step63634 : Forces 14 118 12 [1,3,10,0,0,9,0,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step110623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110624⟩, step110625⟩, True.intro⟩, step110626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63635 : Forces 14 118 12 [1,3,10,0,0,9,0,8,0,6,11,5,2] [] Required := by
  refine priced 10001 [(833,p 0xb94941320e61e68841842082102),(834,p 0xa9494111ce61a58841842082102),(833,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step33234 : Forces 14 118 11 [1,3,10,0,0,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63631⟩, step63632⟩, True.intro⟩, step63633⟩, True.intro⟩, step63634⟩, True.intro⟩, step63635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63636 : Forces 14 118 12 [1,3,0,10,0,9,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step110628 : Forces 14 118 13 [1,3,11,10,0,9,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step110629 : Forces 14 118 13 [1,3,11,10,12,9,0,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step110630 : Forces 14 118 13 [1,3,11,10,0,9,12,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step149337 : Forces 14 118 14 [1,3,11,10,0,9,0,8,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step149338 : Forces 14 118 14 [1,3,11,10,13,9,0,8,12,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c8)] ?_
  decide +kernel

theorem step149339 : Forces 14 118 14 [1,3,11,10,0,9,13,8,12,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step149340 : Forces 14 118 14 [1,3,11,10,0,9,0,8,12,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step110631 : Forces 14 118 13 [1,3,11,10,0,9,0,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step149337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149338⟩, True.intro⟩, step149339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110632 : Forces 14 118 13 [1,3,11,10,0,9,0,8,0,6,12,5,2] [] Required := by
  refine collision 0 4 9 13 25 ?_
  decide +kernel

theorem step63637 : Forces 14 118 12 [1,3,11,10,0,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110629⟩, True.intro⟩, step110630⟩, True.intro⟩, step110631⟩, True.intro⟩, step110632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110633 : Forces 14 118 13 [1,3,0,10,11,9,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step110634 : Forces 14 118 13 [1,3,12,10,11,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step110635 : Forces 14 118 13 [1,3,0,10,11,9,12,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step110636 : Forces 14 118 13 [1,3,0,10,11,9,0,8,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step149341 : Forces 14 118 14 [1,3,0,10,11,9,0,8,0,6,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step149342 : Forces 14 118 14 [1,3,13,10,11,9,0,8,0,6,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step149343 : Forces 14 118 14 [1,3,0,10,11,9,13,8,0,6,12,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step149344 : Forces 14 118 14 [1,3,0,10,11,9,0,8,13,6,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step110637 : Forces 14 118 13 [1,3,0,10,11,9,0,8,0,6,12,5,2] [] Required := by
  refine splitGap ?_ step149341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149343⟩, True.intro⟩, step149344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63638 : Forces 14 118 12 [1,3,0,10,11,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110635⟩, True.intro⟩, step110636⟩, True.intro⟩, step110637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110638 : Forces 14 118 13 [1,3,0,10,0,9,11,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step149345 : Forces 14 118 14 [1,3,12,10,0,9,11,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step149346 : Forces 14 118 14 [1,3,12,10,13,9,11,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step149347 : Forces 14 118 14 [1,3,12,10,0,9,11,8,13,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step149348 : Forces 14 118 14 [1,3,12,10,0,9,11,8,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110639 : Forces 14 118 13 [1,3,12,10,0,9,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149347⟩, True.intro⟩, step149348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149349 : Forces 14 118 14 [1,3,0,10,12,9,11,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149350 : Forces 14 118 14 [1,3,13,10,12,9,11,8,0,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c),(1,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step149351 : Forces 14 118 14 [1,3,0,10,12,9,11,8,13,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step149352 : Forces 14 118 14 [1,3,0,10,12,9,11,8,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110640 : Forces 14 118 13 [1,3,0,10,12,9,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149351⟩, True.intro⟩, step149352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110641 : Forces 14 118 13 [1,3,0,10,0,9,11,8,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step110642 : Forces 14 118 13 [1,3,0,10,0,9,11,8,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63639 : Forces 14 118 12 [1,3,0,10,0,9,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110639⟩, True.intro⟩, step110640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110641⟩, True.intro⟩, step110642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110643 : Forces 14 118 13 [1,3,0,10,0,9,0,8,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step110644 : Forces 14 118 13 [1,3,12,10,0,9,0,8,11,6,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step110645 : Forces 14 118 13 [1,3,0,10,12,9,0,8,11,6,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step149353 : Forces 14 118 14 [1,3,0,10,0,9,12,8,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149354 : Forces 14 118 14 [1,3,13,10,0,9,12,8,11,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step149355 : Forces 14 118 14 [1,3,0,10,13,9,12,8,11,6,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step149356 : Forces 14 118 14 [1,3,0,10,0,9,12,8,11,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110646 : Forces 14 118 13 [1,3,0,10,0,9,12,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step149353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149354⟩, True.intro⟩, step149355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110647 : Forces 14 118 13 [1,3,0,10,0,9,0,8,11,6,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step63640 : Forces 14 118 12 [1,3,0,10,0,9,0,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step110643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110644⟩, True.intro⟩, step110645⟩, True.intro⟩, step110646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63641 : Forces 14 118 12 [1,3,0,10,0,9,0,8,0,6,11,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step33235 : Forces 14 118 11 [1,3,0,10,0,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63637⟩, True.intro⟩, step63638⟩, True.intro⟩, step63639⟩, True.intro⟩, step63640⟩, True.intro⟩, step63641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63642 : Forces 14 118 12 [1,3,0,0,10,9,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step110648 : Forces 14 118 13 [1,3,11,0,10,9,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step110649 : Forces 14 118 13 [1,3,11,12,10,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step149357 : Forces 14 118 14 [1,3,11,0,10,9,12,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149358 : Forces 14 118 14 [1,3,11,13,10,9,12,8,0,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c),(1,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step149359 : Forces 14 118 14 [1,3,11,0,10,9,12,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step149360 : Forces 14 118 14 [1,3,11,0,10,9,12,8,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110650 : Forces 14 118 13 [1,3,11,0,10,9,12,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149359⟩, True.intro⟩, step149360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149361 : Forces 14 118 14 [1,3,11,0,10,9,0,8,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step149362 : Forces 14 118 14 [1,3,11,13,10,9,0,8,12,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c8)] ?_
  decide +kernel

theorem step183090 : Forces 14 118 17 [1,3,11,0,10,9,13,8,12,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183091 : Forces 14 118 17 [1,3,11,16,10,9,13,8,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 10 26 ?_
  decide +kernel

theorem step183092 : Forces 14 118 17 [1,3,11,0,10,9,13,8,12,6,16,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step177376 : Forces 14 118 16 [1,3,11,0,10,9,13,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step183090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167585 : Forces 14 118 15 [1,3,11,0,10,9,13,8,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step177376
  decide +kernel

theorem step149363 : Forces 14 118 14 [1,3,11,0,10,9,13,8,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167585
  decide +kernel

theorem step149364 : Forces 14 118 14 [1,3,11,0,10,9,0,8,12,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step110651 : Forces 14 118 13 [1,3,11,0,10,9,0,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step149361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149362⟩, True.intro⟩, True.intro⟩, step149363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110652 : Forces 14 118 13 [1,3,11,0,10,9,0,8,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63643 : Forces 14 118 12 [1,3,11,0,10,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110649⟩, True.intro⟩, True.intro⟩, step110650⟩, True.intro⟩, step110651⟩, True.intro⟩, step110652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110653 : Forces 14 118 13 [1,3,0,11,10,9,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step110654 : Forces 14 118 13 [1,3,12,11,10,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step110655 : Forces 14 118 13 [1,3,0,11,10,9,12,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step110656 : Forces 14 118 13 [1,3,0,11,10,9,0,8,12,6,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step110657 : Forces 14 118 13 [1,3,0,11,10,9,0,8,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63644 : Forces 14 118 12 [1,3,0,11,10,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110655⟩, True.intro⟩, step110656⟩, True.intro⟩, step110657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63645 : Forces 14 118 12 [1,3,0,0,10,9,11,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step63646 : Forces 14 118 12 [1,3,0,0,10,9,0,8,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step63647 : Forces 14 118 12 [1,3,0,0,10,9,0,8,0,6,11,5,2] [] Required := by
  refine priced 3 [(1,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step33236 : Forces 14 118 11 [1,3,0,0,10,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63643⟩, step63644⟩, True.intro⟩, True.intro⟩, step63645⟩, True.intro⟩, step63646⟩, True.intro⟩, step63647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63648 : Forces 14 118 12 [1,3,0,0,0,9,10,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step110658 : Forces 14 118 13 [1,3,11,0,0,9,10,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step110659 : Forces 14 118 13 [1,3,11,12,0,9,10,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step149365 : Forces 14 118 14 [1,3,11,0,12,9,10,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149366 : Forces 14 118 14 [1,3,11,13,12,9,10,8,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step149367 : Forces 14 118 14 [1,3,11,0,12,9,10,8,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step149368 : Forces 14 118 14 [1,3,11,0,12,9,10,8,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step110660 : Forces 14 118 13 [1,3,11,0,12,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149367⟩, True.intro⟩, step149368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110661 : Forces 14 118 13 [1,3,11,0,0,9,10,8,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step110662 : Forces 14 118 13 [1,3,11,0,0,9,10,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63649 : Forces 14 118 12 [1,3,11,0,0,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110659⟩, step110660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110661⟩, True.intro⟩, step110662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110663 : Forces 14 118 13 [1,3,0,11,0,9,10,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step110664 : Forces 14 118 13 [1,3,12,11,0,9,10,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step149369 : Forces 14 118 14 [1,3,0,11,12,9,10,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149370 : Forces 14 118 14 [1,3,13,11,12,9,10,8,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step149371 : Forces 14 118 14 [1,3,0,11,12,9,10,8,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step149372 : Forces 14 118 14 [1,3,0,11,12,9,10,8,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step110665 : Forces 14 118 13 [1,3,0,11,12,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149371⟩, True.intro⟩, step149372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110666 : Forces 14 118 13 [1,3,0,11,0,9,10,8,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step110667 : Forces 14 118 13 [1,3,0,11,0,9,10,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63650 : Forces 14 118 12 [1,3,0,11,0,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110664⟩, True.intro⟩, step110665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110666⟩, True.intro⟩, step110667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110668 : Forces 14 118 13 [1,3,0,0,11,9,10,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step149373 : Forces 14 118 14 [1,3,12,0,11,9,10,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167586 : Forces 14 118 15 [1,3,12,13,11,9,10,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step167587 : Forces 14 118 15 [1,3,12,13,11,9,10,8,14,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step167588 : Forces 14 118 15 [1,3,12,13,11,9,10,8,0,6,14,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step149374 : Forces 14 118 14 [1,3,12,13,11,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step167586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167587⟩, True.intro⟩, step167588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149375 : Forces 14 118 14 [1,3,12,0,11,9,10,8,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step149376 : Forces 14 118 14 [1,3,12,0,11,9,10,8,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step110669 : Forces 14 118 13 [1,3,12,0,11,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149375⟩, True.intro⟩, step149376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149377 : Forces 14 118 14 [1,3,0,12,11,9,10,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step167589 : Forces 14 118 15 [1,3,13,12,11,9,10,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step167590 : Forces 14 118 15 [1,3,13,12,11,9,10,8,14,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step167591 : Forces 14 118 15 [1,3,13,12,11,9,10,8,0,6,14,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step149378 : Forces 14 118 14 [1,3,13,12,11,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step167589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167590⟩, True.intro⟩, step167591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149379 : Forces 14 118 14 [1,3,0,12,11,9,10,8,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step149380 : Forces 14 118 14 [1,3,0,12,11,9,10,8,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step110670 : Forces 14 118 13 [1,3,0,12,11,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149379⟩, True.intro⟩, step149380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110671 : Forces 14 118 13 [1,3,0,0,11,9,10,8,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step110672 : Forces 14 118 13 [1,3,0,0,11,9,10,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63651 : Forces 14 118 12 [1,3,0,0,11,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110669⟩, step110670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110671⟩, True.intro⟩, step110672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63652 : Forces 14 118 12 [1,3,0,0,0,9,10,8,11,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step63653 : Forces 14 118 12 [1,3,0,0,0,9,10,8,0,6,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step33237 : Forces 14 118 11 [1,3,0,0,0,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63649⟩, step63650⟩, step63651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63652⟩, True.intro⟩, step63653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63654 : Forces 14 118 12 [1,3,0,0,0,9,0,8,10,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step110673 : Forces 14 118 13 [1,3,11,0,0,9,0,8,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step149381 : Forces 14 118 14 [1,3,11,12,0,9,0,8,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step149382 : Forces 14 118 14 [1,3,11,12,13,9,0,8,10,6,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a94730939439c8)] ?_
  decide +kernel

theorem step149383 : Forces 14 118 14 [1,3,11,12,0,9,13,8,10,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a1a2948),(5000,p 0x294a)] ?_
  decide +kernel

theorem step149384 : Forces 14 118 14 [1,3,11,12,0,9,0,8,10,6,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step110674 : Forces 14 118 13 [1,3,11,12,0,9,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step149381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149382⟩, True.intro⟩, step149383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149385 : Forces 14 118 14 [1,3,11,0,12,9,0,8,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step149386 : Forces 14 118 14 [1,3,11,13,12,9,0,8,10,6,0,5,2] [] Required := by
  refine collision 2 4 7 10 24 ?_
  decide +kernel

theorem step149387 : Forces 14 118 14 [1,3,11,0,12,9,13,8,10,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step149388 : Forces 14 118 14 [1,3,11,0,12,9,0,8,10,6,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step110675 : Forces 14 118 13 [1,3,11,0,12,9,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step149385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149386⟩, True.intro⟩, True.intro⟩, step149387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149389 : Forces 14 118 14 [1,3,11,0,0,9,12,8,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step149390 : Forces 14 118 14 [1,3,11,13,0,9,12,8,10,6,0,5,2] [] Required := by
  refine collision 2 4 7 10 24 ?_
  decide +kernel

theorem step185665 : Forces 14 118 18 [1,3,11,0,13,9,12,8,10,6,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185666 : Forces 14 118 18 [1,3,11,17,13,9,12,8,10,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 30 ?_
  decide +kernel

theorem step185667 : Forces 14 118 18 [1,3,11,0,13,9,12,8,10,6,17,5,2] [] Required := by
  refine collision 7 10 10 13 24 ?_
  decide +kernel

theorem step183093 : Forces 14 118 17 [1,3,11,0,13,9,12,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step185665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177377 : Forces 14 118 16 [1,3,11,0,13,9,12,8,10,6,0,5,2] [] Required := by
  refine advance 8 10 ?_ step183093
  decide +kernel

theorem step167592 : Forces 14 118 15 [1,3,11,0,13,9,12,8,10,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step177377
  decide +kernel

theorem step149391 : Forces 14 118 14 [1,3,11,0,13,9,12,8,10,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167592
  decide +kernel

theorem step149392 : Forces 14 118 14 [1,3,11,0,0,9,12,8,10,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110676 : Forces 14 118 13 [1,3,11,0,0,9,12,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step149389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149390⟩, step149391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110677 : Forces 14 118 13 [1,3,11,0,0,9,0,8,10,6,12,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step63655 : Forces 14 118 12 [1,3,11,0,0,9,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110674⟩, step110675⟩, True.intro⟩, step110676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110678 : Forces 14 118 13 [1,3,0,11,0,9,0,8,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step110679 : Forces 14 118 13 [1,3,12,11,0,9,0,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step110680 : Forces 14 118 13 [1,3,0,11,12,9,0,8,10,6,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step149393 : Forces 14 118 14 [1,3,0,11,0,9,12,8,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149394 : Forces 14 118 14 [1,3,13,11,0,9,12,8,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step149395 : Forces 14 118 14 [1,3,0,11,13,9,12,8,10,6,0,5,2] [] Required := by
  refine collision 3 5 7 10 24 ?_
  decide +kernel

theorem step149396 : Forces 14 118 14 [1,3,0,11,0,9,12,8,10,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110681 : Forces 14 118 13 [1,3,0,11,0,9,12,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step149393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149394⟩, True.intro⟩, step149395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110682 : Forces 14 118 13 [1,3,0,11,0,9,0,8,10,6,12,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step63656 : Forces 14 118 12 [1,3,0,11,0,9,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110679⟩, True.intro⟩, step110680⟩, True.intro⟩, step110681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110683 : Forces 14 118 13 [1,3,0,0,11,9,0,8,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step110684 : Forces 14 118 13 [1,3,12,0,11,9,0,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step110685 : Forces 14 118 13 [1,3,0,12,11,9,0,8,10,6,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step110686 : Forces 14 118 13 [1,3,0,0,11,9,12,8,10,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step110687 : Forces 14 118 13 [1,3,0,0,11,9,0,8,10,6,12,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step63657 : Forces 14 118 12 [1,3,0,0,11,9,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110684⟩, step110685⟩, True.intro⟩, True.intro⟩, step110686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110688 : Forces 14 118 13 [1,3,0,0,0,9,11,8,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step110689 : Forces 14 118 13 [1,3,12,0,0,9,11,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step149397 : Forces 14 118 14 [1,3,0,12,0,9,11,8,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149398 : Forces 14 118 14 [1,3,13,12,0,9,11,8,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step149399 : Forces 14 118 14 [1,3,0,12,13,9,11,8,10,6,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step149400 : Forces 14 118 14 [1,3,0,12,0,9,11,8,10,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110690 : Forces 14 118 13 [1,3,0,12,0,9,11,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step149397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149398⟩, True.intro⟩, step149399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149401 : Forces 14 118 14 [1,3,0,0,12,9,11,8,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step149402 : Forces 14 118 14 [1,3,13,0,12,9,11,8,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step149403 : Forces 14 118 14 [1,3,0,13,12,9,11,8,10,6,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48d5a05ace34618830c2),(1,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step149404 : Forces 14 118 14 [1,3,0,0,12,9,11,8,10,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110691 : Forces 14 118 13 [1,3,0,0,12,9,11,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step149401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149402⟩, step149403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110692 : Forces 14 118 13 [1,3,0,0,0,9,11,8,10,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63658 : Forces 14 118 12 [1,3,0,0,0,9,11,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110689⟩, step110690⟩, step110691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63659 : Forces 14 118 12 [1,3,0,0,0,9,0,8,10,6,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step33238 : Forces 14 118 11 [1,3,0,0,0,9,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step63654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63655⟩, step63656⟩, step63657⟩, True.intro⟩, step63658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33239 : Forces 14 118 11 [1,3,0,0,0,9,0,8,0,6,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x1729282641cc3cd24418820c2),(1,p 0x1525282239cc34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step17628 : Forces 14 118 10 [1,3,0,0,0,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33234⟩, step33235⟩, step33236⟩, True.intro⟩, step33237⟩, True.intro⟩, step33238⟩, True.intro⟩, step33239⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
