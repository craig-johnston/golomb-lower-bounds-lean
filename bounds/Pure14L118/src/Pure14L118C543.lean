import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33240 : Forces 14 118 11 [1,3,0,0,0,0,9,8,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step63660 : Forces 14 118 12 [1,3,10,0,0,0,9,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a278c41852082902),(2,p 0x6cd5a8a94940949c89e68841842082102),(2,p 0x6ad64c94a079a2108)] ?_
  decide +kernel

theorem step63661 : Forces 14 118 12 [1,3,10,11,0,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1053,p 0x366ad45ca4a0524e44f18a40a51852882942),(526,p 0x6cc5a8a94940949c89a2948)] ?_
  decide +kernel

theorem step110693 : Forces 14 118 13 [1,3,10,0,11,0,9,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step110694 : Forces 14 118 13 [1,3,10,12,11,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step177378 : Forces 14 118 16 [1,3,10,0,11,12,9,8,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177379 : Forces 14 118 16 [1,3,10,15,11,12,9,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step177380 : Forces 14 118 16 [1,3,10,0,11,12,9,8,15,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step177381 : Forces 14 118 16 [1,3,10,0,11,12,9,8,0,6,15,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step167593 : Forces 14 118 15 [1,3,10,0,11,12,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177380⟩, True.intro⟩, step177381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149405 : Forces 14 118 14 [1,3,10,0,11,12,9,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167593
  decide +kernel

theorem step110695 : Forces 14 118 13 [1,3,10,0,11,12,9,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step149405
  decide +kernel

theorem step110696 : Forces 14 118 13 [1,3,10,0,11,0,9,8,12,6,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x6cd5a85ad244731458a41842082102),(1428,p 0x63182108),(1429,p 0x318c)] ?_
  decide +kernel

theorem step110697 : Forces 14 118 13 [1,3,10,0,11,0,9,8,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step63662 : Forces 14 118 12 [1,3,10,0,11,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110694⟩, True.intro⟩, step110695⟩, True.intro⟩, True.intro⟩, step110696⟩, True.intro⟩, step110697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110698 : Forces 14 118 13 [1,3,10,0,0,11,9,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step110699 : Forces 14 118 13 [1,3,10,12,0,11,9,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step177382 : Forces 14 118 16 [1,3,10,0,12,11,9,8,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177383 : Forces 14 118 16 [1,3,10,15,12,11,9,8,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step177384 : Forces 14 118 16 [1,3,10,0,12,11,9,8,15,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step177385 : Forces 14 118 16 [1,3,10,0,12,11,9,8,0,6,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step167594 : Forces 14 118 15 [1,3,10,0,12,11,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177384⟩, True.intro⟩, step177385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149406 : Forces 14 118 14 [1,3,10,0,12,11,9,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167594
  decide +kernel

theorem step110700 : Forces 14 118 13 [1,3,10,0,12,11,9,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step149406
  decide +kernel

theorem step110701 : Forces 14 118 13 [1,3,10,0,0,11,9,8,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step110702 : Forces 14 118 13 [1,3,10,0,0,11,9,8,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step63663 : Forces 14 118 12 [1,3,10,0,0,11,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110699⟩, step110700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110701⟩, True.intro⟩, step110702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63664 : Forces 14 118 12 [1,3,10,0,0,0,9,8,11,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step63665 : Forces 14 118 12 [1,3,10,0,0,0,9,8,0,6,11,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step33241 : Forces 14 118 11 [1,3,10,0,0,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63661⟩, step63662⟩, step63663⟩, True.intro⟩, True.intro⟩, step63664⟩, True.intro⟩, step63665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63666 : Forces 14 118 12 [1,3,0,10,0,0,9,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step63667 : Forces 14 118 12 [1,3,11,10,0,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1053,p 0x366ad45ca4a0524e44f18a40a51852882942),(526,p 0x6cc5a8a94940949c89a2948)] ?_
  decide +kernel

theorem step110703 : Forces 14 118 13 [1,3,0,10,11,0,9,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step110704 : Forces 14 118 13 [1,3,12,10,11,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step110705 : Forces 14 118 13 [1,3,0,10,11,12,9,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step149407 : Forces 14 118 14 [1,3,0,10,11,0,9,8,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step149408 : Forces 14 118 14 [1,3,13,10,11,0,9,8,12,6,0,5,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step167595 : Forces 14 118 15 [1,3,0,10,11,13,9,8,12,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step167596 : Forces 14 118 15 [1,3,14,10,11,13,9,8,12,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step167597 : Forces 14 118 15 [1,3,0,10,11,13,9,8,12,6,14,5,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step149409 : Forces 14 118 14 [1,3,0,10,11,13,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step167595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149410 : Forces 14 118 14 [1,3,0,10,11,0,9,8,12,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step110706 : Forces 14 118 13 [1,3,0,10,11,0,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step149407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149408⟩, True.intro⟩, True.intro⟩, step149409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110707 : Forces 14 118 13 [1,3,0,10,11,0,9,8,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step63668 : Forces 14 118 12 [1,3,0,10,11,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110704⟩, True.intro⟩, True.intro⟩, step110705⟩, True.intro⟩, True.intro⟩, step110706⟩, True.intro⟩, step110707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110708 : Forces 14 118 13 [1,3,0,10,0,11,9,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step149411 : Forces 14 118 14 [1,3,12,10,0,11,9,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step149412 : Forces 14 118 14 [1,3,12,10,13,11,9,8,0,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c),(1,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step167598 : Forces 14 118 15 [1,3,12,10,0,11,9,8,13,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step167599 : Forces 14 118 15 [1,3,12,10,14,11,9,8,13,6,0,5,2] [] Required := by
  refine collision 2 5 6 10 36 ?_
  decide +kernel

theorem step167600 : Forces 14 118 15 [1,3,12,10,0,11,9,8,13,6,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step149413 : Forces 14 118 14 [1,3,12,10,0,11,9,8,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step167598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149414 : Forces 14 118 14 [1,3,12,10,0,11,9,8,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110709 : Forces 14 118 13 [1,3,12,10,0,11,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149413⟩, True.intro⟩, step149414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149415 : Forces 14 118 14 [1,3,0,10,12,11,9,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149416 : Forces 14 118 14 [1,3,13,10,12,11,9,8,0,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step167601 : Forces 14 118 15 [1,3,0,10,12,11,9,8,13,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step167602 : Forces 14 118 15 [1,3,14,10,12,11,9,8,13,6,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step167603 : Forces 14 118 15 [1,3,0,10,12,11,9,8,13,6,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step149417 : Forces 14 118 14 [1,3,0,10,12,11,9,8,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step167601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149418 : Forces 14 118 14 [1,3,0,10,12,11,9,8,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110710 : Forces 14 118 13 [1,3,0,10,12,11,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149417⟩, True.intro⟩, step149418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110711 : Forces 14 118 13 [1,3,0,10,0,11,9,8,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step110712 : Forces 14 118 13 [1,3,0,10,0,11,9,8,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step63669 : Forces 14 118 12 [1,3,0,10,0,11,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110709⟩, True.intro⟩, step110710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110711⟩, True.intro⟩, step110712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63670 : Forces 14 118 12 [1,3,0,10,0,0,9,8,11,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step63671 : Forces 14 118 12 [1,3,0,10,0,0,9,8,0,6,11,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step33242 : Forces 14 118 11 [1,3,0,10,0,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63667⟩, True.intro⟩, step63668⟩, step63669⟩, True.intro⟩, True.intro⟩, step63670⟩, True.intro⟩, step63671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63672 : Forces 14 118 12 [1,3,0,0,10,0,9,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step110713 : Forces 14 118 13 [1,3,11,0,10,0,9,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step110714 : Forces 14 118 13 [1,3,11,12,10,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step149419 : Forces 14 118 14 [1,3,11,0,10,12,9,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149420 : Forces 14 118 14 [1,3,11,13,10,12,9,8,0,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c),(1,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step149421 : Forces 14 118 14 [1,3,11,0,10,12,9,8,13,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step149422 : Forces 14 118 14 [1,3,11,0,10,12,9,8,0,6,13,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0x94a42108)] ?_
  decide +kernel

theorem step110715 : Forces 14 118 13 [1,3,11,0,10,12,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149421⟩, True.intro⟩, step149422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149423 : Forces 14 118 14 [1,3,11,0,10,0,9,8,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149424 : Forces 14 118 14 [1,3,11,13,10,0,9,8,12,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad44473143188)] ?_
  decide +kernel

theorem step183094 : Forces 14 118 17 [1,3,11,0,10,13,9,8,12,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183095 : Forces 14 118 17 [1,3,11,16,10,13,9,8,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 10 26 ?_
  decide +kernel

theorem step183096 : Forces 14 118 17 [1,3,11,0,10,13,9,8,12,6,16,5,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step177386 : Forces 14 118 16 [1,3,11,0,10,13,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step183094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167604 : Forces 14 118 15 [1,3,11,0,10,13,9,8,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step177386
  decide +kernel

theorem step149425 : Forces 14 118 14 [1,3,11,0,10,13,9,8,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167604
  decide +kernel

theorem step149426 : Forces 14 118 14 [1,3,11,0,10,0,9,8,12,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step110716 : Forces 14 118 13 [1,3,11,0,10,0,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step149423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149424⟩, True.intro⟩, step149425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110717 : Forces 14 118 13 [1,3,11,0,10,0,9,8,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step63673 : Forces 14 118 12 [1,3,11,0,10,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110714⟩, True.intro⟩, step110715⟩, True.intro⟩, True.intro⟩, step110716⟩, True.intro⟩, step110717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110718 : Forces 14 118 13 [1,3,0,11,10,0,9,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step110719 : Forces 14 118 13 [1,3,12,11,10,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step110720 : Forces 14 118 13 [1,3,0,11,10,12,9,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step149427 : Forces 14 118 14 [1,3,0,11,10,0,9,8,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step149428 : Forces 14 118 14 [1,3,13,11,10,0,9,8,12,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step167605 : Forces 14 118 15 [1,3,0,11,10,13,9,8,12,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step167606 : Forces 14 118 15 [1,3,14,11,10,13,9,8,12,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step167607 : Forces 14 118 15 [1,3,0,11,10,13,9,8,12,6,14,5,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step149429 : Forces 14 118 14 [1,3,0,11,10,13,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step167605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149430 : Forces 14 118 14 [1,3,0,11,10,0,9,8,12,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step110721 : Forces 14 118 13 [1,3,0,11,10,0,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step149427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149428⟩, True.intro⟩, True.intro⟩, step149429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110722 : Forces 14 118 13 [1,3,0,11,10,0,9,8,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step63674 : Forces 14 118 12 [1,3,0,11,10,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110719⟩, True.intro⟩, True.intro⟩, step110720⟩, True.intro⟩, True.intro⟩, step110721⟩, True.intro⟩, step110722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110723 : Forces 14 118 13 [1,3,0,0,10,11,9,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step149431 : Forces 14 118 14 [1,3,12,0,10,11,9,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149432 : Forces 14 118 14 [1,3,12,13,10,11,9,8,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step149433 : Forces 14 118 14 [1,3,12,0,10,11,9,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step149434 : Forces 14 118 14 [1,3,12,0,10,11,9,8,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110724 : Forces 14 118 13 [1,3,12,0,10,11,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149433⟩, True.intro⟩, step149434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149435 : Forces 14 118 14 [1,3,0,12,10,11,9,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149436 : Forces 14 118 14 [1,3,13,12,10,11,9,8,0,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step149437 : Forces 14 118 14 [1,3,0,12,10,11,9,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step149438 : Forces 14 118 14 [1,3,0,12,10,11,9,8,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110725 : Forces 14 118 13 [1,3,0,12,10,11,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149437⟩, True.intro⟩, step149438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110726 : Forces 14 118 13 [1,3,0,0,10,11,9,8,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step110727 : Forces 14 118 13 [1,3,0,0,10,11,9,8,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step63675 : Forces 14 118 12 [1,3,0,0,10,11,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110724⟩, step110725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110726⟩, True.intro⟩, step110727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63676 : Forces 14 118 12 [1,3,0,0,10,0,9,8,11,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step63677 : Forces 14 118 12 [1,3,0,0,10,0,9,8,0,6,11,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step33243 : Forces 14 118 11 [1,3,0,0,10,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63673⟩, step63674⟩, True.intro⟩, step63675⟩, True.intro⟩, True.intro⟩, step63676⟩, True.intro⟩, step63677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63678 : Forces 14 118 12 [1,3,0,0,0,10,9,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step110728 : Forces 14 118 13 [1,3,11,0,0,10,9,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step110729 : Forces 14 118 13 [1,3,11,12,0,10,9,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step149439 : Forces 14 118 14 [1,3,11,0,12,10,9,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149440 : Forces 14 118 14 [1,3,11,13,12,10,9,8,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step149441 : Forces 14 118 14 [1,3,11,0,12,10,9,8,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step149442 : Forces 14 118 14 [1,3,11,0,12,10,9,8,0,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step110730 : Forces 14 118 13 [1,3,11,0,12,10,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149441⟩, True.intro⟩, step149442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149443 : Forces 14 118 14 [1,3,11,0,0,10,9,8,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step149444 : Forces 14 118 14 [1,3,11,13,0,10,9,8,12,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step183097 : Forces 14 118 17 [1,3,11,0,13,10,9,8,12,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183098 : Forces 14 118 17 [1,3,11,16,13,10,9,8,12,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 29 ?_
  decide +kernel

theorem step183099 : Forces 14 118 17 [1,3,11,0,13,10,9,8,12,6,16,5,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step177387 : Forces 14 118 16 [1,3,11,0,13,10,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step183097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167608 : Forces 14 118 15 [1,3,11,0,13,10,9,8,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step177387
  decide +kernel

theorem step149445 : Forces 14 118 14 [1,3,11,0,13,10,9,8,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167608
  decide +kernel

theorem step149446 : Forces 14 118 14 [1,3,11,0,0,10,9,8,12,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step110731 : Forces 14 118 13 [1,3,11,0,0,10,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step149443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149444⟩, step149445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110732 : Forces 14 118 13 [1,3,11,0,0,10,9,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63679 : Forces 14 118 12 [1,3,11,0,0,10,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110729⟩, step110730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110731⟩, True.intro⟩, step110732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110733 : Forces 14 118 13 [1,3,0,11,0,10,9,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step110734 : Forces 14 118 13 [1,3,12,11,0,10,9,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step149447 : Forces 14 118 14 [1,3,0,11,12,10,9,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149448 : Forces 14 118 14 [1,3,13,11,12,10,9,8,0,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step149449 : Forces 14 118 14 [1,3,0,11,12,10,9,8,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step149450 : Forces 14 118 14 [1,3,0,11,12,10,9,8,0,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step110735 : Forces 14 118 13 [1,3,0,11,12,10,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149449⟩, True.intro⟩, step149450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149451 : Forces 14 118 14 [1,3,0,11,0,10,9,8,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149452 : Forces 14 118 14 [1,3,13,11,0,10,9,8,12,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step167609 : Forces 14 118 15 [1,3,0,11,13,10,9,8,12,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step167610 : Forces 14 118 15 [1,3,14,11,13,10,9,8,12,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step167611 : Forces 14 118 15 [1,3,0,11,13,10,9,8,12,6,14,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step149453 : Forces 14 118 14 [1,3,0,11,13,10,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step167609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149454 : Forces 14 118 14 [1,3,0,11,0,10,9,8,12,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step110736 : Forces 14 118 13 [1,3,0,11,0,10,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step149451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149452⟩, True.intro⟩, step149453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110737 : Forces 14 118 13 [1,3,0,11,0,10,9,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63680 : Forces 14 118 12 [1,3,0,11,0,10,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110734⟩, True.intro⟩, step110735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110736⟩, True.intro⟩, step110737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110738 : Forces 14 118 13 [1,3,0,0,11,10,9,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step149455 : Forces 14 118 14 [1,3,12,0,11,10,9,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step167612 : Forces 14 118 15 [1,3,12,13,11,10,9,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step167613 : Forces 14 118 15 [1,3,12,13,11,10,9,8,14,6,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step167614 : Forces 14 118 15 [1,3,12,13,11,10,9,8,0,6,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step149456 : Forces 14 118 14 [1,3,12,13,11,10,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step167612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167613⟩, True.intro⟩, step167614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149457 : Forces 14 118 14 [1,3,12,0,11,10,9,8,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step149458 : Forces 14 118 14 [1,3,12,0,11,10,9,8,0,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step110739 : Forces 14 118 13 [1,3,12,0,11,10,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149457⟩, True.intro⟩, step149458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149459 : Forces 14 118 14 [1,3,0,12,11,10,9,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149460 : Forces 14 118 14 [1,3,13,12,11,10,9,8,0,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step149461 : Forces 14 118 14 [1,3,0,12,11,10,9,8,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step149462 : Forces 14 118 14 [1,3,0,12,11,10,9,8,0,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step110740 : Forces 14 118 13 [1,3,0,12,11,10,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149461⟩, True.intro⟩, step149462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149463 : Forces 14 118 14 [1,3,0,0,11,10,9,8,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step149464 : Forces 14 118 14 [1,3,13,0,11,10,9,8,12,6,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step167615 : Forces 14 118 15 [1,3,0,13,11,10,9,8,12,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step167616 : Forces 14 118 15 [1,3,14,13,11,10,9,8,12,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step167617 : Forces 14 118 15 [1,3,0,13,11,10,9,8,12,6,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step149465 : Forces 14 118 14 [1,3,0,13,11,10,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step167615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149466 : Forces 14 118 14 [1,3,0,0,11,10,9,8,12,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step110741 : Forces 14 118 13 [1,3,0,0,11,10,9,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step149463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149464⟩, step149465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110742 : Forces 14 118 13 [1,3,0,0,11,10,9,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63681 : Forces 14 118 12 [1,3,0,0,11,10,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110739⟩, step110740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110741⟩, True.intro⟩, step110742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63682 : Forces 14 118 12 [1,3,0,0,0,10,9,8,11,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step63683 : Forces 14 118 12 [1,3,0,0,0,10,9,8,0,6,11,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step33244 : Forces 14 118 11 [1,3,0,0,0,10,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63679⟩, step63680⟩, step63681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63682⟩, True.intro⟩, step63683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33245 : Forces 14 118 11 [1,3,0,0,0,0,9,8,10,6,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad4356916b41544f2c518828c2),(333,p 0x366ad4356916b41544d2c518828c2),(333,p 0xd2c91c318818c2)] ?_
  decide +kernel

theorem step33246 : Forces 14 118 11 [1,3,0,0,0,0,9,8,0,6,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step17629 : Forces 14 118 10 [1,3,0,0,0,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33241⟩, step33242⟩, step33243⟩, step33244⟩, True.intro⟩, True.intro⟩, step33245⟩, True.intro⟩, step33246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33247 : Forces 14 118 11 [1,3,0,0,0,0,0,8,9,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad055344f34518828c2),(2,p 0x366ad44d13cd24418820c2),(2,p 0x6ad644f3491c318818c2)] ?_
  decide +kernel

theorem step33248 : Forces 14 118 11 [1,3,10,0,0,0,0,8,9,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1e6962108)] ?_
  decide +kernel

theorem step63684 : Forces 14 118 12 [1,3,0,10,0,0,0,8,9,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step63685 : Forces 14 118 12 [1,3,11,10,0,0,0,8,9,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step63686 : Forces 14 118 12 [1,3,0,10,11,0,0,8,9,6,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x366ad435691ab415549314418834618830c2),(445,p 0x366ad4356916b4154c831431882c518828c2),(111,p 0x1b356a16b4954c731431882c518828c2),(111,p 0x1b356a16b49544731431882c518828c2)] ?_
  decide +kernel

theorem step110743 : Forces 14 118 13 [1,3,0,10,0,11,0,8,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step110744 : Forces 14 118 13 [1,3,12,10,0,11,0,8,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step110745 : Forces 14 118 13 [1,3,0,10,12,11,0,8,9,6,0,5,2] [] Required := by
  refine collision 4 6 7 10 23 ?_
  decide +kernel

theorem step110746 : Forces 14 118 13 [1,3,0,10,0,11,12,8,9,6,0,5,2] [] Required := by
  refine collision 5 7 7 10 23 ?_
  decide +kernel

theorem step110747 : Forces 14 118 13 [1,3,0,10,0,11,0,8,9,6,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step63687 : Forces 14 118 12 [1,3,0,10,0,11,0,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step110743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110744⟩, True.intro⟩, step110745⟩, True.intro⟩, step110746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63688 : Forces 14 118 12 [1,3,0,10,0,0,11,8,9,6,0,5,2] [] Required := by
  refine priced 10002 [(877,p 0x1b356a1ab48b5a0aa239482c518828c2),(88,p 0xd9ab50c5a499e31482c518828c2),(88,p 0x6cd5a889a294824418820c2),(263,p 0x1a294a1c318818c2)] ?_
  decide +kernel

theorem step63689 : Forces 14 118 12 [1,3,0,10,0,0,0,8,9,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step33249 : Forces 14 118 11 [1,3,0,10,0,0,0,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step63684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63685⟩, True.intro⟩, step63686⟩, step63687⟩, step63688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33250 : Forces 14 118 11 [1,3,0,0,10,0,0,8,9,6,0,5,2] [] Required := by
  refine priced 10001 [(395,p 0x6cd5a86ad235682aa92628f34618830c2),(526,p 0x6cd5a86ad22d682a990628d2c518828c2),(132,p 0x78c63091c318818c2),(131,p 0x3c631818c6)] ?_
  decide +kernel

theorem step63690 : Forces 14 118 12 [1,3,0,0,0,10,0,8,9,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step63691 : Forces 14 118 12 [1,3,11,0,0,10,0,8,9,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step110748 : Forces 14 118 13 [1,3,0,11,0,10,0,8,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step110749 : Forces 14 118 13 [1,3,12,11,0,10,0,8,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step110750 : Forces 14 118 13 [1,3,0,11,12,10,0,8,9,6,0,5,2] [] Required := by
  refine collision 3 5 7 10 23 ?_
  decide +kernel

theorem step149467 : Forces 14 118 14 [1,3,0,11,0,10,12,8,9,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149468 : Forces 14 118 14 [1,3,13,11,0,10,12,8,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step149469 : Forces 14 118 14 [1,3,0,11,13,10,12,8,9,6,0,5,2] [] Required := by
  refine collision 4 6 7 10 23 ?_
  decide +kernel

theorem step149470 : Forces 14 118 14 [1,3,0,11,0,10,12,8,9,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110751 : Forces 14 118 13 [1,3,0,11,0,10,12,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step149467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149468⟩, True.intro⟩, step149469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110752 : Forces 14 118 13 [1,3,0,11,0,10,0,8,9,6,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step63692 : Forces 14 118 12 [1,3,0,11,0,10,0,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step110748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110749⟩, True.intro⟩, step110750⟩, True.intro⟩, step110751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63693 : Forces 14 118 12 [1,3,0,0,11,10,0,8,9,6,0,5,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad435691ab41528e612728f34618830c2),(454,p 0x366ad4356916b41524e610728d2c518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step63694 : Forces 14 118 12 [1,3,0,0,0,10,11,8,9,6,0,5,2] [] Required := by
  refine priced 50 [(2,p 0xd9ab50d5a45ad044f34518828c2),(3,p 0xd9ab50d5a45ad044d2c518828c2),(1,p 0x2c91c318818c2)] ?_
  decide +kernel

theorem step63695 : Forces 14 118 12 [1,3,0,0,0,10,0,8,9,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step33251 : Forces 14 118 11 [1,3,0,0,0,10,0,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step63690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63691⟩, step63692⟩, step63693⟩, True.intro⟩, step63694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33252 : Forces 14 118 11 [1,3,0,0,0,0,10,8,9,6,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad4356916b41544f2c518828c2),(333,p 0x366ad4356916b41544d2c518828c2),(333,p 0xd2c91c318818c2)] ?_
  decide +kernel

theorem step33253 : Forces 14 118 11 [1,3,0,0,0,0,0,8,9,6,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step17630 : Forces 14 118 10 [1,3,0,0,0,0,0,8,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step33247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33248⟩, step33249⟩, step33250⟩, step33251⟩, step33252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17631 : Forces 14 118 10 [1,3,0,0,0,0,0,8,0,6,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x2e52504d13cd24418820c2)] ?_
  decide +kernel

end Pure14L118
