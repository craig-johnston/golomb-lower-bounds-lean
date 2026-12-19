import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step121682 : Forces 13 101 11 [1,6,0,0,0,9,0,4,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step194254 : Forces 13 101 12 [1,6,10,0,0,9,0,4,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step365623 : Forces 13 101 14 [1,6,10,11,0,9,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step412477 : Forces 13 101 15 [1,6,10,11,13,9,0,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412478 : Forces 13 101 15 [1,6,10,11,13,9,14,4,8,0,2,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step412479 : Forces 13 101 15 [1,6,10,11,13,9,0,4,8,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step365624 : Forces 13 101 14 [1,6,10,11,13,9,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412478⟩, True.intro⟩, True.intro⟩, step412479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365625 : Forces 13 101 14 [1,6,10,11,0,9,13,4,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step365626 : Forces 13 101 14 [1,6,10,11,0,9,0,4,8,13,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step282991 : Forces 13 101 13 [1,6,10,11,0,9,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365624⟩, True.intro⟩, step365625⟩, True.intro⟩, True.intro⟩, step365626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194255 : Forces 13 101 12 [1,6,10,11,0,9,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282991
  decide +kernel

theorem step365627 : Forces 13 101 14 [1,6,10,0,11,9,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step412480 : Forces 13 101 15 [1,6,10,13,11,9,0,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412481 : Forces 13 101 15 [1,6,10,13,11,9,14,4,8,0,2,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step412482 : Forces 13 101 15 [1,6,10,13,11,9,0,4,8,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step365628 : Forces 13 101 14 [1,6,10,13,11,9,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412481⟩, True.intro⟩, True.intro⟩, step412482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365629 : Forces 13 101 14 [1,6,10,0,11,9,13,4,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step365630 : Forces 13 101 14 [1,6,10,0,11,9,0,4,8,13,2,3] [] Required := by
  refine priced 6 [(1,p 0x990730739468841842082102)] ?_
  decide +kernel

theorem step282992 : Forces 13 101 13 [1,6,10,0,11,9,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365628⟩, True.intro⟩, True.intro⟩, step365629⟩, True.intro⟩, True.intro⟩, step365630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194256 : Forces 13 101 12 [1,6,10,0,11,9,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282992
  decide +kernel

theorem step365631 : Forces 13 101 14 [1,6,10,0,0,9,11,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step365632 : Forces 13 101 14 [1,6,10,13,0,9,11,4,8,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step412483 : Forces 13 101 15 [1,6,10,0,13,9,11,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412484 : Forces 13 101 15 [1,6,10,14,13,9,11,4,8,0,2,3] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step412485 : Forces 13 101 15 [1,6,10,0,13,9,11,4,8,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step365633 : Forces 13 101 14 [1,6,10,0,13,9,11,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365634 : Forces 13 101 14 [1,6,10,0,0,9,11,4,8,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step282993 : Forces 13 101 13 [1,6,10,0,0,9,11,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365632⟩, step365633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194257 : Forces 13 101 12 [1,6,10,0,0,9,11,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282993
  decide +kernel

theorem step194258 : Forces 13 101 12 [1,6,10,0,0,9,0,4,8,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121683 : Forces 13 101 11 [1,6,10,0,0,9,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step194254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194255⟩, step194256⟩, True.intro⟩, step194257⟩, True.intro⟩, True.intro⟩, step194258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194259 : Forces 13 101 12 [1,6,0,10,0,9,0,4,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step365635 : Forces 13 101 14 [1,6,11,10,0,9,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step412486 : Forces 13 101 15 [1,6,11,10,13,9,0,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412487 : Forces 13 101 15 [1,6,11,10,13,9,14,4,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step412488 : Forces 13 101 15 [1,6,11,10,13,9,0,4,8,14,2,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step365636 : Forces 13 101 14 [1,6,11,10,13,9,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412487⟩, True.intro⟩, True.intro⟩, step412488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365637 : Forces 13 101 14 [1,6,11,10,0,9,13,4,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step365638 : Forces 13 101 14 [1,6,11,10,0,9,0,4,8,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step282994 : Forces 13 101 13 [1,6,11,10,0,9,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365636⟩, True.intro⟩, step365637⟩, True.intro⟩, True.intro⟩, step365638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194260 : Forces 13 101 12 [1,6,11,10,0,9,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282994
  decide +kernel

theorem step365639 : Forces 13 101 14 [1,6,0,10,11,9,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step365640 : Forces 13 101 14 [1,6,13,10,11,9,0,4,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step412489 : Forces 13 101 15 [1,6,0,10,11,9,13,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412490 : Forces 13 101 15 [1,6,14,10,11,9,13,4,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step412491 : Forces 13 101 15 [1,6,0,10,11,9,13,4,8,14,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step365641 : Forces 13 101 14 [1,6,0,10,11,9,13,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365642 : Forces 13 101 14 [1,6,0,10,11,9,0,4,8,13,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step282995 : Forces 13 101 13 [1,6,0,10,11,9,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365641⟩, True.intro⟩, True.intro⟩, step365642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194261 : Forces 13 101 12 [1,6,0,10,11,9,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282995
  decide +kernel

theorem step365643 : Forces 13 101 14 [1,6,0,10,0,9,11,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step365644 : Forces 13 101 14 [1,6,13,10,0,9,11,4,8,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step365645 : Forces 13 101 14 [1,6,0,10,13,9,11,4,8,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step365646 : Forces 13 101 14 [1,6,0,10,0,9,11,4,8,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step282996 : Forces 13 101 13 [1,6,0,10,0,9,11,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365644⟩, True.intro⟩, step365645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194262 : Forces 13 101 12 [1,6,0,10,0,9,11,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282996
  decide +kernel

theorem step194263 : Forces 13 101 12 [1,6,0,10,0,9,0,4,8,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step121684 : Forces 13 101 11 [1,6,0,10,0,9,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step194259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194260⟩, True.intro⟩, step194261⟩, True.intro⟩, step194262⟩, True.intro⟩, True.intro⟩, step194263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194264 : Forces 13 101 12 [1,6,0,0,10,9,0,4,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step365647 : Forces 13 101 14 [1,6,11,0,10,9,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step412492 : Forces 13 101 15 [1,6,11,13,10,9,0,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412493 : Forces 13 101 15 [1,6,11,13,10,9,14,4,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step412494 : Forces 13 101 15 [1,6,11,13,10,9,0,4,8,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step365648 : Forces 13 101 14 [1,6,11,13,10,9,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412493⟩, True.intro⟩, True.intro⟩, step412494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365649 : Forces 13 101 14 [1,6,11,0,10,9,13,4,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step365650 : Forces 13 101 14 [1,6,11,0,10,9,0,4,8,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step282997 : Forces 13 101 13 [1,6,11,0,10,9,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365648⟩, True.intro⟩, True.intro⟩, step365649⟩, True.intro⟩, True.intro⟩, step365650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194265 : Forces 13 101 12 [1,6,11,0,10,9,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282997
  decide +kernel

theorem step365651 : Forces 13 101 14 [1,6,0,11,10,9,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step365652 : Forces 13 101 14 [1,6,13,11,10,9,0,4,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step412495 : Forces 13 101 15 [1,6,0,11,10,9,13,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412496 : Forces 13 101 15 [1,6,14,11,10,9,13,4,8,0,2,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step412497 : Forces 13 101 15 [1,6,0,11,10,9,13,4,8,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step365653 : Forces 13 101 14 [1,6,0,11,10,9,13,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365654 : Forces 13 101 14 [1,6,0,11,10,9,0,4,8,13,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step282998 : Forces 13 101 13 [1,6,0,11,10,9,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365653⟩, True.intro⟩, True.intro⟩, step365654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194266 : Forces 13 101 12 [1,6,0,11,10,9,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282998
  decide +kernel

theorem step365655 : Forces 13 101 14 [1,6,0,0,10,9,11,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step365656 : Forces 13 101 14 [1,6,13,0,10,9,11,4,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step365657 : Forces 13 101 14 [1,6,0,13,10,9,11,4,8,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step365658 : Forces 13 101 14 [1,6,0,0,10,9,11,4,8,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step282999 : Forces 13 101 13 [1,6,0,0,10,9,11,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365656⟩, step365657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194267 : Forces 13 101 12 [1,6,0,0,10,9,11,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282999
  decide +kernel

theorem step194268 : Forces 13 101 12 [1,6,0,0,10,9,0,4,8,11,2,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step121685 : Forces 13 101 11 [1,6,0,0,10,9,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step194264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194265⟩, step194266⟩, True.intro⟩, True.intro⟩, step194267⟩, True.intro⟩, True.intro⟩, step194268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121686 : Forces 13 101 11 [1,6,0,0,0,9,10,4,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c524629044d2c418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step121687 : Forces 13 101 11 [1,6,0,0,0,9,0,4,8,10,2,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step66388 : Forces 13 101 10 [1,6,0,0,0,9,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step121682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121683⟩, step121684⟩, step121685⟩, True.intro⟩, step121686⟩, True.intro⟩, True.intro⟩, step121687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66389 : Forces 13 101 10 [1,6,0,0,0,0,9,4,8,0,2,3] [] Required := by
  refine priced 10005 [(435,p 0x326292314818a39344d2c518828c2),(435,p 0x326292314816a39344d2c418820c2),(3043,p 0x1a59218c6)] ?_
  decide +kernel

theorem step66390 : Forces 13 101 10 [1,6,0,0,0,0,0,4,8,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step31327 : Forces 13 101 9 [1,6,0,0,0,0,0,4,0,8,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a479a59218c6)] ?_
  decide +kernel

theorem step14218 : Forces 13 101 8 [1,0,6,0,0,0,0,4,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f1483162882),(1,p 0xcb24a504d13cd1083122082),(1,p 0x3299294113cd14840e1882)] ?_
  decide +kernel

theorem step66391 : Forces 13 101 10 [1,7,6,0,0,0,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a278a41852082902),(1,p 0x65925282689e68841842082102),(1,p 0x65325282279a2908)] ?_
  decide +kernel

theorem step66392 : Forces 13 101 10 [1,7,6,9,0,0,0,4,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step121688 : Forces 13 101 11 [1,7,6,0,9,0,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step121689 : Forces 13 101 11 [1,7,6,10,9,0,0,4,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step194269 : Forces 13 101 12 [1,7,6,0,9,10,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step194270 : Forces 13 101 12 [1,7,6,11,9,10,0,4,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step283000 : Forces 13 101 13 [1,7,6,0,9,10,11,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step283001 : Forces 13 101 13 [1,7,6,12,9,10,11,4,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step449574 : Forces 13 101 18 [1,7,6,0,9,10,11,4,12,0,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449575 : Forces 13 101 18 [1,7,6,17,9,10,11,4,12,0,2,3] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step449576 : Forces 13 101 18 [1,7,6,0,9,10,11,4,12,17,2,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step445770 : Forces 13 101 17 [1,7,6,0,9,10,11,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step449574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435951 : Forces 13 101 16 [1,7,6,0,9,10,11,4,12,0,2,3] [] Required := by
  refine advance 7 9 ?_ step445770
  decide +kernel

theorem step412498 : Forces 13 101 15 [1,7,6,0,9,10,11,4,12,0,2,3] [] Required := by
  refine advance 6 8 ?_ step435951
  decide +kernel

theorem step365659 : Forces 13 101 14 [1,7,6,0,9,10,11,4,12,0,2,3] [] Required := by
  refine advance 0 3 ?_ step412498
  decide +kernel

theorem step283002 : Forces 13 101 13 [1,7,6,0,9,10,11,4,12,0,2,3] [] Required := by
  refine advance 1 3 ?_ step365659
  decide +kernel

theorem step283003 : Forces 13 101 13 [1,7,6,0,9,10,11,4,0,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step194271 : Forces 13 101 12 [1,7,6,0,9,10,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283002⟩, step283003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283004 : Forces 13 101 13 [1,7,6,0,9,10,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step283005 : Forces 13 101 13 [1,7,6,12,9,10,0,4,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step449577 : Forces 13 101 18 [1,7,6,0,9,10,12,4,11,0,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449578 : Forces 13 101 18 [1,7,6,17,9,10,12,4,11,0,2,3] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step449579 : Forces 13 101 18 [1,7,6,0,9,10,12,4,11,17,2,3] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step445771 : Forces 13 101 17 [1,7,6,0,9,10,12,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step449577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435952 : Forces 13 101 16 [1,7,6,0,9,10,12,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step445771
  decide +kernel

theorem step412499 : Forces 13 101 15 [1,7,6,0,9,10,12,4,11,0,2,3] [] Required := by
  refine advance 7 9 ?_ step435952
  decide +kernel

theorem step365660 : Forces 13 101 14 [1,7,6,0,9,10,12,4,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step412499
  decide +kernel

theorem step283006 : Forces 13 101 13 [1,7,6,0,9,10,12,4,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step365660
  decide +kernel

theorem step283007 : Forces 13 101 13 [1,7,6,0,9,10,0,4,11,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step194272 : Forces 13 101 12 [1,7,6,0,9,10,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283005⟩, True.intro⟩, True.intro⟩, step283006⟩, True.intro⟩, True.intro⟩, step283007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194273 : Forces 13 101 12 [1,7,6,0,9,10,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step121690 : Forces 13 101 11 [1,7,6,0,9,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194270⟩, True.intro⟩, True.intro⟩, step194271⟩, True.intro⟩, step194272⟩, step194273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121691 : Forces 13 101 11 [1,7,6,0,9,0,10,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step121692 : Forces 13 101 11 [1,7,6,0,9,0,0,4,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step121693 : Forces 13 101 11 [1,7,6,0,9,0,0,4,0,10,2,3] [] Required := by
  refine priced 10002 [(667,p 0xc98941344831468a41852082902),(1333,p 0x99294113463142908),(1333,p 0x1294913463142108)] ?_
  decide +kernel

theorem step66393 : Forces 13 101 10 [1,7,6,0,9,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121689⟩, True.intro⟩, step121690⟩, step121691⟩, True.intro⟩, step121692⟩, step121693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121694 : Forces 13 101 11 [1,7,6,0,0,9,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step194274 : Forces 13 101 12 [1,7,6,10,0,9,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step194275 : Forces 13 101 12 [1,7,6,10,11,9,0,4,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step194276 : Forces 13 101 12 [1,7,6,10,0,9,11,4,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step283008 : Forces 13 101 13 [1,7,6,10,0,9,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283009 : Forces 13 101 13 [1,7,6,10,12,9,0,4,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step283010 : Forces 13 101 13 [1,7,6,10,0,9,12,4,11,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step283011 : Forces 13 101 13 [1,7,6,10,0,9,0,4,11,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step194277 : Forces 13 101 12 [1,7,6,10,0,9,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283009⟩, True.intro⟩, step283010⟩, True.intro⟩, True.intro⟩, step283011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194278 : Forces 13 101 12 [1,7,6,10,0,9,0,4,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step121695 : Forces 13 101 11 [1,7,6,10,0,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194275⟩, True.intro⟩, step194276⟩, True.intro⟩, step194277⟩, step194278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194279 : Forces 13 101 12 [1,7,6,0,10,9,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step283012 : Forces 13 101 13 [1,7,6,11,10,9,0,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step283013 : Forces 13 101 13 [1,7,6,11,10,9,12,4,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step435953 : Forces 13 101 16 [1,7,6,11,10,9,0,4,12,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step435954 : Forces 13 101 16 [1,7,6,11,10,9,15,4,12,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step435955 : Forces 13 101 16 [1,7,6,11,10,9,0,4,12,15,2,3] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step412500 : Forces 13 101 15 [1,7,6,11,10,9,0,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step435953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435954⟩, True.intro⟩, True.intro⟩, step435955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365661 : Forces 13 101 14 [1,7,6,11,10,9,0,4,12,0,2,3] [] Required := by
  refine advance 0 3 ?_ step412500
  decide +kernel

theorem step283014 : Forces 13 101 13 [1,7,6,11,10,9,0,4,12,0,2,3] [] Required := by
  refine advance 1 3 ?_ step365661
  decide +kernel

theorem step283015 : Forces 13 101 13 [1,7,6,11,10,9,0,4,0,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step194280 : Forces 13 101 12 [1,7,6,11,10,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283013⟩, True.intro⟩, step283014⟩, step283015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283016 : Forces 13 101 13 [1,7,6,0,10,9,11,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step283017 : Forces 13 101 13 [1,7,6,12,10,9,11,4,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x194c94a04a4e),(1666,p 0xca64a50),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step283018 : Forces 13 101 13 [1,7,6,0,10,9,11,4,12,0,2,3] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step283019 : Forces 13 101 13 [1,7,6,0,10,9,11,4,0,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step194281 : Forces 13 101 12 [1,7,6,0,10,9,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283018⟩, step283019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283020 : Forces 13 101 13 [1,7,6,0,10,9,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step283021 : Forces 13 101 13 [1,7,6,12,10,9,0,4,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step449580 : Forces 13 101 18 [1,7,6,0,10,9,12,4,11,0,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449581 : Forces 13 101 18 [1,7,6,17,10,9,12,4,11,0,2,3] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step449582 : Forces 13 101 18 [1,7,6,0,10,9,12,4,11,17,2,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step445772 : Forces 13 101 17 [1,7,6,0,10,9,12,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step449580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435956 : Forces 13 101 16 [1,7,6,0,10,9,12,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step445772
  decide +kernel

theorem step412501 : Forces 13 101 15 [1,7,6,0,10,9,12,4,11,0,2,3] [] Required := by
  refine advance 7 9 ?_ step435956
  decide +kernel

theorem step365662 : Forces 13 101 14 [1,7,6,0,10,9,12,4,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step412501
  decide +kernel

theorem step283022 : Forces 13 101 13 [1,7,6,0,10,9,12,4,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step365662
  decide +kernel

theorem step283023 : Forces 13 101 13 [1,7,6,0,10,9,0,4,11,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step194282 : Forces 13 101 12 [1,7,6,0,10,9,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283021⟩, True.intro⟩, True.intro⟩, step283022⟩, True.intro⟩, True.intro⟩, step283023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194283 : Forces 13 101 12 [1,7,6,0,10,9,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step121696 : Forces 13 101 11 [1,7,6,0,10,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194280⟩, True.intro⟩, True.intro⟩, step194281⟩, True.intro⟩, step194282⟩, step194283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121697 : Forces 13 101 11 [1,7,6,0,0,9,10,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step121698 : Forces 13 101 11 [1,7,6,0,0,9,0,4,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step121699 : Forces 13 101 11 [1,7,6,0,0,9,0,4,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step66394 : Forces 13 101 10 [1,7,6,0,0,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121695⟩, step121696⟩, True.intro⟩, step121697⟩, True.intro⟩, step121698⟩, step121699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66395 : Forces 13 101 10 [1,7,6,0,0,0,9,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step66396 : Forces 13 101 10 [1,7,6,0,0,0,0,4,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step66397 : Forces 13 101 10 [1,7,6,0,0,0,0,4,0,9,2,3] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step31328 : Forces 13 101 9 [1,7,6,0,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66392⟩, step66393⟩, step66394⟩, step66395⟩, True.intro⟩, step66396⟩, step66397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14219 : Forces 13 101 8 [1,7,6,0,0,0,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step31328
  decide +kernel

theorem step31329 : Forces 13 101 9 [1,0,6,7,0,0,0,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a2394814a3162882),(1,p 0x32c92941344f18a4122082),(1,p 0x3299294113cd14a40e1882)] ?_
  decide +kernel

theorem step31330 : Forces 13 101 9 [1,8,6,7,0,0,0,4,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step31331 : Forces 13 101 9 [1,0,6,7,8,0,0,4,0,0,2,3] [] Required := by
  refine priced 10002 [(175,p 0x32c989413448314398818c3162882),(878,p 0x32c989413448314318818c3162882),(175,p 0x329929413448314318818c3162882)] ?_
  decide +kernel

theorem step66398 : Forces 13 101 10 [1,0,6,7,0,8,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step66399 : Forces 13 101 10 [1,9,6,7,0,8,0,4,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0992730f18a40c51852882942),(1333,p 0x32992941120e61a2948),(667,p 0x4a52)] ?_
  decide +kernel

theorem step66400 : Forces 13 101 10 [1,0,6,7,9,8,0,4,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step66401 : Forces 13 101 10 [1,0,6,7,0,8,9,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step66402 : Forces 13 101 10 [1,0,6,7,0,8,0,4,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step121700 : Forces 13 101 11 [1,0,6,7,0,8,0,4,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step121701 : Forces 13 101 11 [1,10,6,7,0,8,0,4,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step121702 : Forces 13 101 11 [1,0,6,7,10,8,0,4,0,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step121703 : Forces 13 101 11 [1,0,6,7,0,8,10,4,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step121704 : Forces 13 101 11 [1,0,6,7,0,8,0,4,10,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step66403 : Forces 13 101 10 [1,0,6,7,0,8,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step121700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121701⟩, True.intro⟩, True.intro⟩, step121702⟩, True.intro⟩, step121703⟩, True.intro⟩, step121704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31332 : Forces 13 101 9 [1,0,6,7,0,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66399⟩, True.intro⟩, True.intro⟩, step66400⟩, True.intro⟩, step66401⟩, True.intro⟩, step66402⟩, step66403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66404 : Forces 13 101 10 [1,0,6,7,0,0,8,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step66405 : Forces 13 101 10 [1,9,6,7,0,0,8,4,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x32992940949c89a2948),(1666,p 0x194c94a07962948),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step66406 : Forces 13 101 10 [1,0,6,7,9,0,8,4,0,0,2,3] [] Required := by
  refine priced 10002 [(588,p 0x1964c4a0624e4c831441881cc3162882),(637,p 0x653252812939118c5122082),(50,p 0x194c94a04a4e1cc6122082),(294,p 0x324a5218c60e1882)] ?_
  decide +kernel

theorem step121705 : Forces 13 101 11 [1,0,6,7,0,9,8,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step121706 : Forces 13 101 11 [1,10,6,7,0,9,8,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step121707 : Forces 13 101 11 [1,0,6,7,10,9,8,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step121708 : Forces 13 101 11 [1,0,6,7,0,9,8,4,10,0,2,3] [] Required := by
  refine priced 10002 [(1000,p 0x3262922d4822314818a3122082),(667,p 0x18a50d14a4122082)] ?_
  decide +kernel

theorem step121709 : Forces 13 101 11 [1,0,6,7,0,9,8,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step66407 : Forces 13 101 10 [1,0,6,7,0,9,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121706⟩, True.intro⟩, True.intro⟩, step121707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121708⟩, step121709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66408 : Forces 13 101 10 [1,0,6,7,0,0,8,4,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step66409 : Forces 13 101 10 [1,0,6,7,0,0,8,4,0,9,2,3] [] Required := by
  refine priced 9998 [(263,p 0xc98940c49c9a2394818a3162882),(263,p 0xc98940c49c9a2394818a3122082),(263,p 0xc98940c49c8a2394818a3122082),(2369,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step31333 : Forces 13 101 9 [1,0,6,7,0,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66405⟩, True.intro⟩, True.intro⟩, step66406⟩, step66407⟩, True.intro⟩, True.intro⟩, step66408⟩, step66409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31334 : Forces 13 101 9 [1,0,6,7,0,0,0,4,8,0,2,3] [] Required := by
  refine priced 10003 [(259,p 0x32629231482a9a2394818a3162882),(517,p 0x32629231482699e314818a3162882),(345,p 0x3262922d482699e314814a3122082),(431,p 0x44f14a50e1882)] ?_
  decide +kernel

theorem step31335 : Forces 13 101 9 [1,0,6,7,0,0,0,4,0,8,2,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step14220 : Forces 13 101 8 [1,0,6,7,0,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31330⟩, True.intro⟩, True.intro⟩, step31331⟩, step31332⟩, step31333⟩, True.intro⟩, step31334⟩, step31335⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
