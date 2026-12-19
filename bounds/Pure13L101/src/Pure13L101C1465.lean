import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step145306 : Forces 13 101 11 [1,7,0,0,0,5,0,9,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step224114 : Forces 13 101 12 [1,7,10,0,0,5,0,9,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step386656 : Forces 13 101 14 [1,7,10,11,0,5,0,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step386657 : Forces 13 101 14 [1,7,10,11,13,5,0,9,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step386658 : Forces 13 101 14 [1,7,10,11,0,5,13,9,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step386659 : Forces 13 101 14 [1,7,10,11,0,5,0,9,3,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step317554 : Forces 13 101 13 [1,7,10,11,0,5,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386657⟩, True.intro⟩, step386658⟩, True.intro⟩, True.intro⟩, step386659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224115 : Forces 13 101 12 [1,7,10,11,0,5,0,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317554
  decide +kernel

theorem step386660 : Forces 13 101 14 [1,7,10,0,11,5,0,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step423553 : Forces 13 101 15 [1,7,10,13,11,5,0,9,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423554 : Forces 13 101 15 [1,7,10,13,11,5,14,9,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step423555 : Forces 13 101 15 [1,7,10,13,11,5,0,9,3,14,4,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step386661 : Forces 13 101 14 [1,7,10,13,11,5,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step423553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423554⟩, True.intro⟩, True.intro⟩, step423555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386662 : Forces 13 101 14 [1,7,10,0,11,5,13,9,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step386663 : Forces 13 101 14 [1,7,10,0,11,5,0,9,3,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step317555 : Forces 13 101 13 [1,7,10,0,11,5,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386661⟩, True.intro⟩, True.intro⟩, step386662⟩, True.intro⟩, True.intro⟩, step386663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224116 : Forces 13 101 12 [1,7,10,0,11,5,0,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317555
  decide +kernel

theorem step386664 : Forces 13 101 14 [1,7,10,0,0,5,11,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step386665 : Forces 13 101 14 [1,7,10,13,0,5,11,9,3,0,4,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step386666 : Forces 13 101 14 [1,7,10,0,13,5,11,9,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step386667 : Forces 13 101 14 [1,7,10,0,0,5,11,9,3,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step317556 : Forces 13 101 13 [1,7,10,0,0,5,11,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386665⟩, step386666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224117 : Forces 13 101 12 [1,7,10,0,0,5,11,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317556
  decide +kernel

theorem step224118 : Forces 13 101 12 [1,7,10,0,0,5,0,9,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145307 : Forces 13 101 11 [1,7,10,0,0,5,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step224114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224115⟩, step224116⟩, True.intro⟩, step224117⟩, True.intro⟩, True.intro⟩, step224118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224119 : Forces 13 101 12 [1,7,0,10,0,5,0,9,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step386668 : Forces 13 101 14 [1,7,11,10,0,5,0,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step386669 : Forces 13 101 14 [1,7,11,10,13,5,0,9,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step386670 : Forces 13 101 14 [1,7,11,10,0,5,13,9,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step386671 : Forces 13 101 14 [1,7,11,10,0,5,0,9,3,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step317557 : Forces 13 101 13 [1,7,11,10,0,5,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386669⟩, True.intro⟩, step386670⟩, True.intro⟩, True.intro⟩, step386671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224120 : Forces 13 101 12 [1,7,11,10,0,5,0,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317557
  decide +kernel

theorem step386672 : Forces 13 101 14 [1,7,0,10,11,5,0,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step386673 : Forces 13 101 14 [1,7,13,10,11,5,0,9,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step423556 : Forces 13 101 15 [1,7,0,10,11,5,13,9,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423557 : Forces 13 101 15 [1,7,14,10,11,5,13,9,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step423558 : Forces 13 101 15 [1,7,0,10,11,5,13,9,3,14,4,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step386674 : Forces 13 101 14 [1,7,0,10,11,5,13,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step423556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386675 : Forces 13 101 14 [1,7,0,10,11,5,0,9,3,13,4,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step317558 : Forces 13 101 13 [1,7,0,10,11,5,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386674⟩, True.intro⟩, True.intro⟩, step386675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224121 : Forces 13 101 12 [1,7,0,10,11,5,0,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317558
  decide +kernel

theorem step386676 : Forces 13 101 14 [1,7,0,10,0,5,11,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step386677 : Forces 13 101 14 [1,7,13,10,0,5,11,9,3,0,4,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step386678 : Forces 13 101 14 [1,7,0,10,13,5,11,9,3,0,4,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step386679 : Forces 13 101 14 [1,7,0,10,0,5,11,9,3,13,4,2] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step317559 : Forces 13 101 13 [1,7,0,10,0,5,11,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386677⟩, True.intro⟩, step386678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224122 : Forces 13 101 12 [1,7,0,10,0,5,11,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317559
  decide +kernel

theorem step224123 : Forces 13 101 12 [1,7,0,10,0,5,0,9,3,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step145308 : Forces 13 101 11 [1,7,0,10,0,5,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step224119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224120⟩, True.intro⟩, step224121⟩, True.intro⟩, step224122⟩, True.intro⟩, True.intro⟩, step224123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224124 : Forces 13 101 12 [1,7,0,0,10,5,0,9,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step386680 : Forces 13 101 14 [1,7,11,0,10,5,0,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step423559 : Forces 13 101 15 [1,7,11,13,10,5,0,9,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423560 : Forces 13 101 15 [1,7,11,13,10,5,14,9,3,0,4,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step423561 : Forces 13 101 15 [1,7,11,13,10,5,0,9,3,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step386681 : Forces 13 101 14 [1,7,11,13,10,5,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step423559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423560⟩, True.intro⟩, True.intro⟩, step423561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386682 : Forces 13 101 14 [1,7,11,0,10,5,13,9,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step386683 : Forces 13 101 14 [1,7,11,0,10,5,0,9,3,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step317560 : Forces 13 101 13 [1,7,11,0,10,5,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386681⟩, True.intro⟩, True.intro⟩, step386682⟩, True.intro⟩, True.intro⟩, step386683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224125 : Forces 13 101 12 [1,7,11,0,10,5,0,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317560
  decide +kernel

theorem step386684 : Forces 13 101 14 [1,7,0,11,10,5,0,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step386685 : Forces 13 101 14 [1,7,13,11,10,5,0,9,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step423562 : Forces 13 101 15 [1,7,0,11,10,5,13,9,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423563 : Forces 13 101 15 [1,7,14,11,10,5,13,9,3,0,4,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step423564 : Forces 13 101 15 [1,7,0,11,10,5,13,9,3,14,4,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step386686 : Forces 13 101 14 [1,7,0,11,10,5,13,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step423562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386687 : Forces 13 101 14 [1,7,0,11,10,5,0,9,3,13,4,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step317561 : Forces 13 101 13 [1,7,0,11,10,5,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386686⟩, True.intro⟩, True.intro⟩, step386687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224126 : Forces 13 101 12 [1,7,0,11,10,5,0,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317561
  decide +kernel

theorem step386688 : Forces 13 101 14 [1,7,0,0,10,5,11,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step386689 : Forces 13 101 14 [1,7,13,0,10,5,11,9,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step386690 : Forces 13 101 14 [1,7,0,13,10,5,11,9,3,0,4,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step386691 : Forces 13 101 14 [1,7,0,0,10,5,11,9,3,13,4,2] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step317562 : Forces 13 101 13 [1,7,0,0,10,5,11,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386689⟩, step386690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224127 : Forces 13 101 12 [1,7,0,0,10,5,11,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317562
  decide +kernel

theorem step224128 : Forces 13 101 12 [1,7,0,0,10,5,0,9,3,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step145309 : Forces 13 101 11 [1,7,0,0,10,5,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step224124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224125⟩, step224126⟩, True.intro⟩, True.intro⟩, step224127⟩, True.intro⟩, True.intro⟩, step224128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224129 : Forces 13 101 12 [1,7,0,0,0,5,10,9,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step224130 : Forces 13 101 12 [1,7,11,0,0,5,10,9,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step386692 : Forces 13 101 14 [1,7,0,11,0,5,10,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step386693 : Forces 13 101 14 [1,7,13,11,0,5,10,9,3,0,4,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step386694 : Forces 13 101 14 [1,7,0,11,13,5,10,9,3,0,4,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step386695 : Forces 13 101 14 [1,7,0,11,0,5,10,9,3,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step317563 : Forces 13 101 13 [1,7,0,11,0,5,10,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386693⟩, True.intro⟩, step386694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224131 : Forces 13 101 12 [1,7,0,11,0,5,10,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317563
  decide +kernel

theorem step386696 : Forces 13 101 14 [1,7,0,0,11,5,10,9,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step423565 : Forces 13 101 15 [1,7,13,0,11,5,10,9,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423566 : Forces 13 101 15 [1,7,13,14,11,5,10,9,3,0,4,2] [] Required := by
  refine collision 2 4 5 9 27 ?_
  decide +kernel

theorem step423567 : Forces 13 101 15 [1,7,13,0,11,5,10,9,3,14,4,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step386697 : Forces 13 101 14 [1,7,13,0,11,5,10,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step423565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386698 : Forces 13 101 14 [1,7,0,13,11,5,10,9,3,0,4,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step386699 : Forces 13 101 14 [1,7,0,0,11,5,10,9,3,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step317564 : Forces 13 101 13 [1,7,0,0,11,5,10,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step386696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386697⟩, step386698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224132 : Forces 13 101 12 [1,7,0,0,11,5,10,9,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step317564
  decide +kernel

theorem step224133 : Forces 13 101 12 [1,7,0,0,0,5,10,9,3,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step145310 : Forces 13 101 11 [1,7,0,0,0,5,10,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step224129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224130⟩, step224131⟩, step224132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145311 : Forces 13 101 11 [1,7,0,0,0,5,0,9,3,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step84285 : Forces 13 101 10 [1,7,0,0,0,5,0,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step145306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145307⟩, step145308⟩, step145309⟩, True.intro⟩, step145310⟩, True.intro⟩, True.intro⟩, step145311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84286 : Forces 13 101 10 [1,7,0,0,0,5,0,0,3,9,4,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step40620 : Forces 13 101 9 [1,0,7,0,0,5,0,0,3,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step145312 : Forces 13 101 11 [1,8,7,0,0,5,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step224134 : Forces 13 101 12 [1,8,7,10,0,5,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step224135 : Forces 13 101 12 [1,8,7,10,11,5,0,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step224136 : Forces 13 101 12 [1,8,7,10,0,5,11,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step317565 : Forces 13 101 13 [1,8,7,10,0,5,0,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step317566 : Forces 13 101 13 [1,8,7,10,12,5,0,11,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step317567 : Forces 13 101 13 [1,8,7,10,0,5,12,11,3,0,4,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step317568 : Forces 13 101 13 [1,8,7,10,0,5,0,11,3,12,4,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step224137 : Forces 13 101 12 [1,8,7,10,0,5,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317566⟩, True.intro⟩, step317567⟩, True.intro⟩, True.intro⟩, step317568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224138 : Forces 13 101 12 [1,8,7,10,0,5,0,0,3,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step145313 : Forces 13 101 11 [1,8,7,10,0,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224135⟩, True.intro⟩, step224136⟩, step224137⟩, True.intro⟩, step224138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145314 : Forces 13 101 11 [1,8,7,0,10,5,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step145315 : Forces 13 101 11 [1,8,7,0,0,5,10,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step224139 : Forces 13 101 12 [1,8,7,0,0,5,0,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step317569 : Forces 13 101 13 [1,8,7,11,0,5,0,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step317570 : Forces 13 101 13 [1,8,7,11,12,5,0,10,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step317571 : Forces 13 101 13 [1,8,7,11,0,5,12,10,3,0,4,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step317572 : Forces 13 101 13 [1,8,7,11,0,5,0,10,3,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step224140 : Forces 13 101 12 [1,8,7,11,0,5,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317570⟩, True.intro⟩, step317571⟩, True.intro⟩, True.intro⟩, step317572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224141 : Forces 13 101 12 [1,8,7,0,11,5,0,10,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step224142 : Forces 13 101 12 [1,8,7,0,0,5,11,10,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step224143 : Forces 13 101 12 [1,8,7,0,0,5,0,10,3,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step145316 : Forces 13 101 11 [1,8,7,0,0,5,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step224139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224140⟩, step224141⟩, True.intro⟩, step224142⟩, True.intro⟩, True.intro⟩, step224143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145317 : Forces 13 101 11 [1,8,7,0,0,5,0,0,3,10,4,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step84287 : Forces 13 101 10 [1,8,7,0,0,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145313⟩, step145314⟩, True.intro⟩, step145315⟩, step145316⟩, True.intro⟩, step145317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40621 : Forces 13 101 9 [1,8,7,0,0,5,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step84287
  decide +kernel

theorem step40622 : Forces 13 101 9 [1,0,7,8,0,5,0,0,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x32629255324e61e314818a3122082)] ?_
  decide +kernel

theorem step84288 : Forces 13 101 10 [1,0,7,0,8,5,0,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step224144 : Forces 13 101 12 [1,9,7,0,8,5,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step224145 : Forces 13 101 12 [1,9,7,11,8,5,0,0,3,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x19314932992730939439c8),(417,p 0xc98a4933c739839ca)] ?_
  decide +kernel

theorem step224146 : Forces 13 101 12 [1,9,7,0,8,5,11,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step317573 : Forces 13 101 13 [1,9,7,0,8,5,0,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step317574 : Forces 13 101 13 [1,9,7,12,8,5,0,11,3,0,4,2] [] Required := by
  refine priced 33 [(1,p 0xc98a48c520992730939439c8),(3,p 0x64c5245a904c939839ca)] ?_
  decide +kernel

theorem step317575 : Forces 13 101 13 [1,9,7,0,8,5,12,11,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step317576 : Forces 13 101 13 [1,9,7,0,8,5,0,11,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step224147 : Forces 13 101 12 [1,9,7,0,8,5,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317574⟩, True.intro⟩, True.intro⟩, step317575⟩, True.intro⟩, True.intro⟩, step317576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224148 : Forces 13 101 12 [1,9,7,0,8,5,0,0,3,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step145318 : Forces 13 101 11 [1,9,7,0,8,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224145⟩, True.intro⟩, True.intro⟩, step224146⟩, step224147⟩, True.intro⟩, step224148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84289 : Forces 13 101 10 [1,9,7,0,8,5,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145318
  decide +kernel

theorem step84290 : Forces 13 101 10 [1,0,7,9,8,5,0,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step145319 : Forces 13 101 11 [1,0,7,0,8,5,9,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step317577 : Forces 13 101 13 [1,10,7,0,8,5,9,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317578 : Forces 13 101 13 [1,10,7,12,8,5,9,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step448014 : Forces 13 101 17 [1,10,7,0,8,5,9,12,3,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448015 : Forces 13 101 17 [1,10,7,16,8,5,9,12,3,0,4,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step448016 : Forces 13 101 17 [1,10,7,0,8,5,9,12,3,16,4,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step440830 : Forces 13 101 16 [1,10,7,0,8,5,9,12,3,0,4,2] [] Required := by
  refine splitGap ?_ step448014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423568 : Forces 13 101 15 [1,10,7,0,8,5,9,12,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step440830
  decide +kernel

theorem step386700 : Forces 13 101 14 [1,10,7,0,8,5,9,12,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step423568
  decide +kernel

theorem step317579 : Forces 13 101 13 [1,10,7,0,8,5,9,12,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step386700
  decide +kernel

theorem step317580 : Forces 13 101 13 [1,10,7,0,8,5,9,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step224149 : Forces 13 101 12 [1,10,7,0,8,5,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317579⟩, True.intro⟩, step317580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145320 : Forces 13 101 11 [1,10,7,0,8,5,9,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step224149
  decide +kernel

theorem step145321 : Forces 13 101 11 [1,0,7,10,8,5,9,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step145322 : Forces 13 101 11 [1,0,7,0,8,5,9,10,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step145323 : Forces 13 101 11 [1,0,7,0,8,5,9,0,3,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step84291 : Forces 13 101 10 [1,0,7,0,8,5,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145320⟩, True.intro⟩, step145321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145322⟩, True.intro⟩, step145323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84292 : Forces 13 101 10 [1,0,7,0,8,5,0,9,3,0,4,2] [] Required := by
  refine priced 28 [(1,p 0x19314918a41524e612728d1883162882),(1,p 0x19314918a41324e612728d1883162882),(1,p 0x19314918a41324e612728d1883122082)] ?_
  decide +kernel

theorem step84293 : Forces 13 101 10 [1,0,7,0,8,5,0,0,3,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step40623 : Forces 13 101 9 [1,0,7,0,8,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84289⟩, True.intro⟩, step84290⟩, True.intro⟩, True.intro⟩, step84291⟩, step84292⟩, True.intro⟩, step84293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84294 : Forces 13 101 10 [1,0,7,0,0,5,8,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step224150 : Forces 13 101 12 [1,9,7,0,0,5,8,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step224151 : Forces 13 101 12 [1,9,7,11,0,5,8,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step224152 : Forces 13 101 12 [1,9,7,0,11,5,8,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step317581 : Forces 13 101 13 [1,9,7,0,0,5,8,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step317582 : Forces 13 101 13 [1,9,7,12,0,5,8,11,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step317583 : Forces 13 101 13 [1,9,7,0,12,5,8,11,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step317584 : Forces 13 101 13 [1,9,7,0,0,5,8,11,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step224153 : Forces 13 101 12 [1,9,7,0,0,5,8,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317582⟩, step317583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224154 : Forces 13 101 12 [1,9,7,0,0,5,8,0,3,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step145324 : Forces 13 101 11 [1,9,7,0,0,5,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224151⟩, step224152⟩, True.intro⟩, True.intro⟩, step224153⟩, True.intro⟩, step224154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84295 : Forces 13 101 10 [1,9,7,0,0,5,8,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145324
  decide +kernel

theorem step84296 : Forces 13 101 10 [1,0,7,9,0,5,8,0,3,0,4,2] [] Required := by
  refine priced 10002 [(294,p 0x1931492a4a0e25061e394818a3162882),(882,p 0x1931492a4a0e25061e314814a3122082),(295,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step145325 : Forces 13 101 11 [1,0,7,0,9,5,8,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step317585 : Forces 13 101 13 [1,10,7,0,9,5,8,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317586 : Forces 13 101 13 [1,10,7,12,9,5,8,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step448017 : Forces 13 101 17 [1,10,7,0,9,5,8,12,3,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448018 : Forces 13 101 17 [1,10,7,16,9,5,8,12,3,0,4,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step448019 : Forces 13 101 17 [1,10,7,0,9,5,8,12,3,16,4,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step440831 : Forces 13 101 16 [1,10,7,0,9,5,8,12,3,0,4,2] [] Required := by
  refine splitGap ?_ step448017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423569 : Forces 13 101 15 [1,10,7,0,9,5,8,12,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step440831
  decide +kernel

theorem step386701 : Forces 13 101 14 [1,10,7,0,9,5,8,12,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step423569
  decide +kernel

theorem step317587 : Forces 13 101 13 [1,10,7,0,9,5,8,12,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step386701
  decide +kernel

theorem step317588 : Forces 13 101 13 [1,10,7,0,9,5,8,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step224155 : Forces 13 101 12 [1,10,7,0,9,5,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317587⟩, True.intro⟩, step317588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145326 : Forces 13 101 11 [1,10,7,0,9,5,8,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step224155
  decide +kernel

theorem step145327 : Forces 13 101 11 [1,0,7,10,9,5,8,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step145328 : Forces 13 101 11 [1,0,7,0,9,5,8,10,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step145329 : Forces 13 101 11 [1,0,7,0,9,5,8,0,3,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step84297 : Forces 13 101 10 [1,0,7,0,9,5,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145326⟩, True.intro⟩, step145327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145328⟩, True.intro⟩, step145329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84298 : Forces 13 101 10 [1,0,7,0,0,5,8,9,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x64c524529044d1483122082)] ?_
  decide +kernel

theorem step84299 : Forces 13 101 10 [1,0,7,0,0,5,8,0,3,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step40624 : Forces 13 101 9 [1,0,7,0,0,5,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84295⟩, True.intro⟩, step84296⟩, step84297⟩, True.intro⟩, True.intro⟩, step84298⟩, True.intro⟩, step84299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84300 : Forces 13 101 10 [1,0,7,0,0,5,0,8,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step317589 : Forces 13 101 13 [1,9,7,0,0,5,0,8,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step386702 : Forces 13 101 14 [1,9,7,12,0,5,0,8,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step423570 : Forces 13 101 15 [1,9,7,12,13,5,0,8,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423571 : Forces 13 101 15 [1,9,7,12,13,5,14,8,3,0,4,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step423572 : Forces 13 101 15 [1,9,7,12,13,5,0,8,3,14,4,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step386703 : Forces 13 101 14 [1,9,7,12,13,5,0,8,3,0,4,2] [] Required := by
  refine splitGap ?_ step423570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423571⟩, True.intro⟩, True.intro⟩, step423572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386704 : Forces 13 101 14 [1,9,7,12,0,5,13,8,3,0,4,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step386705 : Forces 13 101 14 [1,9,7,12,0,5,0,8,3,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step317590 : Forces 13 101 13 [1,9,7,12,0,5,0,8,3,0,4,2] [] Required := by
  refine splitGap ?_ step386702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386703⟩, True.intro⟩, step386704⟩, True.intro⟩, True.intro⟩, step386705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317591 : Forces 13 101 13 [1,9,7,0,12,5,0,8,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step317592 : Forces 13 101 13 [1,9,7,0,0,5,12,8,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step317593 : Forces 13 101 13 [1,9,7,0,0,5,0,8,3,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step224156 : Forces 13 101 12 [1,9,7,0,0,5,0,8,3,0,4,2] [] Required := by
  refine splitGap ?_ step317589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317590⟩, step317591⟩, True.intro⟩, step317592⟩, True.intro⟩, True.intro⟩, step317593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145330 : Forces 13 101 11 [1,9,7,0,0,5,0,8,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step224156
  decide +kernel

theorem step84301 : Forces 13 101 10 [1,9,7,0,0,5,0,8,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145330
  decide +kernel

theorem step84302 : Forces 13 101 10 [1,0,7,9,0,5,0,8,3,0,4,2] [] Required := by
  refine priced 10001 [(556,p 0x19314918a41324e622394818a3162882),(555,p 0x19314918a41324e61e314818a3122082),(1111,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step84303 : Forces 13 101 10 [1,0,7,0,9,5,0,8,3,0,4,2] [] Required := by
  refine priced 28 [(1,p 0x19314918a41524e612728d1883162882),(1,p 0x19314918a41324e612728d1883162882),(1,p 0x19314918a41324e612728d1883122082)] ?_
  decide +kernel

theorem step84304 : Forces 13 101 10 [1,0,7,0,0,5,9,8,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x64c524529044d1483122082)] ?_
  decide +kernel

theorem step84305 : Forces 13 101 10 [1,0,7,0,0,5,0,8,3,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step40625 : Forces 13 101 9 [1,0,7,0,0,5,0,8,3,0,4,2] [] Required := by
  refine splitGap ?_ step84300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84301⟩, True.intro⟩, step84302⟩, step84303⟩, True.intro⟩, step84304⟩, True.intro⟩, True.intro⟩, step84305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40626 : Forces 13 101 9 [1,0,7,0,0,5,0,0,3,8,4,2] [] Required := by
  refine priced 10003 [(455,p 0xcaa49cc3cd1883122082),(795,p 0xaa239cc3cd14830e1882),(227,p 0xa9e39cc34910830e1882),(796,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step18348 : Forces 13 101 8 [1,0,7,0,0,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step40620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40621⟩, True.intro⟩, step40622⟩, step40623⟩, True.intro⟩, step40624⟩, step40625⟩, True.intro⟩, step40626⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
