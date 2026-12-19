import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step95229 : Forces 13 101 10 [3,1,0,0,0,5,0,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step95230 : Forces 13 101 10 [3,1,9,0,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a521ce7162108)] ?_
  decide +kernel

theorem step159667 : Forces 13 101 11 [3,1,0,9,0,5,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159668 : Forces 13 101 11 [3,1,10,9,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step243836 : Forces 13 101 12 [3,1,0,9,10,5,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step243837 : Forces 13 101 12 [3,1,11,9,10,5,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step339636 : Forces 13 101 13 [3,1,0,9,10,5,11,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step339637 : Forces 13 101 13 [3,1,12,9,10,5,11,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step339638 : Forces 13 101 13 [3,1,0,9,10,5,11,7,12,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step339639 : Forces 13 101 13 [3,1,0,9,10,5,11,7,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step243838 : Forces 13 101 12 [3,1,0,9,10,5,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step339636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339638⟩, step339639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339640 : Forces 13 101 13 [3,1,0,9,10,5,0,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339641 : Forces 13 101 13 [3,1,12,9,10,5,0,7,11,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step339642 : Forces 13 101 13 [3,1,0,9,10,5,12,7,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step339643 : Forces 13 101 13 [3,1,0,9,10,5,0,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step243839 : Forces 13 101 12 [3,1,0,9,10,5,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step339640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339642⟩, True.intro⟩, True.intro⟩, step339643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243840 : Forces 13 101 12 [3,1,0,9,10,5,0,7,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step159669 : Forces 13 101 11 [3,1,0,9,10,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step243836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243838⟩, True.intro⟩, step243839⟩, step243840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243841 : Forces 13 101 12 [3,1,0,9,0,5,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step243842 : Forces 13 101 12 [3,1,11,9,0,5,10,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step339644 : Forces 13 101 13 [3,1,0,9,11,5,10,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step339645 : Forces 13 101 13 [3,1,12,9,11,5,10,7,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step398963 : Forces 13 101 14 [3,1,0,9,11,5,10,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398964 : Forces 13 101 14 [3,1,13,9,11,5,10,7,12,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step398965 : Forces 13 101 14 [3,1,0,9,11,5,10,7,12,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step339646 : Forces 13 101 13 [3,1,0,9,11,5,10,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step398963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339647 : Forces 13 101 13 [3,1,0,9,11,5,10,7,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step243843 : Forces 13 101 12 [3,1,0,9,11,5,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step339644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339646⟩, step339647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339648 : Forces 13 101 13 [3,1,0,9,0,5,10,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339649 : Forces 13 101 13 [3,1,12,9,0,5,10,7,11,0,6,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step339650 : Forces 13 101 13 [3,1,0,9,12,5,10,7,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step339651 : Forces 13 101 13 [3,1,0,9,0,5,10,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step243844 : Forces 13 101 12 [3,1,0,9,0,5,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step339648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339649⟩, True.intro⟩, step339650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243845 : Forces 13 101 12 [3,1,0,9,0,5,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step159670 : Forces 13 101 11 [3,1,0,9,0,5,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step243841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243842⟩, True.intro⟩, step243843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243844⟩, step243845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243846 : Forces 13 101 12 [3,1,0,9,0,5,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step398966 : Forces 13 101 14 [3,1,11,9,0,5,0,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step398967 : Forces 13 101 14 [3,1,11,9,13,5,0,7,10,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step398968 : Forces 13 101 14 [3,1,11,9,0,5,13,7,10,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step398969 : Forces 13 101 14 [3,1,11,9,0,5,0,7,10,13,6,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step339652 : Forces 13 101 13 [3,1,11,9,0,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step398966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398967⟩, True.intro⟩, step398968⟩, True.intro⟩, True.intro⟩, step398969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243847 : Forces 13 101 12 [3,1,11,9,0,5,0,7,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step339652
  decide +kernel

theorem step339653 : Forces 13 101 13 [3,1,0,9,11,5,0,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339654 : Forces 13 101 13 [3,1,12,9,11,5,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step339655 : Forces 13 101 13 [3,1,0,9,11,5,12,7,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step339656 : Forces 13 101 13 [3,1,0,9,11,5,0,7,10,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step243848 : Forces 13 101 12 [3,1,0,9,11,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step339653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339655⟩, True.intro⟩, True.intro⟩, step339656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339657 : Forces 13 101 13 [3,1,0,9,0,5,11,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339658 : Forces 13 101 13 [3,1,12,9,0,5,11,7,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step339659 : Forces 13 101 13 [3,1,0,9,12,5,11,7,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step339660 : Forces 13 101 13 [3,1,0,9,0,5,11,7,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step243849 : Forces 13 101 12 [3,1,0,9,0,5,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step339657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339658⟩, True.intro⟩, step339659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243850 : Forces 13 101 12 [3,1,0,9,0,5,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step159671 : Forces 13 101 11 [3,1,0,9,0,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step243846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243847⟩, True.intro⟩, step243848⟩, True.intro⟩, step243849⟩, True.intro⟩, True.intro⟩, step243850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243851 : Forces 13 101 12 [3,1,0,9,0,5,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243852 : Forces 13 101 12 [3,1,11,9,0,5,0,7,0,10,6,2] [] Required := by
  refine priced 25 [(1,p 0xc94941120e61a3148),(1,p 0xc9494111ce61a3148),(1,p 0xa9294111ce61a2948),(4,p 0x99294111ce61a2948),(1,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step243853 : Forces 13 101 12 [3,1,0,9,11,5,0,7,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step243854 : Forces 13 101 12 [3,1,0,9,0,5,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step243855 : Forces 13 101 12 [3,1,0,9,0,5,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step159672 : Forces 13 101 11 [3,1,0,9,0,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step243851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243852⟩, True.intro⟩, step243853⟩, True.intro⟩, step243854⟩, True.intro⟩, step243855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95231 : Forces 13 101 10 [3,1,0,9,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step159667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159668⟩, True.intro⟩, step159669⟩, True.intro⟩, step159670⟩, True.intro⟩, step159671⟩, step159672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159673 : Forces 13 101 11 [3,1,0,0,9,5,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step159674 : Forces 13 101 11 [3,1,10,0,9,5,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step243856 : Forces 13 101 12 [3,1,0,10,9,5,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step243857 : Forces 13 101 12 [3,1,11,10,9,5,0,7,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step339661 : Forces 13 101 13 [3,1,0,10,9,5,11,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step339662 : Forces 13 101 13 [3,1,12,10,9,5,11,7,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step339663 : Forces 13 101 13 [3,1,0,10,9,5,11,7,12,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step339664 : Forces 13 101 13 [3,1,0,10,9,5,11,7,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step243858 : Forces 13 101 12 [3,1,0,10,9,5,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step339661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339663⟩, step339664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339665 : Forces 13 101 13 [3,1,0,10,9,5,0,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339666 : Forces 13 101 13 [3,1,12,10,9,5,0,7,11,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step339667 : Forces 13 101 13 [3,1,0,10,9,5,12,7,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step339668 : Forces 13 101 13 [3,1,0,10,9,5,0,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step243859 : Forces 13 101 12 [3,1,0,10,9,5,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step339665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339667⟩, True.intro⟩, True.intro⟩, step339668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243860 : Forces 13 101 12 [3,1,0,10,9,5,0,7,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step159675 : Forces 13 101 11 [3,1,0,10,9,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step243856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243858⟩, True.intro⟩, step243859⟩, step243860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243861 : Forces 13 101 12 [3,1,0,0,9,5,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step243862 : Forces 13 101 12 [3,1,11,0,9,5,10,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step339669 : Forces 13 101 13 [3,1,0,11,9,5,10,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step339670 : Forces 13 101 13 [3,1,12,11,9,5,10,7,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step398970 : Forces 13 101 14 [3,1,0,11,9,5,10,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398971 : Forces 13 101 14 [3,1,13,11,9,5,10,7,12,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step398972 : Forces 13 101 14 [3,1,0,11,9,5,10,7,12,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step339671 : Forces 13 101 13 [3,1,0,11,9,5,10,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step398970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339672 : Forces 13 101 13 [3,1,0,11,9,5,10,7,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step243863 : Forces 13 101 12 [3,1,0,11,9,5,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step339669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339671⟩, step339672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339673 : Forces 13 101 13 [3,1,0,0,9,5,10,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step339674 : Forces 13 101 13 [3,1,12,0,9,5,10,7,11,0,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xc5282108),(6667,p 0x2108)] ?_
  decide +kernel

theorem step398973 : Forces 13 101 14 [3,1,0,12,9,5,10,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398974 : Forces 13 101 14 [3,1,13,12,9,5,10,7,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step398975 : Forces 13 101 14 [3,1,0,12,9,5,10,7,11,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step339675 : Forces 13 101 13 [3,1,0,12,9,5,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step398973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339676 : Forces 13 101 13 [3,1,0,0,9,5,10,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step243864 : Forces 13 101 12 [3,1,0,0,9,5,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step339673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339674⟩, step339675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243865 : Forces 13 101 12 [3,1,0,0,9,5,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step159676 : Forces 13 101 11 [3,1,0,0,9,5,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step243861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243862⟩, step243863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243864⟩, step243865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243866 : Forces 13 101 12 [3,1,0,0,9,5,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step243867 : Forces 13 101 12 [3,1,11,0,9,5,0,7,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step339677 : Forces 13 101 13 [3,1,0,11,9,5,0,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339678 : Forces 13 101 13 [3,1,12,11,9,5,0,7,10,0,6,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step339679 : Forces 13 101 13 [3,1,0,11,9,5,12,7,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step339680 : Forces 13 101 13 [3,1,0,11,9,5,0,7,10,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step243868 : Forces 13 101 12 [3,1,0,11,9,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step339677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339679⟩, True.intro⟩, True.intro⟩, step339680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339681 : Forces 13 101 13 [3,1,0,0,9,5,11,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step339682 : Forces 13 101 13 [3,1,12,0,9,5,11,7,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step398976 : Forces 13 101 14 [3,1,0,12,9,5,11,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398977 : Forces 13 101 14 [3,1,13,12,9,5,11,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step398978 : Forces 13 101 14 [3,1,0,12,9,5,11,7,10,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step339683 : Forces 13 101 13 [3,1,0,12,9,5,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step398976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339684 : Forces 13 101 13 [3,1,0,0,9,5,11,7,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step243869 : Forces 13 101 12 [3,1,0,0,9,5,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step339681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339682⟩, step339683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243870 : Forces 13 101 12 [3,1,0,0,9,5,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step159677 : Forces 13 101 11 [3,1,0,0,9,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step243866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243867⟩, step243868⟩, True.intro⟩, True.intro⟩, step243869⟩, True.intro⟩, True.intro⟩, step243870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243871 : Forces 13 101 12 [3,1,0,0,9,5,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step243872 : Forces 13 101 12 [3,1,11,0,9,5,0,7,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step339685 : Forces 13 101 13 [3,1,0,11,9,5,0,7,0,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step339686 : Forces 13 101 13 [3,1,12,11,9,5,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step398979 : Forces 13 101 14 [3,1,0,11,9,5,12,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step398980 : Forces 13 101 14 [3,1,13,11,9,5,12,7,0,10,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step398981 : Forces 13 101 14 [3,1,0,11,9,5,12,7,13,10,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step339687 : Forces 13 101 13 [3,1,0,11,9,5,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step398979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398982 : Forces 13 101 14 [3,1,0,11,9,5,0,7,12,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step398983 : Forces 13 101 14 [3,1,13,11,9,5,0,7,12,10,6,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step398984 : Forces 13 101 14 [3,1,0,11,9,5,13,7,12,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step339688 : Forces 13 101 13 [3,1,0,11,9,5,0,7,12,10,6,2] [] Required := by
  refine splitGap ?_ step398982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243873 : Forces 13 101 12 [3,1,0,11,9,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step339685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339687⟩, True.intro⟩, step339688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243874 : Forces 13 101 12 [3,1,0,0,9,5,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step243875 : Forces 13 101 12 [3,1,0,0,9,5,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step159678 : Forces 13 101 11 [3,1,0,0,9,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step243871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243872⟩, step243873⟩, True.intro⟩, True.intro⟩, step243874⟩, True.intro⟩, step243875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95232 : Forces 13 101 10 [3,1,0,0,9,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step159673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159674⟩, step159675⟩, True.intro⟩, True.intro⟩, step159676⟩, True.intro⟩, step159677⟩, step159678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159679 : Forces 13 101 11 [3,1,0,0,0,5,9,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step159680 : Forces 13 101 11 [3,1,10,0,0,5,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step243876 : Forces 13 101 12 [3,1,0,10,0,5,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step243877 : Forces 13 101 12 [3,1,11,10,0,5,9,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step243878 : Forces 13 101 12 [3,1,0,10,11,5,9,7,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step339689 : Forces 13 101 13 [3,1,0,10,0,5,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339690 : Forces 13 101 13 [3,1,12,10,0,5,9,7,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step339691 : Forces 13 101 13 [3,1,0,10,12,5,9,7,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step339692 : Forces 13 101 13 [3,1,0,10,0,5,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step243879 : Forces 13 101 12 [3,1,0,10,0,5,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step339689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339690⟩, True.intro⟩, step339691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339693 : Forces 13 101 13 [3,1,0,10,0,5,9,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339694 : Forces 13 101 13 [3,1,12,10,0,5,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step339695 : Forces 13 101 13 [3,1,0,10,12,5,9,7,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step339696 : Forces 13 101 13 [3,1,0,10,0,5,9,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step243880 : Forces 13 101 12 [3,1,0,10,0,5,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step339693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339694⟩, True.intro⟩, step339695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159681 : Forces 13 101 11 [3,1,0,10,0,5,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step243876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243877⟩, True.intro⟩, step243878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243879⟩, step243880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243881 : Forces 13 101 12 [3,1,0,0,10,5,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step243882 : Forces 13 101 12 [3,1,11,0,10,5,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step243883 : Forces 13 101 12 [3,1,0,11,10,5,9,7,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step339697 : Forces 13 101 13 [3,1,0,0,10,5,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step339698 : Forces 13 101 13 [3,1,12,0,10,5,9,7,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step339699 : Forces 13 101 13 [3,1,0,12,10,5,9,7,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step339700 : Forces 13 101 13 [3,1,0,0,10,5,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step243884 : Forces 13 101 12 [3,1,0,0,10,5,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step339697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339698⟩, step339699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339701 : Forces 13 101 13 [3,1,0,0,10,5,9,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step339702 : Forces 13 101 13 [3,1,12,0,10,5,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step398985 : Forces 13 101 14 [3,1,0,12,10,5,9,7,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step398986 : Forces 13 101 14 [3,1,13,12,10,5,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step398987 : Forces 13 101 14 [3,1,0,12,10,5,9,7,13,11,6,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step339703 : Forces 13 101 13 [3,1,0,12,10,5,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step398985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339704 : Forces 13 101 13 [3,1,0,0,10,5,9,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step243885 : Forces 13 101 12 [3,1,0,0,10,5,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step339701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339702⟩, step339703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159682 : Forces 13 101 11 [3,1,0,0,10,5,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step243881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243882⟩, step243883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243884⟩, step243885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243886 : Forces 13 101 12 [3,1,0,0,0,5,9,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step243887 : Forces 13 101 12 [3,1,11,0,0,5,9,7,10,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x1931491e68841842082102),(1,p 0x2d4a1a2108),(1,p 0x162108)] ?_
  decide +kernel

theorem step339705 : Forces 13 101 13 [3,1,0,11,0,5,9,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339706 : Forces 13 101 13 [3,1,12,11,0,5,9,7,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step339707 : Forces 13 101 13 [3,1,0,11,12,5,9,7,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step339708 : Forces 13 101 13 [3,1,0,11,0,5,9,7,10,12,6,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step243888 : Forces 13 101 12 [3,1,0,11,0,5,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step339705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339706⟩, True.intro⟩, step339707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243889 : Forces 13 101 12 [3,1,0,0,11,5,9,7,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step243890 : Forces 13 101 12 [3,1,0,0,0,5,9,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step159683 : Forces 13 101 11 [3,1,0,0,0,5,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step243886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243887⟩, step243888⟩, step243889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159684 : Forces 13 101 11 [3,1,0,0,0,5,9,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step95233 : Forces 13 101 10 [3,1,0,0,0,5,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step159679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159680⟩, step159681⟩, step159682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159683⟩, step159684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159685 : Forces 13 101 11 [3,1,0,0,0,5,0,7,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step339709 : Forces 13 101 13 [3,1,10,0,0,5,0,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step398988 : Forces 13 101 14 [3,1,10,12,0,5,0,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step443612 : Forces 13 101 16 [3,1,10,12,13,5,0,7,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step443613 : Forces 13 101 16 [3,1,10,12,13,5,15,7,9,0,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step443614 : Forces 13 101 16 [3,1,10,12,13,5,0,7,9,15,6,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step430221 : Forces 13 101 15 [3,1,10,12,13,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step443612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443613⟩, True.intro⟩, True.intro⟩, step443614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398989 : Forces 13 101 14 [3,1,10,12,13,5,0,7,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430221
  decide +kernel

theorem step443615 : Forces 13 101 16 [3,1,10,12,0,5,13,7,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step443616 : Forces 13 101 16 [3,1,10,12,15,5,13,7,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step443617 : Forces 13 101 16 [3,1,10,12,0,5,13,7,9,15,6,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step430222 : Forces 13 101 15 [3,1,10,12,0,5,13,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step443615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398990 : Forces 13 101 14 [3,1,10,12,0,5,13,7,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430222
  decide +kernel

theorem step398991 : Forces 13 101 14 [3,1,10,12,0,5,0,7,9,13,6,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step339710 : Forces 13 101 13 [3,1,10,12,0,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step398988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398989⟩, True.intro⟩, step398990⟩, True.intro⟩, True.intro⟩, step398991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339711 : Forces 13 101 13 [3,1,10,0,12,5,0,7,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step339712 : Forces 13 101 13 [3,1,10,0,0,5,12,7,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step339713 : Forces 13 101 13 [3,1,10,0,0,5,0,7,9,12,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61a58841842082102),(1428,p 0xf1ce61a2108),(1429,p 0x1ce71a2108)] ?_
  decide +kernel

theorem step243891 : Forces 13 101 12 [3,1,10,0,0,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step339709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step339710⟩, step339711⟩, True.intro⟩, step339712⟩, True.intro⟩, True.intro⟩, step339713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159686 : Forces 13 101 11 [3,1,10,0,0,5,0,7,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step243891
  decide +kernel

theorem step243892 : Forces 13 101 12 [3,1,0,10,0,5,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step398992 : Forces 13 101 14 [3,1,11,10,0,5,0,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step398993 : Forces 13 101 14 [3,1,11,10,13,5,0,7,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step398994 : Forces 13 101 14 [3,1,11,10,0,5,13,7,9,0,6,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step398995 : Forces 13 101 14 [3,1,11,10,0,5,0,7,9,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step339714 : Forces 13 101 13 [3,1,11,10,0,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step398992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398993⟩, True.intro⟩, step398994⟩, True.intro⟩, True.intro⟩, step398995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243893 : Forces 13 101 12 [3,1,11,10,0,5,0,7,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step339714
  decide +kernel

theorem step243894 : Forces 13 101 12 [3,1,0,10,11,5,0,7,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step243895 : Forces 13 101 12 [3,1,0,10,0,5,11,7,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step339715 : Forces 13 101 13 [3,1,0,10,0,5,0,7,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step339716 : Forces 13 101 13 [3,1,12,10,0,5,0,7,9,11,6,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step339717 : Forces 13 101 13 [3,1,0,10,12,5,0,7,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step339718 : Forces 13 101 13 [3,1,0,10,0,5,12,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step243896 : Forces 13 101 12 [3,1,0,10,0,5,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step339715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339716⟩, True.intro⟩, step339717⟩, True.intro⟩, step339718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159687 : Forces 13 101 11 [3,1,0,10,0,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step243892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243893⟩, True.intro⟩, step243894⟩, True.intro⟩, step243895⟩, True.intro⟩, True.intro⟩, step243896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243897 : Forces 13 101 12 [3,1,0,0,10,5,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step243898 : Forces 13 101 12 [3,1,11,0,10,5,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step339719 : Forces 13 101 13 [3,1,0,11,10,5,0,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339720 : Forces 13 101 13 [3,1,12,11,10,5,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step398996 : Forces 13 101 14 [3,1,0,11,10,5,12,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398997 : Forces 13 101 14 [3,1,13,11,10,5,12,7,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step398998 : Forces 13 101 14 [3,1,0,11,10,5,12,7,9,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step339721 : Forces 13 101 13 [3,1,0,11,10,5,12,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step398996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339722 : Forces 13 101 13 [3,1,0,11,10,5,0,7,9,12,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step243899 : Forces 13 101 12 [3,1,0,11,10,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step339719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339721⟩, True.intro⟩, True.intro⟩, step339722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243900 : Forces 13 101 12 [3,1,0,0,10,5,11,7,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step339723 : Forces 13 101 13 [3,1,0,0,10,5,0,7,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step339724 : Forces 13 101 13 [3,1,12,0,10,5,0,7,9,11,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step339725 : Forces 13 101 13 [3,1,0,12,10,5,0,7,9,11,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step339726 : Forces 13 101 13 [3,1,0,0,10,5,12,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step243901 : Forces 13 101 12 [3,1,0,0,10,5,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step339723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339724⟩, step339725⟩, True.intro⟩, True.intro⟩, step339726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159688 : Forces 13 101 11 [3,1,0,0,10,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step243897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243898⟩, step243899⟩, True.intro⟩, True.intro⟩, step243900⟩, True.intro⟩, True.intro⟩, step243901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243902 : Forces 13 101 12 [3,1,0,0,0,5,10,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step243903 : Forces 13 101 12 [3,1,11,0,0,5,10,7,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step339727 : Forces 13 101 13 [3,1,0,11,0,5,10,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339728 : Forces 13 101 13 [3,1,12,11,0,5,10,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step339729 : Forces 13 101 13 [3,1,0,11,12,5,10,7,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step339730 : Forces 13 101 13 [3,1,0,11,0,5,10,7,9,12,6,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step243904 : Forces 13 101 12 [3,1,0,11,0,5,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step339727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339728⟩, True.intro⟩, step339729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243905 : Forces 13 101 12 [3,1,0,0,11,5,10,7,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step243906 : Forces 13 101 12 [3,1,0,0,0,5,10,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step159689 : Forces 13 101 11 [3,1,0,0,0,5,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step243902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243903⟩, step243904⟩, step243905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159690 : Forces 13 101 11 [3,1,0,0,0,5,0,7,9,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step95234 : Forces 13 101 10 [3,1,0,0,0,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step159685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159686⟩, step159687⟩, step159688⟩, True.intro⟩, step159689⟩, True.intro⟩, True.intro⟩, step159690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159691 : Forces 13 101 11 [3,1,0,0,0,5,0,7,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step159692 : Forces 13 101 11 [3,1,10,0,0,5,0,7,0,9,6,2] [] Required := by
  refine priced 10000 [(435,p 0xc94941120e61a68841842082102),(435,p 0xa92941120e61a68841842082102),(434,p 0xa92941120e61a58841842082102),(1087,p 0xa9294111ce61a2108),(1522,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step243907 : Forces 13 101 12 [3,1,0,10,0,5,0,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243908 : Forces 13 101 12 [3,1,11,10,0,5,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step339731 : Forces 13 101 13 [3,1,0,10,11,5,0,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step339732 : Forces 13 101 13 [3,1,12,10,11,5,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step339733 : Forces 13 101 13 [3,1,0,10,11,5,12,7,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step339734 : Forces 13 101 13 [3,1,0,10,11,5,0,7,12,9,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step243909 : Forces 13 101 12 [3,1,0,10,11,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step339731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339733⟩, True.intro⟩, step339734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339735 : Forces 13 101 13 [3,1,0,10,0,5,11,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339736 : Forces 13 101 13 [3,1,12,10,0,5,11,7,0,9,6,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step339737 : Forces 13 101 13 [3,1,0,10,12,5,11,7,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step339738 : Forces 13 101 13 [3,1,0,10,0,5,11,7,12,9,6,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step243910 : Forces 13 101 12 [3,1,0,10,0,5,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step339735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339736⟩, True.intro⟩, step339737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339739 : Forces 13 101 13 [3,1,0,10,0,5,0,7,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step339740 : Forces 13 101 13 [3,1,12,10,0,5,0,7,11,9,6,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step339741 : Forces 13 101 13 [3,1,0,10,12,5,0,7,11,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step339742 : Forces 13 101 13 [3,1,0,10,0,5,12,7,11,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step243911 : Forces 13 101 12 [3,1,0,10,0,5,0,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step339739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339740⟩, True.intro⟩, step339741⟩, True.intro⟩, step339742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159693 : Forces 13 101 11 [3,1,0,10,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step243907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243908⟩, True.intro⟩, step243909⟩, True.intro⟩, step243910⟩, True.intro⟩, step243911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159694 : Forces 13 101 11 [3,1,0,0,10,5,0,7,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step159695 : Forces 13 101 11 [3,1,0,0,0,5,10,7,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step159696 : Forces 13 101 11 [3,1,0,0,0,5,0,7,10,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step95235 : Forces 13 101 10 [3,1,0,0,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step159691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159692⟩, step159693⟩, step159694⟩, True.intro⟩, step159695⟩, True.intro⟩, step159696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46420 : Forces 13 101 9 [3,1,0,0,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step95229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95230⟩, step95231⟩, step95232⟩, True.intro⟩, step95233⟩, True.intro⟩, step95234⟩, step95235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20344 : Forces 13 101 8 [3,1,0,0,0,5,0,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46420
  decide +kernel

end Pure13L101
