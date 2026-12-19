import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step57697 : Forces 13 101 10 [1,5,0,0,0,2,8,0,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step57698 : Forces 13 101 10 [1,5,9,0,0,2,8,0,0,0,3,4] [] Required := by
  refine priced 2 [(1,p 0x55321081a2108),(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step176778 : Forces 13 101 12 [1,5,0,9,0,2,8,0,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step176779 : Forces 13 101 12 [1,5,11,9,0,2,8,0,0,0,3,4] [] Required := by
  refine priced 5 [(1,p 0x32ba6420e21061e3148),(1,p 0x264210)] ?_
  decide +kernel

theorem step176780 : Forces 13 101 12 [1,5,0,9,11,2,8,0,0,0,3,4] [] Required := by
  refine priced 9998 [(769,p 0xcb29928389418420a2c418820c2),(769,p 0x6574c841c420c24418820c2),(1539,p 0xaa64210)] ?_
  decide +kernel

theorem step264644 : Forces 13 101 13 [1,5,0,9,0,2,8,11,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step264645 : Forces 13 101 13 [1,5,12,9,0,2,8,11,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step264646 : Forces 13 101 13 [1,5,0,9,12,2,8,11,0,0,3,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step354617 : Forces 13 101 14 [1,5,0,9,0,2,8,11,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step354618 : Forces 13 101 14 [1,5,13,9,0,2,8,11,12,0,3,4] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step354619 : Forces 13 101 14 [1,5,0,9,13,2,8,11,12,0,3,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step406707 : Forces 13 101 15 [1,5,0,9,0,2,8,11,12,13,3,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step406708 : Forces 13 101 15 [1,5,14,9,0,2,8,11,12,13,3,4] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step406709 : Forces 13 101 15 [1,5,0,9,14,2,8,11,12,13,3,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step354620 : Forces 13 101 14 [1,5,0,9,0,2,8,11,12,13,3,4] [] Required := by
  refine splitGap ?_ step406707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406708⟩, True.intro⟩, step406709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264647 : Forces 13 101 13 [1,5,0,9,0,2,8,11,12,0,3,4] [] Required := by
  refine splitGap ?_ step354617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354618⟩, True.intro⟩, step354619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264648 : Forces 13 101 13 [1,5,0,9,0,2,8,11,0,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176781 : Forces 13 101 12 [1,5,0,9,0,2,8,11,0,0,3,4] [] Required := by
  refine splitGap ?_ step264644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264645⟩, True.intro⟩, step264646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264647⟩, step264648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264649 : Forces 13 101 13 [1,5,0,9,0,2,8,0,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step264650 : Forces 13 101 13 [1,5,12,9,0,2,8,0,11,0,3,4] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step354621 : Forces 13 101 14 [1,5,0,9,12,2,8,0,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step354622 : Forces 13 101 14 [1,5,13,9,12,2,8,0,11,0,3,4] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step354623 : Forces 13 101 14 [1,5,0,9,12,2,8,13,11,0,3,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step354624 : Forces 13 101 14 [1,5,0,9,12,2,8,0,11,13,3,4] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step264651 : Forces 13 101 13 [1,5,0,9,12,2,8,0,11,0,3,4] [] Required := by
  refine splitGap ?_ step354621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354623⟩, True.intro⟩, step354624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354625 : Forces 13 101 14 [1,5,0,9,0,2,8,12,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step354626 : Forces 13 101 14 [1,5,13,9,0,2,8,12,11,0,3,4] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step354627 : Forces 13 101 14 [1,5,0,9,13,2,8,12,11,0,3,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step354628 : Forces 13 101 14 [1,5,0,9,0,2,8,12,11,13,3,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step264652 : Forces 13 101 13 [1,5,0,9,0,2,8,12,11,0,3,4] [] Required := by
  refine splitGap ?_ step354625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354626⟩, True.intro⟩, step354627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354629 : Forces 13 101 14 [1,5,0,9,0,2,8,0,11,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step354630 : Forces 13 101 14 [1,5,13,9,0,2,8,0,11,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step354631 : Forces 13 101 14 [1,5,0,9,13,2,8,0,11,12,3,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step354632 : Forces 13 101 14 [1,5,0,9,0,2,8,13,11,12,3,4] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step264653 : Forces 13 101 13 [1,5,0,9,0,2,8,0,11,12,3,4] [] Required := by
  refine splitGap ?_ step354629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354630⟩, True.intro⟩, step354631⟩, True.intro⟩, True.intro⟩, step354632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176782 : Forces 13 101 12 [1,5,0,9,0,2,8,0,11,0,3,4] [] Required := by
  refine splitGap ?_ step264649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264650⟩, True.intro⟩, step264651⟩, True.intro⟩, True.intro⟩, step264652⟩, True.intro⟩, step264653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264654 : Forces 13 101 13 [1,5,0,9,0,2,8,0,0,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step264655 : Forces 13 101 13 [1,5,12,9,0,2,8,0,0,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step264656 : Forces 13 101 13 [1,5,0,9,12,2,8,0,0,11,3,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step354633 : Forces 13 101 14 [1,5,0,9,0,2,8,12,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step354634 : Forces 13 101 14 [1,5,13,9,0,2,8,12,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step354635 : Forces 13 101 14 [1,5,0,9,13,2,8,12,0,11,3,4] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step433299 : Forces 13 101 16 [1,5,0,9,0,2,8,12,13,11,3,4] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step433300 : Forces 13 101 16 [1,5,15,9,0,2,8,12,13,11,3,4] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step433301 : Forces 13 101 16 [1,5,0,9,15,2,8,12,13,11,3,4] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step406710 : Forces 13 101 15 [1,5,0,9,0,2,8,12,13,11,3,4] [] Required := by
  refine splitGap ?_ step433299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433300⟩, True.intro⟩, step433301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354636 : Forces 13 101 14 [1,5,0,9,0,2,8,12,13,11,3,4] [] Required := by
  refine advance 9 11 ?_ step406710
  decide +kernel

theorem step264657 : Forces 13 101 13 [1,5,0,9,0,2,8,12,0,11,3,4] [] Required := by
  refine splitGap ?_ step354633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354634⟩, True.intro⟩, step354635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354637 : Forces 13 101 14 [1,5,0,9,0,2,8,0,12,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step354638 : Forces 13 101 14 [1,5,13,9,0,2,8,0,12,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step354639 : Forces 13 101 14 [1,5,0,9,13,2,8,0,12,11,3,4] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step354640 : Forces 13 101 14 [1,5,0,9,0,2,8,13,12,11,3,4] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step264658 : Forces 13 101 13 [1,5,0,9,0,2,8,0,12,11,3,4] [] Required := by
  refine splitGap ?_ step354637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354638⟩, True.intro⟩, step354639⟩, True.intro⟩, True.intro⟩, step354640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176783 : Forces 13 101 12 [1,5,0,9,0,2,8,0,0,11,3,4] [] Required := by
  refine splitGap ?_ step264654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264655⟩, True.intro⟩, step264656⟩, True.intro⟩, True.intro⟩, step264657⟩, step264658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109944 : Forces 13 101 11 [1,5,0,9,0,2,8,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step176778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176779⟩, True.intro⟩, step176780⟩, True.intro⟩, True.intro⟩, step176781⟩, step176782⟩, step176783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57699 : Forces 13 101 10 [1,5,0,9,0,2,8,0,0,0,3,4] [] Required := by
  refine advance 5 7 ?_ step109944
  decide +kernel

theorem step57700 : Forces 13 101 10 [1,5,0,0,9,2,8,0,0,0,3,4] [] Required := by
  refine priced 2 [(1,p 0x5d321081218c6),(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step176784 : Forces 13 101 12 [1,5,0,0,0,2,8,9,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step176785 : Forces 13 101 12 [1,5,11,0,0,2,8,9,0,0,3,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step264659 : Forces 13 101 13 [1,5,0,11,0,2,8,9,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step264660 : Forces 13 101 13 [1,5,12,11,0,2,8,9,0,0,3,4] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step264661 : Forces 13 101 13 [1,5,0,11,12,2,8,9,0,0,3,4] [] Required := by
  refine priced 3 [(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step354641 : Forces 13 101 14 [1,5,0,11,0,2,8,9,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step354642 : Forces 13 101 14 [1,5,13,11,0,2,8,9,12,0,3,4] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step354643 : Forces 13 101 14 [1,5,0,11,13,2,8,9,12,0,3,4] [] Required := by
  refine priced 10002 [(556,p 0x64c524529024418820c2),(555,p 0x32629224418820c2),(556,p 0x325a9224418820c2)] ?_
  decide +kernel

theorem step354644 : Forces 13 101 14 [1,5,0,11,0,2,8,9,12,13,3,4] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step264662 : Forces 13 101 13 [1,5,0,11,0,2,8,9,12,0,3,4] [] Required := by
  refine splitGap ?_ step354641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354642⟩, True.intro⟩, step354643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264663 : Forces 13 101 13 [1,5,0,11,0,2,8,9,0,12,3,4] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step176786 : Forces 13 101 12 [1,5,0,11,0,2,8,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step264659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264660⟩, True.intro⟩, step264661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264662⟩, step264663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176787 : Forces 13 101 12 [1,5,0,0,11,2,8,9,0,0,3,4] [] Required := by
  refine priced 3 [(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step264664 : Forces 13 101 13 [1,5,0,0,0,2,8,9,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step264665 : Forces 13 101 13 [1,5,12,0,0,2,8,9,11,0,3,4] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step354645 : Forces 13 101 14 [1,5,0,12,0,2,8,9,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step354646 : Forces 13 101 14 [1,5,13,12,0,2,8,9,11,0,3,4] [] Required := by
  refine collision 1 4 5 9 30 ?_
  decide +kernel

theorem step354647 : Forces 13 101 14 [1,5,0,12,13,2,8,9,11,0,3,4] [] Required := by
  refine priced 10002 [(556,p 0x64c524529024418820c2),(555,p 0x32629224418820c2),(556,p 0x325a9224418820c2)] ?_
  decide +kernel

theorem step354648 : Forces 13 101 14 [1,5,0,12,0,2,8,9,11,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264666 : Forces 13 101 13 [1,5,0,12,0,2,8,9,11,0,3,4] [] Required := by
  refine splitGap ?_ step354645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354646⟩, True.intro⟩, step354647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264667 : Forces 13 101 13 [1,5,0,0,12,2,8,9,11,0,3,4] [] Required := by
  refine priced 10006 [(417,p 0x64c5246290314718a3133c718838c2),(1250,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step264668 : Forces 13 101 13 [1,5,0,0,0,2,8,9,11,12,3,4] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step176788 : Forces 13 101 12 [1,5,0,0,0,2,8,9,11,0,3,4] [] Required := by
  refine splitGap ?_ step264664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264665⟩, step264666⟩, step264667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176789 : Forces 13 101 12 [1,5,0,0,0,2,8,9,0,11,3,4] [] Required := by
  refine priced 10003 [(556,p 0xc96940949c4a4c44d24418820c2),(1666,p 0x264a503491c318818c2),(1667,p 0x94a469218c6)] ?_
  decide +kernel

theorem step109945 : Forces 13 101 11 [1,5,0,0,0,2,8,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step176784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176785⟩, step176786⟩, step176787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176788⟩, step176789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57701 : Forces 13 101 10 [1,5,0,0,0,2,8,9,0,0,3,4] [] Required := by
  refine advance 5 7 ?_ step109945
  decide +kernel

theorem step176790 : Forces 13 101 12 [1,5,0,0,0,2,8,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step264669 : Forces 13 101 13 [1,5,11,0,0,2,8,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step354649 : Forces 13 101 14 [1,5,11,12,0,2,8,0,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step354650 : Forces 13 101 14 [1,5,11,12,13,2,8,0,9,0,3,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step354651 : Forces 13 101 14 [1,5,11,12,0,2,8,13,9,0,3,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step354652 : Forces 13 101 14 [1,5,11,12,0,2,8,0,9,13,3,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step264670 : Forces 13 101 13 [1,5,11,12,0,2,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step354649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354650⟩, True.intro⟩, True.intro⟩, step354651⟩, True.intro⟩, step354652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264671 : Forces 13 101 13 [1,5,11,0,12,2,8,0,9,0,3,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step354653 : Forces 13 101 14 [1,5,11,0,0,2,8,12,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step354654 : Forces 13 101 14 [1,5,11,13,0,2,8,12,9,0,3,4] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step406711 : Forces 13 101 15 [1,5,11,0,13,2,8,12,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406712 : Forces 13 101 15 [1,5,11,14,13,2,8,12,9,0,3,4] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step406713 : Forces 13 101 15 [1,5,11,0,13,2,8,12,9,14,3,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step354655 : Forces 13 101 14 [1,5,11,0,13,2,8,12,9,0,3,4] [] Required := by
  refine splitGap ?_ step406711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354656 : Forces 13 101 14 [1,5,11,0,0,2,8,12,9,13,3,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step264672 : Forces 13 101 13 [1,5,11,0,0,2,8,12,9,0,3,4] [] Required := by
  refine splitGap ?_ step354653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354654⟩, step354655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264673 : Forces 13 101 13 [1,5,11,0,0,2,8,0,9,12,3,4] [] Required := by
  refine priced 10000 [(1579,p 0x264a0e21061e68841842082102),(526,p 0x26420e21061e2108)] ?_
  decide +kernel

theorem step176791 : Forces 13 101 12 [1,5,11,0,0,2,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step264669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264670⟩, step264671⟩, True.intro⟩, True.intro⟩, step264672⟩, True.intro⟩, step264673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264674 : Forces 13 101 13 [1,5,0,11,0,2,8,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step354657 : Forces 13 101 14 [1,5,12,11,0,2,8,0,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step354658 : Forces 13 101 14 [1,5,12,11,13,2,8,0,9,0,3,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step354659 : Forces 13 101 14 [1,5,12,11,0,2,8,13,9,0,3,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step354660 : Forces 13 101 14 [1,5,12,11,0,2,8,0,9,13,3,4] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step264675 : Forces 13 101 13 [1,5,12,11,0,2,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step354657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354658⟩, True.intro⟩, True.intro⟩, step354659⟩, True.intro⟩, step354660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354661 : Forces 13 101 14 [1,5,0,11,12,2,8,0,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step433302 : Forces 13 101 16 [1,5,13,11,12,2,8,0,9,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433303 : Forces 13 101 16 [1,5,13,11,12,2,8,15,9,0,3,4] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step433304 : Forces 13 101 16 [1,5,13,11,12,2,8,0,9,15,3,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step406714 : Forces 13 101 15 [1,5,13,11,12,2,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step433302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433303⟩, True.intro⟩, step433304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354662 : Forces 13 101 14 [1,5,13,11,12,2,8,0,9,0,3,4] [] Required := by
  refine advance 4 6 ?_ step406714
  decide +kernel

theorem step354663 : Forces 13 101 14 [1,5,0,11,12,2,8,13,9,0,3,4] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step354664 : Forces 13 101 14 [1,5,0,11,12,2,8,0,9,13,3,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step264676 : Forces 13 101 13 [1,5,0,11,12,2,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step354661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354663⟩, True.intro⟩, step354664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354665 : Forces 13 101 14 [1,5,0,11,0,2,8,12,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step354666 : Forces 13 101 14 [1,5,13,11,0,2,8,12,9,0,3,4] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step354667 : Forces 13 101 14 [1,5,0,11,13,2,8,12,9,0,3,4] [] Required := by
  refine priced 6 [(1,p 0x32629224418820c2)] ?_
  decide +kernel

theorem step354668 : Forces 13 101 14 [1,5,0,11,0,2,8,12,9,13,3,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step264677 : Forces 13 101 13 [1,5,0,11,0,2,8,12,9,0,3,4] [] Required := by
  refine splitGap ?_ step354665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354666⟩, True.intro⟩, step354667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264678 : Forces 13 101 13 [1,5,0,11,0,2,8,0,9,12,3,4] [] Required := by
  refine priced 10 [(1,p 0x264a0e25061e314824418820c2),(1,p 0x26420e21061e314824318818c2)] ?_
  decide +kernel

theorem step176792 : Forces 13 101 12 [1,5,0,11,0,2,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step264674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264675⟩, True.intro⟩, step264676⟩, True.intro⟩, True.intro⟩, step264677⟩, True.intro⟩, step264678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264679 : Forces 13 101 13 [1,5,0,0,11,2,8,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step406715 : Forces 13 101 15 [1,5,12,0,11,2,8,0,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step433305 : Forces 13 101 16 [1,5,12,14,11,2,8,0,9,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433306 : Forces 13 101 16 [1,5,12,14,11,2,8,15,9,0,3,4] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step433307 : Forces 13 101 16 [1,5,12,14,11,2,8,0,9,15,3,4] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step406716 : Forces 13 101 15 [1,5,12,14,11,2,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step433305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433306⟩, True.intro⟩, step433307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433308 : Forces 13 101 16 [1,5,12,0,11,2,8,14,9,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433309 : Forces 13 101 16 [1,5,12,15,11,2,8,14,9,0,3,4] [] Required := by
  refine collision 0 4 5 9 33 ?_
  decide +kernel

theorem step433310 : Forces 13 101 16 [1,5,12,0,11,2,8,14,9,15,3,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step406717 : Forces 13 101 15 [1,5,12,0,11,2,8,14,9,0,3,4] [] Required := by
  refine splitGap ?_ step433308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406718 : Forces 13 101 15 [1,5,12,0,11,2,8,0,9,14,3,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step354669 : Forces 13 101 14 [1,5,12,0,11,2,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step406715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406717⟩, True.intro⟩, step406718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264680 : Forces 13 101 13 [1,5,12,0,11,2,8,0,9,0,3,4] [] Required := by
  refine advance 4 6 ?_ step354669
  decide +kernel

theorem step406719 : Forces 13 101 15 [1,5,0,12,11,2,8,0,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step433311 : Forces 13 101 16 [1,5,14,12,11,2,8,0,9,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433312 : Forces 13 101 16 [1,5,14,12,11,2,8,15,9,0,3,4] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step433313 : Forces 13 101 16 [1,5,14,12,11,2,8,0,9,15,3,4] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step406720 : Forces 13 101 15 [1,5,14,12,11,2,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step433311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433312⟩, True.intro⟩, step433313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406721 : Forces 13 101 15 [1,5,0,12,11,2,8,14,9,0,3,4] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step406722 : Forces 13 101 15 [1,5,0,12,11,2,8,0,9,14,3,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step354670 : Forces 13 101 14 [1,5,0,12,11,2,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step406719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406721⟩, True.intro⟩, step406722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264681 : Forces 13 101 13 [1,5,0,12,11,2,8,0,9,0,3,4] [] Required := by
  refine advance 4 6 ?_ step354670
  decide +kernel

theorem step264682 : Forces 13 101 13 [1,5,0,0,11,2,8,12,9,0,3,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step264683 : Forces 13 101 13 [1,5,0,0,11,2,8,0,9,12,3,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step176793 : Forces 13 101 12 [1,5,0,0,11,2,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step264679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264680⟩, step264681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264682⟩, True.intro⟩, step264683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264684 : Forces 13 101 13 [1,5,0,0,0,2,8,11,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step354671 : Forces 13 101 14 [1,5,12,0,0,2,8,11,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step354672 : Forces 13 101 14 [1,5,12,13,0,2,8,11,9,0,3,4] [] Required := by
  refine collision 1 4 5 9 30 ?_
  decide +kernel

theorem step406723 : Forces 13 101 15 [1,5,12,0,13,2,8,11,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444935 : Forces 13 101 17 [1,5,12,14,13,2,8,11,9,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step444936 : Forces 13 101 17 [1,5,12,14,13,2,8,11,9,16,3,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step433314 : Forces 13 101 16 [1,5,12,14,13,2,8,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step444935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406724 : Forces 13 101 15 [1,5,12,14,13,2,8,11,9,0,3,4] [] Required := by
  refine advance 4 6 ?_ step433314
  decide +kernel

theorem step406725 : Forces 13 101 15 [1,5,12,0,13,2,8,11,9,14,3,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step354673 : Forces 13 101 14 [1,5,12,0,13,2,8,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step406723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354674 : Forces 13 101 14 [1,5,12,0,0,2,8,11,9,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264685 : Forces 13 101 13 [1,5,12,0,0,2,8,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step354671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354672⟩, step354673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354675 : Forces 13 101 14 [1,5,0,12,0,2,8,11,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step354676 : Forces 13 101 14 [1,5,13,12,0,2,8,11,9,0,3,4] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step354677 : Forces 13 101 14 [1,5,0,12,13,2,8,11,9,0,3,4] [] Required := by
  refine priced 6 [(1,p 0x32629224418820c2)] ?_
  decide +kernel

theorem step354678 : Forces 13 101 14 [1,5,0,12,0,2,8,11,9,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264686 : Forces 13 101 13 [1,5,0,12,0,2,8,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step354675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354676⟩, True.intro⟩, step354677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354679 : Forces 13 101 14 [1,5,0,0,12,2,8,11,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step354680 : Forces 13 101 14 [1,5,13,0,12,2,8,11,9,0,3,4] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step354681 : Forces 13 101 14 [1,5,0,13,12,2,8,11,9,0,3,4] [] Required := by
  refine priced 6 [(1,p 0x32629224418820c2)] ?_
  decide +kernel

theorem step354682 : Forces 13 101 14 [1,5,0,0,12,2,8,11,9,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264687 : Forces 13 101 13 [1,5,0,0,12,2,8,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step354679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354680⟩, step354681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264688 : Forces 13 101 13 [1,5,0,0,0,2,8,11,9,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176794 : Forces 13 101 12 [1,5,0,0,0,2,8,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step264684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264685⟩, step264686⟩, step264687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176795 : Forces 13 101 12 [1,5,0,0,0,2,8,0,9,11,3,4] [] Required := by
  refine priced 4 [(1,p 0x4c841c420c3cb24318818c2)] ?_
  decide +kernel

theorem step109946 : Forces 13 101 11 [1,5,0,0,0,2,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step176790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176791⟩, step176792⟩, step176793⟩, True.intro⟩, True.intro⟩, step176794⟩, True.intro⟩, step176795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57702 : Forces 13 101 10 [1,5,0,0,0,2,8,0,9,0,3,4] [] Required := by
  refine advance 5 7 ?_ step109946
  decide +kernel

theorem step57703 : Forces 13 101 10 [1,5,0,0,0,2,8,0,0,9,3,4] [] Required := by
  refine priced 1 [(1,p 0x4c842059218c6)] ?_
  decide +kernel

theorem step26370 : Forces 13 101 9 [1,5,0,0,0,2,8,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step57697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57698⟩, step57699⟩, step57700⟩, True.intro⟩, True.intro⟩, step57701⟩, step57702⟩, step57703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57704 : Forces 13 101 10 [1,5,0,0,0,2,0,8,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step109947 : Forces 13 101 11 [1,5,9,0,0,2,0,8,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step176796 : Forces 13 101 12 [1,5,9,10,0,2,0,8,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step176797 : Forces 13 101 12 [1,5,9,10,11,2,0,8,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step176798 : Forces 13 101 12 [1,5,9,10,0,2,11,8,0,0,3,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step176799 : Forces 13 101 12 [1,5,9,10,0,2,0,8,11,0,3,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step176800 : Forces 13 101 12 [1,5,9,10,0,2,0,8,0,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step109948 : Forces 13 101 11 [1,5,9,10,0,2,0,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step176796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176797⟩, True.intro⟩, step176798⟩, True.intro⟩, step176799⟩, step176800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176801 : Forces 13 101 12 [1,5,9,0,10,2,0,8,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step176802 : Forces 13 101 12 [1,5,9,11,10,2,0,8,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step176803 : Forces 13 101 12 [1,5,9,0,10,2,11,8,0,0,3,4] [] Required := by
  refine priced 2 [(1,p 0x174c94a02908)] ?_
  decide +kernel

theorem step354683 : Forces 13 101 14 [1,5,9,0,10,2,0,8,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354684 : Forces 13 101 14 [1,5,9,13,10,2,0,8,11,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x64c52462904c939841ca),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step354685 : Forces 13 101 14 [1,5,9,0,10,2,13,8,11,0,3,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step354686 : Forces 13 101 14 [1,5,9,0,10,2,0,8,11,13,3,4] [] Required := by
  refine priced 9998 [(714,p 0x992730839468c41862082902),(2143,p 0x3c73982108)] ?_
  decide +kernel

theorem step264689 : Forces 13 101 13 [1,5,9,0,10,2,0,8,11,0,3,4] [] Required := by
  refine splitGap ?_ step354683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354684⟩, True.intro⟩, True.intro⟩, step354685⟩, True.intro⟩, True.intro⟩, step354686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176804 : Forces 13 101 12 [1,5,9,0,10,2,0,8,11,0,3,4] [] Required := by
  refine advance 4 6 ?_ step264689
  decide +kernel

theorem step176805 : Forces 13 101 12 [1,5,9,0,10,2,0,8,0,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step109949 : Forces 13 101 11 [1,5,9,0,10,2,0,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step176801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176802⟩, True.intro⟩, True.intro⟩, step176803⟩, True.intro⟩, step176804⟩, step176805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109950 : Forces 13 101 11 [1,5,9,0,0,2,10,8,0,0,3,4] [] Required := by
  refine priced 4 [(1,p 0x194c94a06922106),(1,p 0x154c94a06922106)] ?_
  decide +kernel

theorem step176806 : Forces 13 101 12 [1,5,9,0,0,2,0,8,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step264690 : Forces 13 101 13 [1,5,9,11,0,2,0,8,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step264691 : Forces 13 101 13 [1,5,9,11,12,2,0,8,10,0,3,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step264692 : Forces 13 101 13 [1,5,9,11,0,2,12,8,10,0,3,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step264693 : Forces 13 101 13 [1,5,9,11,0,2,0,8,10,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step176807 : Forces 13 101 12 [1,5,9,11,0,2,0,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step264690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264691⟩, True.intro⟩, step264692⟩, True.intro⟩, True.intro⟩, step264693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264694 : Forces 13 101 13 [1,5,9,0,11,2,0,8,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step264695 : Forces 13 101 13 [1,5,9,12,11,2,0,8,10,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939439c8)] ?_
  decide +kernel

theorem step264696 : Forces 13 101 13 [1,5,9,0,11,2,12,8,10,0,3,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step264697 : Forces 13 101 13 [1,5,9,0,11,2,0,8,10,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step176808 : Forces 13 101 12 [1,5,9,0,11,2,0,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step264694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264695⟩, True.intro⟩, True.intro⟩, step264696⟩, True.intro⟩, True.intro⟩, step264697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176809 : Forces 13 101 12 [1,5,9,0,0,2,11,8,10,0,3,4] [] Required := by
  refine priced 2 [(1,p 0xb5286922106)] ?_
  decide +kernel

theorem step176810 : Forces 13 101 12 [1,5,9,0,0,2,0,8,10,11,3,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step109951 : Forces 13 101 11 [1,5,9,0,0,2,0,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step176806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176807⟩, step176808⟩, True.intro⟩, step176809⟩, True.intro⟩, True.intro⟩, step176810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109952 : Forces 13 101 11 [1,5,9,0,0,2,0,8,0,10,3,4] [] Required := by
  refine priced 9999 [(769,p 0xc96941120e61e68841842082102),(769,p 0x2a4a503c73986922106),(1539,p 0x4a523c73986922106),(769,p 0x12948f1ce61a2108)] ?_
  decide +kernel

theorem step57705 : Forces 13 101 10 [1,5,9,0,0,2,0,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step109947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109948⟩, step109949⟩, True.intro⟩, step109950⟩, True.intro⟩, step109951⟩, step109952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109953 : Forces 13 101 11 [1,5,0,9,0,2,0,8,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176811 : Forces 13 101 12 [1,5,10,9,0,2,0,8,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step176812 : Forces 13 101 12 [1,5,10,9,11,2,0,8,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step176813 : Forces 13 101 12 [1,5,10,9,0,2,11,8,0,0,3,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step176814 : Forces 13 101 12 [1,5,10,9,0,2,0,8,11,0,3,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step176815 : Forces 13 101 12 [1,5,10,9,0,2,0,8,0,11,3,4] [] Required := by
  refine priced 16 [(1,p 0xc96941120e61a3148),(3,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step109954 : Forces 13 101 11 [1,5,10,9,0,2,0,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step176811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176812⟩, True.intro⟩, step176813⟩, True.intro⟩, step176814⟩, step176815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176816 : Forces 13 101 12 [1,5,0,9,10,2,0,8,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step176817 : Forces 13 101 12 [1,5,11,9,10,2,0,8,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step176818 : Forces 13 101 12 [1,5,0,9,10,2,11,8,0,0,3,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step176819 : Forces 13 101 12 [1,5,0,9,10,2,0,8,11,0,3,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step354687 : Forces 13 101 14 [1,5,0,9,10,2,0,8,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step354688 : Forces 13 101 14 [1,5,13,9,10,2,0,8,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step354689 : Forces 13 101 14 [1,5,0,9,10,2,13,8,0,11,3,4] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step354690 : Forces 13 101 14 [1,5,0,9,10,2,0,8,13,11,3,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step264698 : Forces 13 101 13 [1,5,0,9,10,2,0,8,0,11,3,4] [] Required := by
  refine splitGap ?_ step354687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354689⟩, True.intro⟩, step354690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176820 : Forces 13 101 12 [1,5,0,9,10,2,0,8,0,11,3,4] [] Required := by
  refine advance 4 6 ?_ step264698
  decide +kernel

theorem step109955 : Forces 13 101 11 [1,5,0,9,10,2,0,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step176816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176818⟩, True.intro⟩, step176819⟩, step176820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176821 : Forces 13 101 12 [1,5,0,9,0,2,10,8,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step176822 : Forces 13 101 12 [1,5,11,9,0,2,10,8,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step176823 : Forces 13 101 12 [1,5,0,9,11,2,10,8,0,0,3,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step354691 : Forces 13 101 14 [1,5,0,9,0,2,10,8,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step354692 : Forces 13 101 14 [1,5,13,9,0,2,10,8,11,0,3,4] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step354693 : Forces 13 101 14 [1,5,0,9,13,2,10,8,11,0,3,4] [] Required := by
  refine priced 10005 [(444,p 0x19314918a40c51c628c44718838c2),(223,p 0x19314918a40c51c628c3c618830c2)] ?_
  decide +kernel

theorem step354694 : Forces 13 101 14 [1,5,0,9,0,2,10,8,11,13,3,4] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step264699 : Forces 13 101 13 [1,5,0,9,0,2,10,8,11,0,3,4] [] Required := by
  refine splitGap ?_ step354691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354692⟩, True.intro⟩, step354693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176824 : Forces 13 101 12 [1,5,0,9,0,2,10,8,11,0,3,4] [] Required := by
  refine advance 5 7 ?_ step264699
  decide +kernel

theorem step176825 : Forces 13 101 12 [1,5,0,9,0,2,10,8,0,11,3,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step109956 : Forces 13 101 11 [1,5,0,9,0,2,10,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step176821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176822⟩, True.intro⟩, step176823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176824⟩, step176825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176826 : Forces 13 101 12 [1,5,0,9,0,2,0,8,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step264700 : Forces 13 101 13 [1,5,11,9,0,2,0,8,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step264701 : Forces 13 101 13 [1,5,11,9,12,2,0,8,10,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939439c8)] ?_
  decide +kernel

theorem step264702 : Forces 13 101 13 [1,5,11,9,0,2,12,8,10,0,3,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step264703 : Forces 13 101 13 [1,5,11,9,0,2,0,8,10,12,3,4] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step176827 : Forces 13 101 12 [1,5,11,9,0,2,0,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step264700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264701⟩, True.intro⟩, step264702⟩, True.intro⟩, True.intro⟩, step264703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264704 : Forces 13 101 13 [1,5,0,9,11,2,0,8,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step264705 : Forces 13 101 13 [1,5,12,9,11,2,0,8,10,0,3,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step264706 : Forces 13 101 13 [1,5,0,9,11,2,12,8,10,0,3,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step264707 : Forces 13 101 13 [1,5,0,9,11,2,0,8,10,12,3,4] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step176828 : Forces 13 101 12 [1,5,0,9,11,2,0,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step264704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264706⟩, True.intro⟩, True.intro⟩, step264707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264708 : Forces 13 101 13 [1,5,0,9,0,2,11,8,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step264709 : Forces 13 101 13 [1,5,12,9,0,2,11,8,10,0,3,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step264710 : Forces 13 101 13 [1,5,0,9,12,2,11,8,10,0,3,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step264711 : Forces 13 101 13 [1,5,0,9,0,2,11,8,10,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176829 : Forces 13 101 12 [1,5,0,9,0,2,11,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step264708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264709⟩, True.intro⟩, step264710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176830 : Forces 13 101 12 [1,5,0,9,0,2,0,8,10,11,3,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step109957 : Forces 13 101 11 [1,5,0,9,0,2,0,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step176826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176827⟩, True.intro⟩, step176828⟩, True.intro⟩, step176829⟩, True.intro⟩, True.intro⟩, step176830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176831 : Forces 13 101 12 [1,5,0,9,0,2,0,8,0,10,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176832 : Forces 13 101 12 [1,5,11,9,0,2,0,8,0,10,3,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step176833 : Forces 13 101 12 [1,5,0,9,11,2,0,8,0,10,3,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step176834 : Forces 13 101 12 [1,5,0,9,0,2,11,8,0,10,3,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step264712 : Forces 13 101 13 [1,5,0,9,0,2,0,8,11,10,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step264713 : Forces 13 101 13 [1,5,12,9,0,2,0,8,11,10,3,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step264714 : Forces 13 101 13 [1,5,0,9,12,2,0,8,11,10,3,4] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step264715 : Forces 13 101 13 [1,5,0,9,0,2,12,8,11,10,3,4] [] Required := by
  refine priced 10 [(1,p 0x1e314824418820c2),(1,p 0x1e314824318818c2)] ?_
  decide +kernel

theorem step176835 : Forces 13 101 12 [1,5,0,9,0,2,0,8,11,10,3,4] [] Required := by
  refine splitGap ?_ step264712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264713⟩, True.intro⟩, step264714⟩, True.intro⟩, step264715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109958 : Forces 13 101 11 [1,5,0,9,0,2,0,8,0,10,3,4] [] Required := by
  refine splitGap ?_ step176831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176832⟩, True.intro⟩, step176833⟩, True.intro⟩, step176834⟩, True.intro⟩, step176835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57706 : Forces 13 101 10 [1,5,0,9,0,2,0,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step109953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109954⟩, True.intro⟩, step109955⟩, True.intro⟩, step109956⟩, True.intro⟩, step109957⟩, step109958⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
