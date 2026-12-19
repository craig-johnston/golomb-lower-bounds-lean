import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24727 : Forces 13 101 9 [1,2,0,0,0,0,7,0,0,6,5,4] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step24728 : Forces 13 101 9 [1,2,8,0,0,0,7,0,0,6,5,4] [] Required := by
  refine collision 0 3 9 11 11 ?_
  decide +kernel

theorem step107031 : Forces 13 101 11 [1,2,0,8,0,0,7,0,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step107032 : Forces 13 101 11 [1,2,10,8,0,0,7,0,0,6,5,4] [] Required := by
  refine priced 5 [(1,p 0x5a924c841c79a2948),(2,p 0x21081a294a)] ?_
  decide +kernel

theorem step261846 : Forces 13 101 13 [1,2,0,8,10,0,7,0,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step261847 : Forces 13 101 13 [1,2,12,8,10,0,7,0,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352789 : Forces 13 101 14 [1,2,0,8,10,12,7,0,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step352790 : Forces 13 101 14 [1,2,13,8,10,12,7,0,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405712 : Forces 13 101 15 [1,2,0,8,10,12,7,13,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405713 : Forces 13 101 15 [1,2,14,8,10,12,7,13,0,6,5,4] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step405714 : Forces 13 101 15 [1,2,0,8,10,12,7,13,14,6,5,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step352791 : Forces 13 101 14 [1,2,0,8,10,12,7,13,0,6,5,4] [] Required := by
  refine splitGap ?_ step405712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352792 : Forces 13 101 14 [1,2,0,8,10,12,7,0,13,6,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step261848 : Forces 13 101 13 [1,2,0,8,10,12,7,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step352789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352791⟩, step352792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352793 : Forces 13 101 14 [1,2,0,8,10,0,7,12,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352794 : Forces 13 101 14 [1,2,13,8,10,0,7,12,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405715 : Forces 13 101 15 [1,2,0,8,10,13,7,12,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405716 : Forces 13 101 15 [1,2,14,8,10,13,7,12,0,6,5,4] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step405717 : Forces 13 101 15 [1,2,0,8,10,13,7,12,14,6,5,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step352795 : Forces 13 101 14 [1,2,0,8,10,13,7,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step405715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352796 : Forces 13 101 14 [1,2,0,8,10,0,7,12,13,6,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step261849 : Forces 13 101 13 [1,2,0,8,10,0,7,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step352793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352794⟩, True.intro⟩, True.intro⟩, step352795⟩, True.intro⟩, True.intro⟩, step352796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261850 : Forces 13 101 13 [1,2,0,8,10,0,7,0,12,6,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step173634 : Forces 13 101 12 [1,2,0,8,10,0,7,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step261846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261847⟩, True.intro⟩, True.intro⟩, step261848⟩, True.intro⟩, step261849⟩, step261850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107033 : Forces 13 101 11 [1,2,0,8,10,0,7,0,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173634
  decide +kernel

theorem step261851 : Forces 13 101 13 [1,2,0,8,0,10,7,0,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step261852 : Forces 13 101 13 [1,2,12,8,0,10,7,0,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352797 : Forces 13 101 14 [1,2,0,8,12,10,7,0,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step352798 : Forces 13 101 14 [1,2,13,8,12,10,7,0,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352799 : Forces 13 101 14 [1,2,0,8,12,10,7,13,0,6,5,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step405718 : Forces 13 101 15 [1,2,0,8,12,10,7,0,13,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step405719 : Forces 13 101 15 [1,2,14,8,12,10,7,0,13,6,5,4] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step444673 : Forces 13 101 17 [1,2,0,8,12,10,7,14,13,6,5,4] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step444674 : Forces 13 101 17 [1,2,16,8,12,10,7,14,13,6,5,4] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step432843 : Forces 13 101 16 [1,2,0,8,12,10,7,14,13,6,5,4] [] Required := by
  refine splitGap ?_ step444673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405720 : Forces 13 101 15 [1,2,0,8,12,10,7,14,13,6,5,4] [] Required := by
  refine advance 9 12 ?_ step432843
  decide +kernel

theorem step352800 : Forces 13 101 14 [1,2,0,8,12,10,7,0,13,6,5,4] [] Required := by
  refine splitGap ?_ step405718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261853 : Forces 13 101 13 [1,2,0,8,12,10,7,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step352797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352799⟩, step352800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352801 : Forces 13 101 14 [1,2,0,8,0,10,7,12,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352802 : Forces 13 101 14 [1,2,13,8,0,10,7,12,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405721 : Forces 13 101 15 [1,2,0,8,13,10,7,12,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405722 : Forces 13 101 15 [1,2,14,8,13,10,7,12,0,6,5,4] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step405723 : Forces 13 101 15 [1,2,0,8,13,10,7,12,14,6,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step352803 : Forces 13 101 14 [1,2,0,8,13,10,7,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step405721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352804 : Forces 13 101 14 [1,2,0,8,0,10,7,12,13,6,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step261854 : Forces 13 101 13 [1,2,0,8,0,10,7,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step352801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352802⟩, True.intro⟩, step352803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352805 : Forces 13 101 14 [1,2,0,8,0,10,7,0,12,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step352806 : Forces 13 101 14 [1,2,13,8,0,10,7,0,12,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352807 : Forces 13 101 14 [1,2,0,8,13,10,7,0,12,6,5,4] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step352808 : Forces 13 101 14 [1,2,0,8,0,10,7,13,12,6,5,4] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step261855 : Forces 13 101 13 [1,2,0,8,0,10,7,0,12,6,5,4] [] Required := by
  refine splitGap ?_ step352805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352806⟩, True.intro⟩, step352807⟩, True.intro⟩, True.intro⟩, step352808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173635 : Forces 13 101 12 [1,2,0,8,0,10,7,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step261851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261852⟩, True.intro⟩, step261853⟩, True.intro⟩, True.intro⟩, step261854⟩, step261855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107034 : Forces 13 101 11 [1,2,0,8,0,10,7,0,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173635
  decide +kernel

theorem step261856 : Forces 13 101 13 [1,2,0,8,0,0,7,10,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step261857 : Forces 13 101 13 [1,2,12,8,0,0,7,10,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352809 : Forces 13 101 14 [1,2,0,8,12,0,7,10,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352810 : Forces 13 101 14 [1,2,13,8,12,0,7,10,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352811 : Forces 13 101 14 [1,2,0,8,12,13,7,10,0,6,5,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step405724 : Forces 13 101 15 [1,2,0,8,12,0,7,10,13,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405725 : Forces 13 101 15 [1,2,14,8,12,0,7,10,13,6,5,4] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step405726 : Forces 13 101 15 [1,2,0,8,12,14,7,10,13,6,5,4] [] Required := by
  refine collision 3 6 7 11 34 ?_
  decide +kernel

theorem step352812 : Forces 13 101 14 [1,2,0,8,12,0,7,10,13,6,5,4] [] Required := by
  refine splitGap ?_ step405724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405725⟩, True.intro⟩, True.intro⟩, step405726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261858 : Forces 13 101 13 [1,2,0,8,12,0,7,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step352809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352810⟩, True.intro⟩, True.intro⟩, step352811⟩, True.intro⟩, True.intro⟩, step352812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352813 : Forces 13 101 14 [1,2,0,8,0,12,7,10,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352814 : Forces 13 101 14 [1,2,13,8,0,12,7,10,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405727 : Forces 13 101 15 [1,2,0,8,13,12,7,10,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405728 : Forces 13 101 15 [1,2,14,8,13,12,7,10,0,6,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step405729 : Forces 13 101 15 [1,2,0,8,13,12,7,10,14,6,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step352815 : Forces 13 101 14 [1,2,0,8,13,12,7,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step405727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352816 : Forces 13 101 14 [1,2,0,8,0,12,7,10,13,6,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step261859 : Forces 13 101 13 [1,2,0,8,0,12,7,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step352813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352814⟩, True.intro⟩, step352815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261860 : Forces 13 101 13 [1,2,0,8,0,0,7,10,12,6,5,4] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step173636 : Forces 13 101 12 [1,2,0,8,0,0,7,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step261856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261857⟩, True.intro⟩, step261858⟩, step261859⟩, True.intro⟩, True.intro⟩, step261860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107035 : Forces 13 101 11 [1,2,0,8,0,0,7,10,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173636
  decide +kernel

theorem step107036 : Forces 13 101 11 [1,2,0,8,0,0,7,0,10,6,5,4] [] Required := by
  refine priced 10002 [(833,p 0x5c941c89e314824418820c2),(834,p 0x54941c79e314824418820c2),(833,p 0x1a294a)] ?_
  decide +kernel

theorem step55089 : Forces 13 101 10 [1,2,0,8,0,0,7,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step107031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107032⟩, True.intro⟩, step107033⟩, step107034⟩, True.intro⟩, step107035⟩, step107036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24729 : Forces 13 101 9 [1,2,0,8,0,0,7,0,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step55089
  decide +kernel

theorem step107037 : Forces 13 101 11 [1,2,0,0,8,0,7,0,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step107038 : Forces 13 101 11 [1,2,10,0,8,0,7,0,0,6,5,4] [] Required := by
  refine priced 2 [(2,p 0x4c84202108)] ?_
  decide +kernel

theorem step261861 : Forces 13 101 13 [1,2,0,10,8,0,7,0,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step261862 : Forces 13 101 13 [1,2,12,10,8,0,7,0,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352817 : Forces 13 101 14 [1,2,0,10,8,12,7,0,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step352818 : Forces 13 101 14 [1,2,13,10,8,12,7,0,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352819 : Forces 13 101 14 [1,2,0,10,8,12,7,13,0,6,5,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step352820 : Forces 13 101 14 [1,2,0,10,8,12,7,0,13,6,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step261863 : Forces 13 101 13 [1,2,0,10,8,12,7,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step352817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352819⟩, step352820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352821 : Forces 13 101 14 [1,2,0,10,8,0,7,12,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352822 : Forces 13 101 14 [1,2,13,10,8,0,7,12,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405730 : Forces 13 101 15 [1,2,0,10,8,13,7,12,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405731 : Forces 13 101 15 [1,2,14,10,8,13,7,12,0,6,5,4] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step405732 : Forces 13 101 15 [1,2,0,10,8,13,7,12,14,6,5,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step352823 : Forces 13 101 14 [1,2,0,10,8,13,7,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step405730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352824 : Forces 13 101 14 [1,2,0,10,8,0,7,12,13,6,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step261864 : Forces 13 101 13 [1,2,0,10,8,0,7,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step352821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352822⟩, True.intro⟩, True.intro⟩, step352823⟩, True.intro⟩, True.intro⟩, step352824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261865 : Forces 13 101 13 [1,2,0,10,8,0,7,0,12,6,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step173637 : Forces 13 101 12 [1,2,0,10,8,0,7,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step261861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261862⟩, True.intro⟩, True.intro⟩, step261863⟩, True.intro⟩, step261864⟩, step261865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107039 : Forces 13 101 11 [1,2,0,10,8,0,7,0,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173637
  decide +kernel

theorem step107040 : Forces 13 101 11 [1,2,0,0,8,10,7,0,0,6,5,4] [] Required := by
  refine priced 10000 [(1111,p 0x32990838b1c318818c2),(2222,p 0x2a890838b1c318818c2),(2223,p 0x84202108)] ?_
  decide +kernel

theorem step261866 : Forces 13 101 13 [1,2,0,0,8,0,7,10,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step261867 : Forces 13 101 13 [1,2,12,0,8,0,7,10,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352825 : Forces 13 101 14 [1,2,0,12,8,0,7,10,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352826 : Forces 13 101 14 [1,2,13,12,8,0,7,10,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352827 : Forces 13 101 14 [1,2,0,12,8,13,7,10,0,6,5,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step405733 : Forces 13 101 15 [1,2,0,12,8,0,7,10,13,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405734 : Forces 13 101 15 [1,2,14,12,8,0,7,10,13,6,5,4] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step405735 : Forces 13 101 15 [1,2,0,12,8,14,7,10,13,6,5,4] [] Required := by
  refine collision 3 6 7 11 34 ?_
  decide +kernel

theorem step352828 : Forces 13 101 14 [1,2,0,12,8,0,7,10,13,6,5,4] [] Required := by
  refine splitGap ?_ step405733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405734⟩, True.intro⟩, True.intro⟩, step405735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261868 : Forces 13 101 13 [1,2,0,12,8,0,7,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step352825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352826⟩, True.intro⟩, True.intro⟩, step352827⟩, True.intro⟩, True.intro⟩, step352828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352829 : Forces 13 101 14 [1,2,0,0,8,12,7,10,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step352830 : Forces 13 101 14 [1,2,13,0,8,12,7,10,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405736 : Forces 13 101 15 [1,2,0,13,8,12,7,10,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405737 : Forces 13 101 15 [1,2,14,13,8,12,7,10,0,6,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step405738 : Forces 13 101 15 [1,2,0,13,8,12,7,10,14,6,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step352831 : Forces 13 101 14 [1,2,0,13,8,12,7,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step405736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352832 : Forces 13 101 14 [1,2,0,0,8,12,7,10,13,6,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step261869 : Forces 13 101 13 [1,2,0,0,8,12,7,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step352829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352830⟩, step352831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261870 : Forces 13 101 13 [1,2,0,0,8,0,7,10,12,6,5,4] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step173638 : Forces 13 101 12 [1,2,0,0,8,0,7,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step261866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261867⟩, step261868⟩, True.intro⟩, step261869⟩, True.intro⟩, True.intro⟩, step261870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107041 : Forces 13 101 11 [1,2,0,0,8,0,7,10,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173638
  decide +kernel

theorem step107042 : Forces 13 101 11 [1,2,0,0,8,0,7,0,10,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step55090 : Forces 13 101 10 [1,2,0,0,8,0,7,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step107037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107038⟩, step107039⟩, True.intro⟩, step107040⟩, True.intro⟩, step107041⟩, step107042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24730 : Forces 13 101 9 [1,2,0,0,8,0,7,0,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step55090
  decide +kernel

theorem step24731 : Forces 13 101 9 [1,2,0,0,0,8,7,0,0,6,5,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step24732 : Forces 13 101 9 [1,2,0,0,0,0,7,8,0,6,5,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step24733 : Forces 13 101 9 [1,2,0,0,0,0,7,0,8,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step11090 : Forces 13 101 8 [1,2,0,0,0,0,7,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step24727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24728⟩, step24729⟩, step24730⟩, step24731⟩, True.intro⟩, step24732⟩, step24733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24734 : Forces 13 101 9 [1,2,0,0,0,0,0,7,0,6,5,4] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step24735 : Forces 13 101 9 [1,2,8,0,0,0,0,7,0,6,5,4] [] Required := by
  refine collision 0 3 9 11 11 ?_
  decide +kernel

theorem step107043 : Forces 13 101 11 [1,2,0,8,0,0,0,7,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step107044 : Forces 13 101 11 [1,2,10,8,0,0,0,7,0,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x1325282279a2948)] ?_
  decide +kernel

theorem step261871 : Forces 13 101 13 [1,2,0,8,10,0,0,7,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step261872 : Forces 13 101 13 [1,2,12,8,10,0,0,7,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352833 : Forces 13 101 14 [1,2,0,8,10,12,0,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352834 : Forces 13 101 14 [1,2,13,8,10,12,0,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405739 : Forces 13 101 15 [1,2,0,8,10,12,13,7,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405740 : Forces 13 101 15 [1,2,14,8,10,12,13,7,0,6,5,4] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step405741 : Forces 13 101 15 [1,2,0,8,10,12,13,7,14,6,5,4] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step352835 : Forces 13 101 14 [1,2,0,8,10,12,13,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step405739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352836 : Forces 13 101 14 [1,2,0,8,10,12,0,7,13,6,5,4] [] Required := by
  refine priced 6 [(1,p 0x2239cc24418820c2)] ?_
  decide +kernel

theorem step261873 : Forces 13 101 13 [1,2,0,8,10,12,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step352833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352835⟩, True.intro⟩, step352836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352837 : Forces 13 101 14 [1,2,0,8,10,0,12,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352838 : Forces 13 101 14 [1,2,13,8,10,0,12,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405742 : Forces 13 101 15 [1,2,0,8,10,13,12,7,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405743 : Forces 13 101 15 [1,2,14,8,10,13,12,7,0,6,5,4] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step405744 : Forces 13 101 15 [1,2,0,8,10,13,12,7,14,6,5,4] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step352839 : Forces 13 101 14 [1,2,0,8,10,13,12,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step405742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352840 : Forces 13 101 14 [1,2,0,8,10,0,12,7,13,6,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step261874 : Forces 13 101 13 [1,2,0,8,10,0,12,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step352837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352838⟩, True.intro⟩, True.intro⟩, step352839⟩, True.intro⟩, True.intro⟩, step352840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261875 : Forces 13 101 13 [1,2,0,8,10,0,0,7,12,6,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step173639 : Forces 13 101 12 [1,2,0,8,10,0,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step261871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261872⟩, True.intro⟩, True.intro⟩, step261873⟩, step261874⟩, True.intro⟩, step261875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107045 : Forces 13 101 11 [1,2,0,8,10,0,0,7,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173639
  decide +kernel

theorem step261876 : Forces 13 101 13 [1,2,0,8,0,10,0,7,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step261877 : Forces 13 101 13 [1,2,12,8,0,10,0,7,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352841 : Forces 13 101 14 [1,2,0,8,12,10,0,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352842 : Forces 13 101 14 [1,2,13,8,12,10,0,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352843 : Forces 13 101 14 [1,2,0,8,12,10,13,7,0,6,5,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step352844 : Forces 13 101 14 [1,2,0,8,12,10,0,7,13,6,5,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step261878 : Forces 13 101 13 [1,2,0,8,12,10,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step352841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352843⟩, True.intro⟩, step352844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352845 : Forces 13 101 14 [1,2,0,8,0,10,12,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352846 : Forces 13 101 14 [1,2,13,8,0,10,12,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405745 : Forces 13 101 15 [1,2,0,8,13,10,12,7,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405746 : Forces 13 101 15 [1,2,14,8,13,10,12,7,0,6,5,4] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step405747 : Forces 13 101 15 [1,2,0,8,13,10,12,7,14,6,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step352847 : Forces 13 101 14 [1,2,0,8,13,10,12,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step405745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352848 : Forces 13 101 14 [1,2,0,8,0,10,12,7,13,6,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step261879 : Forces 13 101 13 [1,2,0,8,0,10,12,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step352845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352846⟩, True.intro⟩, step352847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261880 : Forces 13 101 13 [1,2,0,8,0,10,0,7,12,6,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step173640 : Forces 13 101 12 [1,2,0,8,0,10,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step261876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261877⟩, True.intro⟩, step261878⟩, True.intro⟩, step261879⟩, True.intro⟩, step261880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107046 : Forces 13 101 11 [1,2,0,8,0,10,0,7,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173640
  decide +kernel

theorem step261881 : Forces 13 101 13 [1,2,0,8,0,0,10,7,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step261882 : Forces 13 101 13 [1,2,12,8,0,0,10,7,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352849 : Forces 13 101 14 [1,2,0,8,12,0,10,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352850 : Forces 13 101 14 [1,2,13,8,12,0,10,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405748 : Forces 13 101 15 [1,2,0,8,12,13,10,7,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405749 : Forces 13 101 15 [1,2,14,8,12,13,10,7,0,6,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step405750 : Forces 13 101 15 [1,2,0,8,12,13,10,7,14,6,5,4] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step352851 : Forces 13 101 14 [1,2,0,8,12,13,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step405748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352852 : Forces 13 101 14 [1,2,0,8,12,0,10,7,13,6,5,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step261883 : Forces 13 101 13 [1,2,0,8,12,0,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step352849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352850⟩, True.intro⟩, True.intro⟩, step352851⟩, True.intro⟩, True.intro⟩, step352852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352853 : Forces 13 101 14 [1,2,0,8,0,12,10,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352854 : Forces 13 101 14 [1,2,13,8,0,12,10,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405751 : Forces 13 101 15 [1,2,0,8,13,12,10,7,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405752 : Forces 13 101 15 [1,2,14,8,13,12,10,7,0,6,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step405753 : Forces 13 101 15 [1,2,0,8,13,12,10,7,14,6,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step352855 : Forces 13 101 14 [1,2,0,8,13,12,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step405751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352856 : Forces 13 101 14 [1,2,0,8,0,12,10,7,13,6,5,4] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step261884 : Forces 13 101 13 [1,2,0,8,0,12,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step352853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352854⟩, True.intro⟩, step352855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261885 : Forces 13 101 13 [1,2,0,8,0,0,10,7,12,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step173641 : Forces 13 101 12 [1,2,0,8,0,0,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step261881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261882⟩, True.intro⟩, step261883⟩, step261884⟩, True.intro⟩, True.intro⟩, step261885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107047 : Forces 13 101 11 [1,2,0,8,0,0,10,7,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173641
  decide +kernel

theorem step107048 : Forces 13 101 11 [1,2,0,8,0,0,0,7,10,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step55091 : Forces 13 101 10 [1,2,0,8,0,0,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step107043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107044⟩, True.intro⟩, step107045⟩, step107046⟩, step107047⟩, True.intro⟩, step107048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24736 : Forces 13 101 9 [1,2,0,8,0,0,0,7,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step55091
  decide +kernel

theorem step107049 : Forces 13 101 11 [1,2,0,0,8,0,0,7,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step107050 : Forces 13 101 11 [1,2,10,0,8,0,0,7,0,6,5,4] [] Required := by
  refine priced 1 [(1,p 0x3c63182108)] ?_
  decide +kernel

theorem step261886 : Forces 13 101 13 [1,2,0,10,8,0,0,7,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step261887 : Forces 13 101 13 [1,2,12,10,8,0,0,7,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352857 : Forces 13 101 14 [1,2,0,10,8,12,0,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352858 : Forces 13 101 14 [1,2,13,10,8,12,0,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352859 : Forces 13 101 14 [1,2,0,10,8,12,13,7,0,6,5,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step352860 : Forces 13 101 14 [1,2,0,10,8,12,0,7,13,6,5,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step261888 : Forces 13 101 13 [1,2,0,10,8,12,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step352857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352859⟩, True.intro⟩, step352860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352861 : Forces 13 101 14 [1,2,0,10,8,0,12,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352862 : Forces 13 101 14 [1,2,13,10,8,0,12,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405754 : Forces 13 101 15 [1,2,0,10,8,13,12,7,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405755 : Forces 13 101 15 [1,2,14,10,8,13,12,7,0,6,5,4] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step405756 : Forces 13 101 15 [1,2,0,10,8,13,12,7,14,6,5,4] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step352863 : Forces 13 101 14 [1,2,0,10,8,13,12,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step405754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352864 : Forces 13 101 14 [1,2,0,10,8,0,12,7,13,6,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step261889 : Forces 13 101 13 [1,2,0,10,8,0,12,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step352861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352862⟩, True.intro⟩, True.intro⟩, step352863⟩, True.intro⟩, True.intro⟩, step352864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261890 : Forces 13 101 13 [1,2,0,10,8,0,0,7,12,6,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step173642 : Forces 13 101 12 [1,2,0,10,8,0,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step261886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261887⟩, True.intro⟩, True.intro⟩, step261888⟩, step261889⟩, True.intro⟩, step261890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107051 : Forces 13 101 11 [1,2,0,10,8,0,0,7,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173642
  decide +kernel

theorem step261891 : Forces 13 101 13 [1,2,0,0,8,10,0,7,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step261892 : Forces 13 101 13 [1,2,12,0,8,10,0,7,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352865 : Forces 13 101 14 [1,2,0,12,8,10,0,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352866 : Forces 13 101 14 [1,2,13,12,8,10,0,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352867 : Forces 13 101 14 [1,2,0,12,8,10,13,7,0,6,5,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step352868 : Forces 13 101 14 [1,2,0,12,8,10,0,7,13,6,5,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step261893 : Forces 13 101 13 [1,2,0,12,8,10,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step352865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352867⟩, True.intro⟩, step352868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352869 : Forces 13 101 14 [1,2,0,0,8,10,12,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step352870 : Forces 13 101 14 [1,2,13,0,8,10,12,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405757 : Forces 13 101 15 [1,2,0,13,8,10,12,7,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405758 : Forces 13 101 15 [1,2,14,13,8,10,12,7,0,6,5,4] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step405759 : Forces 13 101 15 [1,2,0,13,8,10,12,7,14,6,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step352871 : Forces 13 101 14 [1,2,0,13,8,10,12,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step405757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352872 : Forces 13 101 14 [1,2,0,0,8,10,12,7,13,6,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step261894 : Forces 13 101 13 [1,2,0,0,8,10,12,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step352869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352870⟩, step352871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261895 : Forces 13 101 13 [1,2,0,0,8,10,0,7,12,6,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step173643 : Forces 13 101 12 [1,2,0,0,8,10,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step261891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261892⟩, step261893⟩, True.intro⟩, True.intro⟩, step261894⟩, True.intro⟩, step261895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107052 : Forces 13 101 11 [1,2,0,0,8,10,0,7,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173643
  decide +kernel

theorem step261896 : Forces 13 101 13 [1,2,0,0,8,0,10,7,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step261897 : Forces 13 101 13 [1,2,12,0,8,0,10,7,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352873 : Forces 13 101 14 [1,2,0,12,8,0,10,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352874 : Forces 13 101 14 [1,2,13,12,8,0,10,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405760 : Forces 13 101 15 [1,2,0,12,8,13,10,7,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405761 : Forces 13 101 15 [1,2,14,12,8,13,10,7,0,6,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step405762 : Forces 13 101 15 [1,2,0,12,8,13,10,7,14,6,5,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step352875 : Forces 13 101 14 [1,2,0,12,8,13,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step405760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352876 : Forces 13 101 14 [1,2,0,12,8,0,10,7,13,6,5,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step261898 : Forces 13 101 13 [1,2,0,12,8,0,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step352873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352874⟩, True.intro⟩, True.intro⟩, step352875⟩, True.intro⟩, True.intro⟩, step352876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352877 : Forces 13 101 14 [1,2,0,0,8,12,10,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step352878 : Forces 13 101 14 [1,2,13,0,8,12,10,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405763 : Forces 13 101 15 [1,2,0,13,8,12,10,7,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405764 : Forces 13 101 15 [1,2,14,13,8,12,10,7,0,6,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step405765 : Forces 13 101 15 [1,2,0,13,8,12,10,7,14,6,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step352879 : Forces 13 101 14 [1,2,0,13,8,12,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step405763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352880 : Forces 13 101 14 [1,2,0,0,8,12,10,7,13,6,5,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step261899 : Forces 13 101 13 [1,2,0,0,8,12,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step352877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352878⟩, step352879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261900 : Forces 13 101 13 [1,2,0,0,8,0,10,7,12,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step173644 : Forces 13 101 12 [1,2,0,0,8,0,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step261896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261897⟩, step261898⟩, True.intro⟩, step261899⟩, True.intro⟩, True.intro⟩, step261900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107053 : Forces 13 101 11 [1,2,0,0,8,0,10,7,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173644
  decide +kernel

theorem step107054 : Forces 13 101 11 [1,2,0,0,8,0,0,7,10,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step55092 : Forces 13 101 10 [1,2,0,0,8,0,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step107049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107050⟩, step107051⟩, True.intro⟩, step107052⟩, step107053⟩, True.intro⟩, step107054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24737 : Forces 13 101 9 [1,2,0,0,8,0,0,7,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step55092
  decide +kernel

theorem step107055 : Forces 13 101 11 [1,2,0,0,0,8,0,7,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step107056 : Forces 13 101 11 [1,2,10,0,0,8,0,7,0,6,5,4] [] Required := by
  refine priced 2 [(2,p 0x1ce7162108)] ?_
  decide +kernel

theorem step261901 : Forces 13 101 13 [1,2,0,10,0,8,0,7,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step261902 : Forces 13 101 13 [1,2,12,10,0,8,0,7,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352881 : Forces 13 101 14 [1,2,0,10,12,8,0,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352882 : Forces 13 101 14 [1,2,13,10,12,8,0,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352883 : Forces 13 101 14 [1,2,0,10,12,8,13,7,0,6,5,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step352884 : Forces 13 101 14 [1,2,0,10,12,8,0,7,13,6,5,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step261903 : Forces 13 101 13 [1,2,0,10,12,8,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step352881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352883⟩, True.intro⟩, step352884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352885 : Forces 13 101 14 [1,2,0,10,0,8,12,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352886 : Forces 13 101 14 [1,2,13,10,0,8,12,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405766 : Forces 13 101 15 [1,2,0,10,13,8,12,7,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405767 : Forces 13 101 15 [1,2,14,10,13,8,12,7,0,6,5,4] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step405768 : Forces 13 101 15 [1,2,0,10,13,8,12,7,14,6,5,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step352887 : Forces 13 101 14 [1,2,0,10,13,8,12,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step405766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352888 : Forces 13 101 14 [1,2,0,10,0,8,12,7,13,6,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step261904 : Forces 13 101 13 [1,2,0,10,0,8,12,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step352885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352886⟩, True.intro⟩, step352887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261905 : Forces 13 101 13 [1,2,0,10,0,8,0,7,12,6,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step173645 : Forces 13 101 12 [1,2,0,10,0,8,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step261901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261902⟩, True.intro⟩, step261903⟩, True.intro⟩, step261904⟩, True.intro⟩, step261905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107057 : Forces 13 101 11 [1,2,0,10,0,8,0,7,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173645
  decide +kernel

theorem step261906 : Forces 13 101 13 [1,2,0,0,10,8,0,7,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step261907 : Forces 13 101 13 [1,2,12,0,10,8,0,7,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352889 : Forces 13 101 14 [1,2,0,12,10,8,0,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352890 : Forces 13 101 14 [1,2,13,12,10,8,0,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405769 : Forces 13 101 15 [1,2,0,12,10,8,13,7,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405770 : Forces 13 101 15 [1,2,14,12,10,8,13,7,0,6,5,4] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step405771 : Forces 13 101 15 [1,2,0,12,10,8,13,7,14,6,5,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step352891 : Forces 13 101 14 [1,2,0,12,10,8,13,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step405769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352892 : Forces 13 101 14 [1,2,0,12,10,8,0,7,13,6,5,4] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step261908 : Forces 13 101 13 [1,2,0,12,10,8,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step352889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352891⟩, True.intro⟩, step352892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352893 : Forces 13 101 14 [1,2,0,0,10,8,12,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step352894 : Forces 13 101 14 [1,2,13,0,10,8,12,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405772 : Forces 13 101 15 [1,2,0,13,10,8,12,7,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405773 : Forces 13 101 15 [1,2,14,13,10,8,12,7,0,6,5,4] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step405774 : Forces 13 101 15 [1,2,0,13,10,8,12,7,14,6,5,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step352895 : Forces 13 101 14 [1,2,0,13,10,8,12,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step405772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352896 : Forces 13 101 14 [1,2,0,0,10,8,12,7,13,6,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step261909 : Forces 13 101 13 [1,2,0,0,10,8,12,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step352893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352894⟩, step352895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261910 : Forces 13 101 13 [1,2,0,0,10,8,0,7,12,6,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step173646 : Forces 13 101 12 [1,2,0,0,10,8,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step261906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261907⟩, step261908⟩, True.intro⟩, True.intro⟩, step261909⟩, True.intro⟩, step261910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107058 : Forces 13 101 11 [1,2,0,0,10,8,0,7,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173646
  decide +kernel

theorem step261911 : Forces 13 101 13 [1,2,0,0,0,8,10,7,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step261912 : Forces 13 101 13 [1,2,12,0,0,8,10,7,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352897 : Forces 13 101 14 [1,2,0,12,0,8,10,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352898 : Forces 13 101 14 [1,2,13,12,0,8,10,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352899 : Forces 13 101 14 [1,2,0,12,13,8,10,7,0,6,5,4] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step352900 : Forces 13 101 14 [1,2,0,12,0,8,10,7,13,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step261913 : Forces 13 101 13 [1,2,0,12,0,8,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step352897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352898⟩, True.intro⟩, step352899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261914 : Forces 13 101 13 [1,2,0,0,12,8,10,7,0,6,5,4] [] Required := by
  refine priced 3 [(1,p 0xa9294091c318818c2)] ?_
  decide +kernel

theorem step261915 : Forces 13 101 13 [1,2,0,0,0,8,10,7,12,6,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step173647 : Forces 13 101 12 [1,2,0,0,0,8,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step261911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261912⟩, step261913⟩, step261914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107059 : Forces 13 101 11 [1,2,0,0,0,8,10,7,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173647
  decide +kernel

theorem step107060 : Forces 13 101 11 [1,2,0,0,0,8,0,7,10,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step55093 : Forces 13 101 10 [1,2,0,0,0,8,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step107055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107056⟩, step107057⟩, step107058⟩, True.intro⟩, step107059⟩, True.intro⟩, step107060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24738 : Forces 13 101 9 [1,2,0,0,0,8,0,7,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step55093
  decide +kernel

theorem step24739 : Forces 13 101 9 [1,2,0,0,0,0,8,7,0,6,5,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step24740 : Forces 13 101 9 [1,2,0,0,0,0,0,7,8,6,5,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step11091 : Forces 13 101 8 [1,2,0,0,0,0,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step24734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24735⟩, step24736⟩, step24737⟩, step24738⟩, step24739⟩, True.intro⟩, step24740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11092 : Forces 13 101 8 [1,2,0,0,0,0,0,0,7,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
