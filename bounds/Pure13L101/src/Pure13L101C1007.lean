import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step131962 : Forces 13 101 11 [1,3,0,9,0,0,6,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step207803 : Forces 13 101 12 [1,3,10,9,0,0,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step299777 : Forces 13 101 13 [1,3,10,9,11,0,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step299778 : Forces 13 101 13 [1,3,10,9,11,12,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step299779 : Forces 13 101 13 [1,3,10,9,11,0,6,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step299780 : Forces 13 101 13 [1,3,10,9,11,0,6,0,8,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step207804 : Forces 13 101 12 [1,3,10,9,11,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299778⟩, True.intro⟩, step299779⟩, True.intro⟩, step299780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299781 : Forces 13 101 13 [1,3,10,9,0,11,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step299782 : Forces 13 101 13 [1,3,10,9,12,11,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step437762 : Forces 13 101 16 [1,3,10,9,0,11,6,12,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step437763 : Forces 13 101 16 [1,3,10,9,15,11,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step437764 : Forces 13 101 16 [1,3,10,9,0,11,6,12,8,15,5,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step417061 : Forces 13 101 15 [1,3,10,9,0,11,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step437762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375306 : Forces 13 101 14 [1,3,10,9,0,11,6,12,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417061
  decide +kernel

theorem step299783 : Forces 13 101 13 [1,3,10,9,0,11,6,12,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375306
  decide +kernel

theorem step299784 : Forces 13 101 13 [1,3,10,9,0,11,6,0,8,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step207805 : Forces 13 101 12 [1,3,10,9,0,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299782⟩, True.intro⟩, True.intro⟩, step299783⟩, True.intro⟩, step299784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207806 : Forces 13 101 12 [1,3,10,9,0,0,6,11,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step207807 : Forces 13 101 12 [1,3,10,9,0,0,6,0,8,11,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step131963 : Forces 13 101 11 [1,3,10,9,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207804⟩, step207805⟩, True.intro⟩, step207806⟩, True.intro⟩, step207807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207808 : Forces 13 101 12 [1,3,0,9,10,0,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step299785 : Forces 13 101 13 [1,3,11,9,10,0,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step375307 : Forces 13 101 14 [1,3,11,9,10,12,6,0,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step375308 : Forces 13 101 14 [1,3,11,9,10,12,6,13,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step375309 : Forces 13 101 14 [1,3,11,9,10,12,6,0,8,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step299786 : Forces 13 101 13 [1,3,11,9,10,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step375307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375308⟩, True.intro⟩, step375309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299787 : Forces 13 101 13 [1,3,11,9,10,0,6,12,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step299788 : Forces 13 101 13 [1,3,11,9,10,0,6,0,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207809 : Forces 13 101 12 [1,3,11,9,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299786⟩, True.intro⟩, step299787⟩, True.intro⟩, step299788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299789 : Forces 13 101 13 [1,3,0,9,10,11,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299790 : Forces 13 101 13 [1,3,12,9,10,11,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step375310 : Forces 13 101 14 [1,3,0,9,10,11,6,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375311 : Forces 13 101 14 [1,3,13,9,10,11,6,12,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step375312 : Forces 13 101 14 [1,3,0,9,10,11,6,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step299791 : Forces 13 101 13 [1,3,0,9,10,11,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step375310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299792 : Forces 13 101 13 [1,3,0,9,10,11,6,0,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207810 : Forces 13 101 12 [1,3,0,9,10,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299791⟩, True.intro⟩, step299792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207811 : Forces 13 101 12 [1,3,0,9,10,0,6,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step207812 : Forces 13 101 12 [1,3,0,9,10,0,6,0,8,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step131964 : Forces 13 101 11 [1,3,0,9,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207809⟩, True.intro⟩, True.intro⟩, step207810⟩, True.intro⟩, step207811⟩, True.intro⟩, step207812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207813 : Forces 13 101 12 [1,3,0,9,0,10,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step299793 : Forces 13 101 13 [1,3,11,9,0,10,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step375313 : Forces 13 101 14 [1,3,11,9,12,10,6,0,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step375314 : Forces 13 101 14 [1,3,11,9,12,10,6,13,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step375315 : Forces 13 101 14 [1,3,11,9,12,10,6,0,8,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step299794 : Forces 13 101 13 [1,3,11,9,12,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step375313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375314⟩, True.intro⟩, step375315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299795 : Forces 13 101 13 [1,3,11,9,0,10,6,12,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step299796 : Forces 13 101 13 [1,3,11,9,0,10,6,0,8,12,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step207814 : Forces 13 101 12 [1,3,11,9,0,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299794⟩, True.intro⟩, True.intro⟩, step299795⟩, True.intro⟩, step299796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299797 : Forces 13 101 13 [1,3,0,9,11,10,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299798 : Forces 13 101 13 [1,3,12,9,11,10,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step299799 : Forces 13 101 13 [1,3,0,9,11,10,6,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step299800 : Forces 13 101 13 [1,3,0,9,11,10,6,0,8,12,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step207815 : Forces 13 101 12 [1,3,0,9,11,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299799⟩, True.intro⟩, step299800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299801 : Forces 13 101 13 [1,3,0,9,0,10,6,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299802 : Forces 13 101 13 [1,3,12,9,0,10,6,11,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step375316 : Forces 13 101 14 [1,3,0,9,12,10,6,11,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375317 : Forces 13 101 14 [1,3,13,9,12,10,6,11,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step375318 : Forces 13 101 14 [1,3,0,9,12,10,6,11,8,13,5,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step299803 : Forces 13 101 13 [1,3,0,9,12,10,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step375316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299804 : Forces 13 101 13 [1,3,0,9,0,10,6,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207816 : Forces 13 101 12 [1,3,0,9,0,10,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step299801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299802⟩, True.intro⟩, step299803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207817 : Forces 13 101 12 [1,3,0,9,0,10,6,0,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step131965 : Forces 13 101 11 [1,3,0,9,0,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207814⟩, True.intro⟩, step207815⟩, True.intro⟩, True.intro⟩, step207816⟩, True.intro⟩, step207817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207818 : Forces 13 101 12 [1,3,0,9,0,0,6,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step207819 : Forces 13 101 12 [1,3,11,9,0,0,6,10,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step299805 : Forces 13 101 13 [1,3,0,9,11,0,6,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step299806 : Forces 13 101 13 [1,3,12,9,11,0,6,10,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step299807 : Forces 13 101 13 [1,3,0,9,11,12,6,10,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step299808 : Forces 13 101 13 [1,3,0,9,11,0,6,10,8,12,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step207820 : Forces 13 101 12 [1,3,0,9,11,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step299805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299806⟩, True.intro⟩, True.intro⟩, step299807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299809 : Forces 13 101 13 [1,3,0,9,0,11,6,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299810 : Forces 13 101 13 [1,3,12,9,0,11,6,10,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step375319 : Forces 13 101 14 [1,3,0,9,12,11,6,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375320 : Forces 13 101 14 [1,3,13,9,12,11,6,10,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step375321 : Forces 13 101 14 [1,3,0,9,12,11,6,10,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step299811 : Forces 13 101 13 [1,3,0,9,12,11,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step375319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299812 : Forces 13 101 13 [1,3,0,9,0,11,6,10,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step207821 : Forces 13 101 12 [1,3,0,9,0,11,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step299809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299810⟩, True.intro⟩, step299811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207822 : Forces 13 101 12 [1,3,0,9,0,0,6,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131966 : Forces 13 101 11 [1,3,0,9,0,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step207818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207819⟩, True.intro⟩, step207820⟩, step207821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207823 : Forces 13 101 12 [1,3,0,9,0,0,6,0,8,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step207824 : Forces 13 101 12 [1,3,11,9,0,0,6,0,8,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step299813 : Forces 13 101 13 [1,3,0,9,11,0,6,0,8,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step299814 : Forces 13 101 13 [1,3,12,9,11,0,6,0,8,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step299815 : Forces 13 101 13 [1,3,0,9,11,12,6,0,8,10,5,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step299816 : Forces 13 101 13 [1,3,0,9,11,0,6,12,8,10,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step207825 : Forces 13 101 12 [1,3,0,9,11,0,6,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step299813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299814⟩, True.intro⟩, True.intro⟩, step299815⟩, True.intro⟩, step299816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207826 : Forces 13 101 12 [1,3,0,9,0,11,6,0,8,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step207827 : Forces 13 101 12 [1,3,0,9,0,0,6,11,8,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step131967 : Forces 13 101 11 [1,3,0,9,0,0,6,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step207823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207824⟩, True.intro⟩, step207825⟩, step207826⟩, True.intro⟩, step207827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72616 : Forces 13 101 10 [1,3,0,9,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step131962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131963⟩, True.intro⟩, step131964⟩, step131965⟩, True.intro⟩, step131966⟩, True.intro⟩, step131967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131968 : Forces 13 101 11 [1,3,0,0,9,0,6,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step207828 : Forces 13 101 12 [1,3,10,0,9,0,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step299817 : Forces 13 101 13 [1,3,10,11,9,0,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step299818 : Forces 13 101 13 [1,3,10,11,9,12,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step299819 : Forces 13 101 13 [1,3,10,11,9,0,6,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step299820 : Forces 13 101 13 [1,3,10,11,9,0,6,0,8,12,5,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step207829 : Forces 13 101 12 [1,3,10,11,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299818⟩, True.intro⟩, step299819⟩, True.intro⟩, step299820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299821 : Forces 13 101 13 [1,3,10,0,9,11,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step299822 : Forces 13 101 13 [1,3,10,12,9,11,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step299823 : Forces 13 101 13 [1,3,10,0,9,11,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step299824 : Forces 13 101 13 [1,3,10,0,9,11,6,0,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step207830 : Forces 13 101 12 [1,3,10,0,9,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step299822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299823⟩, True.intro⟩, step299824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299825 : Forces 13 101 13 [1,3,10,0,9,0,6,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step299826 : Forces 13 101 13 [1,3,10,12,9,0,6,11,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step437765 : Forces 13 101 16 [1,3,10,0,9,12,6,11,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437766 : Forces 13 101 16 [1,3,10,15,9,12,6,11,8,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step446256 : Forces 13 101 17 [1,3,10,0,9,12,6,11,8,15,5,2] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step446257 : Forces 13 101 17 [1,3,10,16,9,12,6,11,8,15,5,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step437767 : Forces 13 101 16 [1,3,10,0,9,12,6,11,8,15,5,2] [] Required := by
  refine splitGap ?_ step446256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417062 : Forces 13 101 15 [1,3,10,0,9,12,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step437765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375322 : Forces 13 101 14 [1,3,10,0,9,12,6,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417062
  decide +kernel

theorem step299827 : Forces 13 101 13 [1,3,10,0,9,12,6,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375322
  decide +kernel

theorem step299828 : Forces 13 101 13 [1,3,10,0,9,0,6,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207831 : Forces 13 101 12 [1,3,10,0,9,0,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step299825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step299826⟩, True.intro⟩, step299827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299829 : Forces 13 101 13 [1,3,10,0,9,0,6,0,8,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step299830 : Forces 13 101 13 [1,3,10,12,9,0,6,0,8,11,5,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step299831 : Forces 13 101 13 [1,3,10,0,9,12,6,0,8,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step299832 : Forces 13 101 13 [1,3,10,0,9,0,6,12,8,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step207832 : Forces 13 101 12 [1,3,10,0,9,0,6,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step299829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step299830⟩, True.intro⟩, step299831⟩, True.intro⟩, step299832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131969 : Forces 13 101 11 [1,3,10,0,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step207829⟩, True.intro⟩, step207830⟩, True.intro⟩, step207831⟩, True.intro⟩, step207832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207833 : Forces 13 101 12 [1,3,0,10,9,0,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step299833 : Forces 13 101 13 [1,3,11,10,9,0,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step299834 : Forces 13 101 13 [1,3,11,10,9,12,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step375323 : Forces 13 101 14 [1,3,11,10,9,0,6,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step375324 : Forces 13 101 14 [1,3,11,10,9,13,6,12,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step375325 : Forces 13 101 14 [1,3,11,10,9,0,6,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step299835 : Forces 13 101 13 [1,3,11,10,9,0,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step375323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299836 : Forces 13 101 13 [1,3,11,10,9,0,6,0,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207834 : Forces 13 101 12 [1,3,11,10,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299834⟩, True.intro⟩, step299835⟩, True.intro⟩, step299836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299837 : Forces 13 101 13 [1,3,0,10,9,11,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299838 : Forces 13 101 13 [1,3,12,10,9,11,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step299839 : Forces 13 101 13 [1,3,0,10,9,11,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step299840 : Forces 13 101 13 [1,3,0,10,9,11,6,0,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207835 : Forces 13 101 12 [1,3,0,10,9,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299839⟩, True.intro⟩, step299840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207836 : Forces 13 101 12 [1,3,0,10,9,0,6,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step207837 : Forces 13 101 12 [1,3,0,10,9,0,6,0,8,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step131970 : Forces 13 101 11 [1,3,0,10,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207834⟩, True.intro⟩, True.intro⟩, step207835⟩, True.intro⟩, step207836⟩, True.intro⟩, step207837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207838 : Forces 13 101 12 [1,3,0,0,9,10,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step299841 : Forces 13 101 13 [1,3,11,0,9,10,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step375326 : Forces 13 101 14 [1,3,11,12,9,10,6,0,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step375327 : Forces 13 101 14 [1,3,11,12,9,10,6,13,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step375328 : Forces 13 101 14 [1,3,11,12,9,10,6,0,8,13,5,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step299842 : Forces 13 101 13 [1,3,11,12,9,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step375326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375327⟩, True.intro⟩, step375328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375329 : Forces 13 101 14 [1,3,11,0,9,10,6,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375330 : Forces 13 101 14 [1,3,11,13,9,10,6,12,8,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step375331 : Forces 13 101 14 [1,3,11,0,9,10,6,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step299843 : Forces 13 101 13 [1,3,11,0,9,10,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step375329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299844 : Forces 13 101 13 [1,3,11,0,9,10,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step207839 : Forces 13 101 12 [1,3,11,0,9,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step299842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299843⟩, True.intro⟩, step299844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299845 : Forces 13 101 13 [1,3,0,11,9,10,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299846 : Forces 13 101 13 [1,3,12,11,9,10,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step299847 : Forces 13 101 13 [1,3,0,11,9,10,6,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step299848 : Forces 13 101 13 [1,3,0,11,9,10,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step207840 : Forces 13 101 12 [1,3,0,11,9,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299847⟩, True.intro⟩, step299848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207841 : Forces 13 101 12 [1,3,0,0,9,10,6,11,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step207842 : Forces 13 101 12 [1,3,0,0,9,10,6,0,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step131971 : Forces 13 101 11 [1,3,0,0,9,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207839⟩, step207840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207841⟩, True.intro⟩, step207842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207843 : Forces 13 101 12 [1,3,0,0,9,0,6,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step299849 : Forces 13 101 13 [1,3,11,0,9,0,6,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step375332 : Forces 13 101 14 [1,3,11,12,9,0,6,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step449757 : Forces 13 101 18 [1,3,11,12,9,13,6,10,8,0,5,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449758 : Forces 13 101 18 [1,3,11,12,9,13,6,10,8,17,5,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step446258 : Forces 13 101 17 [1,3,11,12,9,13,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step449757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437768 : Forces 13 101 16 [1,3,11,12,9,13,6,10,8,0,5,2] [] Required := by
  refine advance 6 8 ?_ step446258
  decide +kernel

theorem step417063 : Forces 13 101 15 [1,3,11,12,9,13,6,10,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step437768
  decide +kernel

theorem step375333 : Forces 13 101 14 [1,3,11,12,9,13,6,10,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step417063
  decide +kernel

theorem step375334 : Forces 13 101 14 [1,3,11,12,9,0,6,10,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step299850 : Forces 13 101 13 [1,3,11,12,9,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step375332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299851 : Forces 13 101 13 [1,3,11,0,9,12,6,10,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step299852 : Forces 13 101 13 [1,3,11,0,9,0,6,10,8,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x63182108)] ?_
  decide +kernel

theorem step207844 : Forces 13 101 12 [1,3,11,0,9,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step299849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step299850⟩, True.intro⟩, step299851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299853 : Forces 13 101 13 [1,3,0,11,9,0,6,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step299854 : Forces 13 101 13 [1,3,12,11,9,0,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step299855 : Forces 13 101 13 [1,3,0,11,9,12,6,10,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step299856 : Forces 13 101 13 [1,3,0,11,9,0,6,10,8,12,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step207845 : Forces 13 101 12 [1,3,0,11,9,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step299853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299854⟩, True.intro⟩, True.intro⟩, step299855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299857 : Forces 13 101 13 [1,3,0,0,9,11,6,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step299858 : Forces 13 101 13 [1,3,12,0,9,11,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step375335 : Forces 13 101 14 [1,3,0,12,9,11,6,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375336 : Forces 13 101 14 [1,3,13,12,9,11,6,10,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step375337 : Forces 13 101 14 [1,3,0,12,9,11,6,10,8,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step299859 : Forces 13 101 13 [1,3,0,12,9,11,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step375335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299860 : Forces 13 101 13 [1,3,0,0,9,11,6,10,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step207846 : Forces 13 101 12 [1,3,0,0,9,11,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step299857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299858⟩, step299859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207847 : Forces 13 101 12 [1,3,0,0,9,0,6,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131972 : Forces 13 101 11 [1,3,0,0,9,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step207843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207844⟩, step207845⟩, True.intro⟩, step207846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207848 : Forces 13 101 12 [1,3,0,0,9,0,6,0,8,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step207849 : Forces 13 101 12 [1,3,11,0,9,0,6,0,8,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step299861 : Forces 13 101 13 [1,3,0,11,9,0,6,0,8,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step299862 : Forces 13 101 13 [1,3,12,11,9,0,6,0,8,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step299863 : Forces 13 101 13 [1,3,0,11,9,12,6,0,8,10,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step299864 : Forces 13 101 13 [1,3,0,11,9,0,6,12,8,10,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step207850 : Forces 13 101 12 [1,3,0,11,9,0,6,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step299861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299862⟩, True.intro⟩, True.intro⟩, step299863⟩, True.intro⟩, step299864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207851 : Forces 13 101 12 [1,3,0,0,9,11,6,0,8,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step207852 : Forces 13 101 12 [1,3,0,0,9,0,6,11,8,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step131973 : Forces 13 101 11 [1,3,0,0,9,0,6,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step207848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207849⟩, step207850⟩, True.intro⟩, step207851⟩, True.intro⟩, step207852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72617 : Forces 13 101 10 [1,3,0,0,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step131968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131969⟩, step131970⟩, True.intro⟩, step131971⟩, True.intro⟩, step131972⟩, True.intro⟩, step131973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131974 : Forces 13 101 11 [1,3,0,0,0,9,6,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step207853 : Forces 13 101 12 [1,3,10,0,0,9,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step299865 : Forces 13 101 13 [1,3,10,11,0,9,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step299866 : Forces 13 101 13 [1,3,10,11,12,9,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step446259 : Forces 13 101 17 [1,3,10,11,0,9,6,12,8,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step446260 : Forces 13 101 17 [1,3,10,11,16,9,6,12,8,0,5,2] [] Required := by
  refine collision 3 5 5 8 27 ?_
  decide +kernel

theorem step446261 : Forces 13 101 17 [1,3,10,11,0,9,6,12,8,16,5,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step437769 : Forces 13 101 16 [1,3,10,11,0,9,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step446259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417064 : Forces 13 101 15 [1,3,10,11,0,9,6,12,8,0,5,2] [] Required := by
  refine advance 5 7 ?_ step437769
  decide +kernel

theorem step375338 : Forces 13 101 14 [1,3,10,11,0,9,6,12,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417064
  decide +kernel

theorem step299867 : Forces 13 101 13 [1,3,10,11,0,9,6,12,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375338
  decide +kernel

theorem step299868 : Forces 13 101 13 [1,3,10,11,0,9,6,0,8,12,5,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step207854 : Forces 13 101 12 [1,3,10,11,0,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299866⟩, True.intro⟩, True.intro⟩, step299867⟩, True.intro⟩, step299868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299869 : Forces 13 101 13 [1,3,10,0,11,9,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step299870 : Forces 13 101 13 [1,3,10,12,11,9,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step299871 : Forces 13 101 13 [1,3,10,0,11,9,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step299872 : Forces 13 101 13 [1,3,10,0,11,9,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step207855 : Forces 13 101 12 [1,3,10,0,11,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step299870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299871⟩, True.intro⟩, step299872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207856 : Forces 13 101 12 [1,3,10,0,0,9,6,11,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step207857 : Forces 13 101 12 [1,3,10,0,0,9,6,0,8,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x2108162108)] ?_
  decide +kernel

theorem step131975 : Forces 13 101 11 [1,3,10,0,0,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step207854⟩, step207855⟩, True.intro⟩, True.intro⟩, step207856⟩, True.intro⟩, step207857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207858 : Forces 13 101 12 [1,3,0,10,0,9,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step207859 : Forces 13 101 12 [1,3,11,10,0,9,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step299873 : Forces 13 101 13 [1,3,0,10,11,9,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299874 : Forces 13 101 13 [1,3,12,10,11,9,6,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step299875 : Forces 13 101 13 [1,3,0,10,11,9,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step299876 : Forces 13 101 13 [1,3,0,10,11,9,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step207860 : Forces 13 101 12 [1,3,0,10,11,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299875⟩, True.intro⟩, step299876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299877 : Forces 13 101 13 [1,3,0,10,0,9,6,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299878 : Forces 13 101 13 [1,3,12,10,0,9,6,11,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step375339 : Forces 13 101 14 [1,3,0,10,12,9,6,11,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375340 : Forces 13 101 14 [1,3,13,10,12,9,6,11,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step375341 : Forces 13 101 14 [1,3,0,10,12,9,6,11,8,13,5,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step299879 : Forces 13 101 13 [1,3,0,10,12,9,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step375339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299880 : Forces 13 101 13 [1,3,0,10,0,9,6,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207861 : Forces 13 101 12 [1,3,0,10,0,9,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step299877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299878⟩, True.intro⟩, step299879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299881 : Forces 13 101 13 [1,3,0,10,0,9,6,0,8,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step299882 : Forces 13 101 13 [1,3,12,10,0,9,6,0,8,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step375342 : Forces 13 101 14 [1,3,0,10,12,9,6,0,8,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step375343 : Forces 13 101 14 [1,3,13,10,12,9,6,0,8,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step375344 : Forces 13 101 14 [1,3,0,10,12,9,6,13,8,11,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step299883 : Forces 13 101 13 [1,3,0,10,12,9,6,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step375342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299884 : Forces 13 101 13 [1,3,0,10,0,9,6,12,8,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step207862 : Forces 13 101 12 [1,3,0,10,0,9,6,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step299881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299882⟩, True.intro⟩, step299883⟩, True.intro⟩, True.intro⟩, step299884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131976 : Forces 13 101 11 [1,3,0,10,0,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207859⟩, True.intro⟩, step207860⟩, True.intro⟩, True.intro⟩, step207861⟩, True.intro⟩, step207862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207863 : Forces 13 101 12 [1,3,0,0,10,9,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step207864 : Forces 13 101 12 [1,3,11,0,10,9,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step299885 : Forces 13 101 13 [1,3,0,11,10,9,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step299886 : Forces 13 101 13 [1,3,12,11,10,9,6,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step375345 : Forces 13 101 14 [1,3,0,11,10,9,6,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375346 : Forces 13 101 14 [1,3,13,11,10,9,6,12,8,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step375347 : Forces 13 101 14 [1,3,0,11,10,9,6,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step299887 : Forces 13 101 13 [1,3,0,11,10,9,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step375345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299888 : Forces 13 101 13 [1,3,0,11,10,9,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step207865 : Forces 13 101 12 [1,3,0,11,10,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step299885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299887⟩, True.intro⟩, step299888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207866 : Forces 13 101 12 [1,3,0,0,10,9,6,11,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step207867 : Forces 13 101 12 [1,3,0,0,10,9,6,0,8,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step131977 : Forces 13 101 11 [1,3,0,0,10,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step207863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207864⟩, step207865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207866⟩, True.intro⟩, step207867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207868 : Forces 13 101 12 [1,3,0,0,0,9,6,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step207869 : Forces 13 101 12 [1,3,11,0,0,9,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step299889 : Forces 13 101 13 [1,3,0,11,0,9,6,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299890 : Forces 13 101 13 [1,3,12,11,0,9,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step375348 : Forces 13 101 14 [1,3,0,11,12,9,6,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375349 : Forces 13 101 14 [1,3,13,11,12,9,6,10,8,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step375350 : Forces 13 101 14 [1,3,0,11,12,9,6,10,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step299891 : Forces 13 101 13 [1,3,0,11,12,9,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step375348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299892 : Forces 13 101 13 [1,3,0,11,0,9,6,10,8,12,5,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step207870 : Forces 13 101 12 [1,3,0,11,0,9,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step299889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299890⟩, True.intro⟩, step299891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299893 : Forces 13 101 13 [1,3,0,0,11,9,6,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step299894 : Forces 13 101 13 [1,3,12,0,11,9,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step375351 : Forces 13 101 14 [1,3,0,12,11,9,6,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375352 : Forces 13 101 14 [1,3,13,12,11,9,6,10,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step375353 : Forces 13 101 14 [1,3,0,12,11,9,6,10,8,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step299895 : Forces 13 101 13 [1,3,0,12,11,9,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step375351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299896 : Forces 13 101 13 [1,3,0,0,11,9,6,10,8,12,5,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step207871 : Forces 13 101 12 [1,3,0,0,11,9,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step299893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299894⟩, step299895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207872 : Forces 13 101 12 [1,3,0,0,0,9,6,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131978 : Forces 13 101 11 [1,3,0,0,0,9,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step207868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207869⟩, step207870⟩, step207871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131979 : Forces 13 101 11 [1,3,0,0,0,9,6,0,8,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step72618 : Forces 13 101 10 [1,3,0,0,0,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step131974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131975⟩, step131976⟩, step131977⟩, True.intro⟩, True.intro⟩, step131978⟩, True.intro⟩, step131979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131980 : Forces 13 101 11 [1,3,0,0,0,0,6,9,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step131981 : Forces 13 101 11 [1,3,10,0,0,0,6,9,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step207873 : Forces 13 101 12 [1,3,0,10,0,0,6,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step207874 : Forces 13 101 12 [1,3,11,10,0,0,6,9,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step299897 : Forces 13 101 13 [1,3,0,10,11,0,6,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step299898 : Forces 13 101 13 [1,3,12,10,11,0,6,9,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step299899 : Forces 13 101 13 [1,3,0,10,11,12,6,9,8,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step299900 : Forces 13 101 13 [1,3,0,10,11,0,6,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step207875 : Forces 13 101 12 [1,3,0,10,11,0,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step299897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299898⟩, True.intro⟩, True.intro⟩, step299899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207876 : Forces 13 101 12 [1,3,0,10,0,11,6,9,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step207877 : Forces 13 101 12 [1,3,0,10,0,0,6,9,8,11,5,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step131982 : Forces 13 101 11 [1,3,0,10,0,0,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step207873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207874⟩, True.intro⟩, step207875⟩, step207876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207878 : Forces 13 101 12 [1,3,0,0,10,0,6,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step207879 : Forces 13 101 12 [1,3,11,0,10,0,6,9,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step299901 : Forces 13 101 13 [1,3,0,11,10,0,6,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step299902 : Forces 13 101 13 [1,3,12,11,10,0,6,9,8,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step375354 : Forces 13 101 14 [1,3,0,11,10,12,6,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375355 : Forces 13 101 14 [1,3,13,11,10,12,6,9,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step375356 : Forces 13 101 14 [1,3,0,11,10,12,6,9,8,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step299903 : Forces 13 101 13 [1,3,0,11,10,12,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step375354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299904 : Forces 13 101 13 [1,3,0,11,10,0,6,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step207880 : Forces 13 101 12 [1,3,0,11,10,0,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step299901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299902⟩, True.intro⟩, True.intro⟩, step299903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207881 : Forces 13 101 12 [1,3,0,0,10,11,6,9,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step299905 : Forces 13 101 13 [1,3,0,0,10,0,6,9,8,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step299906 : Forces 13 101 13 [1,3,12,0,10,0,6,9,8,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step299907 : Forces 13 101 13 [1,3,0,12,10,0,6,9,8,11,5,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step299908 : Forces 13 101 13 [1,3,0,0,10,12,6,9,8,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step207882 : Forces 13 101 12 [1,3,0,0,10,0,6,9,8,11,5,2] [] Required := by
  refine splitGap ?_ step299905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299906⟩, step299907⟩, True.intro⟩, step299908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131983 : Forces 13 101 11 [1,3,0,0,10,0,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step207878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207879⟩, step207880⟩, True.intro⟩, step207881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207883 : Forces 13 101 12 [1,3,0,0,0,10,6,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step207884 : Forces 13 101 12 [1,3,11,0,0,10,6,9,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step299909 : Forces 13 101 13 [1,3,0,11,0,10,6,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step299910 : Forces 13 101 13 [1,3,12,11,0,10,6,9,8,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step299911 : Forces 13 101 13 [1,3,0,11,12,10,6,9,8,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step299912 : Forces 13 101 13 [1,3,0,11,0,10,6,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step207885 : Forces 13 101 12 [1,3,0,11,0,10,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step299909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299910⟩, True.intro⟩, step299911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299913 : Forces 13 101 13 [1,3,0,0,11,10,6,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step299914 : Forces 13 101 13 [1,3,12,0,11,10,6,9,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step299915 : Forces 13 101 13 [1,3,0,12,11,10,6,9,8,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step299916 : Forces 13 101 13 [1,3,0,0,11,10,6,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step207886 : Forces 13 101 12 [1,3,0,0,11,10,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step299913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299914⟩, step299915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207887 : Forces 13 101 12 [1,3,0,0,0,10,6,9,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step131984 : Forces 13 101 11 [1,3,0,0,0,10,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step207883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207884⟩, step207885⟩, step207886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131985 : Forces 13 101 11 [1,3,0,0,0,0,6,9,8,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step72619 : Forces 13 101 10 [1,3,0,0,0,0,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step131980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131981⟩, step131982⟩, step131983⟩, step131984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131986 : Forces 13 101 11 [1,3,0,0,0,0,6,0,8,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step131987 : Forces 13 101 11 [1,3,10,0,0,0,6,0,8,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step207888 : Forces 13 101 12 [1,3,0,10,0,0,6,0,8,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step207889 : Forces 13 101 12 [1,3,11,10,0,0,6,0,8,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step299917 : Forces 13 101 13 [1,3,0,10,11,0,6,0,8,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step299918 : Forces 13 101 13 [1,3,12,10,11,0,6,0,8,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step375357 : Forces 13 101 14 [1,3,0,10,11,12,6,0,8,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step375358 : Forces 13 101 14 [1,3,13,10,11,12,6,0,8,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375359 : Forces 13 101 14 [1,3,0,10,11,12,6,13,8,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step299919 : Forces 13 101 13 [1,3,0,10,11,12,6,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step375357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375360 : Forces 13 101 14 [1,3,0,10,11,0,6,12,8,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step375361 : Forces 13 101 14 [1,3,13,10,11,0,6,12,8,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375362 : Forces 13 101 14 [1,3,0,10,11,13,6,12,8,9,5,2] [] Required := by
  refine collision 4 6 8 12 24 ?_
  decide +kernel

theorem step299920 : Forces 13 101 13 [1,3,0,10,11,0,6,12,8,9,5,2] [] Required := by
  refine splitGap ?_ step375360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375361⟩, True.intro⟩, True.intro⟩, step375362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207890 : Forces 13 101 12 [1,3,0,10,11,0,6,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step299917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299918⟩, True.intro⟩, True.intro⟩, step299919⟩, True.intro⟩, step299920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207891 : Forces 13 101 12 [1,3,0,10,0,11,6,0,8,9,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step207892 : Forces 13 101 12 [1,3,0,10,0,0,6,11,8,9,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step131988 : Forces 13 101 11 [1,3,0,10,0,0,6,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step207888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207889⟩, True.intro⟩, step207890⟩, step207891⟩, True.intro⟩, step207892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207893 : Forces 13 101 12 [1,3,0,0,10,0,6,0,8,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step207894 : Forces 13 101 12 [1,3,11,0,10,0,6,0,8,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step299921 : Forces 13 101 13 [1,3,0,11,10,0,6,0,8,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step299922 : Forces 13 101 13 [1,3,12,11,10,0,6,0,8,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step299923 : Forces 13 101 13 [1,3,0,11,10,12,6,0,8,9,5,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step375363 : Forces 13 101 14 [1,3,0,11,10,0,6,12,8,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step375364 : Forces 13 101 14 [1,3,13,11,10,0,6,12,8,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375365 : Forces 13 101 14 [1,3,0,11,10,13,6,12,8,9,5,2] [] Required := by
  refine collision 3 6 7 11 34 ?_
  decide +kernel

theorem step299924 : Forces 13 101 13 [1,3,0,11,10,0,6,12,8,9,5,2] [] Required := by
  refine splitGap ?_ step375363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375364⟩, True.intro⟩, True.intro⟩, step375365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207895 : Forces 13 101 12 [1,3,0,11,10,0,6,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step299921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299922⟩, True.intro⟩, True.intro⟩, step299923⟩, True.intro⟩, step299924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207896 : Forces 13 101 12 [1,3,0,0,10,11,6,0,8,9,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step207897 : Forces 13 101 12 [1,3,0,0,10,0,6,11,8,9,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step131989 : Forces 13 101 11 [1,3,0,0,10,0,6,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step207893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207894⟩, step207895⟩, True.intro⟩, step207896⟩, True.intro⟩, step207897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131990 : Forces 13 101 11 [1,3,0,0,0,10,6,0,8,9,5,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step131991 : Forces 13 101 11 [1,3,0,0,0,0,6,10,8,9,5,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step72620 : Forces 13 101 10 [1,3,0,0,0,0,6,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step131986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131987⟩, step131988⟩, step131989⟩, step131990⟩, True.intro⟩, step131991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
