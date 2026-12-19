import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45438 : Forces 13 101 9 [2,1,0,7,0,6,0,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step45439 : Forces 13 101 9 [2,1,8,7,0,6,0,0,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step156823 : Forces 13 101 11 [2,1,0,7,8,6,0,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step156824 : Forces 13 101 11 [2,1,10,7,8,6,0,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step238759 : Forces 13 101 12 [2,1,0,7,8,6,10,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step238760 : Forces 13 101 12 [2,1,11,7,8,6,10,0,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step238761 : Forces 13 101 12 [2,1,0,7,8,6,10,11,0,0,5,4] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step334127 : Forces 13 101 13 [2,1,0,7,8,6,10,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334128 : Forces 13 101 13 [2,1,12,7,8,6,10,0,11,0,5,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step334129 : Forces 13 101 13 [2,1,0,7,8,6,10,12,11,0,5,4] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step334130 : Forces 13 101 13 [2,1,0,7,8,6,10,0,11,12,5,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step238762 : Forces 13 101 12 [2,1,0,7,8,6,10,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step334127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334129⟩, True.intro⟩, step334130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238763 : Forces 13 101 12 [2,1,0,7,8,6,10,0,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step156825 : Forces 13 101 11 [2,1,0,7,8,6,10,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step238759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238761⟩, step238762⟩, step238763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156826 : Forces 13 101 11 [2,1,0,7,8,6,0,10,0,0,5,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce)] ?_
  decide +kernel

theorem step238764 : Forces 13 101 12 [2,1,0,7,8,6,0,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step238765 : Forces 13 101 12 [2,1,11,7,8,6,0,0,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step334131 : Forces 13 101 13 [2,1,0,7,8,6,11,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334132 : Forces 13 101 13 [2,1,12,7,8,6,11,0,10,0,5,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step334133 : Forces 13 101 13 [2,1,0,7,8,6,11,12,10,0,5,4] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step334134 : Forces 13 101 13 [2,1,0,7,8,6,11,0,10,12,5,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step238766 : Forces 13 101 12 [2,1,0,7,8,6,11,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step334131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334133⟩, True.intro⟩, step334134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238767 : Forces 13 101 12 [2,1,0,7,8,6,0,11,10,0,5,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step238768 : Forces 13 101 12 [2,1,0,7,8,6,0,0,10,11,5,4] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step156827 : Forces 13 101 11 [2,1,0,7,8,6,0,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step238764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238766⟩, step238767⟩, True.intro⟩, step238768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156828 : Forces 13 101 11 [2,1,0,7,8,6,0,0,0,10,5,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step93653 : Forces 13 101 10 [2,1,0,7,8,6,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step156823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156825⟩, step156826⟩, step156827⟩, step156828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45440 : Forces 13 101 9 [2,1,0,7,8,6,0,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93653
  decide +kernel

theorem step156829 : Forces 13 101 11 [2,1,0,7,0,6,8,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step156830 : Forces 13 101 11 [2,1,10,7,0,6,8,0,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step238769 : Forces 13 101 12 [2,1,0,7,10,6,8,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step238770 : Forces 13 101 12 [2,1,11,7,10,6,8,0,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step334135 : Forces 13 101 13 [2,1,0,7,10,6,8,11,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334136 : Forces 13 101 13 [2,1,12,7,10,6,8,11,0,0,5,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step334137 : Forces 13 101 13 [2,1,0,7,10,6,8,11,12,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step334138 : Forces 13 101 13 [2,1,0,7,10,6,8,11,0,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step238771 : Forces 13 101 12 [2,1,0,7,10,6,8,11,0,0,5,4] [] Required := by
  refine splitGap ?_ step334135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334137⟩, step334138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334139 : Forces 13 101 13 [2,1,0,7,10,6,8,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334140 : Forces 13 101 13 [2,1,12,7,10,6,8,0,11,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step334141 : Forces 13 101 13 [2,1,0,7,10,6,8,12,11,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step334142 : Forces 13 101 13 [2,1,0,7,10,6,8,0,11,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step238772 : Forces 13 101 12 [2,1,0,7,10,6,8,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step334139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334141⟩, True.intro⟩, step334142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238773 : Forces 13 101 12 [2,1,0,7,10,6,8,0,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156831 : Forces 13 101 11 [2,1,0,7,10,6,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step238769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238771⟩, step238772⟩, step238773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238774 : Forces 13 101 12 [2,1,0,7,0,6,8,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step238775 : Forces 13 101 12 [2,1,11,7,0,6,8,10,0,0,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step238776 : Forces 13 101 12 [2,1,0,7,11,6,8,10,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step334143 : Forces 13 101 13 [2,1,0,7,0,6,8,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334144 : Forces 13 101 13 [2,1,12,7,0,6,8,10,11,0,5,4] [] Required := by
  refine priced 10000 [(1667,p 0x314a1e2948),(1666,p 0xc528314a)] ?_
  decide +kernel

theorem step334145 : Forces 13 101 13 [2,1,0,7,12,6,8,10,11,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step334146 : Forces 13 101 13 [2,1,0,7,0,6,8,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step238777 : Forces 13 101 12 [2,1,0,7,0,6,8,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step334143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334144⟩, True.intro⟩, step334145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334147 : Forces 13 101 13 [2,1,0,7,0,6,8,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step334148 : Forces 13 101 13 [2,1,12,7,0,6,8,10,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step334149 : Forces 13 101 13 [2,1,0,7,12,6,8,10,0,11,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step396528 : Forces 13 101 14 [2,1,0,7,0,6,8,10,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step396529 : Forces 13 101 14 [2,1,13,7,0,6,8,10,12,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step396530 : Forces 13 101 14 [2,1,0,7,13,6,8,10,12,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step334150 : Forces 13 101 13 [2,1,0,7,0,6,8,10,12,11,5,4] [] Required := by
  refine splitGap ?_ step396528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396529⟩, True.intro⟩, step396530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238778 : Forces 13 101 12 [2,1,0,7,0,6,8,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step334147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334148⟩, True.intro⟩, step334149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156832 : Forces 13 101 11 [2,1,0,7,0,6,8,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step238774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238775⟩, True.intro⟩, step238776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238777⟩, step238778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238779 : Forces 13 101 12 [2,1,0,7,0,6,8,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step238780 : Forces 13 101 12 [2,1,11,7,0,6,8,0,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step334151 : Forces 13 101 13 [2,1,0,7,11,6,8,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334152 : Forces 13 101 13 [2,1,12,7,11,6,8,0,10,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step396531 : Forces 13 101 14 [2,1,0,7,11,6,8,12,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396532 : Forces 13 101 14 [2,1,13,7,11,6,8,12,10,0,5,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step396533 : Forces 13 101 14 [2,1,0,7,11,6,8,12,10,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step334153 : Forces 13 101 13 [2,1,0,7,11,6,8,12,10,0,5,4] [] Required := by
  refine splitGap ?_ step396531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334154 : Forces 13 101 13 [2,1,0,7,11,6,8,0,10,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step238781 : Forces 13 101 12 [2,1,0,7,11,6,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step334151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334153⟩, True.intro⟩, step334154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334155 : Forces 13 101 13 [2,1,0,7,0,6,8,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334156 : Forces 13 101 13 [2,1,12,7,0,6,8,11,10,0,5,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step334157 : Forces 13 101 13 [2,1,0,7,12,6,8,11,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step334158 : Forces 13 101 13 [2,1,0,7,0,6,8,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step238782 : Forces 13 101 12 [2,1,0,7,0,6,8,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step334155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334156⟩, True.intro⟩, step334157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334159 : Forces 13 101 13 [2,1,0,7,0,6,8,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step334160 : Forces 13 101 13 [2,1,12,7,0,6,8,0,10,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step334161 : Forces 13 101 13 [2,1,0,7,12,6,8,0,10,11,5,4] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step334162 : Forces 13 101 13 [2,1,0,7,0,6,8,12,10,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step238783 : Forces 13 101 12 [2,1,0,7,0,6,8,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step334159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334160⟩, True.intro⟩, step334161⟩, True.intro⟩, True.intro⟩, step334162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156833 : Forces 13 101 11 [2,1,0,7,0,6,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step238779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238780⟩, True.intro⟩, step238781⟩, True.intro⟩, True.intro⟩, step238782⟩, True.intro⟩, step238783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238784 : Forces 13 101 12 [2,1,0,7,0,6,8,0,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step238785 : Forces 13 101 12 [2,1,11,7,0,6,8,0,0,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step334163 : Forces 13 101 13 [2,1,0,7,11,6,8,0,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step334164 : Forces 13 101 13 [2,1,12,7,11,6,8,0,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step396534 : Forces 13 101 14 [2,1,0,7,11,6,8,12,0,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396535 : Forces 13 101 14 [2,1,13,7,11,6,8,12,0,10,5,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step396536 : Forces 13 101 14 [2,1,0,7,11,6,8,12,13,10,5,4] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step334165 : Forces 13 101 13 [2,1,0,7,11,6,8,12,0,10,5,4] [] Required := by
  refine splitGap ?_ step396534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396537 : Forces 13 101 14 [2,1,0,7,11,6,8,0,12,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step396538 : Forces 13 101 14 [2,1,13,7,11,6,8,0,12,10,5,4] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step396539 : Forces 13 101 14 [2,1,0,7,11,6,8,13,12,10,5,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step334166 : Forces 13 101 13 [2,1,0,7,11,6,8,0,12,10,5,4] [] Required := by
  refine splitGap ?_ step396537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238786 : Forces 13 101 12 [2,1,0,7,11,6,8,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step334163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334165⟩, step334166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238787 : Forces 13 101 12 [2,1,0,7,0,6,8,11,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step334167 : Forces 13 101 13 [2,1,0,7,0,6,8,0,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step334168 : Forces 13 101 13 [2,1,12,7,0,6,8,0,11,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step334169 : Forces 13 101 13 [2,1,0,7,12,6,8,0,11,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step334170 : Forces 13 101 13 [2,1,0,7,0,6,8,12,11,10,5,4] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step238788 : Forces 13 101 12 [2,1,0,7,0,6,8,0,11,10,5,4] [] Required := by
  refine splitGap ?_ step334167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334168⟩, True.intro⟩, step334169⟩, True.intro⟩, True.intro⟩, step334170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156834 : Forces 13 101 11 [2,1,0,7,0,6,8,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step238784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238785⟩, True.intro⟩, step238786⟩, True.intro⟩, True.intro⟩, step238787⟩, step238788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93654 : Forces 13 101 10 [2,1,0,7,0,6,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step156829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156830⟩, True.intro⟩, step156831⟩, True.intro⟩, True.intro⟩, step156832⟩, step156833⟩, step156834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45441 : Forces 13 101 9 [2,1,0,7,0,6,8,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93654
  decide +kernel

theorem step156835 : Forces 13 101 11 [2,1,0,7,0,6,0,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156836 : Forces 13 101 11 [2,1,10,7,0,6,0,8,0,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step238789 : Forces 13 101 12 [2,1,0,7,10,6,0,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step238790 : Forces 13 101 12 [2,1,11,7,10,6,0,8,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step238791 : Forces 13 101 12 [2,1,0,7,10,6,11,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step334171 : Forces 13 101 13 [2,1,0,7,10,6,0,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step334172 : Forces 13 101 13 [2,1,12,7,10,6,0,8,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step396540 : Forces 13 101 14 [2,1,0,7,10,6,12,8,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396541 : Forces 13 101 14 [2,1,13,7,10,6,12,8,11,0,5,4] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step396542 : Forces 13 101 14 [2,1,0,7,10,6,12,8,11,13,5,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step334173 : Forces 13 101 13 [2,1,0,7,10,6,12,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step396540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334174 : Forces 13 101 13 [2,1,0,7,10,6,0,8,11,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step238792 : Forces 13 101 12 [2,1,0,7,10,6,0,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step334171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334173⟩, True.intro⟩, True.intro⟩, step334174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238793 : Forces 13 101 12 [2,1,0,7,10,6,0,8,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156837 : Forces 13 101 11 [2,1,0,7,10,6,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step238789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238791⟩, True.intro⟩, step238792⟩, step238793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238794 : Forces 13 101 12 [2,1,0,7,0,6,10,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step238795 : Forces 13 101 12 [2,1,11,7,0,6,10,8,0,0,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step238796 : Forces 13 101 12 [2,1,0,7,11,6,10,8,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step334175 : Forces 13 101 13 [2,1,0,7,0,6,10,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334176 : Forces 13 101 13 [2,1,12,7,0,6,10,8,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step334177 : Forces 13 101 13 [2,1,0,7,12,6,10,8,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step396543 : Forces 13 101 14 [2,1,0,7,0,6,10,8,11,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step396544 : Forces 13 101 14 [2,1,13,7,0,6,10,8,11,12,5,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step396545 : Forces 13 101 14 [2,1,0,7,13,6,10,8,11,12,5,4] [] Required := by
  refine collision 3 7 7 11 36 ?_
  decide +kernel

theorem step334178 : Forces 13 101 13 [2,1,0,7,0,6,10,8,11,12,5,4] [] Required := by
  refine splitGap ?_ step396543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396544⟩, True.intro⟩, step396545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238797 : Forces 13 101 12 [2,1,0,7,0,6,10,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step334175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334176⟩, True.intro⟩, step334177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238798 : Forces 13 101 12 [2,1,0,7,0,6,10,8,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step156838 : Forces 13 101 11 [2,1,0,7,0,6,10,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step238794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238795⟩, True.intro⟩, step238796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238797⟩, step238798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238799 : Forces 13 101 12 [2,1,0,7,0,6,0,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238800 : Forces 13 101 12 [2,1,11,7,0,6,0,8,10,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step238801 : Forces 13 101 12 [2,1,0,7,11,6,0,8,10,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step334179 : Forces 13 101 13 [2,1,0,7,0,6,11,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334180 : Forces 13 101 13 [2,1,12,7,0,6,11,8,10,0,5,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step334181 : Forces 13 101 13 [2,1,0,7,12,6,11,8,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step334182 : Forces 13 101 13 [2,1,0,7,0,6,11,8,10,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step238802 : Forces 13 101 12 [2,1,0,7,0,6,11,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step334179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334180⟩, True.intro⟩, step334181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334183 : Forces 13 101 13 [2,1,0,7,0,6,0,8,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step334184 : Forces 13 101 13 [2,1,12,7,0,6,0,8,10,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step334185 : Forces 13 101 13 [2,1,0,7,12,6,0,8,10,11,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step334186 : Forces 13 101 13 [2,1,0,7,0,6,12,8,10,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step238803 : Forces 13 101 12 [2,1,0,7,0,6,0,8,10,11,5,4] [] Required := by
  refine splitGap ?_ step334183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334184⟩, True.intro⟩, step334185⟩, True.intro⟩, step334186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156839 : Forces 13 101 11 [2,1,0,7,0,6,0,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step238799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238800⟩, True.intro⟩, step238801⟩, True.intro⟩, step238802⟩, True.intro⟩, True.intro⟩, step238803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238804 : Forces 13 101 12 [2,1,0,7,0,6,0,8,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238805 : Forces 13 101 12 [2,1,11,7,0,6,0,8,0,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step334187 : Forces 13 101 13 [2,1,0,7,11,6,0,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step334188 : Forces 13 101 13 [2,1,12,7,11,6,0,8,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step334189 : Forces 13 101 13 [2,1,0,7,11,6,12,8,0,10,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step396546 : Forces 13 101 14 [2,1,0,7,11,6,0,8,12,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step396547 : Forces 13 101 14 [2,1,13,7,11,6,0,8,12,10,5,4] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step396548 : Forces 13 101 14 [2,1,0,7,11,6,13,8,12,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step334190 : Forces 13 101 13 [2,1,0,7,11,6,0,8,12,10,5,4] [] Required := by
  refine splitGap ?_ step396546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238806 : Forces 13 101 12 [2,1,0,7,11,6,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step334187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334189⟩, True.intro⟩, step334190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238807 : Forces 13 101 12 [2,1,0,7,0,6,11,8,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step238808 : Forces 13 101 12 [2,1,0,7,0,6,0,8,11,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step156840 : Forces 13 101 11 [2,1,0,7,0,6,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step238804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238805⟩, True.intro⟩, step238806⟩, True.intro⟩, step238807⟩, True.intro⟩, step238808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93655 : Forces 13 101 10 [2,1,0,7,0,6,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step156835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156836⟩, True.intro⟩, step156837⟩, True.intro⟩, step156838⟩, True.intro⟩, step156839⟩, step156840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45442 : Forces 13 101 9 [2,1,0,7,0,6,0,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93655
  decide +kernel

theorem step156841 : Forces 13 101 11 [2,1,0,7,0,6,0,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156842 : Forces 13 101 11 [2,1,10,7,0,6,0,0,8,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step238809 : Forces 13 101 12 [2,1,0,7,10,6,0,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step238810 : Forces 13 101 12 [2,1,11,7,10,6,0,0,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step238811 : Forces 13 101 12 [2,1,0,7,10,6,11,0,8,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step334191 : Forces 13 101 13 [2,1,0,7,10,6,0,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step334192 : Forces 13 101 13 [2,1,12,7,10,6,0,11,8,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step334193 : Forces 13 101 13 [2,1,0,7,10,6,12,11,8,0,5,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step334194 : Forces 13 101 13 [2,1,0,7,10,6,0,11,8,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step238812 : Forces 13 101 12 [2,1,0,7,10,6,0,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step334191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334193⟩, True.intro⟩, True.intro⟩, step334194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238813 : Forces 13 101 12 [2,1,0,7,10,6,0,0,8,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156843 : Forces 13 101 11 [2,1,0,7,10,6,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step238809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238811⟩, step238812⟩, True.intro⟩, step238813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238814 : Forces 13 101 12 [2,1,0,7,0,6,10,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step238815 : Forces 13 101 12 [2,1,11,7,0,6,10,0,8,0,5,4] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step334195 : Forces 13 101 13 [2,1,0,7,11,6,10,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334196 : Forces 13 101 13 [2,1,12,7,11,6,10,0,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step396549 : Forces 13 101 14 [2,1,0,7,11,6,10,12,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396550 : Forces 13 101 14 [2,1,13,7,11,6,10,12,8,0,5,4] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step396551 : Forces 13 101 14 [2,1,0,7,11,6,10,12,8,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step334197 : Forces 13 101 13 [2,1,0,7,11,6,10,12,8,0,5,4] [] Required := by
  refine splitGap ?_ step396549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334198 : Forces 13 101 13 [2,1,0,7,11,6,10,0,8,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step238816 : Forces 13 101 12 [2,1,0,7,11,6,10,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step334195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334197⟩, True.intro⟩, step334198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334199 : Forces 13 101 13 [2,1,0,7,0,6,10,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334200 : Forces 13 101 13 [2,1,12,7,0,6,10,11,8,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step334201 : Forces 13 101 13 [2,1,0,7,12,6,10,11,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step334202 : Forces 13 101 13 [2,1,0,7,0,6,10,11,8,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step238817 : Forces 13 101 12 [2,1,0,7,0,6,10,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step334199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334200⟩, True.intro⟩, step334201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238818 : Forces 13 101 12 [2,1,0,7,0,6,10,0,8,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step156844 : Forces 13 101 11 [2,1,0,7,0,6,10,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step238814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238815⟩, True.intro⟩, step238816⟩, True.intro⟩, True.intro⟩, step238817⟩, True.intro⟩, step238818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238819 : Forces 13 101 12 [2,1,0,7,0,6,0,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238820 : Forces 13 101 12 [2,1,11,7,0,6,0,10,8,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step238821 : Forces 13 101 12 [2,1,0,7,11,6,0,10,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step334203 : Forces 13 101 13 [2,1,0,7,0,6,11,10,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334204 : Forces 13 101 13 [2,1,12,7,0,6,11,10,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x192d491e3148),(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step334205 : Forces 13 101 13 [2,1,0,7,12,6,11,10,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step334206 : Forces 13 101 13 [2,1,0,7,0,6,11,10,8,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step238822 : Forces 13 101 12 [2,1,0,7,0,6,11,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step334203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334204⟩, True.intro⟩, step334205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238823 : Forces 13 101 12 [2,1,0,7,0,6,0,10,8,11,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step156845 : Forces 13 101 11 [2,1,0,7,0,6,0,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step238819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238820⟩, True.intro⟩, step238821⟩, True.intro⟩, step238822⟩, True.intro⟩, True.intro⟩, step238823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238824 : Forces 13 101 12 [2,1,0,7,0,6,0,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238825 : Forces 13 101 12 [2,1,11,7,0,6,0,0,8,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step238826 : Forces 13 101 12 [2,1,0,7,11,6,0,0,8,10,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step238827 : Forces 13 101 12 [2,1,0,7,0,6,11,0,8,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step238828 : Forces 13 101 12 [2,1,0,7,0,6,0,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step156846 : Forces 13 101 11 [2,1,0,7,0,6,0,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step238824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238825⟩, True.intro⟩, step238826⟩, True.intro⟩, step238827⟩, step238828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93656 : Forces 13 101 10 [2,1,0,7,0,6,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step156841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156842⟩, True.intro⟩, step156843⟩, True.intro⟩, step156844⟩, step156845⟩, True.intro⟩, step156846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45443 : Forces 13 101 9 [2,1,0,7,0,6,0,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93656
  decide +kernel

theorem step156847 : Forces 13 101 11 [2,1,0,7,0,6,0,0,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156848 : Forces 13 101 11 [2,1,10,7,0,6,0,0,0,8,5,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step156849 : Forces 13 101 11 [2,1,0,7,10,6,0,0,0,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step238829 : Forces 13 101 12 [2,1,0,7,0,6,10,0,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step238830 : Forces 13 101 12 [2,1,11,7,0,6,10,0,0,8,5,4] [] Required := by
  refine priced 2 [(1,p 0x4d12107162948)] ?_
  decide +kernel

theorem step238831 : Forces 13 101 12 [2,1,0,7,11,6,10,0,0,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step334207 : Forces 13 101 13 [2,1,0,7,0,6,10,11,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step334208 : Forces 13 101 13 [2,1,12,7,0,6,10,11,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429288 : Forces 13 101 15 [2,1,0,7,12,6,10,11,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429289 : Forces 13 101 15 [2,1,14,7,12,6,10,11,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429290 : Forces 13 101 15 [2,1,0,7,12,6,10,11,14,8,5,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step396552 : Forces 13 101 14 [2,1,0,7,12,6,10,11,0,8,5,4] [] Required := by
  refine splitGap ?_ step429288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334209 : Forces 13 101 13 [2,1,0,7,12,6,10,11,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step396552
  decide +kernel

theorem step334210 : Forces 13 101 13 [2,1,0,7,0,6,10,11,12,8,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step238832 : Forces 13 101 12 [2,1,0,7,0,6,10,11,0,8,5,4] [] Required := by
  refine splitGap ?_ step334207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334208⟩, True.intro⟩, step334209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238833 : Forces 13 101 12 [2,1,0,7,0,6,10,0,11,8,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step156850 : Forces 13 101 11 [2,1,0,7,0,6,10,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step238829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238830⟩, True.intro⟩, step238831⟩, True.intro⟩, True.intro⟩, step238832⟩, step238833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238834 : Forces 13 101 12 [2,1,0,7,0,6,0,10,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238835 : Forces 13 101 12 [2,1,11,7,0,6,0,10,0,8,5,4] [] Required := by
  refine priced 3 [(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step238836 : Forces 13 101 12 [2,1,0,7,11,6,0,10,0,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step238837 : Forces 13 101 12 [2,1,0,7,0,6,11,10,0,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step238838 : Forces 13 101 12 [2,1,0,7,0,6,0,10,11,8,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step156851 : Forces 13 101 11 [2,1,0,7,0,6,0,10,0,8,5,4] [] Required := by
  refine splitGap ?_ step238834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238835⟩, True.intro⟩, step238836⟩, True.intro⟩, step238837⟩, True.intro⟩, step238838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156852 : Forces 13 101 11 [2,1,0,7,0,6,0,0,10,8,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x55120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step93657 : Forces 13 101 10 [2,1,0,7,0,6,0,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step156847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156848⟩, True.intro⟩, step156849⟩, True.intro⟩, step156850⟩, step156851⟩, step156852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45444 : Forces 13 101 9 [2,1,0,7,0,6,0,0,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step93657
  decide +kernel

theorem step20050 : Forces 13 101 8 [2,1,0,7,0,6,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step45438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45439⟩, True.intro⟩, step45440⟩, True.intro⟩, step45441⟩, step45442⟩, step45443⟩, step45444⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
