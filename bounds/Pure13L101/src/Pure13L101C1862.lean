import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step93844 : Forces 13 101 10 [3,1,0,6,0,8,0,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93845 : Forces 13 101 10 [3,1,9,6,0,8,0,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step93846 : Forces 13 101 10 [3,1,0,6,9,8,0,0,0,0,2,5] [] Required := by
  refine priced 9999 [(370,p 0x32cb2992730839439c82c518828c2),(741,p 0x32cae990730839439c82c518828c2),(370,p 0x2e9a239ce)] ?_
  decide +kernel

theorem step157593 : Forces 13 101 11 [3,1,0,6,0,8,9,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step157594 : Forces 13 101 11 [3,1,10,6,0,8,9,0,0,0,2,5] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step240275 : Forces 13 101 12 [3,1,0,6,10,8,9,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step240276 : Forces 13 101 12 [3,1,11,6,10,8,9,0,0,0,2,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step335767 : Forces 13 101 13 [3,1,0,6,10,8,9,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step335768 : Forces 13 101 13 [3,1,12,6,10,8,9,11,0,0,2,5] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step397188 : Forces 13 101 14 [3,1,0,6,10,8,9,11,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397189 : Forces 13 101 14 [3,1,13,6,10,8,9,11,12,0,2,5] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step397190 : Forces 13 101 14 [3,1,0,6,10,8,9,11,12,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step335769 : Forces 13 101 13 [3,1,0,6,10,8,9,11,12,0,2,5] [] Required := by
  refine splitGap ?_ step397188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397191 : Forces 13 101 14 [3,1,0,6,10,8,9,11,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397192 : Forces 13 101 14 [3,1,13,6,10,8,9,11,0,12,2,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step397193 : Forces 13 101 14 [3,1,0,6,10,8,9,11,13,12,2,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step335770 : Forces 13 101 13 [3,1,0,6,10,8,9,11,0,12,2,5] [] Required := by
  refine splitGap ?_ step397191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240277 : Forces 13 101 12 [3,1,0,6,10,8,9,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step335767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335769⟩, step335770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335771 : Forces 13 101 13 [3,1,0,6,10,8,9,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335772 : Forces 13 101 13 [3,1,12,6,10,8,9,0,11,0,2,5] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step397194 : Forces 13 101 14 [3,1,0,6,10,8,9,12,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397195 : Forces 13 101 14 [3,1,13,6,10,8,9,12,11,0,2,5] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step397196 : Forces 13 101 14 [3,1,0,6,10,8,9,12,11,13,2,5] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step335773 : Forces 13 101 13 [3,1,0,6,10,8,9,12,11,0,2,5] [] Required := by
  refine splitGap ?_ step397194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335774 : Forces 13 101 13 [3,1,0,6,10,8,9,0,11,12,2,5] [] Required := by
  refine priced 6 [(1,p 0x4c941c420c24418820c2)] ?_
  decide +kernel

theorem step240278 : Forces 13 101 12 [3,1,0,6,10,8,9,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step335771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335773⟩, True.intro⟩, step335774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240279 : Forces 13 101 12 [3,1,0,6,10,8,9,0,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step157595 : Forces 13 101 11 [3,1,0,6,10,8,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step240275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240277⟩, step240278⟩, step240279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240280 : Forces 13 101 12 [3,1,0,6,0,8,9,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step240281 : Forces 13 101 12 [3,1,11,6,0,8,9,10,0,0,2,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step240282 : Forces 13 101 12 [3,1,0,6,11,8,9,10,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step335775 : Forces 13 101 13 [3,1,0,6,0,8,9,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335776 : Forces 13 101 13 [3,1,12,6,0,8,9,10,11,0,2,5] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step397197 : Forces 13 101 14 [3,1,0,6,12,8,9,10,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397198 : Forces 13 101 14 [3,1,13,6,12,8,9,10,11,0,2,5] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step397199 : Forces 13 101 14 [3,1,0,6,12,8,9,10,11,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step335777 : Forces 13 101 13 [3,1,0,6,12,8,9,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step397197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335778 : Forces 13 101 13 [3,1,0,6,0,8,9,10,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240283 : Forces 13 101 12 [3,1,0,6,0,8,9,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step335775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335776⟩, True.intro⟩, step335777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335779 : Forces 13 101 13 [3,1,0,6,0,8,9,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step335780 : Forces 13 101 13 [3,1,12,6,0,8,9,10,0,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step335781 : Forces 13 101 13 [3,1,0,6,12,8,9,10,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step335782 : Forces 13 101 13 [3,1,0,6,0,8,9,10,12,11,2,5] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step240284 : Forces 13 101 12 [3,1,0,6,0,8,9,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step335779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335780⟩, True.intro⟩, step335781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157596 : Forces 13 101 11 [3,1,0,6,0,8,9,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step240280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240281⟩, True.intro⟩, step240282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240283⟩, step240284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240285 : Forces 13 101 12 [3,1,0,6,0,8,9,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step240286 : Forces 13 101 12 [3,1,11,6,0,8,9,0,10,0,2,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step240287 : Forces 13 101 12 [3,1,0,6,11,8,9,0,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step335783 : Forces 13 101 13 [3,1,0,6,0,8,9,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335784 : Forces 13 101 13 [3,1,12,6,0,8,9,11,10,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step335785 : Forces 13 101 13 [3,1,0,6,12,8,9,11,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step335786 : Forces 13 101 13 [3,1,0,6,0,8,9,11,10,12,2,5] [] Required := by
  refine priced 10000 [(667,p 0x2239482c518828c2),(666,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step240288 : Forces 13 101 12 [3,1,0,6,0,8,9,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step335783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335784⟩, True.intro⟩, step335785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240289 : Forces 13 101 12 [3,1,0,6,0,8,9,0,10,11,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step157597 : Forces 13 101 11 [3,1,0,6,0,8,9,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step240285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240286⟩, True.intro⟩, step240287⟩, True.intro⟩, True.intro⟩, step240288⟩, True.intro⟩, step240289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157598 : Forces 13 101 11 [3,1,0,6,0,8,9,0,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step93847 : Forces 13 101 10 [3,1,0,6,0,8,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step157593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157594⟩, True.intro⟩, step157595⟩, True.intro⟩, True.intro⟩, step157596⟩, step157597⟩, step157598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157599 : Forces 13 101 11 [3,1,0,6,0,8,0,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157600 : Forces 13 101 11 [3,1,10,6,0,8,0,9,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step240290 : Forces 13 101 12 [3,1,0,6,10,8,0,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step240291 : Forces 13 101 12 [3,1,11,6,10,8,0,9,0,0,2,5] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step335787 : Forces 13 101 13 [3,1,0,6,10,8,11,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step335788 : Forces 13 101 13 [3,1,12,6,10,8,11,9,0,0,2,5] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step335789 : Forces 13 101 13 [3,1,0,6,10,8,11,9,12,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step335790 : Forces 13 101 13 [3,1,0,6,10,8,11,9,0,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step240292 : Forces 13 101 12 [3,1,0,6,10,8,11,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step335787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335789⟩, step335790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240293 : Forces 13 101 12 [3,1,0,6,10,8,0,9,11,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step240294 : Forces 13 101 12 [3,1,0,6,10,8,0,9,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step157601 : Forces 13 101 11 [3,1,0,6,10,8,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step240290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240292⟩, True.intro⟩, step240293⟩, step240294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240295 : Forces 13 101 12 [3,1,0,6,0,8,10,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step240296 : Forces 13 101 12 [3,1,11,6,0,8,10,9,0,0,2,5] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step240297 : Forces 13 101 12 [3,1,0,6,11,8,10,9,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step335791 : Forces 13 101 13 [3,1,0,6,0,8,10,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335792 : Forces 13 101 13 [3,1,12,6,0,8,10,9,11,0,2,5] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step335793 : Forces 13 101 13 [3,1,0,6,12,8,10,9,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step335794 : Forces 13 101 13 [3,1,0,6,0,8,10,9,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240298 : Forces 13 101 12 [3,1,0,6,0,8,10,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step335791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335792⟩, True.intro⟩, step335793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240299 : Forces 13 101 12 [3,1,0,6,0,8,10,9,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step157602 : Forces 13 101 11 [3,1,0,6,0,8,10,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step240295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240296⟩, True.intro⟩, step240297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240298⟩, step240299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240300 : Forces 13 101 12 [3,1,0,6,0,8,0,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240301 : Forces 13 101 12 [3,1,11,6,0,8,0,9,10,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step240302 : Forces 13 101 12 [3,1,0,6,11,8,0,9,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step240303 : Forces 13 101 12 [3,1,0,6,0,8,11,9,10,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step240304 : Forces 13 101 12 [3,1,0,6,0,8,0,9,10,11,2,5] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step157603 : Forces 13 101 11 [3,1,0,6,0,8,0,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step240300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240301⟩, True.intro⟩, step240302⟩, True.intro⟩, step240303⟩, True.intro⟩, True.intro⟩, step240304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240305 : Forces 13 101 12 [3,1,0,6,0,8,0,9,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240306 : Forces 13 101 12 [3,1,11,6,0,8,0,9,0,10,2,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step240307 : Forces 13 101 12 [3,1,0,6,11,8,0,9,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step397200 : Forces 13 101 14 [3,1,0,6,0,8,11,9,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step397201 : Forces 13 101 14 [3,1,13,6,0,8,11,9,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step397202 : Forces 13 101 14 [3,1,0,6,13,8,11,9,0,10,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step397203 : Forces 13 101 14 [3,1,0,6,0,8,11,9,13,10,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step335795 : Forces 13 101 13 [3,1,0,6,0,8,11,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step397200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397201⟩, True.intro⟩, step397202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240308 : Forces 13 101 12 [3,1,0,6,0,8,11,9,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step335795
  decide +kernel

theorem step240309 : Forces 13 101 12 [3,1,0,6,0,8,0,9,11,10,2,5] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step157604 : Forces 13 101 11 [3,1,0,6,0,8,0,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step240305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240306⟩, True.intro⟩, step240307⟩, True.intro⟩, step240308⟩, True.intro⟩, step240309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93848 : Forces 13 101 10 [3,1,0,6,0,8,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step157599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157600⟩, True.intro⟩, step157601⟩, True.intro⟩, step157602⟩, True.intro⟩, step157603⟩, step157604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157605 : Forces 13 101 11 [3,1,0,6,0,8,0,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157606 : Forces 13 101 11 [3,1,10,6,0,8,0,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step157607 : Forces 13 101 11 [3,1,0,6,10,8,0,0,9,0,2,5] [] Required := by
  refine priced 17 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0x1931492e990730739439c82c518820c2)] ?_
  decide +kernel

theorem step240310 : Forces 13 101 12 [3,1,0,6,0,8,10,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step240311 : Forces 13 101 12 [3,1,11,6,0,8,10,0,9,0,2,5] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step335796 : Forces 13 101 13 [3,1,0,6,11,8,10,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335797 : Forces 13 101 13 [3,1,12,6,11,8,10,0,9,0,2,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step397204 : Forces 13 101 14 [3,1,0,6,11,8,10,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397205 : Forces 13 101 14 [3,1,13,6,11,8,10,12,9,0,2,5] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step397206 : Forces 13 101 14 [3,1,0,6,11,8,10,12,9,13,2,5] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step335798 : Forces 13 101 13 [3,1,0,6,11,8,10,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step397204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335799 : Forces 13 101 13 [3,1,0,6,11,8,10,0,9,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step240312 : Forces 13 101 12 [3,1,0,6,11,8,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step335796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335798⟩, True.intro⟩, step335799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335800 : Forces 13 101 13 [3,1,0,6,0,8,10,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335801 : Forces 13 101 13 [3,1,12,6,0,8,10,11,9,0,2,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step335802 : Forces 13 101 13 [3,1,0,6,12,8,10,11,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step335803 : Forces 13 101 13 [3,1,0,6,0,8,10,11,9,12,2,5] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step240313 : Forces 13 101 12 [3,1,0,6,0,8,10,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step335800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335801⟩, True.intro⟩, step335802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240314 : Forces 13 101 12 [3,1,0,6,0,8,10,0,9,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step157608 : Forces 13 101 11 [3,1,0,6,0,8,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step240310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240311⟩, True.intro⟩, step240312⟩, True.intro⟩, True.intro⟩, step240313⟩, True.intro⟩, step240314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240315 : Forces 13 101 12 [3,1,0,6,0,8,0,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240316 : Forces 13 101 12 [3,1,11,6,0,8,0,10,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step240317 : Forces 13 101 12 [3,1,0,6,11,8,0,10,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step240318 : Forces 13 101 12 [3,1,0,6,0,8,11,10,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step240319 : Forces 13 101 12 [3,1,0,6,0,8,0,10,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157609 : Forces 13 101 11 [3,1,0,6,0,8,0,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step240315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240316⟩, True.intro⟩, step240317⟩, True.intro⟩, step240318⟩, True.intro⟩, True.intro⟩, step240319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157610 : Forces 13 101 11 [3,1,0,6,0,8,0,0,9,10,2,5] [] Required := by
  refine priced 10002 [(556,p 0x5d320e61e314824418820c2),(1111,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step93849 : Forces 13 101 10 [3,1,0,6,0,8,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step157605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157606⟩, True.intro⟩, step157607⟩, True.intro⟩, step157608⟩, step157609⟩, True.intro⟩, step157610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93850 : Forces 13 101 10 [3,1,0,6,0,8,0,0,0,9,2,5] [] Required := by
  refine priced 10002 [(417,p 0x195d320e61e314824418820c2),(416,p 0x194d320e61e314824418820c2),(834,p 0x174d11ce61a314824418820c2),(833,p 0x1344739c294a),(1667,p 0x44739c294a)] ?_
  decide +kernel

theorem step45768 : Forces 13 101 9 [3,1,0,6,0,8,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step93844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93845⟩, True.intro⟩, step93846⟩, True.intro⟩, step93847⟩, step93848⟩, step93849⟩, step93850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93851 : Forces 13 101 10 [3,1,0,6,0,0,8,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step93852 : Forces 13 101 10 [3,1,9,6,0,0,8,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step93853 : Forces 13 101 10 [3,1,0,6,9,0,8,0,0,0,2,5] [] Required := by
  refine priced 9999 [(370,p 0x32cb24a0e4c831439882c518828c2),(741,p 0x32cae4a0e44831439882c518828c2),(370,p 0x174c8420318c)] ?_
  decide +kernel

theorem step157611 : Forces 13 101 11 [3,1,0,6,0,9,8,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step157612 : Forces 13 101 11 [3,1,10,6,0,9,8,0,0,0,2,5] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step240320 : Forces 13 101 12 [3,1,0,6,10,9,8,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step240321 : Forces 13 101 12 [3,1,11,6,10,9,8,0,0,0,2,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step240322 : Forces 13 101 12 [3,1,0,6,10,9,8,11,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step335804 : Forces 13 101 13 [3,1,0,6,10,9,8,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335805 : Forces 13 101 13 [3,1,12,6,10,9,8,0,11,0,2,5] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step397207 : Forces 13 101 14 [3,1,0,6,10,9,8,12,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397208 : Forces 13 101 14 [3,1,13,6,10,9,8,12,11,0,2,5] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step397209 : Forces 13 101 14 [3,1,0,6,10,9,8,12,11,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step335806 : Forces 13 101 13 [3,1,0,6,10,9,8,12,11,0,2,5] [] Required := by
  refine splitGap ?_ step397207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335807 : Forces 13 101 13 [3,1,0,6,10,9,8,0,11,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step240323 : Forces 13 101 12 [3,1,0,6,10,9,8,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step335804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335806⟩, True.intro⟩, step335807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335808 : Forces 13 101 13 [3,1,0,6,10,9,8,0,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step335809 : Forces 13 101 13 [3,1,12,6,10,9,8,0,0,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step429599 : Forces 13 101 15 [3,1,0,6,10,9,8,12,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429600 : Forces 13 101 15 [3,1,14,6,10,9,8,12,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step429601 : Forces 13 101 15 [3,1,0,6,10,9,8,12,14,11,2,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step397210 : Forces 13 101 14 [3,1,0,6,10,9,8,12,0,11,2,5] [] Required := by
  refine splitGap ?_ step429599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335810 : Forces 13 101 13 [3,1,0,6,10,9,8,12,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step397210
  decide +kernel

theorem step335811 : Forces 13 101 13 [3,1,0,6,10,9,8,0,12,11,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step240324 : Forces 13 101 12 [3,1,0,6,10,9,8,0,0,11,2,5] [] Required := by
  refine splitGap ?_ step335808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335810⟩, step335811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157613 : Forces 13 101 11 [3,1,0,6,10,9,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step240320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240322⟩, step240323⟩, step240324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240325 : Forces 13 101 12 [3,1,0,6,0,9,8,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step240326 : Forces 13 101 12 [3,1,11,6,0,9,8,10,0,0,2,5] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step240327 : Forces 13 101 12 [3,1,0,6,11,9,8,10,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step335812 : Forces 13 101 13 [3,1,0,6,0,9,8,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335813 : Forces 13 101 13 [3,1,12,6,0,9,8,10,11,0,2,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step335814 : Forces 13 101 13 [3,1,0,6,12,9,8,10,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step335815 : Forces 13 101 13 [3,1,0,6,0,9,8,10,11,12,2,5] [] Required := by
  refine priced 10000 [(667,p 0x2239482c518828c2),(666,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step240328 : Forces 13 101 12 [3,1,0,6,0,9,8,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step335812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335813⟩, True.intro⟩, step335814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240329 : Forces 13 101 12 [3,1,0,6,0,9,8,10,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step157614 : Forces 13 101 11 [3,1,0,6,0,9,8,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step240325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240326⟩, True.intro⟩, step240327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240328⟩, step240329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240330 : Forces 13 101 12 [3,1,0,6,0,9,8,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step240331 : Forces 13 101 12 [3,1,11,6,0,9,8,0,10,0,2,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step240332 : Forces 13 101 12 [3,1,0,6,11,9,8,0,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step335816 : Forces 13 101 13 [3,1,0,6,0,9,8,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335817 : Forces 13 101 13 [3,1,12,6,0,9,8,11,10,0,2,5] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step335818 : Forces 13 101 13 [3,1,0,6,12,9,8,11,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step335819 : Forces 13 101 13 [3,1,0,6,0,9,8,11,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240333 : Forces 13 101 12 [3,1,0,6,0,9,8,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step335816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335817⟩, True.intro⟩, step335818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240334 : Forces 13 101 12 [3,1,0,6,0,9,8,0,10,11,2,5] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step157615 : Forces 13 101 11 [3,1,0,6,0,9,8,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step240330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240331⟩, True.intro⟩, step240332⟩, True.intro⟩, True.intro⟩, step240333⟩, True.intro⟩, step240334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157616 : Forces 13 101 11 [3,1,0,6,0,9,8,0,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step93854 : Forces 13 101 10 [3,1,0,6,0,9,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step157611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157612⟩, True.intro⟩, step157613⟩, True.intro⟩, True.intro⟩, step157614⟩, step157615⟩, step157616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157617 : Forces 13 101 11 [3,1,0,6,0,0,8,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step157618 : Forces 13 101 11 [3,1,10,6,0,0,8,9,0,0,2,5] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step240335 : Forces 13 101 12 [3,1,0,6,10,0,8,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step240336 : Forces 13 101 12 [3,1,11,6,10,0,8,9,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step335820 : Forces 13 101 13 [3,1,0,6,10,11,8,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step335821 : Forces 13 101 13 [3,1,12,6,10,11,8,9,0,0,2,5] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step335822 : Forces 13 101 13 [3,1,0,6,10,11,8,9,12,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step335823 : Forces 13 101 13 [3,1,0,6,10,11,8,9,0,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step240337 : Forces 13 101 12 [3,1,0,6,10,11,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step335820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335822⟩, step335823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240338 : Forces 13 101 12 [3,1,0,6,10,0,8,9,11,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step335824 : Forces 13 101 13 [3,1,0,6,10,0,8,9,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step335825 : Forces 13 101 13 [3,1,12,6,10,0,8,9,0,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step429602 : Forces 13 101 15 [3,1,0,6,10,12,8,9,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429603 : Forces 13 101 15 [3,1,14,6,10,12,8,9,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step429604 : Forces 13 101 15 [3,1,0,6,10,12,8,9,14,11,2,5] [] Required := by
  refine collision 3 7 7 11 36 ?_
  decide +kernel

theorem step397211 : Forces 13 101 14 [3,1,0,6,10,12,8,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step429602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335826 : Forces 13 101 13 [3,1,0,6,10,12,8,9,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step397211
  decide +kernel

theorem step335827 : Forces 13 101 13 [3,1,0,6,10,0,8,9,12,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step240339 : Forces 13 101 12 [3,1,0,6,10,0,8,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step335824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335825⟩, True.intro⟩, True.intro⟩, step335826⟩, True.intro⟩, True.intro⟩, step335827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157619 : Forces 13 101 11 [3,1,0,6,10,0,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step240335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240336⟩, True.intro⟩, True.intro⟩, step240337⟩, True.intro⟩, True.intro⟩, step240338⟩, step240339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240340 : Forces 13 101 12 [3,1,0,6,0,10,8,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step240341 : Forces 13 101 12 [3,1,11,6,0,10,8,9,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step240342 : Forces 13 101 12 [3,1,0,6,11,10,8,9,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step335828 : Forces 13 101 13 [3,1,0,6,0,10,8,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335829 : Forces 13 101 13 [3,1,12,6,0,10,8,9,11,0,2,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step335830 : Forces 13 101 13 [3,1,0,6,12,10,8,9,11,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step335831 : Forces 13 101 13 [3,1,0,6,0,10,8,9,11,12,2,5] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step240343 : Forces 13 101 12 [3,1,0,6,0,10,8,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step335828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335829⟩, True.intro⟩, step335830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240344 : Forces 13 101 12 [3,1,0,6,0,10,8,9,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step157620 : Forces 13 101 11 [3,1,0,6,0,10,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step240340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240341⟩, True.intro⟩, step240342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240343⟩, step240344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240345 : Forces 13 101 12 [3,1,0,6,0,0,8,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step240346 : Forces 13 101 12 [3,1,11,6,0,0,8,9,10,0,2,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step240347 : Forces 13 101 12 [3,1,0,6,11,0,8,9,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step240348 : Forces 13 101 12 [3,1,0,6,0,11,8,9,10,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step240349 : Forces 13 101 12 [3,1,0,6,0,0,8,9,10,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157621 : Forces 13 101 11 [3,1,0,6,0,0,8,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step240345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240346⟩, True.intro⟩, step240347⟩, step240348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157622 : Forces 13 101 11 [3,1,0,6,0,0,8,9,0,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step93855 : Forces 13 101 10 [3,1,0,6,0,0,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step157617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157618⟩, True.intro⟩, step157619⟩, step157620⟩, True.intro⟩, True.intro⟩, step157621⟩, step157622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157623 : Forces 13 101 11 [3,1,0,6,0,0,8,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step157624 : Forces 13 101 11 [3,1,10,6,0,0,8,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step157625 : Forces 13 101 11 [3,1,0,6,10,0,8,0,9,0,2,5] [] Required := by
  refine priced 17 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x1931492e4a0e44731439882c518820c2)] ?_
  decide +kernel

theorem step240350 : Forces 13 101 12 [3,1,0,6,0,10,8,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step240351 : Forces 13 101 12 [3,1,11,6,0,10,8,0,9,0,2,5] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step335832 : Forces 13 101 13 [3,1,0,6,11,10,8,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335833 : Forces 13 101 13 [3,1,12,6,11,10,8,0,9,0,2,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step335834 : Forces 13 101 13 [3,1,0,6,11,10,8,12,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step335835 : Forces 13 101 13 [3,1,0,6,11,10,8,0,9,12,2,5] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step240352 : Forces 13 101 12 [3,1,0,6,11,10,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step335832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335834⟩, True.intro⟩, step335835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335836 : Forces 13 101 13 [3,1,0,6,0,10,8,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335837 : Forces 13 101 13 [3,1,12,6,0,10,8,11,9,0,2,5] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step335838 : Forces 13 101 13 [3,1,0,6,12,10,8,11,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step335839 : Forces 13 101 13 [3,1,0,6,0,10,8,11,9,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240353 : Forces 13 101 12 [3,1,0,6,0,10,8,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step335836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335837⟩, True.intro⟩, step335838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240354 : Forces 13 101 12 [3,1,0,6,0,10,8,0,9,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step157626 : Forces 13 101 11 [3,1,0,6,0,10,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step240350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240351⟩, True.intro⟩, step240352⟩, True.intro⟩, True.intro⟩, step240353⟩, True.intro⟩, step240354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157627 : Forces 13 101 11 [3,1,0,6,0,0,8,10,9,0,2,5] [] Required := by
  refine priced 10000 [(417,p 0x19314918a40a51c9a239482c518828c2),(416,p 0xc98a48b52099e39482c518828c2),(417,p 0x64c52489e314824418820c2)] ?_
  decide +kernel

theorem step157628 : Forces 13 101 11 [3,1,0,6,0,0,8,0,9,10,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x54941c79e314824418820c2),(1666,p 0x21081a294a)] ?_
  decide +kernel

theorem step93856 : Forces 13 101 10 [3,1,0,6,0,0,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step157623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157624⟩, True.intro⟩, step157625⟩, step157626⟩, True.intro⟩, step157627⟩, True.intro⟩, step157628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93857 : Forces 13 101 10 [3,1,0,6,0,0,8,0,0,9,2,5] [] Required := by
  refine priced 10002 [(714,p 0x195c941c89e31482c518820c2),(715,p 0x194c941c89e314824418820c2),(1428,p 0x21081a294a)] ?_
  decide +kernel

theorem step45769 : Forces 13 101 9 [3,1,0,6,0,0,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step93851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93852⟩, True.intro⟩, step93853⟩, step93854⟩, True.intro⟩, step93855⟩, step93856⟩, step93857⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
