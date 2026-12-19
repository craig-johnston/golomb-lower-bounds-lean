import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step86965 : Forces 13 101 10 [1,6,0,4,8,0,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step86966 : Forces 13 101 10 [1,6,9,4,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step148622 : Forces 13 101 11 [1,6,0,4,8,9,0,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step148623 : Forces 13 101 11 [1,6,10,4,8,9,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step226284 : Forces 13 101 12 [1,6,0,4,8,9,10,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step226285 : Forces 13 101 12 [1,6,11,4,8,9,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step226286 : Forces 13 101 12 [1,6,0,4,8,9,10,11,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step387947 : Forces 13 101 14 [1,6,0,4,8,9,10,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step387948 : Forces 13 101 14 [1,6,13,4,8,9,10,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step424743 : Forces 13 101 15 [1,6,0,4,8,9,10,13,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424744 : Forces 13 101 15 [1,6,14,4,8,9,10,13,11,0,3,2] [] Required := by
  refine collision 1 4 7 9 24 ?_
  decide +kernel

theorem step424745 : Forces 13 101 15 [1,6,0,4,8,9,10,13,11,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step387949 : Forces 13 101 14 [1,6,0,4,8,9,10,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step424743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387950 : Forces 13 101 14 [1,6,0,4,8,9,10,0,11,13,3,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step319155 : Forces 13 101 13 [1,6,0,4,8,9,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step387947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387949⟩, True.intro⟩, step387950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226287 : Forces 13 101 12 [1,6,0,4,8,9,10,0,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step319155
  decide +kernel

theorem step387951 : Forces 13 101 14 [1,6,0,4,8,9,10,0,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step387952 : Forces 13 101 14 [1,6,13,4,8,9,10,0,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step441631 : Forces 13 101 16 [1,6,0,4,8,9,10,13,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441632 : Forces 13 101 16 [1,6,15,4,8,9,10,13,0,11,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step441633 : Forces 13 101 16 [1,6,0,4,8,9,10,13,15,11,3,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step424746 : Forces 13 101 15 [1,6,0,4,8,9,10,13,0,11,3,2] [] Required := by
  refine splitGap ?_ step441631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387953 : Forces 13 101 14 [1,6,0,4,8,9,10,13,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424746
  decide +kernel

theorem step387954 : Forces 13 101 14 [1,6,0,4,8,9,10,0,13,11,3,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step319156 : Forces 13 101 13 [1,6,0,4,8,9,10,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step387951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387953⟩, step387954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226288 : Forces 13 101 12 [1,6,0,4,8,9,10,0,0,11,3,2] [] Required := by
  refine advance 3 5 ?_ step319156
  decide +kernel

theorem step148624 : Forces 13 101 11 [1,6,0,4,8,9,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step226284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226286⟩, step226287⟩, step226288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226289 : Forces 13 101 12 [1,6,0,4,8,9,0,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step226290 : Forces 13 101 12 [1,6,11,4,8,9,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step226291 : Forces 13 101 12 [1,6,0,4,8,9,11,10,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step226292 : Forces 13 101 12 [1,6,0,4,8,9,0,10,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step387955 : Forces 13 101 14 [1,6,0,4,8,9,0,10,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step387956 : Forces 13 101 14 [1,6,13,4,8,9,0,10,0,11,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step441634 : Forces 13 101 16 [1,6,0,4,8,9,13,10,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441635 : Forces 13 101 16 [1,6,15,4,8,9,13,10,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step450827 : Forces 13 101 19 [1,6,0,4,8,9,13,10,15,11,3,2] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450828 : Forces 13 101 19 [1,6,18,4,8,9,13,10,15,11,3,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step450328 : Forces 13 101 18 [1,6,0,4,8,9,13,10,15,11,3,2] [] Required := by
  refine splitGap ?_ step450827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448428 : Forces 13 101 17 [1,6,0,4,8,9,13,10,15,11,3,2] [] Required := by
  refine advance 4 6 ?_ step450328
  decide +kernel

theorem step441636 : Forces 13 101 16 [1,6,0,4,8,9,13,10,15,11,3,2] [] Required := by
  refine advance 9 12 ?_ step448428
  decide +kernel

theorem step424747 : Forces 13 101 15 [1,6,0,4,8,9,13,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step441634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387957 : Forces 13 101 14 [1,6,0,4,8,9,13,10,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424747
  decide +kernel

theorem step441637 : Forces 13 101 16 [1,6,0,4,8,9,0,10,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step441638 : Forces 13 101 16 [1,6,15,4,8,9,0,10,13,11,3,2] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step441639 : Forces 13 101 16 [1,6,0,4,8,9,15,10,13,11,3,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step424748 : Forces 13 101 15 [1,6,0,4,8,9,0,10,13,11,3,2] [] Required := by
  refine splitGap ?_ step441637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387958 : Forces 13 101 14 [1,6,0,4,8,9,0,10,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424748
  decide +kernel

theorem step319157 : Forces 13 101 13 [1,6,0,4,8,9,0,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step387955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387957⟩, True.intro⟩, step387958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226293 : Forces 13 101 12 [1,6,0,4,8,9,0,10,0,11,3,2] [] Required := by
  refine advance 3 5 ?_ step319157
  decide +kernel

theorem step148625 : Forces 13 101 11 [1,6,0,4,8,9,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step226289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226291⟩, True.intro⟩, step226292⟩, step226293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226294 : Forces 13 101 12 [1,6,0,4,8,9,0,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step226295 : Forces 13 101 12 [1,6,11,4,8,9,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step387959 : Forces 13 101 14 [1,6,0,4,8,9,11,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step387960 : Forces 13 101 14 [1,6,13,4,8,9,11,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step424749 : Forces 13 101 15 [1,6,0,4,8,9,11,13,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424750 : Forces 13 101 15 [1,6,14,4,8,9,11,13,10,0,3,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step424751 : Forces 13 101 15 [1,6,0,4,8,9,11,13,10,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step387961 : Forces 13 101 14 [1,6,0,4,8,9,11,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step424749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387962 : Forces 13 101 14 [1,6,0,4,8,9,11,0,10,13,3,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step319158 : Forces 13 101 13 [1,6,0,4,8,9,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step387959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387961⟩, True.intro⟩, step387962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226296 : Forces 13 101 12 [1,6,0,4,8,9,11,0,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step319158
  decide +kernel

theorem step226297 : Forces 13 101 12 [1,6,0,4,8,9,0,11,10,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step226298 : Forces 13 101 12 [1,6,0,4,8,9,0,0,10,11,3,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step148626 : Forces 13 101 11 [1,6,0,4,8,9,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step226294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226296⟩, step226297⟩, True.intro⟩, step226298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148627 : Forces 13 101 11 [1,6,0,4,8,9,0,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step86967 : Forces 13 101 10 [1,6,0,4,8,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step148622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148624⟩, step148625⟩, step148626⟩, step148627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148628 : Forces 13 101 11 [1,6,0,4,8,0,9,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step148629 : Forces 13 101 11 [1,6,10,4,8,0,9,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step226299 : Forces 13 101 12 [1,6,0,4,8,10,9,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step226300 : Forces 13 101 12 [1,6,11,4,8,10,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step387963 : Forces 13 101 14 [1,6,0,4,8,10,9,11,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step387964 : Forces 13 101 14 [1,6,13,4,8,10,9,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step424752 : Forces 13 101 15 [1,6,0,4,8,10,9,11,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424753 : Forces 13 101 15 [1,6,14,4,8,10,9,11,13,0,3,2] [] Required := by
  refine collision 1 4 7 9 24 ?_
  decide +kernel

theorem step424754 : Forces 13 101 15 [1,6,0,4,8,10,9,11,13,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step387965 : Forces 13 101 14 [1,6,0,4,8,10,9,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step424752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387966 : Forces 13 101 14 [1,6,0,4,8,10,9,11,0,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319159 : Forces 13 101 13 [1,6,0,4,8,10,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step387963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387965⟩, step387966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226301 : Forces 13 101 12 [1,6,0,4,8,10,9,11,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step319159
  decide +kernel

theorem step387967 : Forces 13 101 14 [1,6,0,4,8,10,9,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step387968 : Forces 13 101 14 [1,6,13,4,8,10,9,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step387969 : Forces 13 101 14 [1,6,0,4,8,10,9,13,11,0,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step387970 : Forces 13 101 14 [1,6,0,4,8,10,9,0,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319160 : Forces 13 101 13 [1,6,0,4,8,10,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step387967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387969⟩, True.intro⟩, step387970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226302 : Forces 13 101 12 [1,6,0,4,8,10,9,0,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step319160
  decide +kernel

theorem step387971 : Forces 13 101 14 [1,6,0,4,8,10,9,0,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step387972 : Forces 13 101 14 [1,6,13,4,8,10,9,0,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step387973 : Forces 13 101 14 [1,6,0,4,8,10,9,13,0,11,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step387974 : Forces 13 101 14 [1,6,0,4,8,10,9,0,13,11,3,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step319161 : Forces 13 101 13 [1,6,0,4,8,10,9,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step387971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387973⟩, step387974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226303 : Forces 13 101 12 [1,6,0,4,8,10,9,0,0,11,3,2] [] Required := by
  refine advance 3 5 ?_ step319161
  decide +kernel

theorem step148630 : Forces 13 101 11 [1,6,0,4,8,10,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step226299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226301⟩, step226302⟩, step226303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226304 : Forces 13 101 12 [1,6,0,4,8,0,9,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step226305 : Forces 13 101 12 [1,6,11,4,8,0,9,10,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step226306 : Forces 13 101 12 [1,6,0,4,8,11,9,10,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step387975 : Forces 13 101 14 [1,6,0,4,8,0,9,10,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step387976 : Forces 13 101 14 [1,6,13,4,8,0,9,10,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step387977 : Forces 13 101 14 [1,6,0,4,8,13,9,10,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step424755 : Forces 13 101 15 [1,6,0,4,8,0,9,10,11,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424756 : Forces 13 101 15 [1,6,14,4,8,0,9,10,11,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step441640 : Forces 13 101 16 [1,6,0,4,8,14,9,10,11,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step441641 : Forces 13 101 16 [1,6,15,4,8,14,9,10,11,13,3,2] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step424757 : Forces 13 101 15 [1,6,0,4,8,14,9,10,11,13,3,2] [] Required := by
  refine splitGap ?_ step441640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387978 : Forces 13 101 14 [1,6,0,4,8,0,9,10,11,13,3,2] [] Required := by
  refine splitGap ?_ step424755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424756⟩, True.intro⟩, True.intro⟩, step424757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319162 : Forces 13 101 13 [1,6,0,4,8,0,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step387975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387976⟩, True.intro⟩, True.intro⟩, step387977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226307 : Forces 13 101 12 [1,6,0,4,8,0,9,10,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step319162
  decide +kernel

theorem step387979 : Forces 13 101 14 [1,6,0,4,8,0,9,10,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step387980 : Forces 13 101 14 [1,6,13,4,8,0,9,10,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step441642 : Forces 13 101 16 [1,6,0,4,8,13,9,10,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441643 : Forces 13 101 16 [1,6,15,4,8,13,9,10,0,11,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step441644 : Forces 13 101 16 [1,6,0,4,8,13,9,10,15,11,3,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step424758 : Forces 13 101 15 [1,6,0,4,8,13,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step441642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387981 : Forces 13 101 14 [1,6,0,4,8,13,9,10,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424758
  decide +kernel

theorem step441645 : Forces 13 101 16 [1,6,0,4,8,0,9,10,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441646 : Forces 13 101 16 [1,6,15,4,8,0,9,10,13,11,3,2] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step441647 : Forces 13 101 16 [1,6,0,4,8,15,9,10,13,11,3,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step424759 : Forces 13 101 15 [1,6,0,4,8,0,9,10,13,11,3,2] [] Required := by
  refine splitGap ?_ step441645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441646⟩, True.intro⟩, True.intro⟩, step441647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387982 : Forces 13 101 14 [1,6,0,4,8,0,9,10,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424759
  decide +kernel

theorem step319163 : Forces 13 101 13 [1,6,0,4,8,0,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step387979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387980⟩, True.intro⟩, True.intro⟩, step387981⟩, True.intro⟩, True.intro⟩, step387982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226308 : Forces 13 101 12 [1,6,0,4,8,0,9,10,0,11,3,2] [] Required := by
  refine advance 3 5 ?_ step319163
  decide +kernel

theorem step148631 : Forces 13 101 11 [1,6,0,4,8,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step226304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226305⟩, True.intro⟩, True.intro⟩, step226306⟩, True.intro⟩, True.intro⟩, step226307⟩, step226308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226309 : Forces 13 101 12 [1,6,0,4,8,0,9,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step226310 : Forces 13 101 12 [1,6,11,4,8,0,9,0,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step387983 : Forces 13 101 14 [1,6,0,4,8,11,9,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step387984 : Forces 13 101 14 [1,6,13,4,8,11,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step387985 : Forces 13 101 14 [1,6,0,4,8,11,9,13,10,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step387986 : Forces 13 101 14 [1,6,0,4,8,11,9,0,10,13,3,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step319164 : Forces 13 101 13 [1,6,0,4,8,11,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step387983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387985⟩, True.intro⟩, step387986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226311 : Forces 13 101 12 [1,6,0,4,8,11,9,0,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step319164
  decide +kernel

theorem step387987 : Forces 13 101 14 [1,6,0,4,8,0,9,11,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step387988 : Forces 13 101 14 [1,6,13,4,8,0,9,11,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step387989 : Forces 13 101 14 [1,6,0,4,8,13,9,11,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step424760 : Forces 13 101 15 [1,6,0,4,8,0,9,11,10,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424761 : Forces 13 101 15 [1,6,14,4,8,0,9,11,10,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step424762 : Forces 13 101 15 [1,6,0,4,8,14,9,11,10,13,3,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step387990 : Forces 13 101 14 [1,6,0,4,8,0,9,11,10,13,3,2] [] Required := by
  refine splitGap ?_ step424760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424761⟩, True.intro⟩, True.intro⟩, step424762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319165 : Forces 13 101 13 [1,6,0,4,8,0,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step387987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387988⟩, True.intro⟩, True.intro⟩, step387989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226312 : Forces 13 101 12 [1,6,0,4,8,0,9,11,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step319165
  decide +kernel

theorem step387991 : Forces 13 101 14 [1,6,0,4,8,0,9,0,10,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step387992 : Forces 13 101 14 [1,6,13,4,8,0,9,0,10,11,3,2] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step387993 : Forces 13 101 14 [1,6,0,4,8,13,9,0,10,11,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step441648 : Forces 13 101 16 [1,6,0,4,8,0,9,13,10,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441649 : Forces 13 101 16 [1,6,15,4,8,0,9,13,10,11,3,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step441650 : Forces 13 101 16 [1,6,0,4,8,15,9,13,10,11,3,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step424763 : Forces 13 101 15 [1,6,0,4,8,0,9,13,10,11,3,2] [] Required := by
  refine splitGap ?_ step441648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441649⟩, True.intro⟩, True.intro⟩, step441650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387994 : Forces 13 101 14 [1,6,0,4,8,0,9,13,10,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424763
  decide +kernel

theorem step319166 : Forces 13 101 13 [1,6,0,4,8,0,9,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step387991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387992⟩, True.intro⟩, True.intro⟩, step387993⟩, True.intro⟩, step387994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226313 : Forces 13 101 12 [1,6,0,4,8,0,9,0,10,11,3,2] [] Required := by
  refine advance 3 5 ?_ step319166
  decide +kernel

theorem step148632 : Forces 13 101 11 [1,6,0,4,8,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step226309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226310⟩, True.intro⟩, True.intro⟩, step226311⟩, True.intro⟩, step226312⟩, True.intro⟩, step226313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148633 : Forces 13 101 11 [1,6,0,4,8,0,9,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x990840631818c6)] ?_
  decide +kernel

theorem step86968 : Forces 13 101 10 [1,6,0,4,8,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step148628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148629⟩, True.intro⟩, True.intro⟩, step148630⟩, True.intro⟩, step148631⟩, step148632⟩, step148633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148634 : Forces 13 101 11 [1,6,0,4,8,0,0,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step148635 : Forces 13 101 11 [1,6,10,4,8,0,0,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step226314 : Forces 13 101 12 [1,6,0,4,8,10,0,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step226315 : Forces 13 101 12 [1,6,11,4,8,10,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step387995 : Forces 13 101 14 [1,6,0,4,8,10,11,9,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step387996 : Forces 13 101 14 [1,6,13,4,8,10,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step387997 : Forces 13 101 14 [1,6,0,4,8,10,11,9,13,0,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step387998 : Forces 13 101 14 [1,6,0,4,8,10,11,9,0,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319167 : Forces 13 101 13 [1,6,0,4,8,10,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step387995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387997⟩, step387998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226316 : Forces 13 101 12 [1,6,0,4,8,10,11,9,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step319167
  decide +kernel

theorem step387999 : Forces 13 101 14 [1,6,0,4,8,10,0,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step388000 : Forces 13 101 14 [1,6,13,4,8,10,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step388001 : Forces 13 101 14 [1,6,0,4,8,10,13,9,11,0,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step388002 : Forces 13 101 14 [1,6,0,4,8,10,0,9,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319168 : Forces 13 101 13 [1,6,0,4,8,10,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step387999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388001⟩, True.intro⟩, True.intro⟩, step388002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226317 : Forces 13 101 12 [1,6,0,4,8,10,0,9,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step319168
  decide +kernel

theorem step388003 : Forces 13 101 14 [1,6,0,4,8,10,0,9,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step388004 : Forces 13 101 14 [1,6,13,4,8,10,0,9,0,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step388005 : Forces 13 101 14 [1,6,0,4,8,10,13,9,0,11,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step388006 : Forces 13 101 14 [1,6,0,4,8,10,0,9,13,11,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step319169 : Forces 13 101 13 [1,6,0,4,8,10,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step388003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388005⟩, True.intro⟩, step388006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226318 : Forces 13 101 12 [1,6,0,4,8,10,0,9,0,11,3,2] [] Required := by
  refine advance 3 5 ?_ step319169
  decide +kernel

theorem step148636 : Forces 13 101 11 [1,6,0,4,8,10,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step226314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226316⟩, True.intro⟩, step226317⟩, step226318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226319 : Forces 13 101 12 [1,6,0,4,8,0,10,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step226320 : Forces 13 101 12 [1,6,11,4,8,0,10,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step226321 : Forces 13 101 12 [1,6,0,4,8,11,10,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step388007 : Forces 13 101 14 [1,6,0,4,8,0,10,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388008 : Forces 13 101 14 [1,6,13,4,8,0,10,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step424764 : Forces 13 101 15 [1,6,0,4,8,13,10,9,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424765 : Forces 13 101 15 [1,6,14,4,8,13,10,9,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step424766 : Forces 13 101 15 [1,6,0,4,8,13,10,9,11,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step388009 : Forces 13 101 14 [1,6,0,4,8,13,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step424764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424767 : Forces 13 101 15 [1,6,0,4,8,0,10,9,11,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424768 : Forces 13 101 15 [1,6,14,4,8,0,10,9,11,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step424769 : Forces 13 101 15 [1,6,0,4,8,14,10,9,11,13,3,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step388010 : Forces 13 101 14 [1,6,0,4,8,0,10,9,11,13,3,2] [] Required := by
  refine splitGap ?_ step424767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424768⟩, True.intro⟩, True.intro⟩, step424769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319170 : Forces 13 101 13 [1,6,0,4,8,0,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step388007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388008⟩, True.intro⟩, True.intro⟩, step388009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226322 : Forces 13 101 12 [1,6,0,4,8,0,10,9,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step319170
  decide +kernel

theorem step388011 : Forces 13 101 14 [1,6,0,4,8,0,10,9,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step388012 : Forces 13 101 14 [1,6,13,4,8,0,10,9,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step441651 : Forces 13 101 16 [1,6,0,4,8,13,10,9,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441652 : Forces 13 101 16 [1,6,15,4,8,13,10,9,0,11,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step441653 : Forces 13 101 16 [1,6,0,4,8,13,10,9,15,11,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step424770 : Forces 13 101 15 [1,6,0,4,8,13,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step441651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388013 : Forces 13 101 14 [1,6,0,4,8,13,10,9,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424770
  decide +kernel

theorem step441654 : Forces 13 101 16 [1,6,0,4,8,0,10,9,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441655 : Forces 13 101 16 [1,6,15,4,8,0,10,9,13,11,3,2] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step441656 : Forces 13 101 16 [1,6,0,4,8,15,10,9,13,11,3,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step424771 : Forces 13 101 15 [1,6,0,4,8,0,10,9,13,11,3,2] [] Required := by
  refine splitGap ?_ step441654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441655⟩, True.intro⟩, True.intro⟩, step441656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388014 : Forces 13 101 14 [1,6,0,4,8,0,10,9,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424771
  decide +kernel

theorem step319171 : Forces 13 101 13 [1,6,0,4,8,0,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step388011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388012⟩, True.intro⟩, True.intro⟩, step388013⟩, True.intro⟩, True.intro⟩, step388014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226323 : Forces 13 101 12 [1,6,0,4,8,0,10,9,0,11,3,2] [] Required := by
  refine advance 3 5 ?_ step319171
  decide +kernel

theorem step148637 : Forces 13 101 11 [1,6,0,4,8,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step226319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226320⟩, True.intro⟩, True.intro⟩, step226321⟩, True.intro⟩, True.intro⟩, step226322⟩, step226323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226324 : Forces 13 101 12 [1,6,0,4,8,0,0,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step226325 : Forces 13 101 12 [1,6,11,4,8,0,0,9,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step226326 : Forces 13 101 12 [1,6,0,4,8,11,0,9,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step388015 : Forces 13 101 14 [1,6,0,4,8,0,11,9,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388016 : Forces 13 101 14 [1,6,13,4,8,0,11,9,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step424772 : Forces 13 101 15 [1,6,0,4,8,13,11,9,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424773 : Forces 13 101 15 [1,6,14,4,8,13,11,9,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step424774 : Forces 13 101 15 [1,6,0,4,8,13,11,9,10,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step388017 : Forces 13 101 14 [1,6,0,4,8,13,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step424772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424775 : Forces 13 101 15 [1,6,0,4,8,0,11,9,10,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424776 : Forces 13 101 15 [1,6,14,4,8,0,11,9,10,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step424777 : Forces 13 101 15 [1,6,0,4,8,14,11,9,10,13,3,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step388018 : Forces 13 101 14 [1,6,0,4,8,0,11,9,10,13,3,2] [] Required := by
  refine splitGap ?_ step424775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424776⟩, True.intro⟩, True.intro⟩, step424777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319172 : Forces 13 101 13 [1,6,0,4,8,0,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step388015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388016⟩, True.intro⟩, True.intro⟩, step388017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226327 : Forces 13 101 12 [1,6,0,4,8,0,11,9,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step319172
  decide +kernel

theorem step226328 : Forces 13 101 12 [1,6,0,4,8,0,0,9,10,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step148638 : Forces 13 101 11 [1,6,0,4,8,0,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step226324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226325⟩, True.intro⟩, True.intro⟩, step226326⟩, step226327⟩, True.intro⟩, True.intro⟩, step226328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148639 : Forces 13 101 11 [1,6,0,4,8,0,0,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x4a523c631818c6)] ?_
  decide +kernel

theorem step86969 : Forces 13 101 10 [1,6,0,4,8,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step148634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148635⟩, True.intro⟩, True.intro⟩, step148636⟩, step148637⟩, True.intro⟩, step148638⟩, step148639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148640 : Forces 13 101 11 [1,6,0,4,8,0,0,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step148641 : Forces 13 101 11 [1,6,10,4,8,0,0,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step226329 : Forces 13 101 12 [1,6,0,4,8,10,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step226330 : Forces 13 101 12 [1,6,11,4,8,10,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step388019 : Forces 13 101 14 [1,6,0,4,8,10,11,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388020 : Forces 13 101 14 [1,6,13,4,8,10,11,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step388021 : Forces 13 101 14 [1,6,0,4,8,10,11,13,9,0,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step388022 : Forces 13 101 14 [1,6,0,4,8,10,11,0,9,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319173 : Forces 13 101 13 [1,6,0,4,8,10,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step388019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388021⟩, True.intro⟩, step388022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226331 : Forces 13 101 12 [1,6,0,4,8,10,11,0,9,0,3,2] [] Required := by
  refine advance 3 5 ?_ step319173
  decide +kernel

theorem step388023 : Forces 13 101 14 [1,6,0,4,8,10,0,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step388024 : Forces 13 101 14 [1,6,13,4,8,10,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step424778 : Forces 13 101 15 [1,6,0,4,8,10,13,11,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424779 : Forces 13 101 15 [1,6,14,4,8,10,13,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step424780 : Forces 13 101 15 [1,6,0,4,8,10,13,11,9,14,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step388025 : Forces 13 101 14 [1,6,0,4,8,10,13,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step424778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388026 : Forces 13 101 14 [1,6,0,4,8,10,0,11,9,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319174 : Forces 13 101 13 [1,6,0,4,8,10,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step388023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388025⟩, True.intro⟩, True.intro⟩, step388026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226332 : Forces 13 101 12 [1,6,0,4,8,10,0,11,9,0,3,2] [] Required := by
  refine advance 3 5 ?_ step319174
  decide +kernel

theorem step226333 : Forces 13 101 12 [1,6,0,4,8,10,0,0,9,11,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x9a239cc2c418820c2),(5714,p 0x2239ce)] ?_
  decide +kernel

theorem step148642 : Forces 13 101 11 [1,6,0,4,8,10,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step226329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226331⟩, step226332⟩, True.intro⟩, step226333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226334 : Forces 13 101 12 [1,6,0,4,8,0,10,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step226335 : Forces 13 101 12 [1,6,11,4,8,0,10,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step388027 : Forces 13 101 14 [1,6,0,4,8,11,10,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388028 : Forces 13 101 14 [1,6,13,4,8,11,10,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step388029 : Forces 13 101 14 [1,6,0,4,8,11,10,13,9,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step424781 : Forces 13 101 15 [1,6,0,4,8,11,10,0,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step424782 : Forces 13 101 15 [1,6,14,4,8,11,10,0,9,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step424783 : Forces 13 101 15 [1,6,0,4,8,11,10,14,9,13,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step388030 : Forces 13 101 14 [1,6,0,4,8,11,10,0,9,13,3,2] [] Required := by
  refine splitGap ?_ step424781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319175 : Forces 13 101 13 [1,6,0,4,8,11,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step388027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388029⟩, True.intro⟩, step388030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226336 : Forces 13 101 12 [1,6,0,4,8,11,10,0,9,0,3,2] [] Required := by
  refine advance 3 5 ?_ step319175
  decide +kernel

theorem step388031 : Forces 13 101 14 [1,6,0,4,8,0,10,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388032 : Forces 13 101 14 [1,6,13,4,8,0,10,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step388033 : Forces 13 101 14 [1,6,0,4,8,13,10,11,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step424784 : Forces 13 101 15 [1,6,0,4,8,0,10,11,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424785 : Forces 13 101 15 [1,6,14,4,8,0,10,11,9,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step424786 : Forces 13 101 15 [1,6,0,4,8,14,10,11,9,13,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step388034 : Forces 13 101 14 [1,6,0,4,8,0,10,11,9,13,3,2] [] Required := by
  refine splitGap ?_ step424784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424785⟩, True.intro⟩, True.intro⟩, step424786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319176 : Forces 13 101 13 [1,6,0,4,8,0,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step388031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388032⟩, True.intro⟩, True.intro⟩, step388033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226337 : Forces 13 101 12 [1,6,0,4,8,0,10,11,9,0,3,2] [] Required := by
  refine advance 3 5 ?_ step319176
  decide +kernel

theorem step388035 : Forces 13 101 14 [1,6,0,4,8,0,10,0,9,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step388036 : Forces 13 101 14 [1,6,13,4,8,0,10,0,9,11,3,2] [] Required := by
  refine collision 2 5 8 12 25 ?_
  decide +kernel

theorem step388037 : Forces 13 101 14 [1,6,0,4,8,13,10,0,9,11,3,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step388038 : Forces 13 101 14 [1,6,0,4,8,0,10,13,9,11,3,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step319177 : Forces 13 101 13 [1,6,0,4,8,0,10,0,9,11,3,2] [] Required := by
  refine splitGap ?_ step388035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388036⟩, True.intro⟩, True.intro⟩, step388037⟩, True.intro⟩, step388038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226338 : Forces 13 101 12 [1,6,0,4,8,0,10,0,9,11,3,2] [] Required := by
  refine advance 3 5 ?_ step319177
  decide +kernel

theorem step148643 : Forces 13 101 11 [1,6,0,4,8,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step226334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226335⟩, True.intro⟩, True.intro⟩, step226336⟩, True.intro⟩, step226337⟩, True.intro⟩, step226338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226339 : Forces 13 101 12 [1,6,0,4,8,0,0,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step226340 : Forces 13 101 12 [1,6,11,4,8,0,0,10,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step226341 : Forces 13 101 12 [1,6,0,4,8,11,0,10,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step388039 : Forces 13 101 14 [1,6,0,4,8,0,11,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388040 : Forces 13 101 14 [1,6,13,4,8,0,11,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step388041 : Forces 13 101 14 [1,6,0,4,8,13,11,10,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step424787 : Forces 13 101 15 [1,6,0,4,8,0,11,10,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424788 : Forces 13 101 15 [1,6,14,4,8,0,11,10,9,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step424789 : Forces 13 101 15 [1,6,0,4,8,14,11,10,9,13,3,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step388042 : Forces 13 101 14 [1,6,0,4,8,0,11,10,9,13,3,2] [] Required := by
  refine splitGap ?_ step424787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424788⟩, True.intro⟩, True.intro⟩, step424789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319178 : Forces 13 101 13 [1,6,0,4,8,0,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step388039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388040⟩, True.intro⟩, True.intro⟩, step388041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226342 : Forces 13 101 12 [1,6,0,4,8,0,11,10,9,0,3,2] [] Required := by
  refine advance 3 5 ?_ step319178
  decide +kernel

theorem step226343 : Forces 13 101 12 [1,6,0,4,8,0,0,10,9,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step148644 : Forces 13 101 11 [1,6,0,4,8,0,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step226339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226340⟩, True.intro⟩, True.intro⟩, step226341⟩, step226342⟩, True.intro⟩, True.intro⟩, step226343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148645 : Forces 13 101 11 [1,6,0,4,8,0,0,0,9,10,3,2] [] Required := by
  refine priced 25 [(2,p 0x65344731439882c518828c2),(1,p 0x4d13c731431882c418820c2),(6,p 0x89e318c)] ?_
  decide +kernel

theorem step86970 : Forces 13 101 10 [1,6,0,4,8,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step148640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148641⟩, True.intro⟩, True.intro⟩, step148642⟩, step148643⟩, step148644⟩, True.intro⟩, step148645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86971 : Forces 13 101 10 [1,6,0,4,8,0,0,0,0,9,3,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step42067 : Forces 13 101 9 [1,6,0,4,8,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step86965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86966⟩, True.intro⟩, True.intro⟩, step86967⟩, step86968⟩, step86969⟩, step86970⟩, step86971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86972 : Forces 13 101 10 [1,6,0,4,0,8,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step86973 : Forces 13 101 10 [1,6,9,4,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

end Pure13L101
