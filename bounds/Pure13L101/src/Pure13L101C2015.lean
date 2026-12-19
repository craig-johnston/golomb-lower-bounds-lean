import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96997 : Forces 13 101 10 [3,1,0,0,0,8,6,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step96998 : Forces 13 101 10 [3,1,9,0,0,8,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5532108162108)] ?_
  decide +kernel

theorem step162420 : Forces 13 101 11 [3,1,0,9,0,8,6,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step162421 : Forces 13 101 11 [3,1,10,9,0,8,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step248280 : Forces 13 101 12 [3,1,0,9,10,8,6,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step248281 : Forces 13 101 12 [3,1,11,9,10,8,6,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step345093 : Forces 13 101 13 [3,1,0,9,10,8,6,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345094 : Forces 13 101 13 [3,1,12,9,10,8,6,11,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step402025 : Forces 13 101 14 [3,1,0,9,10,8,6,11,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402026 : Forces 13 101 14 [3,1,13,9,10,8,6,11,12,0,5,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step402027 : Forces 13 101 14 [3,1,0,9,10,8,6,11,12,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step345095 : Forces 13 101 13 [3,1,0,9,10,8,6,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step402025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345096 : Forces 13 101 13 [3,1,0,9,10,8,6,11,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248282 : Forces 13 101 12 [3,1,0,9,10,8,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step345093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345095⟩, step345096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345097 : Forces 13 101 13 [3,1,0,9,10,8,6,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step345098 : Forces 13 101 13 [3,1,12,9,10,8,6,0,11,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step345099 : Forces 13 101 13 [3,1,0,9,10,8,6,12,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step345100 : Forces 13 101 13 [3,1,0,9,10,8,6,0,11,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248283 : Forces 13 101 12 [3,1,0,9,10,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step345097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345099⟩, True.intro⟩, step345100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248284 : Forces 13 101 12 [3,1,0,9,10,8,6,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step162422 : Forces 13 101 11 [3,1,0,9,10,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step248280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248282⟩, step248283⟩, step248284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248285 : Forces 13 101 12 [3,1,0,9,0,8,6,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step248286 : Forces 13 101 12 [3,1,11,9,0,8,6,10,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step345101 : Forces 13 101 13 [3,1,0,9,11,8,6,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345102 : Forces 13 101 13 [3,1,12,9,11,8,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step345103 : Forces 13 101 13 [3,1,0,9,11,8,6,10,12,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step345104 : Forces 13 101 13 [3,1,0,9,11,8,6,10,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248287 : Forces 13 101 12 [3,1,0,9,11,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step345101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345103⟩, step345104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345105 : Forces 13 101 13 [3,1,0,9,0,8,6,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345106 : Forces 13 101 13 [3,1,12,9,0,8,6,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step345107 : Forces 13 101 13 [3,1,0,9,12,8,6,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step402028 : Forces 13 101 14 [3,1,0,9,0,8,6,10,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step402029 : Forces 13 101 14 [3,1,13,9,0,8,6,10,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step402030 : Forces 13 101 14 [3,1,0,9,13,8,6,10,11,12,5,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step345108 : Forces 13 101 13 [3,1,0,9,0,8,6,10,11,12,5,2] [] Required := by
  refine splitGap ?_ step402028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402029⟩, True.intro⟩, step402030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248288 : Forces 13 101 12 [3,1,0,9,0,8,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step345105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345106⟩, True.intro⟩, step345107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248289 : Forces 13 101 12 [3,1,0,9,0,8,6,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step162423 : Forces 13 101 11 [3,1,0,9,0,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step248285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248286⟩, True.intro⟩, step248287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248288⟩, step248289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248290 : Forces 13 101 12 [3,1,0,9,0,8,6,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step248291 : Forces 13 101 12 [3,1,11,9,0,8,6,0,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step345109 : Forces 13 101 13 [3,1,0,9,11,8,6,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step345110 : Forces 13 101 13 [3,1,12,9,11,8,6,0,10,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step345111 : Forces 13 101 13 [3,1,0,9,11,8,6,12,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step345112 : Forces 13 101 13 [3,1,0,9,11,8,6,0,10,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248292 : Forces 13 101 12 [3,1,0,9,11,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step345109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345111⟩, True.intro⟩, step345112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345113 : Forces 13 101 13 [3,1,0,9,0,8,6,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345114 : Forces 13 101 13 [3,1,12,9,0,8,6,11,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step345115 : Forces 13 101 13 [3,1,0,9,12,8,6,11,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step345116 : Forces 13 101 13 [3,1,0,9,0,8,6,11,10,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step248293 : Forces 13 101 12 [3,1,0,9,0,8,6,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step345113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345114⟩, True.intro⟩, step345115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345117 : Forces 13 101 13 [3,1,0,9,0,8,6,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step345118 : Forces 13 101 13 [3,1,12,9,0,8,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step345119 : Forces 13 101 13 [3,1,0,9,12,8,6,0,10,11,5,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step345120 : Forces 13 101 13 [3,1,0,9,0,8,6,12,10,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step248294 : Forces 13 101 12 [3,1,0,9,0,8,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step345117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345118⟩, True.intro⟩, step345119⟩, True.intro⟩, True.intro⟩, step345120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162424 : Forces 13 101 11 [3,1,0,9,0,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step248290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248291⟩, True.intro⟩, step248292⟩, True.intro⟩, True.intro⟩, step248293⟩, True.intro⟩, step248294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248295 : Forces 13 101 12 [3,1,0,9,0,8,6,0,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step248296 : Forces 13 101 12 [3,1,11,9,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step345121 : Forces 13 101 13 [3,1,0,9,11,8,6,0,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step345122 : Forces 13 101 13 [3,1,12,9,11,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step402031 : Forces 13 101 14 [3,1,0,9,11,8,6,12,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402032 : Forces 13 101 14 [3,1,13,9,11,8,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step402033 : Forces 13 101 14 [3,1,0,9,11,8,6,12,13,10,5,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step345123 : Forces 13 101 13 [3,1,0,9,11,8,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step402031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402034 : Forces 13 101 14 [3,1,0,9,11,8,6,0,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step402035 : Forces 13 101 14 [3,1,13,9,11,8,6,0,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step402036 : Forces 13 101 14 [3,1,0,9,11,8,6,13,12,10,5,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step345124 : Forces 13 101 13 [3,1,0,9,11,8,6,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step402034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248297 : Forces 13 101 12 [3,1,0,9,11,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step345121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345123⟩, step345124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248298 : Forces 13 101 12 [3,1,0,9,0,8,6,11,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step345125 : Forces 13 101 13 [3,1,0,9,0,8,6,0,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step345126 : Forces 13 101 13 [3,1,12,9,0,8,6,0,11,10,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step345127 : Forces 13 101 13 [3,1,0,9,12,8,6,0,11,10,5,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step345128 : Forces 13 101 13 [3,1,0,9,0,8,6,12,11,10,5,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step248299 : Forces 13 101 12 [3,1,0,9,0,8,6,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step345125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345126⟩, True.intro⟩, step345127⟩, True.intro⟩, True.intro⟩, step345128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162425 : Forces 13 101 11 [3,1,0,9,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step248295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248296⟩, True.intro⟩, step248297⟩, True.intro⟩, True.intro⟩, step248298⟩, step248299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96999 : Forces 13 101 10 [3,1,0,9,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step162420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162421⟩, True.intro⟩, step162422⟩, True.intro⟩, True.intro⟩, step162423⟩, step162424⟩, step162425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162426 : Forces 13 101 11 [3,1,0,0,9,8,6,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step162427 : Forces 13 101 11 [3,1,10,0,9,8,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step248300 : Forces 13 101 12 [3,1,0,10,9,8,6,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step248301 : Forces 13 101 12 [3,1,11,10,9,8,6,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step248302 : Forces 13 101 12 [3,1,0,10,9,8,6,11,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step345129 : Forces 13 101 13 [3,1,0,10,9,8,6,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step345130 : Forces 13 101 13 [3,1,12,10,9,8,6,0,11,0,5,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step345131 : Forces 13 101 13 [3,1,0,10,9,8,6,12,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step345132 : Forces 13 101 13 [3,1,0,10,9,8,6,0,11,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248303 : Forces 13 101 12 [3,1,0,10,9,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step345129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345131⟩, True.intro⟩, step345132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345133 : Forces 13 101 13 [3,1,0,10,9,8,6,0,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step345134 : Forces 13 101 13 [3,1,12,10,9,8,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step345135 : Forces 13 101 13 [3,1,0,10,9,8,6,12,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step345136 : Forces 13 101 13 [3,1,0,10,9,8,6,0,12,11,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step248304 : Forces 13 101 12 [3,1,0,10,9,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step345133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345135⟩, step345136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162428 : Forces 13 101 11 [3,1,0,10,9,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step248300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248302⟩, step248303⟩, step248304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248305 : Forces 13 101 12 [3,1,0,0,9,8,6,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step248306 : Forces 13 101 12 [3,1,11,0,9,8,6,10,0,0,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a02908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step345137 : Forces 13 101 13 [3,1,0,11,9,8,6,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345138 : Forces 13 101 13 [3,1,12,11,9,8,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step345139 : Forces 13 101 13 [3,1,0,11,9,8,6,10,12,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step345140 : Forces 13 101 13 [3,1,0,11,9,8,6,10,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step248307 : Forces 13 101 12 [3,1,0,11,9,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step345137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345139⟩, step345140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345141 : Forces 13 101 13 [3,1,0,0,9,8,6,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345142 : Forces 13 101 13 [3,1,12,0,9,8,6,10,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step345143 : Forces 13 101 13 [3,1,0,12,9,8,6,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step345144 : Forces 13 101 13 [3,1,0,0,9,8,6,10,11,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step248308 : Forces 13 101 12 [3,1,0,0,9,8,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step345141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345142⟩, step345143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248309 : Forces 13 101 12 [3,1,0,0,9,8,6,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step162429 : Forces 13 101 11 [3,1,0,0,9,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step248305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248306⟩, step248307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248308⟩, step248309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248310 : Forces 13 101 12 [3,1,0,0,9,8,6,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step248311 : Forces 13 101 12 [3,1,11,0,9,8,6,0,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step345145 : Forces 13 101 13 [3,1,0,11,9,8,6,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step345146 : Forces 13 101 13 [3,1,12,11,9,8,6,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step345147 : Forces 13 101 13 [3,1,0,11,9,8,6,12,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step345148 : Forces 13 101 13 [3,1,0,11,9,8,6,0,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step248312 : Forces 13 101 12 [3,1,0,11,9,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step345145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345147⟩, True.intro⟩, step345148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248313 : Forces 13 101 12 [3,1,0,0,9,8,6,11,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step345149 : Forces 13 101 13 [3,1,0,0,9,8,6,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step345150 : Forces 13 101 13 [3,1,12,0,9,8,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step345151 : Forces 13 101 13 [3,1,0,12,9,8,6,0,10,11,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step345152 : Forces 13 101 13 [3,1,0,0,9,8,6,12,10,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step248314 : Forces 13 101 12 [3,1,0,0,9,8,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step345149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345150⟩, step345151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162430 : Forces 13 101 11 [3,1,0,0,9,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step248310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248311⟩, step248312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248313⟩, True.intro⟩, step248314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162431 : Forces 13 101 11 [3,1,0,0,9,8,6,0,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step97000 : Forces 13 101 10 [3,1,0,0,9,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step162426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162427⟩, step162428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162429⟩, step162430⟩, step162431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162432 : Forces 13 101 11 [3,1,0,0,0,8,6,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step162433 : Forces 13 101 11 [3,1,10,0,0,8,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step248315 : Forces 13 101 12 [3,1,0,10,0,8,6,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step248316 : Forces 13 101 12 [3,1,11,10,0,8,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step345153 : Forces 13 101 13 [3,1,0,10,11,8,6,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345154 : Forces 13 101 13 [3,1,12,10,11,8,6,9,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step345155 : Forces 13 101 13 [3,1,0,10,11,8,6,9,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step345156 : Forces 13 101 13 [3,1,0,10,11,8,6,9,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248317 : Forces 13 101 12 [3,1,0,10,11,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step345153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345155⟩, step345156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345157 : Forces 13 101 13 [3,1,0,10,0,8,6,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345158 : Forces 13 101 13 [3,1,12,10,0,8,6,9,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step345159 : Forces 13 101 13 [3,1,0,10,12,8,6,9,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step345160 : Forces 13 101 13 [3,1,0,10,0,8,6,9,11,12,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step248318 : Forces 13 101 12 [3,1,0,10,0,8,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step345157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345158⟩, True.intro⟩, step345159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345161 : Forces 13 101 13 [3,1,0,10,0,8,6,9,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step345162 : Forces 13 101 13 [3,1,12,10,0,8,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step402037 : Forces 13 101 14 [3,1,0,10,12,8,6,9,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402038 : Forces 13 101 14 [3,1,13,10,12,8,6,9,0,11,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step402039 : Forces 13 101 14 [3,1,0,10,12,8,6,9,13,11,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step345163 : Forces 13 101 13 [3,1,0,10,12,8,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step402037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345164 : Forces 13 101 13 [3,1,0,10,0,8,6,9,12,11,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step248319 : Forces 13 101 12 [3,1,0,10,0,8,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step345161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345162⟩, True.intro⟩, step345163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162434 : Forces 13 101 11 [3,1,0,10,0,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step248315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248316⟩, True.intro⟩, step248317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248318⟩, step248319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248320 : Forces 13 101 12 [3,1,0,0,10,8,6,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step248321 : Forces 13 101 12 [3,1,11,0,10,8,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step345165 : Forces 13 101 13 [3,1,0,11,10,8,6,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345166 : Forces 13 101 13 [3,1,12,11,10,8,6,9,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step345167 : Forces 13 101 13 [3,1,0,11,10,8,6,9,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step402040 : Forces 13 101 14 [3,1,0,11,10,8,6,9,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402041 : Forces 13 101 14 [3,1,13,11,10,8,6,9,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step449102 : Forces 13 101 17 [3,1,0,11,10,8,6,9,13,12,5,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449103 : Forces 13 101 17 [3,1,16,11,10,8,6,9,13,12,5,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step444099 : Forces 13 101 16 [3,1,0,11,10,8,6,9,13,12,5,2] [] Required := by
  refine splitGap ?_ step449102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431260 : Forces 13 101 15 [3,1,0,11,10,8,6,9,13,12,5,2] [] Required := by
  refine advance 6 8 ?_ step444099
  decide +kernel

theorem step402042 : Forces 13 101 14 [3,1,0,11,10,8,6,9,13,12,5,2] [] Required := by
  refine advance 5 7 ?_ step431260
  decide +kernel

theorem step345168 : Forces 13 101 13 [3,1,0,11,10,8,6,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step402040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248322 : Forces 13 101 12 [3,1,0,11,10,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step345165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345167⟩, step345168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345169 : Forces 13 101 13 [3,1,0,0,10,8,6,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345170 : Forces 13 101 13 [3,1,12,0,10,8,6,9,11,0,5,2] [] Required := by
  refine priced 10000 [(3333,p 0xc5282108),(6667,p 0x2108)] ?_
  decide +kernel

theorem step402043 : Forces 13 101 14 [3,1,0,12,10,8,6,9,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402044 : Forces 13 101 14 [3,1,13,12,10,8,6,9,11,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step402045 : Forces 13 101 14 [3,1,0,12,10,8,6,9,11,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step345171 : Forces 13 101 13 [3,1,0,12,10,8,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step402043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345172 : Forces 13 101 13 [3,1,0,0,10,8,6,9,11,12,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step248323 : Forces 13 101 12 [3,1,0,0,10,8,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step345169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345170⟩, step345171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248324 : Forces 13 101 12 [3,1,0,0,10,8,6,9,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step162435 : Forces 13 101 11 [3,1,0,0,10,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step248320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248321⟩, step248322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248323⟩, step248324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248325 : Forces 13 101 12 [3,1,0,0,0,8,6,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step248326 : Forces 13 101 12 [3,1,11,0,0,8,6,9,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step345173 : Forces 13 101 13 [3,1,0,11,0,8,6,9,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345174 : Forces 13 101 13 [3,1,12,11,0,8,6,9,10,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step345175 : Forces 13 101 13 [3,1,0,11,12,8,6,9,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step345176 : Forces 13 101 13 [3,1,0,11,0,8,6,9,10,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step248327 : Forces 13 101 12 [3,1,0,11,0,8,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step345173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345174⟩, True.intro⟩, step345175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248328 : Forces 13 101 12 [3,1,0,0,11,8,6,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step248329 : Forces 13 101 12 [3,1,0,0,0,8,6,9,10,11,5,2] [] Required := by
  refine priced 10000 [(667,p 0x44f24418820c2),(666,p 0x3cd24418820c2),(667,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step162436 : Forces 13 101 11 [3,1,0,0,0,8,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step248325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248326⟩, step248327⟩, step248328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162437 : Forces 13 101 11 [3,1,0,0,0,8,6,9,0,10,5,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step97001 : Forces 13 101 10 [3,1,0,0,0,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step162432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162433⟩, step162434⟩, step162435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162436⟩, step162437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162438 : Forces 13 101 11 [3,1,0,0,0,8,6,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step162439 : Forces 13 101 11 [3,1,10,0,0,8,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step248330 : Forces 13 101 12 [3,1,0,10,0,8,6,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step248331 : Forces 13 101 12 [3,1,11,10,0,8,6,0,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step345177 : Forces 13 101 13 [3,1,0,10,11,8,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step444100 : Forces 13 101 16 [3,1,12,10,11,8,6,0,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444101 : Forces 13 101 16 [3,1,12,10,11,8,6,15,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step444102 : Forces 13 101 16 [3,1,12,10,11,8,6,0,9,15,5,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step431261 : Forces 13 101 15 [3,1,12,10,11,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step444100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444101⟩, True.intro⟩, step444102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402046 : Forces 13 101 14 [3,1,12,10,11,8,6,0,9,0,5,2] [] Required := by
  refine advance 5 7 ?_ step431261
  decide +kernel

theorem step345178 : Forces 13 101 13 [3,1,12,10,11,8,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402046
  decide +kernel

theorem step345179 : Forces 13 101 13 [3,1,0,10,11,8,6,12,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step345180 : Forces 13 101 13 [3,1,0,10,11,8,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248332 : Forces 13 101 12 [3,1,0,10,11,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step345177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345179⟩, True.intro⟩, step345180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345181 : Forces 13 101 13 [3,1,0,10,0,8,6,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345182 : Forces 13 101 13 [3,1,12,10,0,8,6,11,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step345183 : Forces 13 101 13 [3,1,0,10,12,8,6,11,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step345184 : Forces 13 101 13 [3,1,0,10,0,8,6,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step248333 : Forces 13 101 12 [3,1,0,10,0,8,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step345181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345182⟩, True.intro⟩, step345183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345185 : Forces 13 101 13 [3,1,0,10,0,8,6,0,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step345186 : Forces 13 101 13 [3,1,12,10,0,8,6,0,9,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step345187 : Forces 13 101 13 [3,1,0,10,12,8,6,0,9,11,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step345188 : Forces 13 101 13 [3,1,0,10,0,8,6,12,9,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step248334 : Forces 13 101 12 [3,1,0,10,0,8,6,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step345185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345186⟩, True.intro⟩, step345187⟩, True.intro⟩, True.intro⟩, step345188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162440 : Forces 13 101 11 [3,1,0,10,0,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step248330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248331⟩, True.intro⟩, step248332⟩, True.intro⟩, True.intro⟩, step248333⟩, True.intro⟩, step248334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248335 : Forces 13 101 12 [3,1,0,0,10,8,6,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step248336 : Forces 13 101 12 [3,1,11,0,10,8,6,0,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step345189 : Forces 13 101 13 [3,1,0,11,10,8,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step345190 : Forces 13 101 13 [3,1,12,11,10,8,6,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step345191 : Forces 13 101 13 [3,1,0,11,10,8,6,12,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step345192 : Forces 13 101 13 [3,1,0,11,10,8,6,0,9,12,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step248337 : Forces 13 101 12 [3,1,0,11,10,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step345189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345191⟩, True.intro⟩, step345192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345193 : Forces 13 101 13 [3,1,0,0,10,8,6,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345194 : Forces 13 101 13 [3,1,12,0,10,8,6,11,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step402047 : Forces 13 101 14 [3,1,0,12,10,8,6,11,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402048 : Forces 13 101 14 [3,1,13,12,10,8,6,11,9,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step402049 : Forces 13 101 14 [3,1,0,12,10,8,6,11,9,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step345195 : Forces 13 101 13 [3,1,0,12,10,8,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step402047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345196 : Forces 13 101 13 [3,1,0,0,10,8,6,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step248338 : Forces 13 101 12 [3,1,0,0,10,8,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step345193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345194⟩, step345195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248339 : Forces 13 101 12 [3,1,0,0,10,8,6,0,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step162441 : Forces 13 101 11 [3,1,0,0,10,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step248335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248336⟩, step248337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248338⟩, True.intro⟩, step248339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248340 : Forces 13 101 12 [3,1,0,0,0,8,6,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step248341 : Forces 13 101 12 [3,1,11,0,0,8,6,10,9,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x32629229481e58841842082102),(1,p 0x294a1a2108),(2,p 0x162108)] ?_
  decide +kernel

theorem step345197 : Forces 13 101 13 [3,1,0,11,0,8,6,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step345198 : Forces 13 101 13 [3,1,12,11,0,8,6,10,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step402050 : Forces 13 101 14 [3,1,0,11,12,8,6,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402051 : Forces 13 101 14 [3,1,13,11,12,8,6,10,9,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step402052 : Forces 13 101 14 [3,1,0,11,12,8,6,10,9,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step345199 : Forces 13 101 13 [3,1,0,11,12,8,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step402050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345200 : Forces 13 101 13 [3,1,0,11,0,8,6,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step248342 : Forces 13 101 12 [3,1,0,11,0,8,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step345197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345198⟩, True.intro⟩, step345199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248343 : Forces 13 101 12 [3,1,0,0,11,8,6,10,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step248344 : Forces 13 101 12 [3,1,0,0,0,8,6,10,9,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step162442 : Forces 13 101 11 [3,1,0,0,0,8,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step248340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248341⟩, step248342⟩, step248343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248345 : Forces 13 101 12 [3,1,0,0,0,8,6,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step248346 : Forces 13 101 12 [3,1,11,0,0,8,6,0,9,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step345201 : Forces 13 101 13 [3,1,0,11,0,8,6,0,9,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step345202 : Forces 13 101 13 [3,1,12,11,0,8,6,0,9,10,5,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step345203 : Forces 13 101 13 [3,1,0,11,12,8,6,0,9,10,5,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step345204 : Forces 13 101 13 [3,1,0,11,0,8,6,12,9,10,5,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step248347 : Forces 13 101 12 [3,1,0,11,0,8,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step345201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345202⟩, True.intro⟩, step345203⟩, True.intro⟩, True.intro⟩, step345204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248348 : Forces 13 101 12 [3,1,0,0,11,8,6,0,9,10,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step248349 : Forces 13 101 12 [3,1,0,0,0,8,6,11,9,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step162443 : Forces 13 101 11 [3,1,0,0,0,8,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step248345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248346⟩, step248347⟩, step248348⟩, True.intro⟩, True.intro⟩, step248349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97002 : Forces 13 101 10 [3,1,0,0,0,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step162438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162439⟩, step162440⟩, step162441⟩, True.intro⟩, True.intro⟩, step162442⟩, True.intro⟩, step162443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97003 : Forces 13 101 10 [3,1,0,0,0,8,6,0,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step47219 : Forces 13 101 9 [3,1,0,0,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step96997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96998⟩, step96999⟩, step97000⟩, True.intro⟩, True.intro⟩, step97001⟩, step97002⟩, step97003⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
