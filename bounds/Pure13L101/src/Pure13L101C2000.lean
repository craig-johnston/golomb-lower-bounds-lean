import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96892 : Forces 13 101 10 [3,1,0,6,0,0,0,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step96893 : Forces 13 101 10 [3,1,9,6,0,0,0,0,0,8,5,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step96894 : Forces 13 101 10 [3,1,0,6,9,0,0,0,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step162042 : Forces 13 101 11 [3,1,0,6,0,9,0,0,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162043 : Forces 13 101 11 [3,1,10,6,0,9,0,0,0,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x134d11ce61a2948)] ?_
  decide +kernel

theorem step247281 : Forces 13 101 12 [3,1,0,6,10,9,0,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step247282 : Forces 13 101 12 [3,1,11,6,10,9,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step343581 : Forces 13 101 13 [3,1,0,6,10,9,11,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step343582 : Forces 13 101 13 [3,1,12,6,10,9,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430986 : Forces 13 101 15 [3,1,0,6,10,9,11,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430987 : Forces 13 101 15 [3,1,14,6,10,9,11,12,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450478 : Forces 13 101 18 [3,1,0,6,10,9,11,12,14,8,5,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450479 : Forces 13 101 18 [3,1,17,6,10,9,11,12,14,8,5,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step449081 : Forces 13 101 17 [3,1,0,6,10,9,11,12,14,8,5,2] [] Required := by
  refine splitGap ?_ step450478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444004 : Forces 13 101 16 [3,1,0,6,10,9,11,12,14,8,5,2] [] Required := by
  refine advance 3 5 ?_ step449081
  decide +kernel

theorem step430988 : Forces 13 101 15 [3,1,0,6,10,9,11,12,14,8,5,2] [] Required := by
  refine advance 9 12 ?_ step444004
  decide +kernel

theorem step401264 : Forces 13 101 14 [3,1,0,6,10,9,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step430986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343583 : Forces 13 101 13 [3,1,0,6,10,9,11,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401264
  decide +kernel

theorem step343584 : Forces 13 101 13 [3,1,0,6,10,9,11,0,12,8,5,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step247283 : Forces 13 101 12 [3,1,0,6,10,9,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step343581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343583⟩, step343584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343585 : Forces 13 101 13 [3,1,0,6,10,9,0,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step343586 : Forces 13 101 13 [3,1,12,6,10,9,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430989 : Forces 13 101 15 [3,1,0,6,10,9,12,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430990 : Forces 13 101 15 [3,1,14,6,10,9,12,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430991 : Forces 13 101 15 [3,1,0,6,10,9,12,11,14,8,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step401265 : Forces 13 101 14 [3,1,0,6,10,9,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step430989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343587 : Forces 13 101 13 [3,1,0,6,10,9,12,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401265
  decide +kernel

theorem step343588 : Forces 13 101 13 [3,1,0,6,10,9,0,11,12,8,5,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step247284 : Forces 13 101 12 [3,1,0,6,10,9,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step343585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343587⟩, True.intro⟩, step343588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247285 : Forces 13 101 12 [3,1,0,6,10,9,0,0,11,8,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step162044 : Forces 13 101 11 [3,1,0,6,10,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step247281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247283⟩, step247284⟩, step247285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247286 : Forces 13 101 12 [3,1,0,6,0,9,10,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step247287 : Forces 13 101 12 [3,1,11,6,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step343589 : Forces 13 101 13 [3,1,0,6,11,9,10,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step343590 : Forces 13 101 13 [3,1,12,6,11,9,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430992 : Forces 13 101 15 [3,1,0,6,11,9,10,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430993 : Forces 13 101 15 [3,1,14,6,11,9,10,12,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430994 : Forces 13 101 15 [3,1,0,6,11,9,10,12,14,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step401266 : Forces 13 101 14 [3,1,0,6,11,9,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step430992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343591 : Forces 13 101 13 [3,1,0,6,11,9,10,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401266
  decide +kernel

theorem step343592 : Forces 13 101 13 [3,1,0,6,11,9,10,0,12,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step247288 : Forces 13 101 12 [3,1,0,6,11,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step343589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343591⟩, step343592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343593 : Forces 13 101 13 [3,1,0,6,0,9,10,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step343594 : Forces 13 101 13 [3,1,12,6,0,9,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step343595 : Forces 13 101 13 [3,1,0,6,12,9,10,11,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step430995 : Forces 13 101 15 [3,1,0,6,0,9,10,11,12,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430996 : Forces 13 101 15 [3,1,14,6,0,9,10,11,12,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430997 : Forces 13 101 15 [3,1,0,6,14,9,10,11,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step401267 : Forces 13 101 14 [3,1,0,6,0,9,10,11,12,8,5,2] [] Required := by
  refine splitGap ?_ step430995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430996⟩, True.intro⟩, step430997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343596 : Forces 13 101 13 [3,1,0,6,0,9,10,11,12,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401267
  decide +kernel

theorem step247289 : Forces 13 101 12 [3,1,0,6,0,9,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step343593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343594⟩, True.intro⟩, step343595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247290 : Forces 13 101 12 [3,1,0,6,0,9,10,0,11,8,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step162045 : Forces 13 101 11 [3,1,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step247286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247287⟩, True.intro⟩, step247288⟩, True.intro⟩, True.intro⟩, step247289⟩, step247290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247291 : Forces 13 101 12 [3,1,0,6,0,9,0,10,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247292 : Forces 13 101 12 [3,1,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step343597 : Forces 13 101 13 [3,1,0,6,11,9,0,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step343598 : Forces 13 101 13 [3,1,12,6,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430998 : Forces 13 101 15 [3,1,0,6,11,9,12,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430999 : Forces 13 101 15 [3,1,14,6,11,9,12,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431000 : Forces 13 101 15 [3,1,0,6,11,9,12,10,14,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step401268 : Forces 13 101 14 [3,1,0,6,11,9,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step430998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343599 : Forces 13 101 13 [3,1,0,6,11,9,12,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401268
  decide +kernel

theorem step343600 : Forces 13 101 13 [3,1,0,6,11,9,0,10,12,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step247293 : Forces 13 101 12 [3,1,0,6,11,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step343597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343599⟩, True.intro⟩, step343600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343601 : Forces 13 101 13 [3,1,0,6,0,9,11,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step343602 : Forces 13 101 13 [3,1,12,6,0,9,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step343603 : Forces 13 101 13 [3,1,0,6,12,9,11,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step343604 : Forces 13 101 13 [3,1,0,6,0,9,11,10,12,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step247294 : Forces 13 101 12 [3,1,0,6,0,9,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step343601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343602⟩, True.intro⟩, step343603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247295 : Forces 13 101 12 [3,1,0,6,0,9,0,10,11,8,5,2] [] Required := by
  refine priced 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step162046 : Forces 13 101 11 [3,1,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step247291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247292⟩, True.intro⟩, step247293⟩, True.intro⟩, step247294⟩, True.intro⟩, step247295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162047 : Forces 13 101 11 [3,1,0,6,0,9,0,0,10,8,5,2] [] Required := by
  refine priced 10002 [(556,p 0x5d320e61e314824418820c2),(1111,p 0x4d11ce61a314824418820c2),(2777,p 0x44739c294a)] ?_
  decide +kernel

theorem step96895 : Forces 13 101 10 [3,1,0,6,0,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step162042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162043⟩, True.intro⟩, step162044⟩, True.intro⟩, step162045⟩, step162046⟩, step162047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162048 : Forces 13 101 11 [3,1,0,6,0,0,9,0,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step162049 : Forces 13 101 11 [3,1,10,6,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x134c841c79a2948)] ?_
  decide +kernel

theorem step247296 : Forces 13 101 12 [3,1,0,6,10,0,9,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step247297 : Forces 13 101 12 [3,1,11,6,10,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step343605 : Forces 13 101 13 [3,1,0,6,10,11,9,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step343606 : Forces 13 101 13 [3,1,12,6,10,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step343607 : Forces 13 101 13 [3,1,0,6,10,11,9,12,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step343608 : Forces 13 101 13 [3,1,0,6,10,11,9,0,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step247298 : Forces 13 101 12 [3,1,0,6,10,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step343605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343607⟩, step343608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343609 : Forces 13 101 13 [3,1,0,6,10,0,9,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step343610 : Forces 13 101 13 [3,1,12,6,10,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431001 : Forces 13 101 15 [3,1,0,6,10,12,9,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431002 : Forces 13 101 15 [3,1,14,6,10,12,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431003 : Forces 13 101 15 [3,1,0,6,10,12,9,11,14,8,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step401269 : Forces 13 101 14 [3,1,0,6,10,12,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step431001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343611 : Forces 13 101 13 [3,1,0,6,10,12,9,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401269
  decide +kernel

theorem step343612 : Forces 13 101 13 [3,1,0,6,10,0,9,11,12,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step247299 : Forces 13 101 12 [3,1,0,6,10,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step343609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343610⟩, True.intro⟩, True.intro⟩, step343611⟩, True.intro⟩, True.intro⟩, step343612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343613 : Forces 13 101 13 [3,1,0,6,10,0,9,0,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step343614 : Forces 13 101 13 [3,1,12,6,10,0,9,0,11,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431004 : Forces 13 101 15 [3,1,0,6,10,12,9,0,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step431005 : Forces 13 101 15 [3,1,14,6,10,12,9,0,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450480 : Forces 13 101 18 [3,1,0,6,10,12,9,14,11,8,5,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450481 : Forces 13 101 18 [3,1,17,6,10,12,9,14,11,8,5,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step449082 : Forces 13 101 17 [3,1,0,6,10,12,9,14,11,8,5,2] [] Required := by
  refine splitGap ?_ step450480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444005 : Forces 13 101 16 [3,1,0,6,10,12,9,14,11,8,5,2] [] Required := by
  refine advance 3 5 ?_ step449082
  decide +kernel

theorem step431006 : Forces 13 101 15 [3,1,0,6,10,12,9,14,11,8,5,2] [] Required := by
  refine advance 9 12 ?_ step444005
  decide +kernel

theorem step401270 : Forces 13 101 14 [3,1,0,6,10,12,9,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step431004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343615 : Forces 13 101 13 [3,1,0,6,10,12,9,0,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401270
  decide +kernel

theorem step431007 : Forces 13 101 15 [3,1,0,6,10,0,9,12,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step431008 : Forces 13 101 15 [3,1,14,6,10,0,9,12,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431009 : Forces 13 101 15 [3,1,0,6,10,14,9,12,11,8,5,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step401271 : Forces 13 101 14 [3,1,0,6,10,0,9,12,11,8,5,2] [] Required := by
  refine splitGap ?_ step431007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431008⟩, True.intro⟩, True.intro⟩, step431009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343616 : Forces 13 101 13 [3,1,0,6,10,0,9,12,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401271
  decide +kernel

theorem step247300 : Forces 13 101 12 [3,1,0,6,10,0,9,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step343613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343614⟩, True.intro⟩, True.intro⟩, step343615⟩, True.intro⟩, step343616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162050 : Forces 13 101 11 [3,1,0,6,10,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step247296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247297⟩, True.intro⟩, True.intro⟩, step247298⟩, True.intro⟩, step247299⟩, step247300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247301 : Forces 13 101 12 [3,1,0,6,0,10,9,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step247302 : Forces 13 101 12 [3,1,11,6,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step343617 : Forces 13 101 13 [3,1,0,6,11,10,9,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step343618 : Forces 13 101 13 [3,1,12,6,11,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step343619 : Forces 13 101 13 [3,1,0,6,11,10,9,12,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step343620 : Forces 13 101 13 [3,1,0,6,11,10,9,0,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step247303 : Forces 13 101 12 [3,1,0,6,11,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step343617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343619⟩, step343620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343621 : Forces 13 101 13 [3,1,0,6,0,10,9,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step343622 : Forces 13 101 13 [3,1,12,6,0,10,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431010 : Forces 13 101 15 [3,1,0,6,12,10,9,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431011 : Forces 13 101 15 [3,1,14,6,12,10,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431012 : Forces 13 101 15 [3,1,0,6,12,10,9,11,14,8,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step401272 : Forces 13 101 14 [3,1,0,6,12,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step431010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343623 : Forces 13 101 13 [3,1,0,6,12,10,9,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401272
  decide +kernel

theorem step343624 : Forces 13 101 13 [3,1,0,6,0,10,9,11,12,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step247304 : Forces 13 101 12 [3,1,0,6,0,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step343621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343622⟩, True.intro⟩, step343623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247305 : Forces 13 101 12 [3,1,0,6,0,10,9,0,11,8,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step162051 : Forces 13 101 11 [3,1,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step247301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247302⟩, True.intro⟩, step247303⟩, True.intro⟩, True.intro⟩, step247304⟩, step247305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247306 : Forces 13 101 12 [3,1,0,6,0,0,9,10,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step247307 : Forces 13 101 12 [3,1,11,6,0,0,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step343625 : Forces 13 101 13 [3,1,0,6,11,0,9,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step343626 : Forces 13 101 13 [3,1,12,6,11,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431013 : Forces 13 101 15 [3,1,0,6,11,12,9,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431014 : Forces 13 101 15 [3,1,14,6,11,12,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431015 : Forces 13 101 15 [3,1,0,6,11,12,9,10,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step401273 : Forces 13 101 14 [3,1,0,6,11,12,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step431013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343627 : Forces 13 101 13 [3,1,0,6,11,12,9,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401273
  decide +kernel

theorem step431016 : Forces 13 101 15 [3,1,0,6,11,0,9,10,12,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step431017 : Forces 13 101 15 [3,1,14,6,11,0,9,10,12,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431018 : Forces 13 101 15 [3,1,0,6,11,14,9,10,12,8,5,2] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step401274 : Forces 13 101 14 [3,1,0,6,11,0,9,10,12,8,5,2] [] Required := by
  refine splitGap ?_ step431016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431017⟩, True.intro⟩, True.intro⟩, step431018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343628 : Forces 13 101 13 [3,1,0,6,11,0,9,10,12,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401274
  decide +kernel

theorem step247308 : Forces 13 101 12 [3,1,0,6,11,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step343625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343626⟩, True.intro⟩, True.intro⟩, step343627⟩, True.intro⟩, True.intro⟩, step343628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343629 : Forces 13 101 13 [3,1,0,6,0,11,9,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step343630 : Forces 13 101 13 [3,1,12,6,0,11,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431019 : Forces 13 101 15 [3,1,0,6,12,11,9,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431020 : Forces 13 101 15 [3,1,14,6,12,11,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431021 : Forces 13 101 15 [3,1,0,6,12,11,9,10,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step401275 : Forces 13 101 14 [3,1,0,6,12,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step431019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343631 : Forces 13 101 13 [3,1,0,6,12,11,9,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401275
  decide +kernel

theorem step343632 : Forces 13 101 13 [3,1,0,6,0,11,9,10,12,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step247309 : Forces 13 101 12 [3,1,0,6,0,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step343629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343630⟩, True.intro⟩, step343631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247310 : Forces 13 101 12 [3,1,0,6,0,0,9,10,11,8,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step162052 : Forces 13 101 11 [3,1,0,6,0,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step247306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247307⟩, True.intro⟩, step247308⟩, step247309⟩, True.intro⟩, True.intro⟩, step247310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247311 : Forces 13 101 12 [3,1,0,6,0,0,9,0,10,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step247312 : Forces 13 101 12 [3,1,11,6,0,0,9,0,10,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step343633 : Forces 13 101 13 [3,1,0,6,11,0,9,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step343634 : Forces 13 101 13 [3,1,12,6,11,0,9,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step343635 : Forces 13 101 13 [3,1,0,6,11,12,9,0,10,8,5,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step431022 : Forces 13 101 15 [3,1,0,6,11,0,9,12,10,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step431023 : Forces 13 101 15 [3,1,14,6,11,0,9,12,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431024 : Forces 13 101 15 [3,1,0,6,11,14,9,12,10,8,5,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step401276 : Forces 13 101 14 [3,1,0,6,11,0,9,12,10,8,5,2] [] Required := by
  refine splitGap ?_ step431022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431023⟩, True.intro⟩, True.intro⟩, step431024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343636 : Forces 13 101 13 [3,1,0,6,11,0,9,12,10,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401276
  decide +kernel

theorem step247313 : Forces 13 101 12 [3,1,0,6,11,0,9,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step343633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343634⟩, True.intro⟩, True.intro⟩, step343635⟩, True.intro⟩, step343636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343637 : Forces 13 101 13 [3,1,0,6,0,11,9,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step343638 : Forces 13 101 13 [3,1,12,6,0,11,9,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step343639 : Forces 13 101 13 [3,1,0,6,12,11,9,0,10,8,5,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step343640 : Forces 13 101 13 [3,1,0,6,0,11,9,12,10,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step247314 : Forces 13 101 12 [3,1,0,6,0,11,9,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step343637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343638⟩, True.intro⟩, step343639⟩, True.intro⟩, True.intro⟩, step343640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247315 : Forces 13 101 12 [3,1,0,6,0,0,9,11,10,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] ?_
  decide +kernel

theorem step162053 : Forces 13 101 11 [3,1,0,6,0,0,9,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step247311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247312⟩, True.intro⟩, step247313⟩, step247314⟩, True.intro⟩, step247315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96896 : Forces 13 101 10 [3,1,0,6,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step162048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162049⟩, True.intro⟩, step162050⟩, step162051⟩, True.intro⟩, step162052⟩, step162053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162054 : Forces 13 101 11 [3,1,0,6,0,0,0,9,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step162055 : Forces 13 101 11 [3,1,10,6,0,0,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(251,p 0xc9894154d118a40c51862882942),(171,p 0xc9894134d118a40c51862882942),(251,p 0xc94941344f14a40a51852882942),(164,p 0x6494a09a278a520528c2944),(178,p 0x1525282689e2948),(105,p 0x1525282289a2948),(171,p 0x5494a08a2314a),(181,p 0x5494a089e314a),(101,p 0x4c94a089e314a),(181,p 0x94a489e314a),(321,p 0x94a479a294a)] ?_
  decide +kernel

theorem step247316 : Forces 13 101 12 [3,1,0,6,10,0,0,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step247317 : Forces 13 101 12 [3,1,11,6,10,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step343641 : Forces 13 101 13 [3,1,0,6,10,11,0,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step343642 : Forces 13 101 13 [3,1,12,6,10,11,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step343643 : Forces 13 101 13 [3,1,0,6,10,11,12,9,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step343644 : Forces 13 101 13 [3,1,0,6,10,11,0,9,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step247318 : Forces 13 101 12 [3,1,0,6,10,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step343641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343643⟩, True.intro⟩, step343644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343645 : Forces 13 101 13 [3,1,0,6,10,0,11,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step343646 : Forces 13 101 13 [3,1,12,6,10,0,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431025 : Forces 13 101 15 [3,1,0,6,10,12,11,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431026 : Forces 13 101 15 [3,1,14,6,10,12,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431027 : Forces 13 101 15 [3,1,0,6,10,12,11,9,14,8,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step401277 : Forces 13 101 14 [3,1,0,6,10,12,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step431025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343647 : Forces 13 101 13 [3,1,0,6,10,12,11,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401277
  decide +kernel

theorem step343648 : Forces 13 101 13 [3,1,0,6,10,0,11,9,12,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step247319 : Forces 13 101 12 [3,1,0,6,10,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step343645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343646⟩, True.intro⟩, True.intro⟩, step343647⟩, True.intro⟩, True.intro⟩, step343648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247320 : Forces 13 101 12 [3,1,0,6,10,0,0,9,11,8,5,2] [] Required := by
  refine priced 8 [(1,p 0x1344731431882c518820c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step162056 : Forces 13 101 11 [3,1,0,6,10,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step247316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247317⟩, True.intro⟩, True.intro⟩, step247318⟩, step247319⟩, True.intro⟩, step247320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247321 : Forces 13 101 12 [3,1,0,6,0,10,0,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247322 : Forces 13 101 12 [3,1,11,6,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step343649 : Forces 13 101 13 [3,1,0,6,11,10,0,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step343650 : Forces 13 101 13 [3,1,12,6,11,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step343651 : Forces 13 101 13 [3,1,0,6,11,10,12,9,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step343652 : Forces 13 101 13 [3,1,0,6,11,10,0,9,12,8,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step247323 : Forces 13 101 12 [3,1,0,6,11,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step343649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343651⟩, True.intro⟩, step343652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343653 : Forces 13 101 13 [3,1,0,6,0,10,11,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step343654 : Forces 13 101 13 [3,1,12,6,0,10,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431028 : Forces 13 101 15 [3,1,0,6,12,10,11,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431029 : Forces 13 101 15 [3,1,14,6,12,10,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431030 : Forces 13 101 15 [3,1,0,6,12,10,11,9,14,8,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step401278 : Forces 13 101 14 [3,1,0,6,12,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step431028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343655 : Forces 13 101 13 [3,1,0,6,12,10,11,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401278
  decide +kernel

theorem step343656 : Forces 13 101 13 [3,1,0,6,0,10,11,9,12,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step247324 : Forces 13 101 12 [3,1,0,6,0,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step343653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343654⟩, True.intro⟩, step343655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247325 : Forces 13 101 12 [3,1,0,6,0,10,0,9,11,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162057 : Forces 13 101 11 [3,1,0,6,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step247321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247322⟩, True.intro⟩, step247323⟩, True.intro⟩, step247324⟩, True.intro⟩, step247325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247326 : Forces 13 101 12 [3,1,0,6,0,0,10,9,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step247327 : Forces 13 101 12 [3,1,11,6,0,0,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step343657 : Forces 13 101 13 [3,1,0,6,11,0,10,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step343658 : Forces 13 101 13 [3,1,12,6,11,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431031 : Forces 13 101 15 [3,1,0,6,11,12,10,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431032 : Forces 13 101 15 [3,1,14,6,11,12,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431033 : Forces 13 101 15 [3,1,0,6,11,12,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step401279 : Forces 13 101 14 [3,1,0,6,11,12,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step431031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343659 : Forces 13 101 13 [3,1,0,6,11,12,10,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401279
  decide +kernel

theorem step431034 : Forces 13 101 15 [3,1,0,6,11,0,10,9,12,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step431035 : Forces 13 101 15 [3,1,14,6,11,0,10,9,12,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431036 : Forces 13 101 15 [3,1,0,6,11,14,10,9,12,8,5,2] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step401280 : Forces 13 101 14 [3,1,0,6,11,0,10,9,12,8,5,2] [] Required := by
  refine splitGap ?_ step431034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431035⟩, True.intro⟩, True.intro⟩, step431036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343660 : Forces 13 101 13 [3,1,0,6,11,0,10,9,12,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401280
  decide +kernel

theorem step247328 : Forces 13 101 12 [3,1,0,6,11,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step343657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343658⟩, True.intro⟩, True.intro⟩, step343659⟩, True.intro⟩, True.intro⟩, step343660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343661 : Forces 13 101 13 [3,1,0,6,0,11,10,9,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step343662 : Forces 13 101 13 [3,1,12,6,0,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step431037 : Forces 13 101 15 [3,1,0,6,12,11,10,9,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431038 : Forces 13 101 15 [3,1,14,6,12,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step431039 : Forces 13 101 15 [3,1,0,6,12,11,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step401281 : Forces 13 101 14 [3,1,0,6,12,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step431037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343663 : Forces 13 101 13 [3,1,0,6,12,11,10,9,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step401281
  decide +kernel

theorem step343664 : Forces 13 101 13 [3,1,0,6,0,11,10,9,12,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step247329 : Forces 13 101 12 [3,1,0,6,0,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step343661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343662⟩, True.intro⟩, step343663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247330 : Forces 13 101 12 [3,1,0,6,0,0,10,9,11,8,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step162058 : Forces 13 101 11 [3,1,0,6,0,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step247326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247327⟩, True.intro⟩, step247328⟩, step247329⟩, True.intro⟩, True.intro⟩, step247330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162059 : Forces 13 101 11 [3,1,0,6,0,0,0,9,10,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step96897 : Forces 13 101 10 [3,1,0,6,0,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step162054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162055⟩, True.intro⟩, step162056⟩, step162057⟩, step162058⟩, True.intro⟩, step162059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96898 : Forces 13 101 10 [3,1,0,6,0,0,0,0,9,8,5,2] [] Required := by
  refine priced 11 [(1,p 0xaa679a314824418820c2),(1,p 0x9a279a314824418818c2),(3,p 0x2279a294a)] ?_
  decide +kernel

theorem step47198 : Forces 13 101 9 [3,1,0,6,0,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step96892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96893⟩, True.intro⟩, step96894⟩, step96895⟩, step96896⟩, step96897⟩, step96898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47199 : Forces 13 101 9 [3,1,0,0,6,0,0,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step47200 : Forces 13 101 9 [3,1,8,0,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x6594d344731468a41852082902),(2500,p 0x55344f3463142108),(2500,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step96899 : Forces 13 101 10 [3,1,0,8,6,0,0,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step96900 : Forces 13 101 10 [3,1,9,8,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step162060 : Forces 13 101 11 [3,1,0,8,6,9,0,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step162061 : Forces 13 101 11 [3,1,10,8,6,9,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step247331 : Forces 13 101 12 [3,1,0,8,6,9,10,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step247332 : Forces 13 101 12 [3,1,11,8,6,9,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step343665 : Forces 13 101 13 [3,1,0,8,6,9,10,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343666 : Forces 13 101 13 [3,1,12,8,6,9,10,11,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step343667 : Forces 13 101 13 [3,1,0,8,6,9,10,11,12,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step343668 : Forces 13 101 13 [3,1,0,8,6,9,10,11,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247333 : Forces 13 101 12 [3,1,0,8,6,9,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step343665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343667⟩, step343668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343669 : Forces 13 101 13 [3,1,0,8,6,9,10,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343670 : Forces 13 101 13 [3,1,12,8,6,9,10,0,11,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step343671 : Forces 13 101 13 [3,1,0,8,6,9,10,12,11,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step343672 : Forces 13 101 13 [3,1,0,8,6,9,10,0,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247334 : Forces 13 101 12 [3,1,0,8,6,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step343669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343671⟩, True.intro⟩, step343672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343673 : Forces 13 101 13 [3,1,0,8,6,9,10,0,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step343674 : Forces 13 101 13 [3,1,12,8,6,9,10,0,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step401282 : Forces 13 101 14 [3,1,0,8,6,9,10,12,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401283 : Forces 13 101 14 [3,1,13,8,6,9,10,12,0,11,5,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step401284 : Forces 13 101 14 [3,1,0,8,6,9,10,12,13,11,5,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step343675 : Forces 13 101 13 [3,1,0,8,6,9,10,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step401282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343676 : Forces 13 101 13 [3,1,0,8,6,9,10,0,12,11,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step247335 : Forces 13 101 12 [3,1,0,8,6,9,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step343673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343675⟩, step343676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162062 : Forces 13 101 11 [3,1,0,8,6,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step247331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247333⟩, step247334⟩, step247335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247336 : Forces 13 101 12 [3,1,0,8,6,9,0,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step247337 : Forces 13 101 12 [3,1,11,8,6,9,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step343677 : Forces 13 101 13 [3,1,0,8,6,9,11,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step343678 : Forces 13 101 13 [3,1,12,8,6,9,11,10,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step401285 : Forces 13 101 14 [3,1,0,8,6,9,11,10,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401286 : Forces 13 101 14 [3,1,13,8,6,9,11,10,12,0,5,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step401287 : Forces 13 101 14 [3,1,0,8,6,9,11,10,12,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step343679 : Forces 13 101 13 [3,1,0,8,6,9,11,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step401285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401288 : Forces 13 101 14 [3,1,0,8,6,9,11,10,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401289 : Forces 13 101 14 [3,1,13,8,6,9,11,10,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401290 : Forces 13 101 14 [3,1,0,8,6,9,11,10,13,12,5,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step343680 : Forces 13 101 13 [3,1,0,8,6,9,11,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step401288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247338 : Forces 13 101 12 [3,1,0,8,6,9,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step343677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343679⟩, step343680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343681 : Forces 13 101 13 [3,1,0,8,6,9,0,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343682 : Forces 13 101 13 [3,1,12,8,6,9,0,10,11,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step343683 : Forces 13 101 13 [3,1,0,8,6,9,12,10,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step343684 : Forces 13 101 13 [3,1,0,8,6,9,0,10,11,12,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step247339 : Forces 13 101 12 [3,1,0,8,6,9,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step343681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343683⟩, True.intro⟩, True.intro⟩, step343684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343685 : Forces 13 101 13 [3,1,0,8,6,9,0,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step343686 : Forces 13 101 13 [3,1,12,8,6,9,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step401291 : Forces 13 101 14 [3,1,0,8,6,9,12,10,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401292 : Forces 13 101 14 [3,1,13,8,6,9,12,10,0,11,5,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step401293 : Forces 13 101 14 [3,1,0,8,6,9,12,10,13,11,5,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step343687 : Forces 13 101 13 [3,1,0,8,6,9,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step401291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343688 : Forces 13 101 13 [3,1,0,8,6,9,0,10,12,11,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step247340 : Forces 13 101 12 [3,1,0,8,6,9,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step343685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343687⟩, True.intro⟩, step343688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162063 : Forces 13 101 11 [3,1,0,8,6,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step247336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247338⟩, True.intro⟩, step247339⟩, step247340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247341 : Forces 13 101 12 [3,1,0,8,6,9,0,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step247342 : Forces 13 101 12 [3,1,11,8,6,9,0,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step343689 : Forces 13 101 13 [3,1,0,8,6,9,11,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step343690 : Forces 13 101 13 [3,1,12,8,6,9,11,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step343691 : Forces 13 101 13 [3,1,0,8,6,9,11,12,10,0,5,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step401294 : Forces 13 101 14 [3,1,0,8,6,9,11,0,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step401295 : Forces 13 101 14 [3,1,13,8,6,9,11,0,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401296 : Forces 13 101 14 [3,1,0,8,6,9,11,13,10,12,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step343692 : Forces 13 101 13 [3,1,0,8,6,9,11,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step401294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247343 : Forces 13 101 12 [3,1,0,8,6,9,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step343689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343691⟩, True.intro⟩, step343692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343693 : Forces 13 101 13 [3,1,0,8,6,9,0,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step343694 : Forces 13 101 13 [3,1,12,8,6,9,0,11,10,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step343695 : Forces 13 101 13 [3,1,0,8,6,9,12,11,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step401297 : Forces 13 101 14 [3,1,0,8,6,9,0,11,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401298 : Forces 13 101 14 [3,1,13,8,6,9,0,11,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401299 : Forces 13 101 14 [3,1,0,8,6,9,13,11,10,12,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step343696 : Forces 13 101 13 [3,1,0,8,6,9,0,11,10,12,5,2] [] Required := by
  refine splitGap ?_ step401297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247344 : Forces 13 101 12 [3,1,0,8,6,9,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step343693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343695⟩, True.intro⟩, True.intro⟩, step343696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step343697 : Forces 13 101 13 [3,1,0,8,6,9,0,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step343698 : Forces 13 101 13 [3,1,12,8,6,9,0,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step343699 : Forces 13 101 13 [3,1,0,8,6,9,12,0,10,11,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step401300 : Forces 13 101 14 [3,1,0,8,6,9,0,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401301 : Forces 13 101 14 [3,1,13,8,6,9,0,12,10,11,5,2] [] Required := by
  refine collision 1 5 8 12 28 ?_
  decide +kernel

theorem step401302 : Forces 13 101 14 [3,1,0,8,6,9,13,12,10,11,5,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step343700 : Forces 13 101 13 [3,1,0,8,6,9,0,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step401300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247345 : Forces 13 101 12 [3,1,0,8,6,9,0,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step343697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step343698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step343699⟩, step343700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162064 : Forces 13 101 11 [3,1,0,8,6,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step247341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247343⟩, step247344⟩, True.intro⟩, step247345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162065 : Forces 13 101 11 [3,1,0,8,6,9,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step96901 : Forces 13 101 10 [3,1,0,8,6,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step162060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162062⟩, step162063⟩, step162064⟩, step162065⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
