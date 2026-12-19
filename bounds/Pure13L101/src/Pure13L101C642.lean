import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step64617 : Forces 13 101 10 [1,6,0,4,8,0,0,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step64618 : Forces 13 101 10 [1,6,9,4,8,0,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step118981 : Forces 13 101 11 [1,6,0,4,8,9,0,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step118982 : Forces 13 101 11 [1,6,10,4,8,9,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step188994 : Forces 13 101 12 [1,6,0,4,8,9,10,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step188995 : Forces 13 101 12 [1,6,11,4,8,9,10,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step188996 : Forces 13 101 12 [1,6,0,4,8,9,10,11,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step361668 : Forces 13 101 14 [1,6,0,4,8,9,10,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step361669 : Forces 13 101 14 [1,6,13,4,8,9,10,0,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step410406 : Forces 13 101 15 [1,6,0,4,8,9,10,13,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410407 : Forces 13 101 15 [1,6,14,4,8,9,10,13,11,0,2,3] [] Required := by
  refine collision 1 4 7 9 24 ?_
  decide +kernel

theorem step410408 : Forces 13 101 15 [1,6,0,4,8,9,10,13,11,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step361670 : Forces 13 101 14 [1,6,0,4,8,9,10,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step410406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410409 : Forces 13 101 15 [1,6,0,4,8,9,10,0,11,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step410410 : Forces 13 101 15 [1,6,14,4,8,9,10,0,11,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step410411 : Forces 13 101 15 [1,6,0,4,8,9,10,14,11,13,2,3] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step361671 : Forces 13 101 14 [1,6,0,4,8,9,10,0,11,13,2,3] [] Required := by
  refine splitGap ?_ step410409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276508 : Forces 13 101 13 [1,6,0,4,8,9,10,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step361668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361670⟩, True.intro⟩, step361671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188997 : Forces 13 101 12 [1,6,0,4,8,9,10,0,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step276508
  decide +kernel

theorem step188998 : Forces 13 101 12 [1,6,0,4,8,9,10,0,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step118983 : Forces 13 101 11 [1,6,0,4,8,9,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step188994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188996⟩, step188997⟩, step188998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188999 : Forces 13 101 12 [1,6,0,4,8,9,0,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step189000 : Forces 13 101 12 [1,6,11,4,8,9,0,10,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step189001 : Forces 13 101 12 [1,6,0,4,8,9,11,10,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step189002 : Forces 13 101 12 [1,6,0,4,8,9,0,10,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step189003 : Forces 13 101 12 [1,6,0,4,8,9,0,10,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step118984 : Forces 13 101 11 [1,6,0,4,8,9,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step188999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189001⟩, True.intro⟩, step189002⟩, step189003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189004 : Forces 13 101 12 [1,6,0,4,8,9,0,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step189005 : Forces 13 101 12 [1,6,11,4,8,9,0,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step361672 : Forces 13 101 14 [1,6,0,4,8,9,11,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step361673 : Forces 13 101 14 [1,6,13,4,8,9,11,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step410412 : Forces 13 101 15 [1,6,0,4,8,9,11,13,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410413 : Forces 13 101 15 [1,6,14,4,8,9,11,13,10,0,2,3] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step410414 : Forces 13 101 15 [1,6,0,4,8,9,11,13,10,14,2,3] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step361674 : Forces 13 101 14 [1,6,0,4,8,9,11,13,10,0,2,3] [] Required := by
  refine splitGap ?_ step410412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361675 : Forces 13 101 14 [1,6,0,4,8,9,11,0,10,13,2,3] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step276509 : Forces 13 101 13 [1,6,0,4,8,9,11,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step361672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361674⟩, True.intro⟩, step361675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189006 : Forces 13 101 12 [1,6,0,4,8,9,11,0,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step276509
  decide +kernel

theorem step189007 : Forces 13 101 12 [1,6,0,4,8,9,0,11,10,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step189008 : Forces 13 101 12 [1,6,0,4,8,9,0,0,10,11,2,3] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step118985 : Forces 13 101 11 [1,6,0,4,8,9,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step189004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189006⟩, step189007⟩, True.intro⟩, step189008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118986 : Forces 13 101 11 [1,6,0,4,8,9,0,0,0,10,2,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step64619 : Forces 13 101 10 [1,6,0,4,8,9,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step118981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118983⟩, step118984⟩, step118985⟩, step118986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118987 : Forces 13 101 11 [1,6,0,4,8,0,9,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step118988 : Forces 13 101 11 [1,6,10,4,8,0,9,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step189009 : Forces 13 101 12 [1,6,0,4,8,10,9,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step189010 : Forces 13 101 12 [1,6,11,4,8,10,9,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step361676 : Forces 13 101 14 [1,6,0,4,8,10,9,11,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step361677 : Forces 13 101 14 [1,6,13,4,8,10,9,11,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step410415 : Forces 13 101 15 [1,6,0,4,8,10,9,11,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410416 : Forces 13 101 15 [1,6,14,4,8,10,9,11,13,0,2,3] [] Required := by
  refine collision 1 4 7 9 24 ?_
  decide +kernel

theorem step410417 : Forces 13 101 15 [1,6,0,4,8,10,9,11,13,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step361678 : Forces 13 101 14 [1,6,0,4,8,10,9,11,13,0,2,3] [] Required := by
  refine splitGap ?_ step410415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361679 : Forces 13 101 14 [1,6,0,4,8,10,9,11,0,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step276510 : Forces 13 101 13 [1,6,0,4,8,10,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step361676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361678⟩, step361679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189011 : Forces 13 101 12 [1,6,0,4,8,10,9,11,0,0,2,3] [] Required := by
  refine advance 3 5 ?_ step276510
  decide +kernel

theorem step361680 : Forces 13 101 14 [1,6,0,4,8,10,9,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step361681 : Forces 13 101 14 [1,6,13,4,8,10,9,0,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step361682 : Forces 13 101 14 [1,6,0,4,8,10,9,13,11,0,2,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step361683 : Forces 13 101 14 [1,6,0,4,8,10,9,0,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step276511 : Forces 13 101 13 [1,6,0,4,8,10,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step361680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361682⟩, True.intro⟩, step361683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189012 : Forces 13 101 12 [1,6,0,4,8,10,9,0,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step276511
  decide +kernel

theorem step189013 : Forces 13 101 12 [1,6,0,4,8,10,9,0,0,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x194c841c420c2c418820c2),(2857,p 0x264210),(1428,p 0x4210)] ?_
  decide +kernel

theorem step118989 : Forces 13 101 11 [1,6,0,4,8,10,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step189009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189011⟩, step189012⟩, step189013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189014 : Forces 13 101 12 [1,6,0,4,8,0,9,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step189015 : Forces 13 101 12 [1,6,11,4,8,0,9,10,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step189016 : Forces 13 101 12 [1,6,0,4,8,11,9,10,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step361684 : Forces 13 101 14 [1,6,0,4,8,0,9,10,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step361685 : Forces 13 101 14 [1,6,13,4,8,0,9,10,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step361686 : Forces 13 101 14 [1,6,0,4,8,13,9,10,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step410418 : Forces 13 101 15 [1,6,0,4,8,0,9,10,11,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step410419 : Forces 13 101 15 [1,6,14,4,8,0,9,10,11,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step410420 : Forces 13 101 15 [1,6,0,4,8,14,9,10,11,13,2,3] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step361687 : Forces 13 101 14 [1,6,0,4,8,0,9,10,11,13,2,3] [] Required := by
  refine splitGap ?_ step410418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410419⟩, True.intro⟩, True.intro⟩, step410420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276512 : Forces 13 101 13 [1,6,0,4,8,0,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step361684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361685⟩, True.intro⟩, True.intro⟩, step361686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189017 : Forces 13 101 12 [1,6,0,4,8,0,9,10,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step276512
  decide +kernel

theorem step410421 : Forces 13 101 15 [1,6,0,4,8,0,9,10,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step410422 : Forces 13 101 15 [1,6,14,4,8,0,9,10,0,11,2,3] [] Required := by
  refine priced 7 [(1,p 0x64a4a04a4e4473143988)] ?_
  decide +kernel

theorem step434986 : Forces 13 101 16 [1,6,0,4,8,14,9,10,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434987 : Forces 13 101 16 [1,6,15,4,8,14,9,10,0,11,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step434988 : Forces 13 101 16 [1,6,0,4,8,14,9,10,15,11,2,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step410423 : Forces 13 101 15 [1,6,0,4,8,14,9,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step434986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434989 : Forces 13 101 16 [1,6,0,4,8,0,9,10,14,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step434990 : Forces 13 101 16 [1,6,15,4,8,0,9,10,14,11,2,3] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step434991 : Forces 13 101 16 [1,6,0,4,8,15,9,10,14,11,2,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step410424 : Forces 13 101 15 [1,6,0,4,8,0,9,10,14,11,2,3] [] Required := by
  refine splitGap ?_ step434989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434990⟩, True.intro⟩, True.intro⟩, step434991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361688 : Forces 13 101 14 [1,6,0,4,8,0,9,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step410421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410422⟩, True.intro⟩, True.intro⟩, step410423⟩, True.intro⟩, True.intro⟩, step410424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276513 : Forces 13 101 13 [1,6,0,4,8,0,9,10,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361688
  decide +kernel

theorem step189018 : Forces 13 101 12 [1,6,0,4,8,0,9,10,0,11,2,3] [] Required := by
  refine advance 3 5 ?_ step276513
  decide +kernel

theorem step118990 : Forces 13 101 11 [1,6,0,4,8,0,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step189014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189015⟩, True.intro⟩, True.intro⟩, step189016⟩, True.intro⟩, True.intro⟩, step189017⟩, step189018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189019 : Forces 13 101 12 [1,6,0,4,8,0,9,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step189020 : Forces 13 101 12 [1,6,11,4,8,0,9,0,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step361689 : Forces 13 101 14 [1,6,0,4,8,11,9,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step361690 : Forces 13 101 14 [1,6,13,4,8,11,9,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step361691 : Forces 13 101 14 [1,6,0,4,8,11,9,13,10,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step361692 : Forces 13 101 14 [1,6,0,4,8,11,9,0,10,13,2,3] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step276514 : Forces 13 101 13 [1,6,0,4,8,11,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step361689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361691⟩, True.intro⟩, step361692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189021 : Forces 13 101 12 [1,6,0,4,8,11,9,0,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step276514
  decide +kernel

theorem step361693 : Forces 13 101 14 [1,6,0,4,8,0,9,11,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step361694 : Forces 13 101 14 [1,6,13,4,8,0,9,11,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step361695 : Forces 13 101 14 [1,6,0,4,8,13,9,11,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step410425 : Forces 13 101 15 [1,6,0,4,8,0,9,11,10,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step410426 : Forces 13 101 15 [1,6,14,4,8,0,9,11,10,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step410427 : Forces 13 101 15 [1,6,0,4,8,14,9,11,10,13,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step361696 : Forces 13 101 14 [1,6,0,4,8,0,9,11,10,13,2,3] [] Required := by
  refine splitGap ?_ step410425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410426⟩, True.intro⟩, True.intro⟩, step410427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276515 : Forces 13 101 13 [1,6,0,4,8,0,9,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step361693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361694⟩, True.intro⟩, True.intro⟩, step361695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189022 : Forces 13 101 12 [1,6,0,4,8,0,9,11,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step276515
  decide +kernel

theorem step189023 : Forces 13 101 12 [1,6,0,4,8,0,9,0,10,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step118991 : Forces 13 101 11 [1,6,0,4,8,0,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step189019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189020⟩, True.intro⟩, True.intro⟩, step189021⟩, True.intro⟩, step189022⟩, True.intro⟩, step189023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118992 : Forces 13 101 11 [1,6,0,4,8,0,9,0,0,10,2,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step64620 : Forces 13 101 10 [1,6,0,4,8,0,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step118987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118988⟩, True.intro⟩, True.intro⟩, step118989⟩, True.intro⟩, step118990⟩, step118991⟩, step118992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118993 : Forces 13 101 11 [1,6,0,4,8,0,0,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step118994 : Forces 13 101 11 [1,6,10,4,8,0,0,9,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step189024 : Forces 13 101 12 [1,6,0,4,8,10,0,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step189025 : Forces 13 101 12 [1,6,11,4,8,10,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step361697 : Forces 13 101 14 [1,6,0,4,8,10,11,9,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step361698 : Forces 13 101 14 [1,6,13,4,8,10,11,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step361699 : Forces 13 101 14 [1,6,0,4,8,10,11,9,13,0,2,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step361700 : Forces 13 101 14 [1,6,0,4,8,10,11,9,0,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step276516 : Forces 13 101 13 [1,6,0,4,8,10,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step361697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361699⟩, step361700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189026 : Forces 13 101 12 [1,6,0,4,8,10,11,9,0,0,2,3] [] Required := by
  refine advance 3 5 ?_ step276516
  decide +kernel

theorem step361701 : Forces 13 101 14 [1,6,0,4,8,10,0,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step361702 : Forces 13 101 14 [1,6,13,4,8,10,0,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step361703 : Forces 13 101 14 [1,6,0,4,8,10,13,9,11,0,2,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step361704 : Forces 13 101 14 [1,6,0,4,8,10,0,9,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step276517 : Forces 13 101 13 [1,6,0,4,8,10,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step361701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361703⟩, True.intro⟩, True.intro⟩, step361704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189027 : Forces 13 101 12 [1,6,0,4,8,10,0,9,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step276517
  decide +kernel

theorem step410428 : Forces 13 101 15 [1,6,0,4,8,10,0,9,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step410429 : Forces 13 101 15 [1,6,14,4,8,10,0,9,0,11,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step434992 : Forces 13 101 16 [1,6,0,4,8,10,14,9,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434993 : Forces 13 101 16 [1,6,15,4,8,10,14,9,0,11,2,3] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step434994 : Forces 13 101 16 [1,6,0,4,8,10,14,9,15,11,2,3] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step410430 : Forces 13 101 15 [1,6,0,4,8,10,14,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step434992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410431 : Forces 13 101 15 [1,6,0,4,8,10,0,9,14,11,2,3] [] Required := by
  refine priced 10 [(1,p 0x990730839439c834518828c2)] ?_
  decide +kernel

theorem step361705 : Forces 13 101 14 [1,6,0,4,8,10,0,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step410428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410430⟩, True.intro⟩, step410431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276518 : Forces 13 101 13 [1,6,0,4,8,10,0,9,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361705
  decide +kernel

theorem step189028 : Forces 13 101 12 [1,6,0,4,8,10,0,9,0,11,2,3] [] Required := by
  refine advance 3 5 ?_ step276518
  decide +kernel

theorem step118995 : Forces 13 101 11 [1,6,0,4,8,10,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step189024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189026⟩, True.intro⟩, step189027⟩, step189028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189029 : Forces 13 101 12 [1,6,0,4,8,0,10,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step189030 : Forces 13 101 12 [1,6,11,4,8,0,10,9,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step189031 : Forces 13 101 12 [1,6,0,4,8,11,10,9,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step361706 : Forces 13 101 14 [1,6,0,4,8,0,10,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step361707 : Forces 13 101 14 [1,6,13,4,8,0,10,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step410432 : Forces 13 101 15 [1,6,0,4,8,13,10,9,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410433 : Forces 13 101 15 [1,6,14,4,8,13,10,9,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step410434 : Forces 13 101 15 [1,6,0,4,8,13,10,9,11,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step361708 : Forces 13 101 14 [1,6,0,4,8,13,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step410432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410435 : Forces 13 101 15 [1,6,0,4,8,0,10,9,11,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step410436 : Forces 13 101 15 [1,6,14,4,8,0,10,9,11,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step410437 : Forces 13 101 15 [1,6,0,4,8,14,10,9,11,13,2,3] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step361709 : Forces 13 101 14 [1,6,0,4,8,0,10,9,11,13,2,3] [] Required := by
  refine splitGap ?_ step410435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410436⟩, True.intro⟩, True.intro⟩, step410437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276519 : Forces 13 101 13 [1,6,0,4,8,0,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step361706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361707⟩, True.intro⟩, True.intro⟩, step361708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189032 : Forces 13 101 12 [1,6,0,4,8,0,10,9,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step276519
  decide +kernel

theorem step410438 : Forces 13 101 15 [1,6,0,4,8,0,10,9,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step410439 : Forces 13 101 15 [1,6,14,4,8,0,10,9,0,11,2,3] [] Required := by
  refine priced 7 [(1,p 0x64a4a04a4e4473143988)] ?_
  decide +kernel

theorem step434995 : Forces 13 101 16 [1,6,0,4,8,14,10,9,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434996 : Forces 13 101 16 [1,6,15,4,8,14,10,9,0,11,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step434997 : Forces 13 101 16 [1,6,0,4,8,14,10,9,15,11,2,3] [] Required := by
  refine collision 3 6 8 10 26 ?_
  decide +kernel

theorem step410440 : Forces 13 101 15 [1,6,0,4,8,14,10,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step434995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434998 : Forces 13 101 16 [1,6,0,4,8,0,10,9,14,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step434999 : Forces 13 101 16 [1,6,15,4,8,0,10,9,14,11,2,3] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step435000 : Forces 13 101 16 [1,6,0,4,8,15,10,9,14,11,2,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step410441 : Forces 13 101 15 [1,6,0,4,8,0,10,9,14,11,2,3] [] Required := by
  refine splitGap ?_ step434998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434999⟩, True.intro⟩, True.intro⟩, step435000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361710 : Forces 13 101 14 [1,6,0,4,8,0,10,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step410438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410439⟩, True.intro⟩, True.intro⟩, step410440⟩, True.intro⟩, True.intro⟩, step410441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276520 : Forces 13 101 13 [1,6,0,4,8,0,10,9,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361710
  decide +kernel

theorem step189033 : Forces 13 101 12 [1,6,0,4,8,0,10,9,0,11,2,3] [] Required := by
  refine advance 3 5 ?_ step276520
  decide +kernel

theorem step118996 : Forces 13 101 11 [1,6,0,4,8,0,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step189029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189030⟩, True.intro⟩, True.intro⟩, step189031⟩, True.intro⟩, True.intro⟩, step189032⟩, step189033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189034 : Forces 13 101 12 [1,6,0,4,8,0,0,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step189035 : Forces 13 101 12 [1,6,11,4,8,0,0,9,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step189036 : Forces 13 101 12 [1,6,0,4,8,11,0,9,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step361711 : Forces 13 101 14 [1,6,0,4,8,0,11,9,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step361712 : Forces 13 101 14 [1,6,13,4,8,0,11,9,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step410442 : Forces 13 101 15 [1,6,0,4,8,13,11,9,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410443 : Forces 13 101 15 [1,6,14,4,8,13,11,9,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step410444 : Forces 13 101 15 [1,6,0,4,8,13,11,9,10,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step361713 : Forces 13 101 14 [1,6,0,4,8,13,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step410442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410445 : Forces 13 101 15 [1,6,0,4,8,0,11,9,10,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step410446 : Forces 13 101 15 [1,6,14,4,8,0,11,9,10,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step410447 : Forces 13 101 15 [1,6,0,4,8,14,11,9,10,13,2,3] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step361714 : Forces 13 101 14 [1,6,0,4,8,0,11,9,10,13,2,3] [] Required := by
  refine splitGap ?_ step410445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410446⟩, True.intro⟩, True.intro⟩, step410447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276521 : Forces 13 101 13 [1,6,0,4,8,0,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step361711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361712⟩, True.intro⟩, True.intro⟩, step361713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189037 : Forces 13 101 12 [1,6,0,4,8,0,11,9,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step276521
  decide +kernel

theorem step189038 : Forces 13 101 12 [1,6,0,4,8,0,0,9,10,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step118997 : Forces 13 101 11 [1,6,0,4,8,0,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step189034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189035⟩, True.intro⟩, True.intro⟩, step189036⟩, step189037⟩, True.intro⟩, True.intro⟩, step189038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118998 : Forces 13 101 11 [1,6,0,4,8,0,0,9,0,10,2,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step64621 : Forces 13 101 10 [1,6,0,4,8,0,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step118993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118994⟩, True.intro⟩, True.intro⟩, step118995⟩, step118996⟩, True.intro⟩, step118997⟩, step118998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118999 : Forces 13 101 11 [1,6,0,4,8,0,0,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step119000 : Forces 13 101 11 [1,6,10,4,8,0,0,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step189039 : Forces 13 101 12 [1,6,0,4,8,10,0,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step189040 : Forces 13 101 12 [1,6,11,4,8,10,0,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step361715 : Forces 13 101 14 [1,6,0,4,8,10,11,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step361716 : Forces 13 101 14 [1,6,13,4,8,10,11,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step361717 : Forces 13 101 14 [1,6,0,4,8,10,11,13,9,0,2,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step361718 : Forces 13 101 14 [1,6,0,4,8,10,11,0,9,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step276522 : Forces 13 101 13 [1,6,0,4,8,10,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step361715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361717⟩, True.intro⟩, step361718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189041 : Forces 13 101 12 [1,6,0,4,8,10,11,0,9,0,2,3] [] Required := by
  refine advance 3 5 ?_ step276522
  decide +kernel

theorem step361719 : Forces 13 101 14 [1,6,0,4,8,10,0,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step361720 : Forces 13 101 14 [1,6,13,4,8,10,0,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step410448 : Forces 13 101 15 [1,6,0,4,8,10,13,11,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410449 : Forces 13 101 15 [1,6,14,4,8,10,13,11,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step410450 : Forces 13 101 15 [1,6,0,4,8,10,13,11,9,14,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step361721 : Forces 13 101 14 [1,6,0,4,8,10,13,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step410448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361722 : Forces 13 101 14 [1,6,0,4,8,10,0,11,9,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step276523 : Forces 13 101 13 [1,6,0,4,8,10,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step361719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361721⟩, True.intro⟩, True.intro⟩, step361722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189042 : Forces 13 101 12 [1,6,0,4,8,10,0,11,9,0,2,3] [] Required := by
  refine advance 3 5 ?_ step276523
  decide +kernel

theorem step189043 : Forces 13 101 12 [1,6,0,4,8,10,0,0,9,11,2,3] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step119001 : Forces 13 101 11 [1,6,0,4,8,10,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step189039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189041⟩, step189042⟩, True.intro⟩, step189043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189044 : Forces 13 101 12 [1,6,0,4,8,0,10,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step189045 : Forces 13 101 12 [1,6,11,4,8,0,10,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step361723 : Forces 13 101 14 [1,6,0,4,8,11,10,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step361724 : Forces 13 101 14 [1,6,13,4,8,11,10,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step361725 : Forces 13 101 14 [1,6,0,4,8,11,10,13,9,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step410451 : Forces 13 101 15 [1,6,0,4,8,11,10,0,9,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step410452 : Forces 13 101 15 [1,6,14,4,8,11,10,0,9,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step410453 : Forces 13 101 15 [1,6,0,4,8,11,10,14,9,13,2,3] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step361726 : Forces 13 101 14 [1,6,0,4,8,11,10,0,9,13,2,3] [] Required := by
  refine splitGap ?_ step410451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276524 : Forces 13 101 13 [1,6,0,4,8,11,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step361723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361725⟩, True.intro⟩, step361726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189046 : Forces 13 101 12 [1,6,0,4,8,11,10,0,9,0,2,3] [] Required := by
  refine advance 3 5 ?_ step276524
  decide +kernel

theorem step361727 : Forces 13 101 14 [1,6,0,4,8,0,10,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step361728 : Forces 13 101 14 [1,6,13,4,8,0,10,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step361729 : Forces 13 101 14 [1,6,0,4,8,13,10,11,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step410454 : Forces 13 101 15 [1,6,0,4,8,0,10,11,9,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step410455 : Forces 13 101 15 [1,6,14,4,8,0,10,11,9,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step410456 : Forces 13 101 15 [1,6,0,4,8,14,10,11,9,13,2,3] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step361730 : Forces 13 101 14 [1,6,0,4,8,0,10,11,9,13,2,3] [] Required := by
  refine splitGap ?_ step410454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410455⟩, True.intro⟩, True.intro⟩, step410456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276525 : Forces 13 101 13 [1,6,0,4,8,0,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step361727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361728⟩, True.intro⟩, True.intro⟩, step361729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189047 : Forces 13 101 12 [1,6,0,4,8,0,10,11,9,0,2,3] [] Required := by
  refine advance 3 5 ?_ step276525
  decide +kernel

theorem step189048 : Forces 13 101 12 [1,6,0,4,8,0,10,0,9,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step119002 : Forces 13 101 11 [1,6,0,4,8,0,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step189044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189045⟩, True.intro⟩, True.intro⟩, step189046⟩, True.intro⟩, step189047⟩, True.intro⟩, step189048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189049 : Forces 13 101 12 [1,6,0,4,8,0,0,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step189050 : Forces 13 101 12 [1,6,11,4,8,0,0,10,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step189051 : Forces 13 101 12 [1,6,0,4,8,11,0,10,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step361731 : Forces 13 101 14 [1,6,0,4,8,0,11,10,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step361732 : Forces 13 101 14 [1,6,13,4,8,0,11,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step361733 : Forces 13 101 14 [1,6,0,4,8,13,11,10,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step410457 : Forces 13 101 15 [1,6,0,4,8,0,11,10,9,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step410458 : Forces 13 101 15 [1,6,14,4,8,0,11,10,9,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step410459 : Forces 13 101 15 [1,6,0,4,8,14,11,10,9,13,2,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step361734 : Forces 13 101 14 [1,6,0,4,8,0,11,10,9,13,2,3] [] Required := by
  refine splitGap ?_ step410457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410458⟩, True.intro⟩, True.intro⟩, step410459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276526 : Forces 13 101 13 [1,6,0,4,8,0,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step361731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361732⟩, True.intro⟩, True.intro⟩, step361733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189052 : Forces 13 101 12 [1,6,0,4,8,0,11,10,9,0,2,3] [] Required := by
  refine advance 3 5 ?_ step276526
  decide +kernel

theorem step189053 : Forces 13 101 12 [1,6,0,4,8,0,0,10,9,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step119003 : Forces 13 101 11 [1,6,0,4,8,0,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step189049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189050⟩, True.intro⟩, True.intro⟩, step189051⟩, step189052⟩, True.intro⟩, True.intro⟩, step189053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119004 : Forces 13 101 11 [1,6,0,4,8,0,0,0,9,10,2,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step64622 : Forces 13 101 10 [1,6,0,4,8,0,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step118999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119000⟩, True.intro⟩, True.intro⟩, step119001⟩, step119002⟩, step119003⟩, True.intro⟩, step119004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64623 : Forces 13 101 10 [1,6,0,4,8,0,0,0,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x4d13c631818c6)] ?_
  decide +kernel

theorem step30495 : Forces 13 101 9 [1,6,0,4,8,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64618⟩, True.intro⟩, True.intro⟩, step64619⟩, step64620⟩, step64621⟩, step64622⟩, step64623⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
