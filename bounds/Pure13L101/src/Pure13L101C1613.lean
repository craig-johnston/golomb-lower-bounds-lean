import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step150366 : Forces 13 101 11 [1,6,0,0,0,4,9,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step229637 : Forces 13 101 12 [1,6,10,0,0,4,9,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step323442 : Forces 13 101 13 [1,6,10,11,0,4,9,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step323443 : Forces 13 101 13 [1,6,10,11,12,4,9,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step323444 : Forces 13 101 13 [1,6,10,11,0,4,9,12,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step323445 : Forces 13 101 13 [1,6,10,11,0,4,9,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229638 : Forces 13 101 12 [1,6,10,11,0,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323443⟩, True.intro⟩, True.intro⟩, step323444⟩, True.intro⟩, step323445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323446 : Forces 13 101 13 [1,6,10,0,11,4,9,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step426222 : Forces 13 101 15 [1,6,10,12,11,4,9,0,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426223 : Forces 13 101 15 [1,6,10,12,11,4,9,14,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step426224 : Forces 13 101 15 [1,6,10,12,11,4,9,0,8,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step390608 : Forces 13 101 14 [1,6,10,12,11,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step426222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426223⟩, True.intro⟩, step426224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323447 : Forces 13 101 13 [1,6,10,12,11,4,9,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390608
  decide +kernel

theorem step426225 : Forces 13 101 15 [1,6,10,0,11,4,9,12,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426226 : Forces 13 101 15 [1,6,10,14,11,4,9,12,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step426227 : Forces 13 101 15 [1,6,10,0,11,4,9,12,8,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step390609 : Forces 13 101 14 [1,6,10,0,11,4,9,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step426225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323448 : Forces 13 101 13 [1,6,10,0,11,4,9,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390609
  decide +kernel

theorem step323449 : Forces 13 101 13 [1,6,10,0,11,4,9,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229639 : Forces 13 101 12 [1,6,10,0,11,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323448⟩, True.intro⟩, step323449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323450 : Forces 13 101 13 [1,6,10,0,0,4,9,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step323451 : Forces 13 101 13 [1,6,10,12,0,4,9,11,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step323452 : Forces 13 101 13 [1,6,10,0,12,4,9,11,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step323453 : Forces 13 101 13 [1,6,10,0,0,4,9,11,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229640 : Forces 13 101 12 [1,6,10,0,0,4,9,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step323450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323451⟩, step323452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229641 : Forces 13 101 12 [1,6,10,0,0,4,9,0,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150367 : Forces 13 101 11 [1,6,10,0,0,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step229637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229638⟩, step229639⟩, True.intro⟩, True.intro⟩, step229640⟩, True.intro⟩, step229641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229642 : Forces 13 101 12 [1,6,0,10,0,4,9,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step323454 : Forces 13 101 13 [1,6,11,10,0,4,9,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step426228 : Forces 13 101 15 [1,6,11,10,12,4,9,0,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426229 : Forces 13 101 15 [1,6,11,10,12,4,9,14,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step426230 : Forces 13 101 15 [1,6,11,10,12,4,9,0,8,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step390610 : Forces 13 101 14 [1,6,11,10,12,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step426228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426229⟩, True.intro⟩, step426230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323455 : Forces 13 101 13 [1,6,11,10,12,4,9,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390610
  decide +kernel

theorem step323456 : Forces 13 101 13 [1,6,11,10,0,4,9,12,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step323457 : Forces 13 101 13 [1,6,11,10,0,4,9,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229643 : Forces 13 101 12 [1,6,11,10,0,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323455⟩, True.intro⟩, True.intro⟩, step323456⟩, True.intro⟩, step323457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323458 : Forces 13 101 13 [1,6,0,10,11,4,9,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step426231 : Forces 13 101 15 [1,6,12,10,11,4,9,0,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426232 : Forces 13 101 15 [1,6,12,10,11,4,9,14,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step426233 : Forces 13 101 15 [1,6,12,10,11,4,9,0,8,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step390611 : Forces 13 101 14 [1,6,12,10,11,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step426231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426232⟩, True.intro⟩, step426233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323459 : Forces 13 101 13 [1,6,12,10,11,4,9,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390611
  decide +kernel

theorem step323460 : Forces 13 101 13 [1,6,0,10,11,4,9,12,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step323461 : Forces 13 101 13 [1,6,0,10,11,4,9,0,8,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step229644 : Forces 13 101 12 [1,6,0,10,11,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323460⟩, True.intro⟩, step323461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323462 : Forces 13 101 13 [1,6,0,10,0,4,9,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323463 : Forces 13 101 13 [1,6,12,10,0,4,9,11,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step426234 : Forces 13 101 15 [1,6,0,10,12,4,9,11,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426235 : Forces 13 101 15 [1,6,14,10,12,4,9,11,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step426236 : Forces 13 101 15 [1,6,0,10,12,4,9,11,8,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step390612 : Forces 13 101 14 [1,6,0,10,12,4,9,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step426234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323464 : Forces 13 101 13 [1,6,0,10,12,4,9,11,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390612
  decide +kernel

theorem step323465 : Forces 13 101 13 [1,6,0,10,0,4,9,11,8,12,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step229645 : Forces 13 101 12 [1,6,0,10,0,4,9,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step323462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323463⟩, True.intro⟩, step323464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323466 : Forces 13 101 13 [1,6,0,10,0,4,9,0,8,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step323467 : Forces 13 101 13 [1,6,12,10,0,4,9,0,8,11,3,2] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step323468 : Forces 13 101 13 [1,6,0,10,12,4,9,0,8,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step323469 : Forces 13 101 13 [1,6,0,10,0,4,9,12,8,11,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step229646 : Forces 13 101 12 [1,6,0,10,0,4,9,0,8,11,3,2] [] Required := by
  refine splitGap ?_ step323466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323467⟩, True.intro⟩, step323468⟩, True.intro⟩, True.intro⟩, step323469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150368 : Forces 13 101 11 [1,6,0,10,0,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step229642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229643⟩, True.intro⟩, step229644⟩, True.intro⟩, True.intro⟩, step229645⟩, True.intro⟩, step229646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229647 : Forces 13 101 12 [1,6,0,0,10,4,9,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step323470 : Forces 13 101 13 [1,6,11,0,10,4,9,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step323471 : Forces 13 101 13 [1,6,11,12,10,4,9,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step442247 : Forces 13 101 16 [1,6,11,0,10,4,9,12,8,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442248 : Forces 13 101 16 [1,6,11,15,10,4,9,12,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step442249 : Forces 13 101 16 [1,6,11,0,10,4,9,12,8,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step426237 : Forces 13 101 15 [1,6,11,0,10,4,9,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step442247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390613 : Forces 13 101 14 [1,6,11,0,10,4,9,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step426237
  decide +kernel

theorem step323472 : Forces 13 101 13 [1,6,11,0,10,4,9,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390613
  decide +kernel

theorem step323473 : Forces 13 101 13 [1,6,11,0,10,4,9,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229648 : Forces 13 101 12 [1,6,11,0,10,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323472⟩, True.intro⟩, step323473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323474 : Forces 13 101 13 [1,6,0,11,10,4,9,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step323475 : Forces 13 101 13 [1,6,12,11,10,4,9,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step323476 : Forces 13 101 13 [1,6,0,11,10,4,9,12,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step323477 : Forces 13 101 13 [1,6,0,11,10,4,9,0,8,12,3,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step229649 : Forces 13 101 12 [1,6,0,11,10,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323476⟩, True.intro⟩, step323477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323478 : Forces 13 101 13 [1,6,0,0,10,4,9,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step323479 : Forces 13 101 13 [1,6,12,0,10,4,9,11,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step442250 : Forces 13 101 16 [1,6,0,12,10,4,9,11,8,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442251 : Forces 13 101 16 [1,6,15,12,10,4,9,11,8,0,3,2] [] Required := by
  refine collision 0 4 4 8 34 ?_
  decide +kernel

theorem step442252 : Forces 13 101 16 [1,6,0,12,10,4,9,11,8,15,3,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step426238 : Forces 13 101 15 [1,6,0,12,10,4,9,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step442250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390614 : Forces 13 101 14 [1,6,0,12,10,4,9,11,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step426238
  decide +kernel

theorem step323480 : Forces 13 101 13 [1,6,0,12,10,4,9,11,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390614
  decide +kernel

theorem step323481 : Forces 13 101 13 [1,6,0,0,10,4,9,11,8,12,3,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step229650 : Forces 13 101 12 [1,6,0,0,10,4,9,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step323478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323479⟩, step323480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229651 : Forces 13 101 12 [1,6,0,0,10,4,9,0,8,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150369 : Forces 13 101 11 [1,6,0,0,10,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step229647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229648⟩, step229649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229650⟩, True.intro⟩, step229651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229652 : Forces 13 101 12 [1,6,0,0,0,4,9,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step229653 : Forces 13 101 12 [1,6,11,0,0,4,9,10,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step323482 : Forces 13 101 13 [1,6,0,11,0,4,9,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323483 : Forces 13 101 13 [1,6,12,11,0,4,9,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step323484 : Forces 13 101 13 [1,6,0,11,12,4,9,10,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step323485 : Forces 13 101 13 [1,6,0,11,0,4,9,10,8,12,3,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step229654 : Forces 13 101 12 [1,6,0,11,0,4,9,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step323482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323483⟩, True.intro⟩, step323484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323486 : Forces 13 101 13 [1,6,0,0,11,4,9,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step323487 : Forces 13 101 13 [1,6,12,0,11,4,9,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step323488 : Forces 13 101 13 [1,6,0,12,11,4,9,10,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step323489 : Forces 13 101 13 [1,6,0,0,11,4,9,10,8,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step229655 : Forces 13 101 12 [1,6,0,0,11,4,9,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step323486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323487⟩, step323488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229656 : Forces 13 101 12 [1,6,0,0,0,4,9,10,8,11,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step150370 : Forces 13 101 11 [1,6,0,0,0,4,9,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step229652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229653⟩, step229654⟩, step229655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150371 : Forces 13 101 11 [1,6,0,0,0,4,9,0,8,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88058 : Forces 13 101 10 [1,6,0,0,0,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step150366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150367⟩, step150368⟩, step150369⟩, True.intro⟩, True.intro⟩, step150370⟩, True.intro⟩, step150371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150372 : Forces 13 101 11 [1,6,0,0,0,4,0,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step150373 : Forces 13 101 11 [1,6,10,0,0,4,0,9,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step229657 : Forces 13 101 12 [1,6,0,10,0,4,0,9,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229658 : Forces 13 101 12 [1,6,11,10,0,4,0,9,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step323490 : Forces 13 101 13 [1,6,0,10,11,4,0,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step390615 : Forces 13 101 14 [1,6,12,10,11,4,0,9,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step390616 : Forces 13 101 14 [1,6,12,10,11,4,13,9,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step390617 : Forces 13 101 14 [1,6,12,10,11,4,0,9,8,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step323491 : Forces 13 101 13 [1,6,12,10,11,4,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step390615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390616⟩, True.intro⟩, True.intro⟩, step390617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323492 : Forces 13 101 13 [1,6,0,10,11,4,12,9,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step323493 : Forces 13 101 13 [1,6,0,10,11,4,0,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step229659 : Forces 13 101 12 [1,6,0,10,11,4,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step323490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323492⟩, True.intro⟩, True.intro⟩, step323493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323494 : Forces 13 101 13 [1,6,0,10,0,4,11,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323495 : Forces 13 101 13 [1,6,12,10,0,4,11,9,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step390618 : Forces 13 101 14 [1,6,0,10,12,4,11,9,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390619 : Forces 13 101 14 [1,6,13,10,12,4,11,9,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step390620 : Forces 13 101 14 [1,6,0,10,12,4,11,9,8,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step323496 : Forces 13 101 13 [1,6,0,10,12,4,11,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step390618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323497 : Forces 13 101 13 [1,6,0,10,0,4,11,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step229660 : Forces 13 101 12 [1,6,0,10,0,4,11,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step323494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323495⟩, True.intro⟩, step323496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229661 : Forces 13 101 12 [1,6,0,10,0,4,0,9,8,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step150374 : Forces 13 101 11 [1,6,0,10,0,4,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step229657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229658⟩, True.intro⟩, step229659⟩, True.intro⟩, step229660⟩, True.intro⟩, True.intro⟩, step229661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229662 : Forces 13 101 12 [1,6,0,0,10,4,0,9,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step229663 : Forces 13 101 12 [1,6,11,0,10,4,0,9,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step323498 : Forces 13 101 13 [1,6,0,11,10,4,0,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step390621 : Forces 13 101 14 [1,6,12,11,10,4,0,9,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step390622 : Forces 13 101 14 [1,6,12,11,10,4,13,9,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step390623 : Forces 13 101 14 [1,6,12,11,10,4,0,9,8,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step323499 : Forces 13 101 13 [1,6,12,11,10,4,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step390621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390622⟩, True.intro⟩, True.intro⟩, step390623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323500 : Forces 13 101 13 [1,6,0,11,10,4,12,9,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step323501 : Forces 13 101 13 [1,6,0,11,10,4,0,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step229664 : Forces 13 101 12 [1,6,0,11,10,4,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step323498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323500⟩, True.intro⟩, True.intro⟩, step323501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323502 : Forces 13 101 13 [1,6,0,0,10,4,11,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step390624 : Forces 13 101 14 [1,6,12,0,10,4,11,9,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step390625 : Forces 13 101 14 [1,6,12,13,10,4,11,9,8,0,3,2] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step390626 : Forces 13 101 14 [1,6,12,0,10,4,11,9,8,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step323503 : Forces 13 101 13 [1,6,12,0,10,4,11,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step390624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390627 : Forces 13 101 14 [1,6,0,12,10,4,11,9,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390628 : Forces 13 101 14 [1,6,13,12,10,4,11,9,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step390629 : Forces 13 101 14 [1,6,0,12,10,4,11,9,8,13,3,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step323504 : Forces 13 101 13 [1,6,0,12,10,4,11,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step390627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323505 : Forces 13 101 13 [1,6,0,0,10,4,11,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step229665 : Forces 13 101 12 [1,6,0,0,10,4,11,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step323502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323503⟩, step323504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229666 : Forces 13 101 12 [1,6,0,0,10,4,0,9,8,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150375 : Forces 13 101 11 [1,6,0,0,10,4,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step229662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229663⟩, step229664⟩, True.intro⟩, True.intro⟩, step229665⟩, True.intro⟩, True.intro⟩, step229666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229667 : Forces 13 101 12 [1,6,0,0,0,4,10,9,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step229668 : Forces 13 101 12 [1,6,11,0,0,4,10,9,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step323506 : Forces 13 101 13 [1,6,0,11,0,4,10,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323507 : Forces 13 101 13 [1,6,12,11,0,4,10,9,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step323508 : Forces 13 101 13 [1,6,0,11,12,4,10,9,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step323509 : Forces 13 101 13 [1,6,0,11,0,4,10,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step229669 : Forces 13 101 12 [1,6,0,11,0,4,10,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step323506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323507⟩, True.intro⟩, step323508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323510 : Forces 13 101 13 [1,6,0,0,11,4,10,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step323511 : Forces 13 101 13 [1,6,12,0,11,4,10,9,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step323512 : Forces 13 101 13 [1,6,0,12,11,4,10,9,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step323513 : Forces 13 101 13 [1,6,0,0,11,4,10,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step229670 : Forces 13 101 12 [1,6,0,0,11,4,10,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step323510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323511⟩, step323512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229671 : Forces 13 101 12 [1,6,0,0,0,4,10,9,8,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150376 : Forces 13 101 11 [1,6,0,0,0,4,10,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step229667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229668⟩, step229669⟩, step229670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150377 : Forces 13 101 11 [1,6,0,0,0,4,0,9,8,10,3,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step88059 : Forces 13 101 10 [1,6,0,0,0,4,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step150372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150373⟩, step150374⟩, step150375⟩, True.intro⟩, step150376⟩, True.intro⟩, True.intro⟩, step150377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88060 : Forces 13 101 10 [1,6,0,0,0,4,0,0,8,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step88061 : Forces 13 101 10 [1,6,0,0,0,4,0,0,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step88062 : Forces 13 101 10 [1,6,9,0,0,4,0,0,0,8,3,2] [] Required := by
  refine priced 10002 [(417,p 0x194d320e61e68841842082102),(833,p 0x194d120e61e68841842082102),(417,p 0x6533c73986962106),(1250,p 0x1344f1ce61a2108)] ?_
  decide +kernel

theorem step150378 : Forces 13 101 11 [1,6,0,9,0,4,0,0,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step150379 : Forces 13 101 11 [1,6,10,9,0,4,0,0,0,8,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x194d120e61a3148),(1666,p 0x4d13c7398314a)] ?_
  decide +kernel

theorem step150380 : Forces 13 101 11 [1,6,0,9,10,4,0,0,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x4d13c739818c6),(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step150381 : Forces 13 101 11 [1,6,0,9,0,4,10,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x990840529418c6)] ?_
  decide +kernel

theorem step323514 : Forces 13 101 13 [1,6,0,9,0,4,0,10,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step426239 : Forces 13 101 15 [1,6,12,9,0,4,0,10,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step426240 : Forces 13 101 15 [1,6,12,9,14,4,0,10,0,8,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step426241 : Forces 13 101 15 [1,6,12,9,0,4,14,10,0,8,3,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step426242 : Forces 13 101 15 [1,6,12,9,0,4,0,10,14,8,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step390630 : Forces 13 101 14 [1,6,12,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step426239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426240⟩, True.intro⟩, step426241⟩, True.intro⟩, step426242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323515 : Forces 13 101 13 [1,6,12,9,0,4,0,10,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step390630
  decide +kernel

theorem step323516 : Forces 13 101 13 [1,6,0,9,12,4,0,10,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step323517 : Forces 13 101 13 [1,6,0,9,0,4,12,10,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step426243 : Forces 13 101 15 [1,6,0,9,0,4,0,10,12,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step426244 : Forces 13 101 15 [1,6,14,9,0,4,0,10,12,8,3,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step426245 : Forces 13 101 15 [1,6,0,9,14,4,0,10,12,8,3,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step442253 : Forces 13 101 16 [1,6,0,9,0,4,14,10,12,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step442254 : Forces 13 101 16 [1,6,15,9,0,4,14,10,12,8,3,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step442255 : Forces 13 101 16 [1,6,0,9,15,4,14,10,12,8,3,2] [] Required := by
  refine collision 4 7 7 11 33 ?_
  decide +kernel

theorem step426246 : Forces 13 101 15 [1,6,0,9,0,4,14,10,12,8,3,2] [] Required := by
  refine splitGap ?_ step442253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442254⟩, True.intro⟩, step442255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390631 : Forces 13 101 14 [1,6,0,9,0,4,0,10,12,8,3,2] [] Required := by
  refine splitGap ?_ step426243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426244⟩, True.intro⟩, step426245⟩, True.intro⟩, step426246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323518 : Forces 13 101 13 [1,6,0,9,0,4,0,10,12,8,3,2] [] Required := by
  refine advance 9 12 ?_ step390631
  decide +kernel

theorem step229672 : Forces 13 101 12 [1,6,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step323514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323515⟩, True.intro⟩, step323516⟩, True.intro⟩, step323517⟩, True.intro⟩, step323518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150382 : Forces 13 101 11 [1,6,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step229672
  decide +kernel

theorem step150383 : Forces 13 101 11 [1,6,0,9,0,4,0,0,10,8,3,2] [] Required := by
  refine priced 4 [(1,p 0x4d11ce61a314824318818c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step88063 : Forces 13 101 10 [1,6,0,9,0,4,0,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step150378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150379⟩, True.intro⟩, step150380⟩, True.intro⟩, step150381⟩, step150382⟩, step150383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88064 : Forces 13 101 10 [1,6,0,0,9,4,0,0,0,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step88065 : Forces 13 101 10 [1,6,0,0,0,4,9,0,0,8,3,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step150384 : Forces 13 101 11 [1,6,0,0,0,4,0,9,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step150385 : Forces 13 101 11 [1,6,10,0,0,4,0,9,0,8,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc96941120e61a68841842082102),(334,p 0xc9694111ce61a68841842082102),(333,p 0xc9494111ce61a48841842082102),(3333,p 0x12948f1ce61a2108)] ?_
  decide +kernel

theorem step323519 : Forces 13 101 13 [1,6,0,10,0,4,0,9,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step426247 : Forces 13 101 15 [1,6,12,10,0,4,0,9,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step426248 : Forces 13 101 15 [1,6,12,10,14,4,0,9,0,8,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step426249 : Forces 13 101 15 [1,6,12,10,0,4,14,9,0,8,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step426250 : Forces 13 101 15 [1,6,12,10,0,4,0,9,14,8,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step390632 : Forces 13 101 14 [1,6,12,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step426247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426248⟩, True.intro⟩, step426249⟩, True.intro⟩, step426250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323520 : Forces 13 101 13 [1,6,12,10,0,4,0,9,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step390632
  decide +kernel

theorem step323521 : Forces 13 101 13 [1,6,0,10,12,4,0,9,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step323522 : Forces 13 101 13 [1,6,0,10,0,4,12,9,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step426251 : Forces 13 101 15 [1,6,0,10,0,4,0,9,12,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step426252 : Forces 13 101 15 [1,6,14,10,0,4,0,9,12,8,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step442256 : Forces 13 101 16 [1,6,0,10,14,4,0,9,12,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step442257 : Forces 13 101 16 [1,6,15,10,14,4,0,9,12,8,3,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step442258 : Forces 13 101 16 [1,6,0,10,14,4,15,9,12,8,3,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step426253 : Forces 13 101 15 [1,6,0,10,14,4,0,9,12,8,3,2] [] Required := by
  refine splitGap ?_ step442256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426254 : Forces 13 101 15 [1,6,0,10,0,4,14,9,12,8,3,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step390633 : Forces 13 101 14 [1,6,0,10,0,4,0,9,12,8,3,2] [] Required := by
  refine splitGap ?_ step426251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426252⟩, True.intro⟩, step426253⟩, True.intro⟩, step426254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323523 : Forces 13 101 13 [1,6,0,10,0,4,0,9,12,8,3,2] [] Required := by
  refine advance 9 12 ?_ step390633
  decide +kernel

theorem step229673 : Forces 13 101 12 [1,6,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step323519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323520⟩, True.intro⟩, step323521⟩, True.intro⟩, step323522⟩, True.intro⟩, step323523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150386 : Forces 13 101 11 [1,6,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step229673
  decide +kernel

theorem step150387 : Forces 13 101 11 [1,6,0,0,10,4,0,9,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x12948f1ce61218c6),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step150388 : Forces 13 101 11 [1,6,0,0,0,4,10,9,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step150389 : Forces 13 101 11 [1,6,0,0,0,4,0,9,10,8,3,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step88066 : Forces 13 101 10 [1,6,0,0,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step150384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150385⟩, step150386⟩, step150387⟩, True.intro⟩, step150388⟩, True.intro⟩, step150389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88067 : Forces 13 101 10 [1,6,0,0,0,4,0,0,9,8,3,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step42540 : Forces 13 101 9 [1,6,0,0,0,4,0,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step88061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88062⟩, step88063⟩, step88064⟩, True.intro⟩, step88065⟩, step88066⟩, step88067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19188 : Forces 13 101 8 [1,0,6,0,0,4,0,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

end Pure13L101
