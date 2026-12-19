import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42951 : Forces 13 101 9 [1,0,0,0,0,6,4,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step231900 : Forces 13 101 12 [1,8,0,0,0,6,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step326451 : Forces 13 101 13 [1,8,11,0,0,6,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step392655 : Forces 13 101 14 [1,8,11,12,0,6,4,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step392656 : Forces 13 101 14 [1,8,11,12,13,6,4,0,7,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step392657 : Forces 13 101 14 [1,8,11,12,0,6,4,13,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step392658 : Forces 13 101 14 [1,8,11,12,0,6,4,0,7,13,3,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step326452 : Forces 13 101 13 [1,8,11,12,0,6,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step392655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392656⟩, True.intro⟩, True.intro⟩, step392657⟩, True.intro⟩, step392658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392659 : Forces 13 101 14 [1,8,11,0,12,6,4,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step427406 : Forces 13 101 15 [1,8,11,13,12,6,4,0,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427407 : Forces 13 101 15 [1,8,11,13,12,6,4,14,7,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step427408 : Forces 13 101 15 [1,8,11,13,12,6,4,0,7,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step392660 : Forces 13 101 14 [1,8,11,13,12,6,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step427406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427407⟩, True.intro⟩, step427408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392661 : Forces 13 101 14 [1,8,11,0,12,6,4,13,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step392662 : Forces 13 101 14 [1,8,11,0,12,6,4,0,7,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step326453 : Forces 13 101 13 [1,8,11,0,12,6,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step392659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392661⟩, True.intro⟩, step392662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326454 : Forces 13 101 13 [1,8,11,0,0,6,4,12,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step326455 : Forces 13 101 13 [1,8,11,0,0,6,4,0,7,12,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step231901 : Forces 13 101 12 [1,8,11,0,0,6,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step326451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326452⟩, step326453⟩, True.intro⟩, True.intro⟩, step326454⟩, True.intro⟩, step326455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326456 : Forces 13 101 13 [1,8,0,11,0,6,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step392663 : Forces 13 101 14 [1,8,12,11,0,6,4,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step392664 : Forces 13 101 14 [1,8,12,11,13,6,4,0,7,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step392665 : Forces 13 101 14 [1,8,12,11,0,6,4,13,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step392666 : Forces 13 101 14 [1,8,12,11,0,6,4,0,7,13,3,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step326457 : Forces 13 101 13 [1,8,12,11,0,6,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step392663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392664⟩, True.intro⟩, True.intro⟩, step392665⟩, True.intro⟩, step392666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392667 : Forces 13 101 14 [1,8,0,11,12,6,4,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step392668 : Forces 13 101 14 [1,8,13,11,12,6,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step392669 : Forces 13 101 14 [1,8,0,11,12,6,4,13,7,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step392670 : Forces 13 101 14 [1,8,0,11,12,6,4,0,7,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step326458 : Forces 13 101 13 [1,8,0,11,12,6,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step392667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392669⟩, True.intro⟩, step392670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392671 : Forces 13 101 14 [1,8,0,11,0,6,4,12,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392672 : Forces 13 101 14 [1,8,13,11,0,6,4,12,7,0,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step392673 : Forces 13 101 14 [1,8,0,11,13,6,4,12,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step392674 : Forces 13 101 14 [1,8,0,11,0,6,4,12,7,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step326459 : Forces 13 101 13 [1,8,0,11,0,6,4,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step392671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392672⟩, True.intro⟩, step392673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392675 : Forces 13 101 14 [1,8,0,11,0,6,4,0,7,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step392676 : Forces 13 101 14 [1,8,13,11,0,6,4,0,7,12,3,2] [] Required := by
  refine collision 2 4 8 12 24 ?_
  decide +kernel

theorem step392677 : Forces 13 101 14 [1,8,0,11,13,6,4,0,7,12,3,2] [] Required := by
  refine collision 3 5 8 12 24 ?_
  decide +kernel

theorem step392678 : Forces 13 101 14 [1,8,0,11,0,6,4,13,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step326460 : Forces 13 101 13 [1,8,0,11,0,6,4,0,7,12,3,2] [] Required := by
  refine splitGap ?_ step392675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392676⟩, True.intro⟩, step392677⟩, True.intro⟩, True.intro⟩, step392678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231902 : Forces 13 101 12 [1,8,0,11,0,6,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step326456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326457⟩, True.intro⟩, step326458⟩, True.intro⟩, True.intro⟩, step326459⟩, True.intro⟩, step326460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326461 : Forces 13 101 13 [1,8,0,0,11,6,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step326462 : Forces 13 101 13 [1,8,12,0,11,6,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step392679 : Forces 13 101 14 [1,8,0,12,11,6,4,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step392680 : Forces 13 101 14 [1,8,13,12,11,6,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step392681 : Forces 13 101 14 [1,8,0,12,11,6,4,13,7,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step392682 : Forces 13 101 14 [1,8,0,12,11,6,4,0,7,13,3,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step326463 : Forces 13 101 13 [1,8,0,12,11,6,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step392679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392681⟩, True.intro⟩, step392682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392683 : Forces 13 101 14 [1,8,0,0,11,6,4,12,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step392684 : Forces 13 101 14 [1,8,13,0,11,6,4,12,7,0,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step427409 : Forces 13 101 15 [1,8,0,13,11,6,4,12,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427410 : Forces 13 101 15 [1,8,14,13,11,6,4,12,7,0,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step427411 : Forces 13 101 15 [1,8,0,13,11,6,4,12,7,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step392685 : Forces 13 101 14 [1,8,0,13,11,6,4,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step427409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392686 : Forces 13 101 14 [1,8,0,0,11,6,4,12,7,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step326464 : Forces 13 101 13 [1,8,0,0,11,6,4,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step392683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392684⟩, step392685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326465 : Forces 13 101 13 [1,8,0,0,11,6,4,0,7,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step231903 : Forces 13 101 12 [1,8,0,0,11,6,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step326461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326462⟩, step326463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326464⟩, True.intro⟩, step326465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326466 : Forces 13 101 13 [1,8,0,0,0,6,4,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step326467 : Forces 13 101 13 [1,8,12,0,0,6,4,11,7,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step392687 : Forces 13 101 14 [1,8,0,12,0,6,4,11,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392688 : Forces 13 101 14 [1,8,13,12,0,6,4,11,7,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step427412 : Forces 13 101 15 [1,8,0,12,13,6,4,11,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427413 : Forces 13 101 15 [1,8,14,12,13,6,4,11,7,0,3,2] [] Required := by
  refine collision 1 3 6 9 22 ?_
  decide +kernel

theorem step427414 : Forces 13 101 15 [1,8,0,12,13,6,4,11,7,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step392689 : Forces 13 101 14 [1,8,0,12,13,6,4,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step427412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392690 : Forces 13 101 14 [1,8,0,12,0,6,4,11,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326468 : Forces 13 101 13 [1,8,0,12,0,6,4,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step392687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392688⟩, True.intro⟩, step392689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326469 : Forces 13 101 13 [1,8,0,0,12,6,4,11,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step326470 : Forces 13 101 13 [1,8,0,0,0,6,4,11,7,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231904 : Forces 13 101 12 [1,8,0,0,0,6,4,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step326466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326467⟩, step326468⟩, step326469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231905 : Forces 13 101 12 [1,8,0,0,0,6,4,0,7,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24318818c2)] ?_
  decide +kernel

theorem step151800 : Forces 13 101 11 [1,8,0,0,0,6,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231901⟩, step231902⟩, step231903⟩, True.intro⟩, True.intro⟩, step231904⟩, True.intro⟩, step231905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89213 : Forces 13 101 10 [1,8,0,0,0,6,4,0,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step151800
  decide +kernel

theorem step42952 : Forces 13 101 9 [1,8,0,0,0,6,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89213
  decide +kernel

theorem step89214 : Forces 13 101 10 [1,0,8,0,0,6,4,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step89215 : Forces 13 101 10 [1,9,8,0,0,6,4,0,7,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step89216 : Forces 13 101 10 [1,0,8,9,0,6,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step231906 : Forces 13 101 12 [1,0,8,0,9,6,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step231907 : Forces 13 101 12 [1,11,8,0,9,6,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step231908 : Forces 13 101 12 [1,0,8,11,9,6,4,0,7,0,3,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step231909 : Forces 13 101 12 [1,0,8,0,9,6,4,11,7,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step231910 : Forces 13 101 12 [1,0,8,0,9,6,4,0,7,11,3,2] [] Required := by
  refine priced 10000 [(357,p 0x32620e25061082911c83162882),(357,p 0x15250710830b10830e1882),(1429,p 0x890838b10830e1882)] ?_
  decide +kernel

theorem step151801 : Forces 13 101 11 [1,0,8,0,9,6,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231907⟩, True.intro⟩, step231908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231909⟩, True.intro⟩, step231910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89217 : Forces 13 101 10 [1,0,8,0,9,6,4,0,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step151801
  decide +kernel

theorem step89218 : Forces 13 101 10 [1,0,8,0,0,6,4,9,7,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x19314918a40c51c5a8c4d11c83162882),(833,p 0x5a9434910830e1882),(555,p 0x52942c910830e1882)] ?_
  decide +kernel

theorem step89219 : Forces 13 101 10 [1,0,8,0,0,6,4,0,7,9,3,2] [] Required := by
  refine priced 10001 [(114,p 0x64c41c620c4cf1c83122082),(113,p 0x64941c4a0c44f1883122082),(909,p 0x4c941c420c3cd1083122082),(796,p 0x26420e3cb10830e1882)] ?_
  decide +kernel

theorem step42953 : Forces 13 101 9 [1,0,8,0,0,6,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step89214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89215⟩, True.intro⟩, step89216⟩, step89217⟩, True.intro⟩, True.intro⟩, step89218⟩, True.intro⟩, step89219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42954 : Forces 13 101 9 [1,0,0,8,0,6,4,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step89220 : Forces 13 101 10 [1,0,0,0,8,6,4,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step89221 : Forces 13 101 10 [1,9,0,0,8,6,4,0,7,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step231911 : Forces 13 101 12 [1,0,9,0,8,6,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step392691 : Forces 13 101 14 [1,11,9,0,8,6,4,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step392692 : Forces 13 101 14 [1,11,9,13,8,6,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step392693 : Forces 13 101 14 [1,11,9,0,8,6,4,13,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step392694 : Forces 13 101 14 [1,11,9,0,8,6,4,0,7,13,3,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step326471 : Forces 13 101 13 [1,11,9,0,8,6,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step392691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392693⟩, True.intro⟩, step392694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231912 : Forces 13 101 12 [1,11,9,0,8,6,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step326471
  decide +kernel

theorem step231913 : Forces 13 101 12 [1,0,9,11,8,6,4,0,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x193149264a0e2106122082),(1,p 0x192949264a0e21060e1882)] ?_
  decide +kernel

theorem step231914 : Forces 13 101 12 [1,0,9,0,8,6,4,11,7,0,3,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step231915 : Forces 13 101 12 [1,0,9,0,8,6,4,0,7,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step151802 : Forces 13 101 11 [1,0,9,0,8,6,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231912⟩, True.intro⟩, step231913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231914⟩, True.intro⟩, step231915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89222 : Forces 13 101 10 [1,0,9,0,8,6,4,0,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step151802
  decide +kernel

theorem step89223 : Forces 13 101 10 [1,0,0,9,8,6,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0xc98a49325071283084145922082),(834,p 0x64c524992838841858e1882)] ?_
  decide +kernel

theorem step89224 : Forces 13 101 10 [1,0,0,0,8,6,4,9,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629231481e5962882),(1,p 0x1931491a4922082),(1,p 0x314a1638e1882)] ?_
  decide +kernel

theorem step89225 : Forces 13 101 10 [1,0,0,0,8,6,4,0,7,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step42955 : Forces 13 101 9 [1,0,0,0,8,6,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step89220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89221⟩, step89222⟩, step89223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89224⟩, True.intro⟩, step89225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42956 : Forces 13 101 9 [1,0,0,0,0,6,4,8,7,0,3,2] [] Required := by
  refine priced 10003 [(143,p 0x326292314818a38c5189a679a3082),(1000,p 0xc98a48a52089a4922082),(143,p 0x64c52479a4922082),(857,p 0x59238a1082)] ?_
  decide +kernel

theorem step42957 : Forces 13 101 9 [1,0,0,0,0,6,4,0,7,8,3,2] [] Required := by
  refine priced 16 [(2,p 0xa90838841879a48e1882),(1,p 0x44841c69248a1082),(1,p 0x44841c69238a1082),(1,p 0x44841c59238a1082),(1,p 0x59238a1082),(3,p 0x1218c6)] ?_
  decide +kernel

theorem step19275 : Forces 13 101 8 [1,0,0,0,0,6,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step42951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42952⟩, step42953⟩, step42954⟩, step42955⟩, True.intro⟩, True.intro⟩, step42956⟩, True.intro⟩, step42957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19276 : Forces 13 101 8 [1,0,0,0,0,6,4,0,0,7,3,2] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step19277 : Forces 13 101 8 [1,0,0,0,0,0,4,6,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2625025272689e5962882),(1,p 0xcb24a5025272279a4922082),(1,p 0x65325281e69638e1882)] ?_
  decide +kernel

end Pure13L101
