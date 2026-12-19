import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37628 : Forces 13 101 9 [1,0,0,0,0,3,7,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step216894 : Forces 13 101 12 [1,8,0,0,0,3,7,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step309778 : Forces 13 101 13 [1,8,11,0,0,3,7,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step381450 : Forces 13 101 14 [1,8,11,12,0,3,7,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step381451 : Forces 13 101 14 [1,8,11,12,13,3,7,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step381452 : Forces 13 101 14 [1,8,11,12,0,3,7,13,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step381453 : Forces 13 101 14 [1,8,11,12,0,3,7,0,5,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step309779 : Forces 13 101 13 [1,8,11,12,0,3,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step381450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381451⟩, True.intro⟩, True.intro⟩, step381452⟩, True.intro⟩, step381453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381454 : Forces 13 101 14 [1,8,11,0,12,3,7,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step420742 : Forces 13 101 15 [1,8,11,13,12,3,7,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step420743 : Forces 13 101 15 [1,8,11,13,12,3,7,14,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step420744 : Forces 13 101 15 [1,8,11,13,12,3,7,0,5,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step381455 : Forces 13 101 14 [1,8,11,13,12,3,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step420742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420743⟩, True.intro⟩, step420744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381456 : Forces 13 101 14 [1,8,11,0,12,3,7,13,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step381457 : Forces 13 101 14 [1,8,11,0,12,3,7,0,5,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step309780 : Forces 13 101 13 [1,8,11,0,12,3,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step381454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381456⟩, True.intro⟩, step381457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309781 : Forces 13 101 13 [1,8,11,0,0,3,7,12,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step309782 : Forces 13 101 13 [1,8,11,0,0,3,7,0,5,12,4,2] [] Required := by
  refine priced 5 [(1,p 0x992838841879a2106)] ?_
  decide +kernel

theorem step216895 : Forces 13 101 12 [1,8,11,0,0,3,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309779⟩, step309780⟩, True.intro⟩, True.intro⟩, step309781⟩, True.intro⟩, step309782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309783 : Forces 13 101 13 [1,8,0,11,0,3,7,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step381458 : Forces 13 101 14 [1,8,12,11,0,3,7,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step381459 : Forces 13 101 14 [1,8,12,11,13,3,7,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step381460 : Forces 13 101 14 [1,8,12,11,0,3,7,13,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step381461 : Forces 13 101 14 [1,8,12,11,0,3,7,0,5,13,4,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e3148)] ?_
  decide +kernel

theorem step309784 : Forces 13 101 13 [1,8,12,11,0,3,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step381458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381459⟩, True.intro⟩, True.intro⟩, step381460⟩, True.intro⟩, step381461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381462 : Forces 13 101 14 [1,8,0,11,12,3,7,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step381463 : Forces 13 101 14 [1,8,13,11,12,3,7,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step381464 : Forces 13 101 14 [1,8,0,11,12,3,7,13,5,0,4,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step381465 : Forces 13 101 14 [1,8,0,11,12,3,7,0,5,13,4,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step309785 : Forces 13 101 13 [1,8,0,11,12,3,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step381462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381464⟩, True.intro⟩, step381465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309786 : Forces 13 101 13 [1,8,0,11,0,3,7,12,5,0,4,2] [] Required := by
  refine priced 9996 [(370,p 0xc98a48c520628e31462649483c618830c2),(741,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step309787 : Forces 13 101 13 [1,8,0,11,0,3,7,0,5,12,4,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e21061e314824418820c2),(1,p 0x264a0e21061e314824318818c2)] ?_
  decide +kernel

theorem step216896 : Forces 13 101 12 [1,8,0,11,0,3,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309784⟩, True.intro⟩, step309785⟩, True.intro⟩, True.intro⟩, step309786⟩, True.intro⟩, step309787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309788 : Forces 13 101 13 [1,8,0,0,11,3,7,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step309789 : Forces 13 101 13 [1,8,12,0,11,3,7,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step381466 : Forces 13 101 14 [1,8,0,12,11,3,7,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step381467 : Forces 13 101 14 [1,8,13,12,11,3,7,0,5,0,4,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step381468 : Forces 13 101 14 [1,8,0,12,11,3,7,13,5,0,4,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step381469 : Forces 13 101 14 [1,8,0,12,11,3,7,0,5,13,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c24418820c2),(1,p 0x4c941c420c24318818c2)] ?_
  decide +kernel

theorem step309790 : Forces 13 101 13 [1,8,0,12,11,3,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step381466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381468⟩, True.intro⟩, step381469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309791 : Forces 13 101 13 [1,8,0,0,11,3,7,12,5,0,4,2] [] Required := by
  refine priced 10004 [(556,p 0x64c5246290314718a3133c618830c2),(277,p 0xc98a48d24318818c2)] ?_
  decide +kernel

theorem step309792 : Forces 13 101 13 [1,8,0,0,11,3,7,0,5,12,4,2] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step216897 : Forces 13 101 12 [1,8,0,0,11,3,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309789⟩, step309790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309791⟩, True.intro⟩, step309792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216898 : Forces 13 101 12 [1,8,0,0,0,3,7,11,5,0,4,2] [] Required := by
  refine priced 9996 [(370,p 0x19314918a40c51c628c4d33c618830c2),(556,p 0x3262923cd24418820c2),(185,p 0x3262923cd24318818c2)] ?_
  decide +kernel

theorem step216899 : Forces 13 101 12 [1,8,0,0,0,3,7,0,5,11,4,2] [] Required := by
  refine priced 11 [(1,p 0x4c941c420c3cd24418820c2),(1,p 0x4c941c420c3cb24318818c2),(1,p 0x842069218c6)] ?_
  decide +kernel

theorem step139620 : Forces 13 101 11 [1,8,0,0,0,3,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216895⟩, step216896⟩, step216897⟩, True.intro⟩, True.intro⟩, step216898⟩, True.intro⟩, step216899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79214 : Forces 13 101 10 [1,8,0,0,0,3,7,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step139620
  decide +kernel

theorem step37629 : Forces 13 101 9 [1,8,0,0,0,3,7,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step79214
  decide +kernel

theorem step79215 : Forces 13 101 10 [1,0,8,0,0,3,7,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step79216 : Forces 13 101 10 [1,9,8,0,0,3,7,0,5,0,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step79217 : Forces 13 101 10 [1,0,8,9,0,3,7,0,5,0,4,2] [] Required := by
  refine priced 10003 [(417,p 0x193149264a0e250622394818a3122082),(833,p 0xc98a493250712830f18a4122082),(417,p 0xc98a493250710830f18a4122082)] ?_
  decide +kernel

theorem step79218 : Forces 13 101 10 [1,0,8,0,9,3,7,0,5,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0x1931492a4a0e250610828f1883122082),(769,p 0xc98a493250710830d10830e1882),(1154,p 0xa1082)] ?_
  decide +kernel

theorem step79219 : Forces 13 101 10 [1,0,8,0,0,3,7,9,5,0,4,2] [] Required := by
  refine priced 10006 [(132,p 0x19314918a40c51c628c65324831e3882),(263,p 0x32629244d1083122082),(789,p 0x3262923cd1083122082),(263,p 0x325a923cd10830e1882)] ?_
  decide +kernel

theorem step79220 : Forces 13 101 10 [1,0,8,0,0,3,7,0,5,9,4,2] [] Required := by
  refine priced 10005 [(152,p 0x64c41c5a0c4cf1c83122082),(909,p 0x4c941c420c3cd1083122082),(757,p 0x4c841c420c3cd10830e1882)] ?_
  decide +kernel

theorem step37630 : Forces 13 101 9 [1,0,8,0,0,3,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step79215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79216⟩, True.intro⟩, step79217⟩, step79218⟩, True.intro⟩, True.intro⟩, step79219⟩, True.intro⟩, step79220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37631 : Forces 13 101 9 [1,0,0,8,0,3,7,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step37632 : Forces 13 101 9 [1,0,0,0,8,3,7,0,5,0,4,2] [] Required := by
  refine priced 80 [(1,p 0x32629264c41c620c2d052679e3882),(3,p 0x32629254941c4a0c21051e6922082),(7,p 0x193149264a0e21061e48e1882),(11,p 0x38a1082)] ?_
  decide +kernel

theorem step37633 : Forces 13 101 9 [1,0,0,0,0,3,7,8,5,0,4,2] [] Required := by
  refine priced 10000 [(161,p 0x326292314818a38c518aa689a3082),(1022,p 0x64c52479a4922082),(430,p 0xc52869638e1882),(269,p 0x69238a1082)] ?_
  decide +kernel

theorem step37634 : Forces 13 101 9 [1,0,0,0,0,3,7,0,5,8,4,2] [] Required := by
  refine priced 10000 [(183,p 0xc94838941889e5922082),(1056,p 0x992838841879a4922082),(183,p 0x992838841879a48e1882),(275,p 0x4c841c79a38e1882),(46,p 0x4c841c69638e1882),(275,p 0x4c841c69638a1082)] ?_
  decide +kernel

theorem step16895 : Forces 13 101 8 [1,0,0,0,0,3,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step37628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37629⟩, step37630⟩, step37631⟩, step37632⟩, True.intro⟩, True.intro⟩, step37633⟩, True.intro⟩, step37634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37635 : Forces 13 101 9 [1,0,0,0,0,3,0,7,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904c939889e5962882),(1,p 0x3262924c839879a4922082),(1,p 0x629444739869638e1882)] ?_
  decide +kernel

theorem step139621 : Forces 13 101 11 [1,8,0,0,0,3,0,7,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step216900 : Forces 13 101 12 [1,8,10,0,0,3,0,7,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step381470 : Forces 13 101 14 [1,8,10,11,0,3,0,7,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step420745 : Forces 13 101 15 [1,8,10,11,13,3,0,7,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step420746 : Forces 13 101 15 [1,8,10,11,13,3,14,7,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step420747 : Forces 13 101 15 [1,8,10,11,13,3,0,7,5,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step381471 : Forces 13 101 14 [1,8,10,11,13,3,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step420745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420746⟩, True.intro⟩, True.intro⟩, step420747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420748 : Forces 13 101 15 [1,8,10,11,0,3,13,7,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step420749 : Forces 13 101 15 [1,8,10,11,14,3,13,7,5,0,4,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step420750 : Forces 13 101 15 [1,8,10,11,0,3,13,7,5,14,4,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step381472 : Forces 13 101 14 [1,8,10,11,0,3,13,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step420748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381473 : Forces 13 101 14 [1,8,10,11,0,3,0,7,5,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step309793 : Forces 13 101 13 [1,8,10,11,0,3,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step381470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381471⟩, True.intro⟩, step381472⟩, True.intro⟩, True.intro⟩, step381473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216901 : Forces 13 101 12 [1,8,10,11,0,3,0,7,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step309793
  decide +kernel

theorem step381474 : Forces 13 101 14 [1,8,10,0,11,3,0,7,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step439558 : Forces 13 101 16 [1,8,10,13,11,3,0,7,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step439559 : Forces 13 101 16 [1,8,10,13,11,3,15,7,5,0,4,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step439560 : Forces 13 101 16 [1,8,10,13,11,3,0,7,5,15,4,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step420751 : Forces 13 101 15 [1,8,10,13,11,3,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step439558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439559⟩, True.intro⟩, True.intro⟩, step439560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381475 : Forces 13 101 14 [1,8,10,13,11,3,0,7,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step420751
  decide +kernel

theorem step439561 : Forces 13 101 16 [1,8,10,0,11,3,13,7,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439562 : Forces 13 101 16 [1,8,10,15,11,3,13,7,5,0,4,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step439563 : Forces 13 101 16 [1,8,10,0,11,3,13,7,5,15,4,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step420752 : Forces 13 101 15 [1,8,10,0,11,3,13,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step439561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381476 : Forces 13 101 14 [1,8,10,0,11,3,13,7,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step420752
  decide +kernel

theorem step381477 : Forces 13 101 14 [1,8,10,0,11,3,0,7,5,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step309794 : Forces 13 101 13 [1,8,10,0,11,3,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step381474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381475⟩, True.intro⟩, True.intro⟩, step381476⟩, True.intro⟩, True.intro⟩, step381477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216902 : Forces 13 101 12 [1,8,10,0,11,3,0,7,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step309794
  decide +kernel

theorem step216903 : Forces 13 101 12 [1,8,10,0,0,3,11,7,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step216904 : Forces 13 101 12 [1,8,10,0,0,3,0,7,5,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62278a41852082902),(1,p 0x1320e61e68841842082102),(1,p 0x111ce61a2908)] ?_
  decide +kernel

theorem step139622 : Forces 13 101 11 [1,8,10,0,0,3,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step216900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216901⟩, step216902⟩, True.intro⟩, step216903⟩, True.intro⟩, True.intro⟩, step216904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216905 : Forces 13 101 12 [1,8,0,10,0,3,0,7,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step381478 : Forces 13 101 14 [1,8,11,10,0,3,0,7,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step420753 : Forces 13 101 15 [1,8,11,10,13,3,0,7,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step420754 : Forces 13 101 15 [1,8,11,10,13,3,14,7,5,0,4,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step420755 : Forces 13 101 15 [1,8,11,10,13,3,0,7,5,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step381479 : Forces 13 101 14 [1,8,11,10,13,3,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step420753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420754⟩, True.intro⟩, True.intro⟩, step420755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381480 : Forces 13 101 14 [1,8,11,10,0,3,13,7,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step381481 : Forces 13 101 14 [1,8,11,10,0,3,0,7,5,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step309795 : Forces 13 101 13 [1,8,11,10,0,3,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step381478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381479⟩, True.intro⟩, step381480⟩, True.intro⟩, True.intro⟩, step381481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216906 : Forces 13 101 12 [1,8,11,10,0,3,0,7,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step309795
  decide +kernel

theorem step216907 : Forces 13 101 12 [1,8,0,10,11,3,0,7,5,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c834518828c2),(555,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step216908 : Forces 13 101 12 [1,8,0,10,0,3,11,7,5,0,4,2] [] Required := by
  refine priced 10004 [(492,p 0xc98a48c520628e31462649483c618830c2),(328,p 0x3262922d481e314824418820c2),(1639,p 0x18c6)] ?_
  decide +kernel

theorem step216909 : Forces 13 101 12 [1,8,0,10,0,3,0,7,5,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step139623 : Forces 13 101 11 [1,8,0,10,0,3,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step216905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216906⟩, True.intro⟩, step216907⟩, True.intro⟩, step216908⟩, True.intro⟩, True.intro⟩, step216909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216910 : Forces 13 101 12 [1,8,0,0,10,3,0,7,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step420756 : Forces 13 101 15 [1,8,11,0,10,3,0,7,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step439564 : Forces 13 101 16 [1,8,11,14,10,3,0,7,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step439565 : Forces 13 101 16 [1,8,11,14,10,3,15,7,5,0,4,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step439566 : Forces 13 101 16 [1,8,11,14,10,3,0,7,5,15,4,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step420757 : Forces 13 101 15 [1,8,11,14,10,3,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step439564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439565⟩, True.intro⟩, True.intro⟩, step439566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420758 : Forces 13 101 15 [1,8,11,0,10,3,14,7,5,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52068c41842082102)] ?_
  decide +kernel

theorem step420759 : Forces 13 101 15 [1,8,11,0,10,3,0,7,5,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step381482 : Forces 13 101 14 [1,8,11,0,10,3,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step420756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420757⟩, True.intro⟩, True.intro⟩, step420758⟩, True.intro⟩, True.intro⟩, step420759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309796 : Forces 13 101 13 [1,8,11,0,10,3,0,7,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step381482
  decide +kernel

theorem step216911 : Forces 13 101 12 [1,8,11,0,10,3,0,7,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step309796
  decide +kernel

theorem step216912 : Forces 13 101 12 [1,8,0,11,10,3,0,7,5,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c834418820c2),(555,p 0x64c52462904c939841ca34418820c2),(1111,p 0x18c6)] ?_
  decide +kernel

theorem step216913 : Forces 13 101 12 [1,8,0,0,10,3,11,7,5,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0xc98a48d24318818c2),(3333,p 0x1218c6)] ?_
  decide +kernel

theorem step216914 : Forces 13 101 12 [1,8,0,0,10,3,0,7,5,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step139624 : Forces 13 101 11 [1,8,0,0,10,3,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step216910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216911⟩, step216912⟩, True.intro⟩, True.intro⟩, step216913⟩, True.intro⟩, True.intro⟩, step216914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139625 : Forces 13 101 11 [1,8,0,0,0,3,10,7,5,0,4,2] [] Required := by
  refine priced 9999 [(345,p 0x19314918a40c51c628c4d33c618830c2),(689,p 0x64c524529044d24418820c2),(345,p 0x1218c6)] ?_
  decide +kernel

theorem step139626 : Forces 13 101 11 [1,8,0,0,0,3,0,7,5,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step79221 : Forces 13 101 10 [1,8,0,0,0,3,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step139621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139622⟩, step139623⟩, step139624⟩, True.intro⟩, step139625⟩, True.intro⟩, True.intro⟩, step139626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37636 : Forces 13 101 9 [1,8,0,0,0,3,0,7,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step79221
  decide +kernel

theorem step79222 : Forces 13 101 10 [1,0,8,0,0,3,0,7,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step216915 : Forces 13 101 12 [1,9,8,0,0,3,0,7,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step381483 : Forces 13 101 14 [1,9,8,11,0,3,0,7,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step381484 : Forces 13 101 14 [1,9,8,11,13,3,0,7,5,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step381485 : Forces 13 101 14 [1,9,8,11,0,3,13,7,5,0,4,2] [] Required := by
  refine collision 1 4 5 9 28 ?_
  decide +kernel

theorem step381486 : Forces 13 101 14 [1,9,8,11,0,3,0,7,5,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step309797 : Forces 13 101 13 [1,9,8,11,0,3,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step381483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381484⟩, True.intro⟩, step381485⟩, True.intro⟩, True.intro⟩, step381486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216916 : Forces 13 101 12 [1,9,8,11,0,3,0,7,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step309797
  decide +kernel

theorem step216917 : Forces 13 101 12 [1,9,8,0,11,3,0,7,5,0,4,2] [] Required := by
  refine priced 9999 [(222,p 0xc98a48c520992730939478c41862083102),(667,p 0xc98a48c520992730939468c41842082102),(222,p 0xc98a48c520992730839468c41842082102)] ?_
  decide +kernel

theorem step216918 : Forces 13 101 12 [1,9,8,0,0,3,11,7,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step216919 : Forces 13 101 12 [1,9,8,0,0,3,0,7,5,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step139627 : Forces 13 101 11 [1,9,8,0,0,3,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step216915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216916⟩, step216917⟩, True.intro⟩, step216918⟩, True.intro⟩, True.intro⟩, step216919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79223 : Forces 13 101 10 [1,9,8,0,0,3,0,7,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139627
  decide +kernel

theorem step79224 : Forces 13 101 10 [1,0,8,9,0,3,0,7,5,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e622314818a3122082),(1,p 0x19314914a41324e622314818a3122082)] ?_
  decide +kernel

theorem step79225 : Forces 13 101 10 [1,0,8,0,9,3,0,7,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step79226 : Forces 13 101 10 [1,0,8,0,0,3,9,7,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 12 ?_
  decide +kernel

theorem step79227 : Forces 13 101 10 [1,0,8,0,0,3,0,7,5,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step37637 : Forces 13 101 9 [1,0,8,0,0,3,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step79222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79223⟩, True.intro⟩, step79224⟩, step79225⟩, True.intro⟩, step79226⟩, True.intro⟩, True.intro⟩, step79227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37638 : Forces 13 101 9 [1,0,0,8,0,3,0,7,5,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc4472906922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step37639 : Forces 13 101 9 [1,0,0,0,8,3,0,7,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482649cc24e51e6922082),(1,p 0x294a1238a1082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step37640 : Forces 13 101 9 [1,0,0,0,0,3,8,7,5,0,4,2] [] Required := by
  refine priced 10000 [(161,p 0x326292314818a38c518aa689a3082),(1022,p 0x64c52479a4922082),(430,p 0xc52869638e1882),(269,p 0x69238a1082)] ?_
  decide +kernel

theorem step37641 : Forces 13 101 9 [1,0,0,0,0,3,0,7,5,8,4,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step16896 : Forces 13 101 8 [1,0,0,0,0,3,0,7,5,0,4,2] [] Required := by
  refine splitGap ?_ step37635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37636⟩, step37637⟩, step37638⟩, step37639⟩, True.intro⟩, step37640⟩, True.intro⟩, True.intro⟩, step37641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16897 : Forces 13 101 8 [1,0,0,0,0,3,0,0,5,7,4,2] [] Required := by
  refine priced 10000 [(357,p 0x1954939889e6922082),(119,p 0x134c839879a4922082),(238,p 0x1344739879a48e1882),(1429,p 0x1344739869638e1882),(238,p 0x133c739869638a1082)] ?_
  decide +kernel

end Pure13L101
