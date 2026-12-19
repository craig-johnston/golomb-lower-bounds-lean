import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37845 : Forces 13 101 9 [1,4,0,0,0,7,3,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step79545 : Forces 13 101 10 [1,4,8,0,0,7,3,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step79546 : Forces 13 101 10 [1,4,8,9,0,7,3,0,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x6593149264a0e21061e3148),(1,p 0x6592949264a0e21061e3148)] ?_
  decide +kernel

theorem step79547 : Forces 13 101 10 [1,4,8,0,9,7,3,0,6,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a495290712830941478c41852082902),(834,p 0xcaa529244841c2108),(1666,p 0x325294)] ?_
  decide +kernel

theorem step79548 : Forces 13 101 10 [1,4,8,0,0,7,3,9,6,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step217443 : Forces 13 101 12 [1,4,8,0,0,7,3,0,6,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step217444 : Forces 13 101 12 [1,4,8,11,0,7,3,0,6,9,0,2] [] Required := by
  refine priced 40 [(1,p 0x19316a18b49529071483111ca40c51852882942),(5,p 0x3262d43169264a0e21061e3148),(1,p 0x19316a264a0e21061e2948)] ?_
  decide +kernel

theorem step217445 : Forces 13 101 12 [1,4,8,0,11,7,3,0,6,9,0,2] [] Required := by
  refine priced 10007 [(455,p 0x19316a18b499310714830a41478e41872083902),(2727,p 0x18b5884202108)] ?_
  decide +kernel

theorem step217446 : Forces 13 101 12 [1,4,8,0,0,7,3,11,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682278a41852082902),(1,p 0x3262d431691e68841842082102),(1,p 0x19316a1a2908)] ?_
  decide +kernel

theorem step217447 : Forces 13 101 12 [1,4,8,0,0,7,3,0,6,9,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step140029 : Forces 13 101 11 [1,4,8,0,0,7,3,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step217443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217444⟩, step217445⟩, True.intro⟩, True.intro⟩, step217446⟩, True.intro⟩, True.intro⟩, step217447⟩, True.intro⟩
  decide +kernel

theorem step79549 : Forces 13 101 10 [1,4,8,0,0,7,3,0,6,9,0,2] [] Required := by
  refine advance 5 7 ?_ step140029
  decide +kernel

theorem step79550 : Forces 13 101 10 [1,4,8,0,0,7,3,0,6,0,9,2] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e25061e58841842082102),(1428,p 0x52942108162108),(1429,p 0x162108),(1428,p 0x294a)] ?_
  decide +kernel

theorem step37846 : Forces 13 101 9 [1,4,8,0,0,7,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step79545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79546⟩, step79547⟩, True.intro⟩, True.intro⟩, step79548⟩, True.intro⟩, step79549⟩, step79550⟩, True.intro⟩
  decide +kernel

theorem step37847 : Forces 13 101 9 [1,4,0,8,0,7,3,0,6,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step79551 : Forces 13 101 10 [1,4,0,0,8,7,3,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step79552 : Forces 13 101 10 [1,4,9,0,8,7,3,0,6,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a495290712830941478c41852082902),(834,p 0xcaa529244841c2108),(1666,p 0x325294)] ?_
  decide +kernel

theorem step79553 : Forces 13 101 10 [1,4,0,9,8,7,3,0,6,0,0,2] [] Required := by
  refine priced 51 [(2,p 0x32c98a499310714830a4144a083c718838c2),(3,p 0xcb262924c941c420c2c418820c2)] ?_
  decide +kernel

theorem step79554 : Forces 13 101 10 [1,4,0,0,8,7,3,9,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step79555 : Forces 13 101 10 [1,4,0,0,8,7,3,0,6,9,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step310407 : Forces 13 101 13 [1,4,0,0,8,7,3,0,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step381968 : Forces 13 101 14 [1,4,12,0,8,7,3,0,6,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step381969 : Forces 13 101 14 [1,4,12,13,8,7,3,0,6,0,9,2] [] Required := by
  refine priced 13 [(1,p 0x64c524a928389418420a),(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step381970 : Forces 13 101 14 [1,4,12,0,8,7,3,13,6,0,9,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step420968 : Forces 13 101 15 [1,4,12,0,8,7,3,0,6,13,9,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step420969 : Forces 13 101 15 [1,4,12,14,8,7,3,0,6,13,9,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step420970 : Forces 13 101 15 [1,4,12,0,8,7,3,14,6,13,9,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step381971 : Forces 13 101 14 [1,4,12,0,8,7,3,0,6,13,9,2] [] Required := by
  refine splitGap ?_ step420968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310408 : Forces 13 101 13 [1,4,12,0,8,7,3,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step381968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381970⟩, True.intro⟩, step381971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381972 : Forces 13 101 14 [1,4,0,12,8,7,3,0,6,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step381973 : Forces 13 101 14 [1,4,13,12,8,7,3,0,6,0,9,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step381974 : Forces 13 101 14 [1,4,0,12,8,7,3,13,6,0,9,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e3c618830c2)] ?_
  decide +kernel

theorem step381975 : Forces 13 101 14 [1,4,0,12,8,7,3,0,6,13,9,2] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step310409 : Forces 13 101 13 [1,4,0,12,8,7,3,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step381972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381974⟩, True.intro⟩, step381975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310410 : Forces 13 101 13 [1,4,0,0,8,7,3,12,6,0,9,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step310411 : Forces 13 101 13 [1,4,0,0,8,7,3,0,6,12,9,2] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step217448 : Forces 13 101 12 [1,4,0,0,8,7,3,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step310407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310408⟩, step310409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310410⟩, True.intro⟩, step310411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140030 : Forces 13 101 11 [1,4,0,0,8,7,3,0,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step217448
  decide +kernel

theorem step79556 : Forces 13 101 10 [1,4,0,0,8,7,3,0,6,0,9,2] [] Required := by
  refine advance 5 7 ?_ step140030
  decide +kernel

theorem step37848 : Forces 13 101 9 [1,4,0,0,8,7,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step79551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79552⟩, step79553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79554⟩, True.intro⟩, step79555⟩, step79556⟩, True.intro⟩
  decide +kernel

theorem step37849 : Forces 13 101 9 [1,4,0,0,0,7,3,8,6,0,0,2] [] Required := by
  refine priced 9999 [(1333,p 0x1964b524529044f24418820c2),(667,p 0x3262942c91c318818c2)] ?_
  decide +kernel

theorem step79557 : Forces 13 101 10 [1,4,0,0,0,7,3,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step79558 : Forces 13 101 10 [1,4,9,0,0,7,3,0,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step79559 : Forces 13 101 10 [1,4,0,9,0,7,3,0,6,8,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d431692a520e25061e394824418820c2),(1111,p 0x3262d43169264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step217449 : Forces 13 101 12 [1,4,0,0,9,7,3,0,6,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step217450 : Forces 13 101 12 [1,4,11,0,9,7,3,0,6,8,0,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step217451 : Forces 13 101 12 [1,4,0,11,9,7,3,0,6,8,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254941c4a0c24418820c2),(834,p 0x64c5a862d24c941c420c24418820c2)] ?_
  decide +kernel

theorem step217452 : Forces 13 101 12 [1,4,0,0,9,7,3,11,6,8,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step217453 : Forces 13 101 12 [1,4,0,0,9,7,3,0,6,8,11,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step140031 : Forces 13 101 11 [1,4,0,0,9,7,3,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step217449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217450⟩, step217451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217452⟩, True.intro⟩, True.intro⟩, step217453⟩, True.intro⟩
  decide +kernel

theorem step79560 : Forces 13 101 10 [1,4,0,0,9,7,3,0,6,8,0,2] [] Required := by
  refine advance 5 7 ?_ step140031
  decide +kernel

theorem step79561 : Forces 13 101 10 [1,4,0,0,0,7,3,9,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step310412 : Forces 13 101 13 [1,4,0,0,0,7,3,0,6,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step310413 : Forces 13 101 13 [1,4,12,0,0,7,3,0,6,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step381976 : Forces 13 101 14 [1,4,0,12,0,7,3,0,6,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step381977 : Forces 13 101 14 [1,4,13,12,0,7,3,0,6,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step381978 : Forces 13 101 14 [1,4,0,12,13,7,3,0,6,8,9,2] [] Required := by
  refine collision 3 5 8 12 25 ?_
  decide +kernel

theorem step381979 : Forces 13 101 14 [1,4,0,12,0,7,3,13,6,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step310414 : Forces 13 101 13 [1,4,0,12,0,7,3,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step381976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381977⟩, True.intro⟩, step381978⟩, True.intro⟩, True.intro⟩, step381979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310415 : Forces 13 101 13 [1,4,0,0,12,7,3,0,6,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step310416 : Forces 13 101 13 [1,4,0,0,0,7,3,12,6,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step217454 : Forces 13 101 12 [1,4,0,0,0,7,3,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step310412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310413⟩, step310414⟩, step310415⟩, True.intro⟩, True.intro⟩, step310416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140032 : Forces 13 101 11 [1,4,0,0,0,7,3,0,6,8,9,2] [] Required := by
  refine advance 10 12 ?_ step217454
  decide +kernel

theorem step79562 : Forces 13 101 10 [1,4,0,0,0,7,3,0,6,8,9,2] [] Required := by
  refine advance 5 7 ?_ step140032
  decide +kernel

theorem step37850 : Forces 13 101 9 [1,4,0,0,0,7,3,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step79557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79558⟩, step79559⟩, step79560⟩, True.intro⟩, True.intro⟩, step79561⟩, True.intro⟩, True.intro⟩, step79562⟩, True.intro⟩
  decide +kernel

theorem step37851 : Forces 13 101 9 [1,4,0,0,0,7,3,0,6,0,8,2] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step16950 : Forces 13 101 8 [1,4,0,0,0,7,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step37845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37846⟩, step37847⟩, step37848⟩, True.intro⟩, True.intro⟩, step37849⟩, True.intro⟩, step37850⟩, step37851⟩, True.intro⟩
  decide +kernel

theorem step16951 : Forces 13 101 8 [1,4,0,0,0,0,3,7,6,0,0,2] [] Required := by
  refine priced 73 [(3,p 0xcb26292314818a3934d12c518828c2),(3,p 0xcb26292314816a39344f2c518828c2),(1,p 0xc94a5112cb24318818c2),(2,p 0xc94a5112c91c318818c2),(1,p 0xc94a50f2c91c318818c2),(2,p 0x18b58d2c91c318818c2),(2,p 0xc5ac2108)] ?_
  decide +kernel

theorem step37852 : Forces 13 101 9 [1,4,0,0,0,0,3,0,6,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c92839344f2c518828c2),(1,p 0xc98b50c5a499283913cd24418820c2),(1,p 0x64c5a8990838f34b1c318818c2)] ?_
  decide +kernel

theorem step37853 : Forces 13 101 9 [1,4,8,0,0,0,3,0,6,7,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step37854 : Forces 13 101 9 [1,4,0,8,0,0,3,0,6,7,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step79563 : Forces 13 101 10 [1,4,0,0,8,0,3,0,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step79564 : Forces 13 101 10 [1,4,9,0,8,0,3,0,6,7,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step79565 : Forces 13 101 10 [1,4,0,9,8,0,3,0,6,7,0,2] [] Required := by
  refine priced 7 [(1,p 0x3262d431692a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step140033 : Forces 13 101 11 [1,4,0,0,8,9,3,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step217455 : Forces 13 101 12 [1,4,10,0,8,9,3,0,6,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step217456 : Forces 13 101 12 [1,4,10,11,8,9,3,0,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step217457 : Forces 13 101 12 [1,4,10,0,8,9,3,11,6,7,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step217458 : Forces 13 101 12 [1,4,10,0,8,9,3,0,6,7,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step140034 : Forces 13 101 11 [1,4,10,0,8,9,3,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step217455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217457⟩, True.intro⟩, True.intro⟩, step217458⟩, True.intro⟩
  decide +kernel

theorem step140035 : Forces 13 101 11 [1,4,0,10,8,9,3,0,6,7,0,2] [] Required := by
  refine priced 9998 [(769,p 0x64c5a862d254a41c4a0c2c418820c2),(769,p 0x64c5a862d24c941c420c24418820c2),(385,p 0x62d6)] ?_
  decide +kernel

theorem step140036 : Forces 13 101 11 [1,4,0,0,8,9,3,10,6,7,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step140037 : Forces 13 101 11 [1,4,0,0,8,9,3,0,6,7,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step79566 : Forces 13 101 10 [1,4,0,0,8,9,3,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step140033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140034⟩, step140035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140036⟩, True.intro⟩, True.intro⟩, step140037⟩, True.intro⟩
  decide +kernel

theorem step79567 : Forces 13 101 10 [1,4,0,0,8,0,3,9,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step140038 : Forces 13 101 11 [1,4,0,0,8,0,3,0,6,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step140039 : Forces 13 101 11 [1,4,10,0,8,0,3,0,6,7,9,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x89083873182108)] ?_
  decide +kernel

theorem step140040 : Forces 13 101 11 [1,4,0,10,8,0,3,0,6,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step140041 : Forces 13 101 11 [1,4,0,0,8,10,3,0,6,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step140042 : Forces 13 101 11 [1,4,0,0,8,0,3,10,6,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step79568 : Forces 13 101 10 [1,4,0,0,8,0,3,0,6,7,9,2] [] Required := by
  refine splitGap ?_ step140038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140039⟩, step140040⟩, True.intro⟩, step140041⟩, True.intro⟩, step140042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37855 : Forces 13 101 9 [1,4,0,0,8,0,3,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step79563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79564⟩, step79565⟩, True.intro⟩, step79566⟩, True.intro⟩, step79567⟩, True.intro⟩, True.intro⟩, step79568⟩, True.intro⟩
  decide +kernel

theorem step79569 : Forces 13 101 10 [1,4,0,0,0,8,3,0,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step79570 : Forces 13 101 10 [1,4,9,0,0,8,3,0,6,7,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step79571 : Forces 13 101 10 [1,4,0,9,0,8,3,0,6,7,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d431692a520e25061e394824418820c2),(1111,p 0x3262d43169264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step140043 : Forces 13 101 11 [1,4,0,0,9,8,3,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step310417 : Forces 13 101 13 [1,4,10,0,9,8,3,0,6,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step310418 : Forces 13 101 13 [1,4,10,12,9,8,3,0,6,7,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948388418420a),(1,p 0xc5ac4210)] ?_
  decide +kernel

theorem step310419 : Forces 13 101 13 [1,4,10,0,9,8,3,12,6,7,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step310420 : Forces 13 101 13 [1,4,10,0,9,8,3,0,6,7,12,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step217459 : Forces 13 101 12 [1,4,10,0,9,8,3,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step310417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310419⟩, True.intro⟩, True.intro⟩, step310420⟩, True.intro⟩
  decide +kernel

theorem step140044 : Forces 13 101 11 [1,4,10,0,9,8,3,0,6,7,0,2] [] Required := by
  refine advance 5 7 ?_ step217459
  decide +kernel

theorem step140045 : Forces 13 101 11 [1,4,0,10,9,8,3,0,6,7,0,2] [] Required := by
  refine priced 9998 [(769,p 0x64c5a862d254a41c4a0c2c418820c2),(769,p 0x64c5a862d24c941c420c24418820c2),(385,p 0x62d6)] ?_
  decide +kernel

theorem step140046 : Forces 13 101 11 [1,4,0,0,9,8,3,10,6,7,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step140047 : Forces 13 101 11 [1,4,0,0,9,8,3,0,6,7,10,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step79572 : Forces 13 101 10 [1,4,0,0,9,8,3,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step140043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140044⟩, step140045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140046⟩, True.intro⟩, True.intro⟩, step140047⟩, True.intro⟩
  decide +kernel

theorem step79573 : Forces 13 101 10 [1,4,0,0,0,8,3,9,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step79574 : Forces 13 101 10 [1,4,0,0,0,8,3,0,6,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step37856 : Forces 13 101 9 [1,4,0,0,0,8,3,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step79569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79570⟩, step79571⟩, step79572⟩, True.intro⟩, True.intro⟩, step79573⟩, True.intro⟩, True.intro⟩, step79574⟩, True.intro⟩
  decide +kernel

theorem step37857 : Forces 13 101 9 [1,4,0,0,0,0,3,8,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step79575 : Forces 13 101 10 [1,4,0,0,0,0,3,0,6,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step79576 : Forces 13 101 10 [1,4,9,0,0,0,3,0,6,7,8,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step217460 : Forces 13 101 12 [1,4,0,9,0,0,3,0,6,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step217461 : Forces 13 101 12 [1,4,11,9,0,0,3,0,6,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step310421 : Forces 13 101 13 [1,4,0,9,11,0,3,0,6,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310422 : Forces 13 101 13 [1,4,12,9,11,0,3,0,6,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310423 : Forces 13 101 13 [1,4,0,9,11,12,3,0,6,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step310424 : Forces 13 101 13 [1,4,0,9,11,0,3,12,6,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step217462 : Forces 13 101 12 [1,4,0,9,11,0,3,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step310421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310422⟩, True.intro⟩, True.intro⟩, step310423⟩, True.intro⟩, step310424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310425 : Forces 13 101 13 [1,4,0,9,0,11,3,0,6,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step310426 : Forces 13 101 13 [1,4,12,9,0,11,3,0,6,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310427 : Forces 13 101 13 [1,4,0,9,12,11,3,0,6,7,8,2] [] Required := by
  refine collision 4 6 8 12 23 ?_
  decide +kernel

theorem step310428 : Forces 13 101 13 [1,4,0,9,0,11,3,12,6,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step217463 : Forces 13 101 12 [1,4,0,9,0,11,3,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step310425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310426⟩, True.intro⟩, step310427⟩, True.intro⟩, True.intro⟩, step310428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217464 : Forces 13 101 12 [1,4,0,9,0,0,3,11,6,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step140048 : Forces 13 101 11 [1,4,0,9,0,0,3,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step217460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217461⟩, True.intro⟩, step217462⟩, step217463⟩, True.intro⟩, step217464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79577 : Forces 13 101 10 [1,4,0,9,0,0,3,0,6,7,8,2] [] Required := by
  refine advance 10 12 ?_ step140048
  decide +kernel

theorem step79578 : Forces 13 101 10 [1,4,0,0,9,0,3,0,6,7,8,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step79579 : Forces 13 101 10 [1,4,0,0,0,9,3,0,6,7,8,2] [] Required := by
  refine priced 10 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x264a0e3cb24318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step79580 : Forces 13 101 10 [1,4,0,0,0,0,3,9,6,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step37858 : Forces 13 101 9 [1,4,0,0,0,0,3,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step79575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79576⟩, step79577⟩, step79578⟩, step79579⟩, True.intro⟩, step79580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16952 : Forces 13 101 8 [1,4,0,0,0,0,3,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step37852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37853⟩, step37854⟩, step37855⟩, step37856⟩, True.intro⟩, step37857⟩, True.intro⟩, True.intro⟩, step37858⟩, True.intro⟩
  decide +kernel

end Pure13L101
