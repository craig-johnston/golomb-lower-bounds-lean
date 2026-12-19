import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step78256 : Forces 13 101 10 [1,5,0,0,0,3,4,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step78257 : Forces 13 101 10 [1,5,9,0,0,3,4,0,0,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x5532108162108)] ?_
  decide +kernel

theorem step215709 : Forces 13 101 12 [1,5,0,9,0,3,4,0,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step215710 : Forces 13 101 12 [1,5,11,9,0,3,4,0,0,0,8,2] [] Required := by
  refine priced 5 [(1,p 0x32aa64a0e21061e3148)] ?_
  decide +kernel

theorem step215711 : Forces 13 101 12 [1,5,0,9,11,3,4,0,0,0,8,2] [] Required := by
  refine priced 4 [(1,p 0x6554c841c420c24318818c2)] ?_
  decide +kernel

theorem step308532 : Forces 13 101 13 [1,5,0,9,0,3,4,11,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step308533 : Forces 13 101 13 [1,5,12,9,0,3,4,11,0,0,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step308534 : Forces 13 101 13 [1,5,0,9,12,3,4,11,0,0,8,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step308535 : Forces 13 101 13 [1,5,0,9,0,3,4,11,12,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step380680 : Forces 13 101 14 [1,5,0,9,0,3,4,11,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step380681 : Forces 13 101 14 [1,5,13,9,0,3,4,11,0,12,8,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step380682 : Forces 13 101 14 [1,5,0,9,13,3,4,11,0,12,8,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step380683 : Forces 13 101 14 [1,5,0,9,0,3,4,11,13,12,8,2] [] Required := by
  refine priced 7 [(1,p 0x22394824418820c2)] ?_
  decide +kernel

theorem step308536 : Forces 13 101 13 [1,5,0,9,0,3,4,11,0,12,8,2] [] Required := by
  refine splitGap ?_ step380680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380681⟩, True.intro⟩, step380682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215712 : Forces 13 101 12 [1,5,0,9,0,3,4,11,0,0,8,2] [] Required := by
  refine splitGap ?_ step308532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308533⟩, True.intro⟩, step308534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308535⟩, step308536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215713 : Forces 13 101 12 [1,5,0,9,0,3,4,0,11,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step308537 : Forces 13 101 13 [1,5,0,9,0,3,4,0,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step308538 : Forces 13 101 13 [1,5,12,9,0,3,4,0,0,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step308539 : Forces 13 101 13 [1,5,0,9,12,3,4,0,0,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step308540 : Forces 13 101 13 [1,5,0,9,0,3,4,12,0,11,8,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step308541 : Forces 13 101 13 [1,5,0,9,0,3,4,0,12,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step215714 : Forces 13 101 12 [1,5,0,9,0,3,4,0,0,11,8,2] [] Required := by
  refine splitGap ?_ step308537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308538⟩, True.intro⟩, step308539⟩, True.intro⟩, True.intro⟩, step308540⟩, step308541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138600 : Forces 13 101 11 [1,5,0,9,0,3,4,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step215709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215710⟩, True.intro⟩, step215711⟩, True.intro⟩, True.intro⟩, step215712⟩, step215713⟩, step215714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78258 : Forces 13 101 10 [1,5,0,9,0,3,4,0,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step138600
  decide +kernel

theorem step78259 : Forces 13 101 10 [1,5,0,0,9,3,4,0,0,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x32ca64a0e250610828f2c418820c2),(1,p 0x19551210710830b1c318818c2)] ?_
  decide +kernel

theorem step78260 : Forces 13 101 10 [1,5,0,0,0,3,4,9,0,0,8,2] [] Required := by
  refine priced 10002 [(952,p 0x32c94940949c4a4c44f24418820c2),(477,p 0x195494a04a4e3cd24418820c2),(476,p 0x324a523491c318818c2)] ?_
  decide +kernel

theorem step215715 : Forces 13 101 12 [1,5,0,0,0,3,4,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step308542 : Forces 13 101 13 [1,5,11,0,0,3,4,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step308543 : Forces 13 101 13 [1,5,11,12,0,3,4,0,9,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e3948)] ?_
  decide +kernel

theorem step380684 : Forces 13 101 14 [1,5,11,0,12,3,4,0,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step420248 : Forces 13 101 15 [1,5,11,13,12,3,4,0,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step420249 : Forces 13 101 15 [1,5,11,13,12,3,4,14,9,0,8,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step420250 : Forces 13 101 15 [1,5,11,13,12,3,4,0,9,14,8,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step380685 : Forces 13 101 14 [1,5,11,13,12,3,4,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step420248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420249⟩, True.intro⟩, step420250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380686 : Forces 13 101 14 [1,5,11,0,12,3,4,13,9,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step420251 : Forces 13 101 15 [1,5,11,0,12,3,4,0,9,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step420252 : Forces 13 101 15 [1,5,11,14,12,3,4,0,9,13,8,2] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step420253 : Forces 13 101 15 [1,5,11,0,12,3,4,14,9,13,8,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step380687 : Forces 13 101 14 [1,5,11,0,12,3,4,0,9,13,8,2] [] Required := by
  refine splitGap ?_ step420251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308544 : Forces 13 101 13 [1,5,11,0,12,3,4,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step380684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380686⟩, True.intro⟩, step380687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308545 : Forces 13 101 13 [1,5,11,0,0,3,4,12,9,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step380688 : Forces 13 101 14 [1,5,11,0,0,3,4,0,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step380689 : Forces 13 101 14 [1,5,11,13,0,3,4,0,9,12,8,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step380690 : Forces 13 101 14 [1,5,11,0,13,3,4,0,9,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step380691 : Forces 13 101 14 [1,5,11,0,0,3,4,13,9,12,8,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step308546 : Forces 13 101 13 [1,5,11,0,0,3,4,0,9,12,8,2] [] Required := by
  refine splitGap ?_ step380688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380689⟩, step380690⟩, True.intro⟩, True.intro⟩, step380691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215716 : Forces 13 101 12 [1,5,11,0,0,3,4,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step308542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308543⟩, step308544⟩, True.intro⟩, True.intro⟩, step308545⟩, True.intro⟩, step308546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215717 : Forces 13 101 12 [1,5,0,11,0,3,4,0,9,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step308547 : Forces 13 101 13 [1,5,0,0,11,3,4,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step308548 : Forces 13 101 13 [1,5,12,0,11,3,4,0,9,0,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step308549 : Forces 13 101 13 [1,5,0,12,11,3,4,0,9,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x64c5249928389418420a2c418820c2)] ?_
  decide +kernel

theorem step308550 : Forces 13 101 13 [1,5,0,0,11,3,4,12,9,0,8,2] [] Required := by
  refine priced 9999 [(86,p 0xc98a48c520628e314618a29344818840c2),(29,p 0x64c5246290314718a31344818840c2),(86,p 0x64c5246290314718a30f3c718838c2),(891,p 0xc98a48d24418820c2),(431,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step380692 : Forces 13 101 14 [1,5,0,0,11,3,4,0,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step380693 : Forces 13 101 14 [1,5,13,0,11,3,4,0,9,12,8,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step380694 : Forces 13 101 14 [1,5,0,13,11,3,4,0,9,12,8,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step380695 : Forces 13 101 14 [1,5,0,0,11,3,4,13,9,12,8,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step308551 : Forces 13 101 13 [1,5,0,0,11,3,4,0,9,12,8,2] [] Required := by
  refine splitGap ?_ step380692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380693⟩, step380694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215718 : Forces 13 101 12 [1,5,0,0,11,3,4,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step308547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308548⟩, step308549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308550⟩, True.intro⟩, step308551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215719 : Forces 13 101 12 [1,5,0,0,0,3,4,11,9,0,8,2] [] Required := by
  refine priced 42 [(1,p 0x19314918a40c51c628c5533c718838c2),(2,p 0x64c524529044d24418820c2),(2,p 0x3262923cd24418820c2)] ?_
  decide +kernel

theorem step308552 : Forces 13 101 13 [1,5,0,0,0,3,4,0,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step380696 : Forces 13 101 14 [1,5,12,0,0,3,4,0,9,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step380697 : Forces 13 101 14 [1,5,12,13,0,3,4,0,9,11,8,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step380698 : Forces 13 101 14 [1,5,12,0,13,3,4,0,9,11,8,2] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step380699 : Forces 13 101 14 [1,5,12,0,0,3,4,13,9,11,8,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step308553 : Forces 13 101 13 [1,5,12,0,0,3,4,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step380696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380697⟩, step380698⟩, True.intro⟩, True.intro⟩, step380699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308554 : Forces 13 101 13 [1,5,0,12,0,3,4,0,9,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step308555 : Forces 13 101 13 [1,5,0,0,12,3,4,0,9,11,8,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step308556 : Forces 13 101 13 [1,5,0,0,0,3,4,12,9,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step215720 : Forces 13 101 12 [1,5,0,0,0,3,4,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step308552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308553⟩, step308554⟩, step308555⟩, True.intro⟩, True.intro⟩, step308556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138601 : Forces 13 101 11 [1,5,0,0,0,3,4,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step215715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215716⟩, step215717⟩, step215718⟩, True.intro⟩, True.intro⟩, step215719⟩, True.intro⟩, step215720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78261 : Forces 13 101 10 [1,5,0,0,0,3,4,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step138601
  decide +kernel

theorem step215721 : Forces 13 101 12 [1,5,0,0,0,3,4,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step215722 : Forces 13 101 12 [1,5,11,0,0,3,4,0,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step308557 : Forces 13 101 13 [1,5,0,11,0,3,4,0,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step308558 : Forces 13 101 13 [1,5,12,11,0,3,4,0,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step308559 : Forces 13 101 13 [1,5,0,11,12,3,4,0,0,9,8,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step308560 : Forces 13 101 13 [1,5,0,11,0,3,4,12,0,9,8,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step380700 : Forces 13 101 14 [1,5,0,11,0,3,4,0,12,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step380701 : Forces 13 101 14 [1,5,13,11,0,3,4,0,12,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step380702 : Forces 13 101 14 [1,5,0,11,13,3,4,0,12,9,8,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step380703 : Forces 13 101 14 [1,5,0,11,0,3,4,13,12,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step308561 : Forces 13 101 13 [1,5,0,11,0,3,4,0,12,9,8,2] [] Required := by
  refine splitGap ?_ step380700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380701⟩, True.intro⟩, step380702⟩, True.intro⟩, True.intro⟩, step380703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215723 : Forces 13 101 12 [1,5,0,11,0,3,4,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step308557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308558⟩, True.intro⟩, step308559⟩, True.intro⟩, True.intro⟩, step308560⟩, step308561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215724 : Forces 13 101 12 [1,5,0,0,11,3,4,0,0,9,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x553210710830d1c318818c2),(1666,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step215725 : Forces 13 101 12 [1,5,0,0,0,3,4,11,0,9,8,2] [] Required := by
  refine priced 10002 [(667,p 0xc94940949c4a4c44f24418820c2),(666,p 0x2a4a503c91c318818c2),(667,p 0x264a503c91c318818c2),(667,p 0x264a503491c318818c2)] ?_
  decide +kernel

theorem step308562 : Forces 13 101 13 [1,5,0,0,0,3,4,0,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step308563 : Forces 13 101 13 [1,5,12,0,0,3,4,0,11,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step380704 : Forces 13 101 14 [1,5,0,12,0,3,4,0,11,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step380705 : Forces 13 101 14 [1,5,13,12,0,3,4,0,11,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step380706 : Forces 13 101 14 [1,5,0,12,13,3,4,0,11,9,8,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step380707 : Forces 13 101 14 [1,5,0,12,0,3,4,13,11,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step308564 : Forces 13 101 13 [1,5,0,12,0,3,4,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step380704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380705⟩, True.intro⟩, step380706⟩, True.intro⟩, True.intro⟩, step380707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308565 : Forces 13 101 13 [1,5,0,0,12,3,4,0,11,9,8,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step308566 : Forces 13 101 13 [1,5,0,0,0,3,4,12,11,9,8,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step215726 : Forces 13 101 12 [1,5,0,0,0,3,4,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step308562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308563⟩, step308564⟩, step308565⟩, True.intro⟩, True.intro⟩, step308566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138602 : Forces 13 101 11 [1,5,0,0,0,3,4,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step215721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215722⟩, step215723⟩, step215724⟩, True.intro⟩, True.intro⟩, step215725⟩, step215726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78262 : Forces 13 101 10 [1,5,0,0,0,3,4,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step138602
  decide +kernel

theorem step37097 : Forces 13 101 9 [1,5,0,0,0,3,4,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step78256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78257⟩, step78258⟩, step78259⟩, True.intro⟩, True.intro⟩, step78260⟩, step78261⟩, step78262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7654 : Forces 13 101 7 [1,0,5,0,0,3,4,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f1483162882),(1,p 0x196594c941c420c3cd1083122082),(1,p 0x32ca6990838d14840e1882)] ?_
  decide +kernel

theorem step7655 : Forces 13 101 7 [1,6,5,0,0,3,4,0,0,0,0,2] [] Required := by
  refine collision 0 2 5 7 7 ?_
  decide +kernel

theorem step7656 : Forces 13 101 7 [1,0,5,6,0,3,4,0,0,0,0,2] [] Required := by
  refine priced 9996 [(225,p 0xcb2cb2620e310626414820a31e3882),(41,p 0xcb2ca64a0e21061e394818a3122082),(902,p 0x659653250710830f18a4122082),(41,p 0x659553250710830f18a4122082),(225,p 0x6594d1210710830d14a40e1882),(123,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step7657 : Forces 13 101 7 [1,0,5,0,6,3,4,0,0,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0xcb2cb2520e290612828f1c831a3082),(166,p 0x32caa890838b10830e1882),(167,p 0xcb2aa2420e10840e1882),(167,p 0x65955121070e1882),(166,p 0x1965321080e1882),(167,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step7658 : Forces 13 101 7 [1,0,5,0,0,3,4,6,0,0,0,2] [] Required := by
  refine priced 10000 [(497,p 0xcb2c98940c49c624c45120831a3082),(45,p 0xcb2c98940b49c524c44f1c83122082),(136,p 0x32ca64a5034b10830e1882),(135,p 0xcb2992940d14840e1882),(136,p 0x32c92948b10840e1882),(647,p 0x32a92948b10840e1882),(136,p 0xcaa4a5210840e1882)] ?_
  decide +kernel

theorem step7659 : Forces 13 101 7 [1,0,5,0,0,3,4,0,6,0,0,2] [] Required := by
  refine priced 10000 [(294,p 0xcb2629254941c4a0c44f1883122082),(882,p 0xcb262924c941c4a0c3cd1483122082),(589,p 0xcb252924c841c420c3c910830e1882),(294,p 0x32529414a50a1082)] ?_
  decide +kernel

theorem step7660 : Forces 13 101 7 [1,0,5,0,0,3,4,0,0,6,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step78263 : Forces 13 101 10 [1,0,5,0,0,3,4,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step78264 : Forces 13 101 10 [1,9,5,0,0,3,4,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32ca64a0e25061e68a41842082102),(1,p 0xca689083884187922106),(1,p 0x4a52)] ?_
  decide +kernel

theorem step78265 : Forces 13 101 10 [1,0,5,9,0,3,4,0,0,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x32caa4a0e25061e394818a3122082),(1,p 0x32ca64a0e25061e314814a3122082),(1,p 0x65344841c420c18a50e1882)] ?_
  decide +kernel

theorem step78266 : Forces 13 101 10 [1,0,5,0,9,3,4,0,0,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x32cb2620e2d0612829120831e3882),(714,p 0x19551210710830b10830e1882),(715,p 0xca6890838910830e1882)] ?_
  decide +kernel

theorem step78267 : Forces 13 101 10 [1,0,5,0,0,3,4,9,0,0,6,2] [] Required := by
  refine priced 10000 [(294,p 0x32c98940c49c624c4d120831e3882),(294,p 0x32c94940949c4a4c44d1083122082),(883,p 0xcaa4a503c910830e1882)] ?_
  decide +kernel

theorem step138603 : Forces 13 101 11 [1,0,5,0,0,3,4,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step308567 : Forces 13 101 13 [1,10,5,0,0,3,4,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step308568 : Forces 13 101 13 [1,10,5,12,0,3,4,0,9,0,6,2] [] Required := by
  refine priced 10002 [(1111,p 0x3262924c941c4a0c3c62903146),(556,p 0x193149264a0e25061e2948)] ?_
  decide +kernel

theorem step308569 : Forces 13 101 13 [1,10,5,0,12,3,4,0,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step308570 : Forces 13 101 13 [1,10,5,0,0,3,4,12,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step308571 : Forces 13 101 13 [1,10,5,0,0,3,4,0,9,12,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x264a0e25061e68a41842082102),(741,p 0x99083884187922106),(370,p 0x84207922106)] ?_
  decide +kernel

theorem step215727 : Forces 13 101 12 [1,10,5,0,0,3,4,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step308567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308568⟩, step308569⟩, True.intro⟩, True.intro⟩, step308570⟩, True.intro⟩, step308571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138604 : Forces 13 101 11 [1,10,5,0,0,3,4,0,9,0,6,2] [] Required := by
  refine advance 0 2 ?_ step215727
  decide +kernel

theorem step138605 : Forces 13 101 11 [1,0,5,10,0,3,4,0,9,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x1931492a4a0e25062239481ca3122082),(2,p 0x1931492a4a0e25061e314814a3122082),(1,p 0x193149264a0e25061e314814a3122082),(1,p 0xc98a493250710830f18a4122082)] ?_
  decide +kernel

theorem step138606 : Forces 13 101 11 [1,0,5,0,10,3,4,0,9,0,6,2] [] Required := by
  refine priced 10000 [(370,p 0x19314932620e31061482911c831e3882),(371,p 0x1931492a4a0e250610828f1c83122082),(1481,p 0x294a0a1082)] ?_
  decide +kernel

theorem step138607 : Forces 13 101 11 [1,0,5,0,0,3,4,10,9,0,6,2] [] Required := by
  refine priced 10007 [(233,p 0x19314918a40c51c628c55320831e3882),(814,p 0x3262923cd1083122082),(348,p 0x3252923c910830e1882)] ?_
  decide +kernel

theorem step138608 : Forces 13 101 11 [1,0,5,0,0,3,4,0,9,10,6,2] [] Required := by
  refine priced 50 [(2,p 0x54941c4a0c3cf1883122082),(3,p 0x4c941c420c3cd1083122082),(1,p 0x4c941c420c3cb10830e1882),(3,p 0x4c841c420c3cb10830e1882),(1,p 0x4c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step78268 : Forces 13 101 10 [1,0,5,0,0,3,4,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step138603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138604⟩, True.intro⟩, step138605⟩, step138606⟩, True.intro⟩, True.intro⟩, step138607⟩, True.intro⟩, step138608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78269 : Forces 13 101 10 [1,0,5,0,0,3,4,0,0,9,6,2] [] Required := by
  refine priced 10000 [(476,p 0x1954941c4a0c44f1883122082),(238,p 0x1954941c4a0c3cd1083122082),(476,p 0x194c941c420c3cd1083122082),(715,p 0x1544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step37098 : Forces 13 101 9 [1,0,5,0,0,3,4,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step78263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78264⟩, True.intro⟩, step78265⟩, step78266⟩, True.intro⟩, True.intro⟩, step78267⟩, step78268⟩, step78269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16629 : Forces 13 101 8 [1,0,5,0,0,3,4,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step37098
  decide +kernel

theorem step7661 : Forces 13 101 7 [1,0,5,0,0,3,4,0,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step16629
  decide +kernel

theorem step3009 : Forces 13 101 6 [1,0,5,0,0,3,4,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7655⟩, True.intro⟩, step7656⟩, step7657⟩, True.intro⟩, True.intro⟩, step7658⟩, step7659⟩, step7660⟩, step7661⟩, True.intro⟩
  decide +kernel

theorem step3010 : Forces 13 101 6 [1,0,0,5,0,3,4,0,0,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x1965954941c4a0c4472905922082),(715,p 0x196594c941c420c3c72904922082),(714,p 0xc94a50842038a1082)] ?_
  decide +kernel

theorem step3011 : Forces 13 101 6 [1,0,0,0,5,3,4,0,0,0,0,2] [] Required := by
  refine priced 10008 [(455,p 0x1965964c41c5a0c29052279e3882),(606,p 0x6594d321071638e1882),(1060,p 0x65525291238a1082)] ?_
  decide +kernel

theorem step3012 : Forces 13 101 6 [1,0,0,0,0,3,4,5,0,0,0,2] [] Required := by
  refine priced 10003 [(309,p 0x19659312818938c4989a689e3882),(26,p 0x19659312818938c4988a27922082),(259,p 0x19655292814938a49889a4922082),(159,p 0x6594c94a069648e1882),(502,p 0x6594c94a069638e1882),(159,p 0x1965325281238e1882),(181,p 0x65925291238a1082),(130,p 0x65525291238a1082),(29,p 0x19294a1238a1082),(312,p 0x316b1238a1082)] ?_
  decide +kernel

theorem step3013 : Forces 13 101 6 [1,0,0,0,0,3,4,0,5,0,0,2] [] Required := by
  refine priced 9998 [(156,p 0x1964c524c98838c418aa279e3882),(313,p 0x1964c524a92838941879e5922082),(156,p 0x1964c524a92838941879e4922082),(625,p 0x1964c524992838941879a4922082),(469,p 0xc94a50529438a1082),(312,p 0x18b58529438a1082)] ?_
  decide +kernel

theorem step7662 : Forces 13 101 7 [1,0,0,0,0,3,4,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92838941889e5962882),(1,p 0x19316a32992838841879a4922082),(1,p 0xc98b5134c841c69638e1882)] ?_
  decide +kernel

theorem step7663 : Forces 13 101 7 [1,6,0,0,0,3,4,0,0,5,0,2] [] Required := by
  refine collision 0 2 5 7 7 ?_
  decide +kernel

theorem step7664 : Forces 13 101 7 [1,0,6,0,0,3,4,0,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step7665 : Forces 13 101 7 [1,0,0,6,0,3,4,0,0,5,0,2] [] Required := by
  refine priced 10000 [(155,p 0xc98b51964c41c620c4c829089e3882),(897,p 0xc98b51954941c420c3c72904922082),(207,p 0xc98b5174c841c420c3c72904922082),(86,p 0xc98b5154c841c420c3c62904922082),(379,p 0xc96b50842038a1082),(121,p 0x62d621080a1082)] ?_
  decide +kernel

theorem step7666 : Forces 13 101 7 [1,0,0,0,6,3,4,0,0,5,0,2] [] Required := by
  refine priced 9998 [(304,p 0xc98b51964c41c520c29052279e3882),(34,p 0xc98b51954941c420c21051e58e1882),(371,p 0xc98b51954941c420c21051a58e1882),(34,p 0x3262d465321071a58e1882),(439,p 0x3262d455321071a38e1882),(169,p 0x3262d44d321071638e1882),(34,p 0x3262d44d121071638e1882),(439,p 0x3262d425291638e1882)] ?_
  decide +kernel

theorem step7667 : Forces 13 101 7 [1,0,0,0,0,3,4,6,0,5,0,2] [] Required := by
  refine priced 9998 [(105,p 0xc98b519312818938c498aa68a24082),(579,p 0xc98b519292814938a49889e6922082),(158,p 0xc98b515292814938a49889a4922082),(474,p 0x3262d44c94a069638e1882),(684,p 0x19316a1238a1082),(421,p 0x38a1082)] ?_
  decide +kernel

theorem step7668 : Forces 13 101 7 [1,0,0,0,0,3,4,0,6,5,0,2] [] Required := by
  refine priced 10001 [(191,p 0xc98b50c5a4c98838c418aa279e3882),(319,p 0xc98b50c5a4a94838941879e4922082),(700,p 0xc98b50c5a4992838841879a4922082),(319,p 0x19316a16b48842079238e1882),(159,p 0xa1082)] ?_
  decide +kernel

theorem step7669 : Forces 13 101 7 [1,0,0,0,0,3,4,0,0,5,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x32890838841879648e1882),(1666,p 0x2a890838841869248a1082),(1667,p 0x2108)] ?_
  decide +kernel

theorem step3014 : Forces 13 101 6 [1,0,0,0,0,3,4,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step7662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7663⟩, step7664⟩, step7665⟩, step7666⟩, True.intro⟩, True.intro⟩, step7667⟩, step7668⟩, True.intro⟩, step7669⟩, True.intro⟩
  decide +kernel

theorem step3015 : Forces 13 101 6 [1,0,0,0,0,3,4,0,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 7 ?_
  decide +kernel

theorem step3016 : Forces 13 101 6 [1,0,0,0,0,3,0,4,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504c939889e5962882),(1,p 0x32cb24a504c839879a4922082),(1,p 0x32ca64a5044739869638e1882)] ?_
  decide +kernel

theorem step16630 : Forces 13 101 8 [1,5,0,0,0,3,0,4,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step37099 : Forces 13 101 9 [1,5,7,0,0,3,0,4,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step37100 : Forces 13 101 9 [1,5,7,8,0,3,0,4,0,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0992730f18a40c51862883142),(556,p 0xcb2a94941120e61a3148),(741,p 0xcb2a92941120e61a2948),(740,p 0x32aa64a50447398314a),(186,p 0x32aa64a50)] ?_
  decide +kernel

theorem step78270 : Forces 13 101 10 [1,5,7,0,8,3,0,4,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839478a41852082902),(1,p 0x6596494a0990730739468841842082102),(1,p 0x32ca64a504473982908)] ?_
  decide +kernel

theorem step78271 : Forces 13 101 10 [1,5,7,9,8,3,0,4,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839439c8),(1,p 0x32cb24a504c839839ca),(1,p 0x1965325282239cc)] ?_
  decide +kernel

theorem step78272 : Forces 13 101 10 [1,5,7,0,8,3,9,4,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step78273 : Forces 13 101 10 [1,5,7,0,8,3,0,4,9,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step138609 : Forces 13 101 11 [1,5,7,0,8,3,0,4,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step138610 : Forces 13 101 11 [1,5,7,10,8,3,0,4,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step138611 : Forces 13 101 11 [1,5,7,0,8,3,10,4,0,9,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step138612 : Forces 13 101 11 [1,5,7,0,8,3,0,4,10,9,0,2] [] Required := by
  refine priced 80 [(6,p 0x19316a18b48c5a0a94730939468c41862083102),(7,p 0x3262d43c73982108),(1,p 0x64c5a82108)] ?_
  decide +kernel

theorem step138613 : Forces 13 101 11 [1,5,7,0,8,3,0,4,0,9,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step78274 : Forces 13 101 10 [1,5,7,0,8,3,0,4,0,9,0,2] [] Required := by
  refine splitGap ?_ step138609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138610⟩, True.intro⟩, True.intro⟩, step138611⟩, True.intro⟩, step138612⟩, True.intro⟩, step138613⟩, True.intro⟩
  decide +kernel

theorem step78275 : Forces 13 101 10 [1,5,7,0,8,3,0,4,0,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step37101 : Forces 13 101 9 [1,5,7,0,8,3,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step78270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78271⟩, True.intro⟩, True.intro⟩, step78272⟩, True.intro⟩, step78273⟩, step78274⟩, step78275⟩, True.intro⟩
  decide +kernel

theorem step37102 : Forces 13 101 9 [1,5,7,0,0,3,8,4,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step37103 : Forces 13 101 9 [1,5,7,0,0,3,0,4,8,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step78276 : Forces 13 101 10 [1,5,7,0,0,3,0,4,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step78277 : Forces 13 101 10 [1,5,7,9,0,3,0,4,0,8,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step78278 : Forces 13 101 10 [1,5,7,0,9,3,0,4,0,8,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step78279 : Forces 13 101 10 [1,5,7,0,0,3,9,4,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step78280 : Forces 13 101 10 [1,5,7,0,0,3,0,4,9,8,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step138614 : Forces 13 101 11 [1,5,7,0,0,3,0,4,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step138615 : Forces 13 101 11 [1,5,7,10,0,3,0,4,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step138616 : Forces 13 101 11 [1,5,7,0,10,3,0,4,0,8,9,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step138617 : Forces 13 101 11 [1,5,7,0,0,3,10,4,0,8,9,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step138618 : Forces 13 101 11 [1,5,7,0,0,3,0,4,10,8,9,2] [] Required := by
  refine priced 2 [(1,p 0x3c73986922106)] ?_
  decide +kernel

theorem step78281 : Forces 13 101 10 [1,5,7,0,0,3,0,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step138614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138615⟩, step138616⟩, True.intro⟩, step138617⟩, True.intro⟩, step138618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37104 : Forces 13 101 9 [1,5,7,0,0,3,0,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step78276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78277⟩, step78278⟩, True.intro⟩, step78279⟩, True.intro⟩, step78280⟩, True.intro⟩, step78281⟩, True.intro⟩
  decide +kernel

theorem step78282 : Forces 13 101 10 [1,5,7,0,0,3,0,4,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step78283 : Forces 13 101 10 [1,5,7,9,0,3,0,4,0,0,8,2] [] Required := by
  refine priced 10001 [(213,p 0x1964c4a0992730f18a40c51862883142),(425,p 0x65525282241cc3462903146),(1277,p 0x32a92941120e61a2948),(425,p 0x32992941120e61a2948),(1915,p 0x4a52)] ?_
  decide +kernel

theorem step78284 : Forces 13 101 10 [1,5,7,0,9,3,0,4,0,0,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step78285 : Forces 13 101 10 [1,5,7,0,0,3,9,4,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step78286 : Forces 13 101 10 [1,5,7,0,0,3,0,4,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step215728 : Forces 13 101 12 [1,5,7,0,0,3,0,4,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step215729 : Forces 13 101 12 [1,5,7,11,0,3,0,4,0,9,8,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step439361 : Forces 13 101 16 [1,5,7,0,11,3,0,4,0,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step447147 : Forces 13 101 17 [1,5,7,15,11,3,0,4,0,9,8,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447148 : Forces 13 101 17 [1,5,7,15,11,3,16,4,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step447149 : Forces 13 101 17 [1,5,7,15,11,3,0,4,16,9,8,2] [] Required := by
  refine collision 2 5 8 11 33 ?_
  decide +kernel

theorem step439362 : Forces 13 101 16 [1,5,7,15,11,3,0,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step447147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447148⟩, True.intro⟩, step447149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439363 : Forces 13 101 16 [1,5,7,0,11,3,15,4,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step439364 : Forces 13 101 16 [1,5,7,0,11,3,0,4,15,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step420254 : Forces 13 101 15 [1,5,7,0,11,3,0,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step439361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439362⟩, True.intro⟩, True.intro⟩, step439363⟩, True.intro⟩, step439364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380708 : Forces 13 101 14 [1,5,7,0,11,3,0,4,0,9,8,2] [] Required := by
  refine advance 4 6 ?_ step420254
  decide +kernel

theorem step308572 : Forces 13 101 13 [1,5,7,0,11,3,0,4,0,9,8,2] [] Required := by
  refine advance 0 3 ?_ step380708
  decide +kernel

theorem step215730 : Forces 13 101 12 [1,5,7,0,11,3,0,4,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step308572
  decide +kernel

theorem step215731 : Forces 13 101 12 [1,5,7,0,0,3,11,4,0,9,8,2] [] Required := by
  refine priced 9999 [(357,p 0x64c4a04a4e25262268c41862083102),(714,p 0x1525281a48841842082102),(1429,p 0x5494a06922106)] ?_
  decide +kernel

theorem step215732 : Forces 13 101 12 [1,5,7,0,0,3,0,4,11,9,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x4473986922106),(1667,p 0x6922106)] ?_
  decide +kernel

theorem step138619 : Forces 13 101 11 [1,5,7,0,0,3,0,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step215728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215729⟩, step215730⟩, True.intro⟩, step215731⟩, True.intro⟩, step215732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78287 : Forces 13 101 10 [1,5,7,0,0,3,0,4,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step138619
  decide +kernel

theorem step37105 : Forces 13 101 9 [1,5,7,0,0,3,0,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step78282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78283⟩, step78284⟩, True.intro⟩, step78285⟩, True.intro⟩, step78286⟩, step78287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16631 : Forces 13 101 8 [1,5,7,0,0,3,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step37099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37100⟩, step37101⟩, True.intro⟩, step37102⟩, True.intro⟩, step37103⟩, step37104⟩, step37105⟩, True.intro⟩
  decide +kernel

end Pure13L101
