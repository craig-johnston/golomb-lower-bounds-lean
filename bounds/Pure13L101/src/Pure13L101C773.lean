import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step66973 : Forces 13 101 10 [1,7,0,0,0,0,6,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step122596 : Forces 13 101 11 [1,7,9,0,0,0,6,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step196098 : Forces 13 101 12 [1,7,9,10,0,0,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step285232 : Forces 13 101 13 [1,7,9,10,11,0,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step366528 : Forces 13 101 14 [1,7,9,10,11,12,6,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366529 : Forces 13 101 14 [1,7,9,10,11,12,6,13,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step366530 : Forces 13 101 14 [1,7,9,10,11,12,6,0,4,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step285233 : Forces 13 101 13 [1,7,9,10,11,12,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366529⟩, True.intro⟩, step366530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285234 : Forces 13 101 13 [1,7,9,10,11,0,6,12,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step285235 : Forces 13 101 13 [1,7,9,10,11,0,6,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step196099 : Forces 13 101 12 [1,7,9,10,11,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285233⟩, True.intro⟩, step285234⟩, True.intro⟩, step285235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196100 : Forces 13 101 12 [1,7,9,10,0,11,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step196101 : Forces 13 101 12 [1,7,9,10,0,0,6,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step196102 : Forces 13 101 12 [1,7,9,10,0,0,6,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122597 : Forces 13 101 11 [1,7,9,10,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196099⟩, step196100⟩, True.intro⟩, step196101⟩, True.intro⟩, step196102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196103 : Forces 13 101 12 [1,7,9,0,10,0,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step285236 : Forces 13 101 13 [1,7,9,11,10,0,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step285237 : Forces 13 101 13 [1,7,9,11,10,12,6,0,4,0,2,3] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step285238 : Forces 13 101 13 [1,7,9,11,10,0,6,12,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step285239 : Forces 13 101 13 [1,7,9,11,10,0,6,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step196104 : Forces 13 101 12 [1,7,9,11,10,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285237⟩, True.intro⟩, step285238⟩, True.intro⟩, step285239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196105 : Forces 13 101 12 [1,7,9,0,10,11,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step196106 : Forces 13 101 12 [1,7,9,0,10,0,6,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step196107 : Forces 13 101 12 [1,7,9,0,10,0,6,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122598 : Forces 13 101 11 [1,7,9,0,10,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196104⟩, True.intro⟩, step196105⟩, True.intro⟩, step196106⟩, True.intro⟩, step196107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122599 : Forces 13 101 11 [1,7,9,0,0,10,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step122600 : Forces 13 101 11 [1,7,9,0,0,0,6,10,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step122601 : Forces 13 101 11 [1,7,9,0,0,0,6,0,4,10,2,3] [] Required := by
  refine collision 1 3 8 11 16 ?_
  decide +kernel

theorem step66974 : Forces 13 101 10 [1,7,9,0,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122597⟩, step122598⟩, step122599⟩, True.intro⟩, step122600⟩, True.intro⟩, step122601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122602 : Forces 13 101 11 [1,7,0,9,0,0,6,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step196108 : Forces 13 101 12 [1,7,10,9,0,0,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step285240 : Forces 13 101 13 [1,7,10,9,11,0,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step285241 : Forces 13 101 13 [1,7,10,9,11,12,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step285242 : Forces 13 101 13 [1,7,10,9,11,0,6,12,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step285243 : Forces 13 101 13 [1,7,10,9,11,0,6,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step196109 : Forces 13 101 12 [1,7,10,9,11,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285241⟩, True.intro⟩, step285242⟩, True.intro⟩, step285243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196110 : Forces 13 101 12 [1,7,10,9,0,11,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step196111 : Forces 13 101 12 [1,7,10,9,0,0,6,11,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step196112 : Forces 13 101 12 [1,7,10,9,0,0,6,0,4,11,2,3] [] Required := by
  refine collision 1 3 8 11 17 ?_
  decide +kernel

theorem step122603 : Forces 13 101 11 [1,7,10,9,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196109⟩, step196110⟩, True.intro⟩, step196111⟩, True.intro⟩, step196112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196113 : Forces 13 101 12 [1,7,0,9,10,0,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step196114 : Forces 13 101 12 [1,7,11,9,10,0,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step285244 : Forces 13 101 13 [1,7,0,9,10,11,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285245 : Forces 13 101 13 [1,7,12,9,10,11,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step366531 : Forces 13 101 14 [1,7,0,9,10,11,6,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366532 : Forces 13 101 14 [1,7,13,9,10,11,6,12,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step366533 : Forces 13 101 14 [1,7,0,9,10,11,6,12,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step285246 : Forces 13 101 13 [1,7,0,9,10,11,6,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285247 : Forces 13 101 13 [1,7,0,9,10,11,6,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step196115 : Forces 13 101 12 [1,7,0,9,10,11,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285246⟩, True.intro⟩, step285247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285248 : Forces 13 101 13 [1,7,0,9,10,0,6,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step285249 : Forces 13 101 13 [1,7,12,9,10,0,6,11,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step366534 : Forces 13 101 14 [1,7,0,9,10,12,6,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366535 : Forces 13 101 14 [1,7,13,9,10,12,6,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step366536 : Forces 13 101 14 [1,7,0,9,10,12,6,11,4,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step285250 : Forces 13 101 13 [1,7,0,9,10,12,6,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285251 : Forces 13 101 13 [1,7,0,9,10,0,6,11,4,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step196116 : Forces 13 101 12 [1,7,0,9,10,0,6,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step285248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285249⟩, True.intro⟩, True.intro⟩, step285250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196117 : Forces 13 101 12 [1,7,0,9,10,0,6,0,4,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122604 : Forces 13 101 11 [1,7,0,9,10,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196114⟩, True.intro⟩, True.intro⟩, step196115⟩, True.intro⟩, step196116⟩, True.intro⟩, step196117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196118 : Forces 13 101 12 [1,7,0,9,0,10,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step285252 : Forces 13 101 13 [1,7,11,9,0,10,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step285253 : Forces 13 101 13 [1,7,11,9,12,10,6,0,4,0,2,3] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step285254 : Forces 13 101 13 [1,7,11,9,0,10,6,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step285255 : Forces 13 101 13 [1,7,11,9,0,10,6,0,4,12,2,3] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step196119 : Forces 13 101 12 [1,7,11,9,0,10,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285253⟩, True.intro⟩, True.intro⟩, step285254⟩, True.intro⟩, step285255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285256 : Forces 13 101 13 [1,7,0,9,11,10,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285257 : Forces 13 101 13 [1,7,12,9,11,10,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step285258 : Forces 13 101 13 [1,7,0,9,11,10,6,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step285259 : Forces 13 101 13 [1,7,0,9,11,10,6,0,4,12,2,3] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step196120 : Forces 13 101 12 [1,7,0,9,11,10,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285258⟩, True.intro⟩, step285259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285260 : Forces 13 101 13 [1,7,0,9,0,10,6,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285261 : Forces 13 101 13 [1,7,12,9,0,10,6,11,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step285262 : Forces 13 101 13 [1,7,0,9,12,10,6,11,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step285263 : Forces 13 101 13 [1,7,0,9,0,10,6,11,4,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step196121 : Forces 13 101 12 [1,7,0,9,0,10,6,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step285260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285261⟩, True.intro⟩, step285262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196122 : Forces 13 101 12 [1,7,0,9,0,10,6,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step122605 : Forces 13 101 11 [1,7,0,9,0,10,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196119⟩, True.intro⟩, step196120⟩, True.intro⟩, True.intro⟩, step196121⟩, True.intro⟩, step196122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196123 : Forces 13 101 12 [1,7,0,9,0,0,6,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step196124 : Forces 13 101 12 [1,7,11,9,0,0,6,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step196125 : Forces 13 101 12 [1,7,0,9,11,0,6,10,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step285264 : Forces 13 101 13 [1,7,0,9,0,11,6,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285265 : Forces 13 101 13 [1,7,12,9,0,11,6,10,4,0,2,3] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step366537 : Forces 13 101 14 [1,7,0,9,12,11,6,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366538 : Forces 13 101 14 [1,7,13,9,12,11,6,10,4,0,2,3] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step366539 : Forces 13 101 14 [1,7,0,9,12,11,6,10,4,13,2,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step285266 : Forces 13 101 13 [1,7,0,9,12,11,6,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285267 : Forces 13 101 13 [1,7,0,9,0,11,6,10,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step196126 : Forces 13 101 12 [1,7,0,9,0,11,6,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step285264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285265⟩, True.intro⟩, step285266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196127 : Forces 13 101 12 [1,7,0,9,0,0,6,10,4,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step122606 : Forces 13 101 11 [1,7,0,9,0,0,6,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step196123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196124⟩, True.intro⟩, step196125⟩, step196126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122607 : Forces 13 101 11 [1,7,0,9,0,0,6,0,4,10,2,3] [] Required := by
  refine priced 8 [(1,p 0x4c941c79e314824318818c2),(1,p 0x4c941c79a294824318818c2)] ?_
  decide +kernel

theorem step66975 : Forces 13 101 10 [1,7,0,9,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122603⟩, True.intro⟩, step122604⟩, step122605⟩, True.intro⟩, step122606⟩, True.intro⟩, step122607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122608 : Forces 13 101 11 [1,7,0,0,9,0,6,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step196128 : Forces 13 101 12 [1,7,10,0,9,0,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step285268 : Forces 13 101 13 [1,7,10,11,9,0,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step285269 : Forces 13 101 13 [1,7,10,11,9,12,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step285270 : Forces 13 101 13 [1,7,10,11,9,0,6,12,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step285271 : Forces 13 101 13 [1,7,10,11,9,0,6,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step196129 : Forces 13 101 12 [1,7,10,11,9,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285269⟩, True.intro⟩, step285270⟩, True.intro⟩, step285271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196130 : Forces 13 101 12 [1,7,10,0,9,11,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step196131 : Forces 13 101 12 [1,7,10,0,9,0,6,11,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step196132 : Forces 13 101 12 [1,7,10,0,9,0,6,0,4,11,2,3] [] Required := by
  refine collision 1 3 8 11 17 ?_
  decide +kernel

theorem step122609 : Forces 13 101 11 [1,7,10,0,9,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196129⟩, True.intro⟩, step196130⟩, True.intro⟩, step196131⟩, True.intro⟩, step196132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196133 : Forces 13 101 12 [1,7,0,10,9,0,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step196134 : Forces 13 101 12 [1,7,11,10,9,0,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step285272 : Forces 13 101 13 [1,7,0,10,9,11,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285273 : Forces 13 101 13 [1,7,12,10,9,11,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step366540 : Forces 13 101 14 [1,7,0,10,9,11,6,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366541 : Forces 13 101 14 [1,7,13,10,9,11,6,12,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step366542 : Forces 13 101 14 [1,7,0,10,9,11,6,12,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step285274 : Forces 13 101 13 [1,7,0,10,9,11,6,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285275 : Forces 13 101 13 [1,7,0,10,9,11,6,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step196135 : Forces 13 101 12 [1,7,0,10,9,11,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285274⟩, True.intro⟩, step285275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285276 : Forces 13 101 13 [1,7,0,10,9,0,6,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step285277 : Forces 13 101 13 [1,7,12,10,9,0,6,11,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step285278 : Forces 13 101 13 [1,7,0,10,9,12,6,11,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step285279 : Forces 13 101 13 [1,7,0,10,9,0,6,11,4,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step196136 : Forces 13 101 12 [1,7,0,10,9,0,6,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step285276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285277⟩, True.intro⟩, True.intro⟩, step285278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196137 : Forces 13 101 12 [1,7,0,10,9,0,6,0,4,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122610 : Forces 13 101 11 [1,7,0,10,9,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196134⟩, True.intro⟩, True.intro⟩, step196135⟩, True.intro⟩, step196136⟩, True.intro⟩, step196137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196138 : Forces 13 101 12 [1,7,0,0,9,10,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step196139 : Forces 13 101 12 [1,7,11,0,9,10,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step285280 : Forces 13 101 13 [1,7,0,11,9,10,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285281 : Forces 13 101 13 [1,7,12,11,9,10,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step285282 : Forces 13 101 13 [1,7,0,11,9,10,6,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step285283 : Forces 13 101 13 [1,7,0,11,9,10,6,0,4,12,2,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step196140 : Forces 13 101 12 [1,7,0,11,9,10,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285282⟩, True.intro⟩, step285283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285284 : Forces 13 101 13 [1,7,0,0,9,10,6,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step285285 : Forces 13 101 13 [1,7,12,0,9,10,6,11,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step285286 : Forces 13 101 13 [1,7,0,12,9,10,6,11,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step285287 : Forces 13 101 13 [1,7,0,0,9,10,6,11,4,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step196141 : Forces 13 101 12 [1,7,0,0,9,10,6,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step285284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285285⟩, step285286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196142 : Forces 13 101 12 [1,7,0,0,9,10,6,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step122611 : Forces 13 101 11 [1,7,0,0,9,10,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196139⟩, step196140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196141⟩, True.intro⟩, step196142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196143 : Forces 13 101 12 [1,7,0,0,9,0,6,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step285288 : Forces 13 101 13 [1,7,11,0,9,0,6,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step366543 : Forces 13 101 14 [1,7,11,12,9,0,6,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step366544 : Forces 13 101 14 [1,7,11,12,9,13,6,10,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step366545 : Forces 13 101 14 [1,7,11,12,9,0,6,10,4,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step285289 : Forces 13 101 13 [1,7,11,12,9,0,6,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285290 : Forces 13 101 13 [1,7,11,0,9,12,6,10,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step285291 : Forces 13 101 13 [1,7,11,0,9,0,6,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step196144 : Forces 13 101 12 [1,7,11,0,9,0,6,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step285288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285289⟩, True.intro⟩, step285290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196145 : Forces 13 101 12 [1,7,0,11,9,0,6,10,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step196146 : Forces 13 101 12 [1,7,0,0,9,11,6,10,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step196147 : Forces 13 101 12 [1,7,0,0,9,0,6,10,4,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step122612 : Forces 13 101 11 [1,7,0,0,9,0,6,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step196143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196144⟩, step196145⟩, True.intro⟩, step196146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122613 : Forces 13 101 11 [1,7,0,0,9,0,6,0,4,10,2,3] [] Required := by
  refine priced 10002 [(417,p 0x64c41c890628f2c518828c2),(1250,p 0x4c841c78e628b24318818c2),(416,p 0x4c841c78e628b1c318818c2),(1250,p 0x2108)] ?_
  decide +kernel

theorem step66976 : Forces 13 101 10 [1,7,0,0,9,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122609⟩, step122610⟩, True.intro⟩, step122611⟩, True.intro⟩, step122612⟩, True.intro⟩, step122613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122614 : Forces 13 101 11 [1,7,0,0,0,9,6,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step196148 : Forces 13 101 12 [1,7,10,0,0,9,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step285292 : Forces 13 101 13 [1,7,10,11,0,9,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step285293 : Forces 13 101 13 [1,7,10,11,12,9,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step285294 : Forces 13 101 13 [1,7,10,11,0,9,6,12,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step285295 : Forces 13 101 13 [1,7,10,11,0,9,6,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step196149 : Forces 13 101 12 [1,7,10,11,0,9,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285293⟩, True.intro⟩, True.intro⟩, step285294⟩, True.intro⟩, step285295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285296 : Forces 13 101 13 [1,7,10,0,11,9,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step366546 : Forces 13 101 14 [1,7,10,12,11,9,6,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366547 : Forces 13 101 14 [1,7,10,12,11,9,6,13,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step366548 : Forces 13 101 14 [1,7,10,12,11,9,6,0,4,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step285297 : Forces 13 101 13 [1,7,10,12,11,9,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366547⟩, True.intro⟩, step366548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285298 : Forces 13 101 13 [1,7,10,0,11,9,6,12,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step285299 : Forces 13 101 13 [1,7,10,0,11,9,6,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step196150 : Forces 13 101 12 [1,7,10,0,11,9,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285298⟩, True.intro⟩, step285299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196151 : Forces 13 101 12 [1,7,10,0,0,9,6,11,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step196152 : Forces 13 101 12 [1,7,10,0,0,9,6,0,4,11,2,3] [] Required := by
  refine collision 1 3 8 11 17 ?_
  decide +kernel

theorem step122615 : Forces 13 101 11 [1,7,10,0,0,9,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196149⟩, step196150⟩, True.intro⟩, True.intro⟩, step196151⟩, True.intro⟩, step196152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196153 : Forces 13 101 12 [1,7,0,10,0,9,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step285300 : Forces 13 101 13 [1,7,11,10,0,9,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step285301 : Forces 13 101 13 [1,7,11,10,12,9,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step285302 : Forces 13 101 13 [1,7,11,10,0,9,6,12,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step285303 : Forces 13 101 13 [1,7,11,10,0,9,6,0,4,12,2,3] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step196154 : Forces 13 101 12 [1,7,11,10,0,9,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285301⟩, True.intro⟩, True.intro⟩, step285302⟩, True.intro⟩, step285303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285304 : Forces 13 101 13 [1,7,0,10,11,9,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285305 : Forces 13 101 13 [1,7,12,10,11,9,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step366549 : Forces 13 101 14 [1,7,0,10,11,9,6,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366550 : Forces 13 101 14 [1,7,13,10,11,9,6,12,4,0,2,3] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step366551 : Forces 13 101 14 [1,7,0,10,11,9,6,12,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step285306 : Forces 13 101 13 [1,7,0,10,11,9,6,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285307 : Forces 13 101 13 [1,7,0,10,11,9,6,0,4,12,2,3] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step196155 : Forces 13 101 12 [1,7,0,10,11,9,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285306⟩, True.intro⟩, step285307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196156 : Forces 13 101 12 [1,7,0,10,0,9,6,11,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step196157 : Forces 13 101 12 [1,7,0,10,0,9,6,0,4,11,2,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step122616 : Forces 13 101 11 [1,7,0,10,0,9,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196154⟩, True.intro⟩, step196155⟩, True.intro⟩, True.intro⟩, step196156⟩, True.intro⟩, step196157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196158 : Forces 13 101 12 [1,7,0,0,10,9,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step196159 : Forces 13 101 12 [1,7,11,0,10,9,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step285308 : Forces 13 101 13 [1,7,0,11,10,9,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285309 : Forces 13 101 13 [1,7,12,11,10,9,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step366552 : Forces 13 101 14 [1,7,0,11,10,9,6,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366553 : Forces 13 101 14 [1,7,13,11,10,9,6,12,4,0,2,3] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step366554 : Forces 13 101 14 [1,7,0,11,10,9,6,12,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step285310 : Forces 13 101 13 [1,7,0,11,10,9,6,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285311 : Forces 13 101 13 [1,7,0,11,10,9,6,0,4,12,2,3] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step196160 : Forces 13 101 12 [1,7,0,11,10,9,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285310⟩, True.intro⟩, step285311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196161 : Forces 13 101 12 [1,7,0,0,10,9,6,11,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step196162 : Forces 13 101 12 [1,7,0,0,10,9,6,0,4,11,2,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step122617 : Forces 13 101 11 [1,7,0,0,10,9,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196159⟩, step196160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196161⟩, True.intro⟩, step196162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196163 : Forces 13 101 12 [1,7,0,0,0,9,6,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step285312 : Forces 13 101 13 [1,7,11,0,0,9,6,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step366555 : Forces 13 101 14 [1,7,11,12,0,9,6,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step366556 : Forces 13 101 14 [1,7,11,12,13,9,6,10,4,0,2,3] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step366557 : Forces 13 101 14 [1,7,11,12,0,9,6,10,4,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step285313 : Forces 13 101 13 [1,7,11,12,0,9,6,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366558 : Forces 13 101 14 [1,7,11,0,12,9,6,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366559 : Forces 13 101 14 [1,7,11,13,12,9,6,10,4,0,2,3] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step366560 : Forces 13 101 14 [1,7,11,0,12,9,6,10,4,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step285314 : Forces 13 101 13 [1,7,11,0,12,9,6,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285315 : Forces 13 101 13 [1,7,11,0,0,9,6,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step196164 : Forces 13 101 12 [1,7,11,0,0,9,6,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step285312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285313⟩, step285314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285316 : Forces 13 101 13 [1,7,0,11,0,9,6,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285317 : Forces 13 101 13 [1,7,12,11,0,9,6,10,4,0,2,3] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step366561 : Forces 13 101 14 [1,7,0,11,12,9,6,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366562 : Forces 13 101 14 [1,7,13,11,12,9,6,10,4,0,2,3] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step366563 : Forces 13 101 14 [1,7,0,11,12,9,6,10,4,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step285318 : Forces 13 101 13 [1,7,0,11,12,9,6,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285319 : Forces 13 101 13 [1,7,0,11,0,9,6,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step196165 : Forces 13 101 12 [1,7,0,11,0,9,6,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step285316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285317⟩, True.intro⟩, step285318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196166 : Forces 13 101 12 [1,7,0,0,11,9,6,10,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step196167 : Forces 13 101 12 [1,7,0,0,0,9,6,10,4,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step122618 : Forces 13 101 11 [1,7,0,0,0,9,6,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step196163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196164⟩, step196165⟩, step196166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122619 : Forces 13 101 11 [1,7,0,0,0,9,6,0,4,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step66977 : Forces 13 101 10 [1,7,0,0,0,9,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122615⟩, step122616⟩, step122617⟩, True.intro⟩, True.intro⟩, step122618⟩, True.intro⟩, step122619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122620 : Forces 13 101 11 [1,7,0,0,0,0,6,9,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step196168 : Forces 13 101 12 [1,7,10,0,0,0,6,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step285320 : Forces 13 101 13 [1,7,10,11,0,0,6,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step412903 : Forces 13 101 15 [1,7,10,11,12,0,6,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412904 : Forces 13 101 15 [1,7,10,11,12,14,6,9,4,0,2,3] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step412905 : Forces 13 101 15 [1,7,10,11,12,0,6,9,4,14,2,3] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step366564 : Forces 13 101 14 [1,7,10,11,12,0,6,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285321 : Forces 13 101 13 [1,7,10,11,12,0,6,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366564
  decide +kernel

theorem step285322 : Forces 13 101 13 [1,7,10,11,0,12,6,9,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step285323 : Forces 13 101 13 [1,7,10,11,0,0,6,9,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step196169 : Forces 13 101 12 [1,7,10,11,0,0,6,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step285320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285321⟩, step285322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285324 : Forces 13 101 13 [1,7,10,0,11,0,6,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step412906 : Forces 13 101 15 [1,7,10,12,11,0,6,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412907 : Forces 13 101 15 [1,7,10,12,11,14,6,9,4,0,2,3] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step412908 : Forces 13 101 15 [1,7,10,12,11,0,6,9,4,14,2,3] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step366565 : Forces 13 101 14 [1,7,10,12,11,0,6,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285325 : Forces 13 101 13 [1,7,10,12,11,0,6,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366565
  decide +kernel

theorem step285326 : Forces 13 101 13 [1,7,10,0,11,12,6,9,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step285327 : Forces 13 101 13 [1,7,10,0,11,0,6,9,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step196170 : Forces 13 101 12 [1,7,10,0,11,0,6,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step285324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285325⟩, True.intro⟩, step285326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196171 : Forces 13 101 12 [1,7,10,0,0,11,6,9,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step196172 : Forces 13 101 12 [1,7,10,0,0,0,6,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122621 : Forces 13 101 11 [1,7,10,0,0,0,6,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step196168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196169⟩, step196170⟩, step196171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196173 : Forces 13 101 12 [1,7,0,10,0,0,6,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step196174 : Forces 13 101 12 [1,7,11,10,0,0,6,9,4,0,2,3] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step196175 : Forces 13 101 12 [1,7,0,10,11,0,6,9,4,0,2,3] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e4c931439882c518828c2),(1667,p 0x631818c6)] ?_
  decide +kernel

theorem step285328 : Forces 13 101 13 [1,7,0,10,0,11,6,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285329 : Forces 13 101 13 [1,7,12,10,0,11,6,9,4,0,2,3] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step285330 : Forces 13 101 13 [1,7,0,10,12,11,6,9,4,0,2,3] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e34518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step285331 : Forces 13 101 13 [1,7,0,10,0,11,6,9,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step196176 : Forces 13 101 12 [1,7,0,10,0,11,6,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step285328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285329⟩, True.intro⟩, step285330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196177 : Forces 13 101 12 [1,7,0,10,0,0,6,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122622 : Forces 13 101 11 [1,7,0,10,0,0,6,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step196173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196174⟩, True.intro⟩, step196175⟩, step196176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122623 : Forces 13 101 11 [1,7,0,0,10,0,6,9,4,0,2,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f2c518828c2),(1667,p 0x18c61218c6)] ?_
  decide +kernel

theorem step196178 : Forces 13 101 12 [1,7,0,0,0,10,6,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step196179 : Forces 13 101 12 [1,7,11,0,0,10,6,9,4,0,2,3] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step285332 : Forces 13 101 13 [1,7,0,11,0,10,6,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285333 : Forces 13 101 13 [1,7,12,11,0,10,6,9,4,0,2,3] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step285334 : Forces 13 101 13 [1,7,0,11,12,10,6,9,4,0,2,3] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e34518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step285335 : Forces 13 101 13 [1,7,0,11,0,10,6,9,4,12,2,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step196180 : Forces 13 101 12 [1,7,0,11,0,10,6,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step285332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285333⟩, True.intro⟩, step285334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196181 : Forces 13 101 12 [1,7,0,0,11,10,6,9,4,0,2,3] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a38f2c518828c2),(1667,p 0x1218c6)] ?_
  decide +kernel

theorem step196182 : Forces 13 101 12 [1,7,0,0,0,10,6,9,4,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step122624 : Forces 13 101 11 [1,7,0,0,0,10,6,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step196178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196179⟩, step196180⟩, step196181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122625 : Forces 13 101 11 [1,7,0,0,0,0,6,9,4,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step66978 : Forces 13 101 10 [1,7,0,0,0,0,6,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step122620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122621⟩, step122622⟩, step122623⟩, step122624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66979 : Forces 13 101 10 [1,7,0,0,0,0,6,0,4,9,2,3] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step31632 : Forces 13 101 9 [1,7,0,0,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66974⟩, step66975⟩, step66976⟩, step66977⟩, True.intro⟩, step66978⟩, True.intro⟩, step66979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14292 : Forces 13 101 8 [1,7,0,0,0,0,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step31632
  decide +kernel

end Pure13L101
