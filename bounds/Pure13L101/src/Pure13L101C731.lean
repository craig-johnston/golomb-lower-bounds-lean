import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step66264 : Forces 13 101 10 [1,7,0,0,0,0,4,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step121396 : Forces 13 101 11 [1,7,9,0,0,0,4,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step193577 : Forces 13 101 12 [1,7,9,10,0,0,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step282144 : Forces 13 101 13 [1,7,9,10,11,0,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step282145 : Forces 13 101 13 [1,7,9,10,11,12,4,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step282146 : Forces 13 101 13 [1,7,9,10,11,0,4,12,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step282147 : Forces 13 101 13 [1,7,9,10,11,0,4,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193578 : Forces 13 101 12 [1,7,9,10,11,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282145⟩, True.intro⟩, step282146⟩, True.intro⟩, step282147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282148 : Forces 13 101 13 [1,7,9,10,0,11,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step282149 : Forces 13 101 13 [1,7,9,10,12,11,4,0,6,0,2,3] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step282150 : Forces 13 101 13 [1,7,9,10,0,11,4,12,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step282151 : Forces 13 101 13 [1,7,9,10,0,11,4,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193579 : Forces 13 101 12 [1,7,9,10,0,11,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282149⟩, True.intro⟩, True.intro⟩, step282150⟩, True.intro⟩, step282151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193580 : Forces 13 101 12 [1,7,9,10,0,0,4,11,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step193581 : Forces 13 101 12 [1,7,9,10,0,0,4,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121397 : Forces 13 101 11 [1,7,9,10,0,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193578⟩, step193579⟩, True.intro⟩, step193580⟩, True.intro⟩, step193581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193582 : Forces 13 101 12 [1,7,9,0,10,0,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step282152 : Forces 13 101 13 [1,7,9,11,10,0,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step282153 : Forces 13 101 13 [1,7,9,11,10,12,4,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step282154 : Forces 13 101 13 [1,7,9,11,10,0,4,12,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step282155 : Forces 13 101 13 [1,7,9,11,10,0,4,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193583 : Forces 13 101 12 [1,7,9,11,10,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282153⟩, True.intro⟩, step282154⟩, True.intro⟩, step282155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282156 : Forces 13 101 13 [1,7,9,0,10,11,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step282157 : Forces 13 101 13 [1,7,9,12,10,11,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step282158 : Forces 13 101 13 [1,7,9,0,10,11,4,12,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step282159 : Forces 13 101 13 [1,7,9,0,10,11,4,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193584 : Forces 13 101 12 [1,7,9,0,10,11,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282158⟩, True.intro⟩, step282159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193585 : Forces 13 101 12 [1,7,9,0,10,0,4,11,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step193586 : Forces 13 101 12 [1,7,9,0,10,0,4,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121398 : Forces 13 101 11 [1,7,9,0,10,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193583⟩, True.intro⟩, step193584⟩, True.intro⟩, step193585⟩, True.intro⟩, step193586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193587 : Forces 13 101 12 [1,7,9,0,0,10,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step282160 : Forces 13 101 13 [1,7,9,11,0,10,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step365073 : Forces 13 101 14 [1,7,9,11,12,10,4,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step365074 : Forces 13 101 14 [1,7,9,11,12,10,4,13,6,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step365075 : Forces 13 101 14 [1,7,9,11,12,10,4,0,6,13,2,3] [] Required := by
  refine priced 4 [(1,p 0x4c841c420c)] ?_
  decide +kernel

theorem step282161 : Forces 13 101 13 [1,7,9,11,12,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step365073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365074⟩, True.intro⟩, step365075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282162 : Forces 13 101 13 [1,7,9,11,0,10,4,12,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step282163 : Forces 13 101 13 [1,7,9,11,0,10,4,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193588 : Forces 13 101 12 [1,7,9,11,0,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282161⟩, True.intro⟩, True.intro⟩, step282162⟩, True.intro⟩, step282163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282164 : Forces 13 101 13 [1,7,9,0,11,10,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step282165 : Forces 13 101 13 [1,7,9,12,11,10,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step282166 : Forces 13 101 13 [1,7,9,0,11,10,4,12,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step282167 : Forces 13 101 13 [1,7,9,0,11,10,4,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193589 : Forces 13 101 12 [1,7,9,0,11,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282166⟩, True.intro⟩, step282167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193590 : Forces 13 101 12 [1,7,9,0,0,10,4,11,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step193591 : Forces 13 101 12 [1,7,9,0,0,10,4,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121399 : Forces 13 101 11 [1,7,9,0,0,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193588⟩, step193589⟩, True.intro⟩, True.intro⟩, step193590⟩, True.intro⟩, step193591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121400 : Forces 13 101 11 [1,7,9,0,0,0,4,10,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step121401 : Forces 13 101 11 [1,7,9,0,0,0,4,0,6,10,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step66265 : Forces 13 101 10 [1,7,9,0,0,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step121396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121397⟩, step121398⟩, step121399⟩, True.intro⟩, step121400⟩, True.intro⟩, step121401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121402 : Forces 13 101 11 [1,7,0,9,0,0,4,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step193592 : Forces 13 101 12 [1,7,10,9,0,0,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step282168 : Forces 13 101 13 [1,7,10,9,11,0,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step282169 : Forces 13 101 13 [1,7,10,9,11,12,4,0,6,0,2,3] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step282170 : Forces 13 101 13 [1,7,10,9,11,0,4,12,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step282171 : Forces 13 101 13 [1,7,10,9,11,0,4,0,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193593 : Forces 13 101 12 [1,7,10,9,11,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282169⟩, True.intro⟩, step282170⟩, True.intro⟩, step282171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282172 : Forces 13 101 13 [1,7,10,9,0,11,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step282173 : Forces 13 101 13 [1,7,10,9,12,11,4,0,6,0,2,3] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step282174 : Forces 13 101 13 [1,7,10,9,0,11,4,12,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step282175 : Forces 13 101 13 [1,7,10,9,0,11,4,0,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193594 : Forces 13 101 12 [1,7,10,9,0,11,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282173⟩, True.intro⟩, True.intro⟩, step282174⟩, True.intro⟩, step282175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193595 : Forces 13 101 12 [1,7,10,9,0,0,4,11,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step193596 : Forces 13 101 12 [1,7,10,9,0,0,4,0,6,11,2,3] [] Required := by
  refine collision 2 4 8 11 19 ?_
  decide +kernel

theorem step121403 : Forces 13 101 11 [1,7,10,9,0,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193593⟩, step193594⟩, True.intro⟩, step193595⟩, True.intro⟩, step193596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193597 : Forces 13 101 12 [1,7,0,9,10,0,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step193598 : Forces 13 101 12 [1,7,11,9,10,0,4,0,6,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step282176 : Forces 13 101 13 [1,7,0,9,10,11,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step282177 : Forces 13 101 13 [1,7,12,9,10,11,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step365076 : Forces 13 101 14 [1,7,0,9,10,11,4,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365077 : Forces 13 101 14 [1,7,13,9,10,11,4,12,6,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step365078 : Forces 13 101 14 [1,7,0,9,10,11,4,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step282178 : Forces 13 101 13 [1,7,0,9,10,11,4,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step365076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282179 : Forces 13 101 13 [1,7,0,9,10,11,4,0,6,12,2,3] [] Required := by
  refine priced 4 [(1,p 0x264a0e24318818c2)] ?_
  decide +kernel

theorem step193599 : Forces 13 101 12 [1,7,0,9,10,11,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282178⟩, True.intro⟩, step282179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282180 : Forces 13 101 13 [1,7,0,9,10,0,4,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step282181 : Forces 13 101 13 [1,7,12,9,10,0,4,11,6,0,2,3] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step365079 : Forces 13 101 14 [1,7,0,9,10,12,4,11,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365080 : Forces 13 101 14 [1,7,13,9,10,12,4,11,6,0,2,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step365081 : Forces 13 101 14 [1,7,0,9,10,12,4,11,6,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step282182 : Forces 13 101 13 [1,7,0,9,10,12,4,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step365079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282183 : Forces 13 101 13 [1,7,0,9,10,0,4,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step193600 : Forces 13 101 12 [1,7,0,9,10,0,4,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step282180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282181⟩, True.intro⟩, True.intro⟩, step282182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193601 : Forces 13 101 12 [1,7,0,9,10,0,4,0,6,11,2,3] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step121404 : Forces 13 101 11 [1,7,0,9,10,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193598⟩, True.intro⟩, True.intro⟩, step193599⟩, True.intro⟩, step193600⟩, True.intro⟩, step193601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193602 : Forces 13 101 12 [1,7,0,9,0,10,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step282184 : Forces 13 101 13 [1,7,11,9,0,10,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step365082 : Forces 13 101 14 [1,7,11,9,12,10,4,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step365083 : Forces 13 101 14 [1,7,11,9,12,10,4,13,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step365084 : Forces 13 101 14 [1,7,11,9,12,10,4,0,6,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step282185 : Forces 13 101 13 [1,7,11,9,12,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step365082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365083⟩, True.intro⟩, step365084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282186 : Forces 13 101 13 [1,7,11,9,0,10,4,12,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step282187 : Forces 13 101 13 [1,7,11,9,0,10,4,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step193603 : Forces 13 101 12 [1,7,11,9,0,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282185⟩, True.intro⟩, True.intro⟩, step282186⟩, True.intro⟩, step282187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282188 : Forces 13 101 13 [1,7,0,9,11,10,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step282189 : Forces 13 101 13 [1,7,12,9,11,10,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step365085 : Forces 13 101 14 [1,7,0,9,11,10,4,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365086 : Forces 13 101 14 [1,7,13,9,11,10,4,12,6,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step365087 : Forces 13 101 14 [1,7,0,9,11,10,4,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step282190 : Forces 13 101 13 [1,7,0,9,11,10,4,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step365085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282191 : Forces 13 101 13 [1,7,0,9,11,10,4,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step193604 : Forces 13 101 12 [1,7,0,9,11,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282190⟩, True.intro⟩, step282191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282192 : Forces 13 101 13 [1,7,0,9,0,10,4,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step282193 : Forces 13 101 13 [1,7,12,9,0,10,4,11,6,0,2,3] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step282194 : Forces 13 101 13 [1,7,0,9,12,10,4,11,6,0,2,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step282195 : Forces 13 101 13 [1,7,0,9,0,10,4,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step193605 : Forces 13 101 12 [1,7,0,9,0,10,4,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step282192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282193⟩, True.intro⟩, step282194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193606 : Forces 13 101 12 [1,7,0,9,0,10,4,0,6,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e294824318818c2)] ?_
  decide +kernel

theorem step121405 : Forces 13 101 11 [1,7,0,9,0,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193603⟩, True.intro⟩, step193604⟩, True.intro⟩, True.intro⟩, step193605⟩, True.intro⟩, step193606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193607 : Forces 13 101 12 [1,7,0,9,0,0,4,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step193608 : Forces 13 101 12 [1,7,11,9,0,0,4,10,6,0,2,3] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step193609 : Forces 13 101 12 [1,7,0,9,11,0,4,10,6,0,2,3] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step282196 : Forces 13 101 13 [1,7,0,9,0,11,4,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step282197 : Forces 13 101 13 [1,7,12,9,0,11,4,10,6,0,2,3] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step365088 : Forces 13 101 14 [1,7,0,9,12,11,4,10,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365089 : Forces 13 101 14 [1,7,13,9,12,11,4,10,6,0,2,3] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step365090 : Forces 13 101 14 [1,7,0,9,12,11,4,10,6,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step282198 : Forces 13 101 13 [1,7,0,9,12,11,4,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step365088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282199 : Forces 13 101 13 [1,7,0,9,0,11,4,10,6,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193610 : Forces 13 101 12 [1,7,0,9,0,11,4,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step282196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282197⟩, True.intro⟩, step282198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193611 : Forces 13 101 12 [1,7,0,9,0,0,4,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step121406 : Forces 13 101 11 [1,7,0,9,0,0,4,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step193607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193608⟩, True.intro⟩, step193609⟩, step193610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121407 : Forces 13 101 11 [1,7,0,9,0,0,4,0,6,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step66266 : Forces 13 101 10 [1,7,0,9,0,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step121402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121403⟩, True.intro⟩, step121404⟩, step121405⟩, True.intro⟩, step121406⟩, True.intro⟩, step121407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121408 : Forces 13 101 11 [1,7,0,0,9,0,4,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step193612 : Forces 13 101 12 [1,7,10,0,9,0,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step282200 : Forces 13 101 13 [1,7,10,11,9,0,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step282201 : Forces 13 101 13 [1,7,10,11,9,12,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step282202 : Forces 13 101 13 [1,7,10,11,9,0,4,12,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step282203 : Forces 13 101 13 [1,7,10,11,9,0,4,0,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193613 : Forces 13 101 12 [1,7,10,11,9,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282201⟩, True.intro⟩, step282202⟩, True.intro⟩, step282203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282204 : Forces 13 101 13 [1,7,10,0,9,11,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step365091 : Forces 13 101 14 [1,7,10,12,9,11,4,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step365092 : Forces 13 101 14 [1,7,10,12,9,11,4,13,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step365093 : Forces 13 101 14 [1,7,10,12,9,11,4,0,6,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step282205 : Forces 13 101 13 [1,7,10,12,9,11,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step365091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365092⟩, True.intro⟩, step365093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282206 : Forces 13 101 13 [1,7,10,0,9,11,4,12,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step282207 : Forces 13 101 13 [1,7,10,0,9,11,4,0,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193614 : Forces 13 101 12 [1,7,10,0,9,11,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282206⟩, True.intro⟩, step282207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193615 : Forces 13 101 12 [1,7,10,0,9,0,4,11,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step193616 : Forces 13 101 12 [1,7,10,0,9,0,4,0,6,11,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step121409 : Forces 13 101 11 [1,7,10,0,9,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193613⟩, True.intro⟩, step193614⟩, True.intro⟩, step193615⟩, True.intro⟩, step193616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193617 : Forces 13 101 12 [1,7,0,10,9,0,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step193618 : Forces 13 101 12 [1,7,11,10,9,0,4,0,6,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step282208 : Forces 13 101 13 [1,7,0,10,9,11,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step282209 : Forces 13 101 13 [1,7,12,10,9,11,4,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step365094 : Forces 13 101 14 [1,7,0,10,9,11,4,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365095 : Forces 13 101 14 [1,7,13,10,9,11,4,12,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step365096 : Forces 13 101 14 [1,7,0,10,9,11,4,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step282210 : Forces 13 101 13 [1,7,0,10,9,11,4,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step365094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282211 : Forces 13 101 13 [1,7,0,10,9,11,4,0,6,12,2,3] [] Required := by
  refine collision 4 6 8 11 20 ?_
  decide +kernel

theorem step193619 : Forces 13 101 12 [1,7,0,10,9,11,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282210⟩, True.intro⟩, step282211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282212 : Forces 13 101 13 [1,7,0,10,9,0,4,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step282213 : Forces 13 101 13 [1,7,12,10,9,0,4,11,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step282214 : Forces 13 101 13 [1,7,0,10,9,12,4,11,6,0,2,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step282215 : Forces 13 101 13 [1,7,0,10,9,0,4,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step193620 : Forces 13 101 12 [1,7,0,10,9,0,4,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step282212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282213⟩, True.intro⟩, True.intro⟩, step282214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193621 : Forces 13 101 12 [1,7,0,10,9,0,4,0,6,11,2,3] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step121410 : Forces 13 101 11 [1,7,0,10,9,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193618⟩, True.intro⟩, True.intro⟩, step193619⟩, True.intro⟩, step193620⟩, True.intro⟩, step193621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193622 : Forces 13 101 12 [1,7,0,0,9,10,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step193623 : Forces 13 101 12 [1,7,11,0,9,10,4,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step282216 : Forces 13 101 13 [1,7,0,11,9,10,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step282217 : Forces 13 101 13 [1,7,12,11,9,10,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step365097 : Forces 13 101 14 [1,7,0,11,9,10,4,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365098 : Forces 13 101 14 [1,7,13,11,9,10,4,12,6,0,2,3] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step365099 : Forces 13 101 14 [1,7,0,11,9,10,4,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step282218 : Forces 13 101 13 [1,7,0,11,9,10,4,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step365097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282219 : Forces 13 101 13 [1,7,0,11,9,10,4,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step193624 : Forces 13 101 12 [1,7,0,11,9,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282218⟩, True.intro⟩, step282219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282220 : Forces 13 101 13 [1,7,0,0,9,10,4,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step282221 : Forces 13 101 13 [1,7,12,0,9,10,4,11,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step282222 : Forces 13 101 13 [1,7,0,12,9,10,4,11,6,0,2,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step282223 : Forces 13 101 13 [1,7,0,0,9,10,4,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step193625 : Forces 13 101 12 [1,7,0,0,9,10,4,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step282220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282221⟩, step282222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193626 : Forces 13 101 12 [1,7,0,0,9,10,4,0,6,11,2,3] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step121411 : Forces 13 101 11 [1,7,0,0,9,10,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193623⟩, step193624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193625⟩, True.intro⟩, step193626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193627 : Forces 13 101 12 [1,7,0,0,9,0,4,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step282224 : Forces 13 101 13 [1,7,11,0,9,0,4,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step365100 : Forces 13 101 14 [1,7,11,12,9,0,4,10,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step435810 : Forces 13 101 16 [1,7,11,12,9,13,4,10,6,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step435811 : Forces 13 101 16 [1,7,11,12,9,13,4,10,6,15,2,3] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step412157 : Forces 13 101 15 [1,7,11,12,9,13,4,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step435810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365101 : Forces 13 101 14 [1,7,11,12,9,13,4,10,6,0,2,3] [] Required := by
  refine advance 6 8 ?_ step412157
  decide +kernel

theorem step365102 : Forces 13 101 14 [1,7,11,12,9,0,4,10,6,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step282225 : Forces 13 101 13 [1,7,11,12,9,0,4,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step365100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282226 : Forces 13 101 13 [1,7,11,0,9,12,4,10,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step282227 : Forces 13 101 13 [1,7,11,0,9,0,4,10,6,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193628 : Forces 13 101 12 [1,7,11,0,9,0,4,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step282224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282225⟩, True.intro⟩, step282226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193629 : Forces 13 101 12 [1,7,0,11,9,0,4,10,6,0,2,3] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step193630 : Forces 13 101 12 [1,7,0,0,9,11,4,10,6,0,2,3] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step193631 : Forces 13 101 12 [1,7,0,0,9,0,4,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step121412 : Forces 13 101 11 [1,7,0,0,9,0,4,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step193627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193628⟩, step193629⟩, True.intro⟩, step193630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121413 : Forces 13 101 11 [1,7,0,0,9,0,4,0,6,10,2,3] [] Required := by
  refine priced 10002 [(417,p 0x64c41c890628f2c518828c2),(1250,p 0x4c841c78e628b24318818c2),(416,p 0x4c841c78e628b1c318818c2),(1250,p 0x2108)] ?_
  decide +kernel

theorem step66267 : Forces 13 101 10 [1,7,0,0,9,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step121408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121409⟩, step121410⟩, True.intro⟩, step121411⟩, True.intro⟩, step121412⟩, True.intro⟩, step121413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121414 : Forces 13 101 11 [1,7,0,0,0,9,4,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step193632 : Forces 13 101 12 [1,7,10,0,0,9,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step282228 : Forces 13 101 13 [1,7,10,11,0,9,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step282229 : Forces 13 101 13 [1,7,10,11,12,9,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step282230 : Forces 13 101 13 [1,7,10,11,0,9,4,12,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step282231 : Forces 13 101 13 [1,7,10,11,0,9,4,0,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193633 : Forces 13 101 12 [1,7,10,11,0,9,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282229⟩, True.intro⟩, True.intro⟩, step282230⟩, True.intro⟩, step282231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282232 : Forces 13 101 13 [1,7,10,0,11,9,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step412158 : Forces 13 101 15 [1,7,10,12,11,9,4,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step412159 : Forces 13 101 15 [1,7,10,12,11,9,4,14,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step412160 : Forces 13 101 15 [1,7,10,12,11,9,4,0,6,14,2,3] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step365103 : Forces 13 101 14 [1,7,10,12,11,9,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step412158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412159⟩, True.intro⟩, step412160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282233 : Forces 13 101 13 [1,7,10,12,11,9,4,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step365103
  decide +kernel

theorem step282234 : Forces 13 101 13 [1,7,10,0,11,9,4,12,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step282235 : Forces 13 101 13 [1,7,10,0,11,9,4,0,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193634 : Forces 13 101 12 [1,7,10,0,11,9,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282234⟩, True.intro⟩, step282235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193635 : Forces 13 101 12 [1,7,10,0,0,9,4,11,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step193636 : Forces 13 101 12 [1,7,10,0,0,9,4,0,6,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step121415 : Forces 13 101 11 [1,7,10,0,0,9,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193633⟩, step193634⟩, True.intro⟩, True.intro⟩, step193635⟩, True.intro⟩, step193636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193637 : Forces 13 101 12 [1,7,0,10,0,9,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step282236 : Forces 13 101 13 [1,7,11,10,0,9,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step282237 : Forces 13 101 13 [1,7,11,10,12,9,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step282238 : Forces 13 101 13 [1,7,11,10,0,9,4,12,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step282239 : Forces 13 101 13 [1,7,11,10,0,9,4,0,6,12,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step193638 : Forces 13 101 12 [1,7,11,10,0,9,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282237⟩, True.intro⟩, True.intro⟩, step282238⟩, True.intro⟩, step282239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282240 : Forces 13 101 13 [1,7,0,10,11,9,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step282241 : Forces 13 101 13 [1,7,12,10,11,9,4,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step412161 : Forces 13 101 15 [1,7,0,10,11,9,4,12,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412162 : Forces 13 101 15 [1,7,14,10,11,9,4,12,6,0,2,3] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step412163 : Forces 13 101 15 [1,7,0,10,11,9,4,12,6,14,2,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step365104 : Forces 13 101 14 [1,7,0,10,11,9,4,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step412161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282242 : Forces 13 101 13 [1,7,0,10,11,9,4,12,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step365104
  decide +kernel

theorem step282243 : Forces 13 101 13 [1,7,0,10,11,9,4,0,6,12,2,3] [] Required := by
  refine collision 4 6 8 11 20 ?_
  decide +kernel

theorem step193639 : Forces 13 101 12 [1,7,0,10,11,9,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282242⟩, True.intro⟩, step282243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282244 : Forces 13 101 13 [1,7,0,10,0,9,4,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step282245 : Forces 13 101 13 [1,7,12,10,0,9,4,11,6,0,2,3] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step282246 : Forces 13 101 13 [1,7,0,10,12,9,4,11,6,0,2,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step282247 : Forces 13 101 13 [1,7,0,10,0,9,4,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step193640 : Forces 13 101 12 [1,7,0,10,0,9,4,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step282244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282245⟩, True.intro⟩, step282246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193641 : Forces 13 101 12 [1,7,0,10,0,9,4,0,6,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step121416 : Forces 13 101 11 [1,7,0,10,0,9,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193638⟩, True.intro⟩, step193639⟩, True.intro⟩, True.intro⟩, step193640⟩, True.intro⟩, step193641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193642 : Forces 13 101 12 [1,7,0,0,10,9,4,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step193643 : Forces 13 101 12 [1,7,11,0,10,9,4,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step282248 : Forces 13 101 13 [1,7,0,11,10,9,4,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step282249 : Forces 13 101 13 [1,7,12,11,10,9,4,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step412164 : Forces 13 101 15 [1,7,0,11,10,9,4,12,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412165 : Forces 13 101 15 [1,7,14,11,10,9,4,12,6,0,2,3] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step412166 : Forces 13 101 15 [1,7,0,11,10,9,4,12,6,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step365105 : Forces 13 101 14 [1,7,0,11,10,9,4,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step412164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282250 : Forces 13 101 13 [1,7,0,11,10,9,4,12,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step365105
  decide +kernel

theorem step282251 : Forces 13 101 13 [1,7,0,11,10,9,4,0,6,12,2,3] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step193644 : Forces 13 101 12 [1,7,0,11,10,9,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step282248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282250⟩, True.intro⟩, step282251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282252 : Forces 13 101 13 [1,7,0,0,10,9,4,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step282253 : Forces 13 101 13 [1,7,12,0,10,9,4,11,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step412167 : Forces 13 101 15 [1,7,0,12,10,9,4,11,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412168 : Forces 13 101 15 [1,7,14,12,10,9,4,11,6,0,2,3] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step412169 : Forces 13 101 15 [1,7,0,12,10,9,4,11,6,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step365106 : Forces 13 101 14 [1,7,0,12,10,9,4,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step412167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282254 : Forces 13 101 13 [1,7,0,12,10,9,4,11,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step365106
  decide +kernel

theorem step282255 : Forces 13 101 13 [1,7,0,0,10,9,4,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step193645 : Forces 13 101 12 [1,7,0,0,10,9,4,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step282252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282253⟩, step282254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193646 : Forces 13 101 12 [1,7,0,0,10,9,4,0,6,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step121417 : Forces 13 101 11 [1,7,0,0,10,9,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step193642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193643⟩, step193644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193645⟩, True.intro⟩, step193646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193647 : Forces 13 101 12 [1,7,0,0,0,9,4,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step282256 : Forces 13 101 13 [1,7,11,0,0,9,4,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step282257 : Forces 13 101 13 [1,7,11,12,0,9,4,10,6,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step435812 : Forces 13 101 16 [1,7,11,0,12,9,4,10,6,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449568 : Forces 13 101 18 [1,7,11,15,12,9,4,10,6,0,2,3] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449569 : Forces 13 101 18 [1,7,11,15,12,9,4,10,6,17,2,3] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step445756 : Forces 13 101 17 [1,7,11,15,12,9,4,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step449568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435813 : Forces 13 101 16 [1,7,11,15,12,9,4,10,6,0,2,3] [] Required := by
  refine advance 7 9 ?_ step445756
  decide +kernel

theorem step435814 : Forces 13 101 16 [1,7,11,0,12,9,4,10,6,15,2,3] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step412170 : Forces 13 101 15 [1,7,11,0,12,9,4,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step435812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365107 : Forces 13 101 14 [1,7,11,0,12,9,4,10,6,0,2,3] [] Required := by
  refine advance 6 8 ?_ step412170
  decide +kernel

theorem step282258 : Forces 13 101 13 [1,7,11,0,12,9,4,10,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step365107
  decide +kernel

theorem step282259 : Forces 13 101 13 [1,7,11,0,0,9,4,10,6,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193648 : Forces 13 101 12 [1,7,11,0,0,9,4,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step282256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282257⟩, step282258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282260 : Forces 13 101 13 [1,7,0,11,0,9,4,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step282261 : Forces 13 101 13 [1,7,12,11,0,9,4,10,6,0,2,3] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step282262 : Forces 13 101 13 [1,7,0,11,12,9,4,10,6,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step282263 : Forces 13 101 13 [1,7,0,11,0,9,4,10,6,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193649 : Forces 13 101 12 [1,7,0,11,0,9,4,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step282260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282261⟩, True.intro⟩, step282262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193650 : Forces 13 101 12 [1,7,0,0,11,9,4,10,6,0,2,3] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step193651 : Forces 13 101 12 [1,7,0,0,0,9,4,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step121418 : Forces 13 101 11 [1,7,0,0,0,9,4,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step193647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193648⟩, step193649⟩, step193650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121419 : Forces 13 101 11 [1,7,0,0,0,9,4,0,6,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step66268 : Forces 13 101 10 [1,7,0,0,0,9,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step121414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121415⟩, step121416⟩, step121417⟩, True.intro⟩, True.intro⟩, step121418⟩, True.intro⟩, step121419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121420 : Forces 13 101 11 [1,7,0,0,0,0,4,9,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step193652 : Forces 13 101 12 [1,7,10,0,0,0,4,9,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step282264 : Forces 13 101 13 [1,7,10,11,0,0,4,9,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step412171 : Forces 13 101 15 [1,7,10,11,12,0,4,9,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412172 : Forces 13 101 15 [1,7,10,11,12,14,4,9,6,0,2,3] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step412173 : Forces 13 101 15 [1,7,10,11,12,0,4,9,6,14,2,3] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step365108 : Forces 13 101 14 [1,7,10,11,12,0,4,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step412171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282265 : Forces 13 101 13 [1,7,10,11,12,0,4,9,6,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365108
  decide +kernel

theorem step412174 : Forces 13 101 15 [1,7,10,11,0,12,4,9,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step412175 : Forces 13 101 15 [1,7,10,11,14,12,4,9,6,0,2,3] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step412176 : Forces 13 101 15 [1,7,10,11,0,12,4,9,6,14,2,3] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step365109 : Forces 13 101 14 [1,7,10,11,0,12,4,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step412174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282266 : Forces 13 101 13 [1,7,10,11,0,12,4,9,6,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365109
  decide +kernel

theorem step282267 : Forces 13 101 13 [1,7,10,11,0,0,4,9,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193653 : Forces 13 101 12 [1,7,10,11,0,0,4,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step282264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282265⟩, step282266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282268 : Forces 13 101 13 [1,7,10,0,11,0,4,9,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step412177 : Forces 13 101 15 [1,7,10,12,11,0,4,9,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412178 : Forces 13 101 15 [1,7,10,12,11,14,4,9,6,0,2,3] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step412179 : Forces 13 101 15 [1,7,10,12,11,0,4,9,6,14,2,3] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step365110 : Forces 13 101 14 [1,7,10,12,11,0,4,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step412177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282269 : Forces 13 101 13 [1,7,10,12,11,0,4,9,6,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365110
  decide +kernel

theorem step412180 : Forces 13 101 15 [1,7,10,0,11,12,4,9,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412181 : Forces 13 101 15 [1,7,10,14,11,12,4,9,6,0,2,3] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step412182 : Forces 13 101 15 [1,7,10,0,11,12,4,9,6,14,2,3] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step365111 : Forces 13 101 14 [1,7,10,0,11,12,4,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step412180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282270 : Forces 13 101 13 [1,7,10,0,11,12,4,9,6,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365111
  decide +kernel

theorem step282271 : Forces 13 101 13 [1,7,10,0,11,0,4,9,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193654 : Forces 13 101 12 [1,7,10,0,11,0,4,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step282268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282269⟩, True.intro⟩, step282270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193655 : Forces 13 101 12 [1,7,10,0,0,11,4,9,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step193656 : Forces 13 101 12 [1,7,10,0,0,0,4,9,6,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121421 : Forces 13 101 11 [1,7,10,0,0,0,4,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step193652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193653⟩, step193654⟩, step193655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193657 : Forces 13 101 12 [1,7,0,10,0,0,4,9,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step193658 : Forces 13 101 12 [1,7,11,10,0,0,4,9,6,0,2,3] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step282272 : Forces 13 101 13 [1,7,0,10,11,0,4,9,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step282273 : Forces 13 101 13 [1,7,12,10,11,0,4,9,6,0,2,3] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step282274 : Forces 13 101 13 [1,7,0,10,11,12,4,9,6,0,2,3] [] Required := by
  refine priced 9996 [(417,p 0xc98a48c520628e3c518828c2),(416,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step282275 : Forces 13 101 13 [1,7,0,10,11,0,4,9,6,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step193659 : Forces 13 101 12 [1,7,0,10,11,0,4,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step282272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282273⟩, True.intro⟩, True.intro⟩, step282274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193660 : Forces 13 101 12 [1,7,0,10,0,11,4,9,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step193661 : Forces 13 101 12 [1,7,0,10,0,0,4,9,6,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121422 : Forces 13 101 11 [1,7,0,10,0,0,4,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step193657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193658⟩, True.intro⟩, step193659⟩, step193660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193662 : Forces 13 101 12 [1,7,0,0,10,0,4,9,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step193663 : Forces 13 101 12 [1,7,11,0,10,0,4,9,6,0,2,3] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step282276 : Forces 13 101 13 [1,7,0,11,10,0,4,9,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step282277 : Forces 13 101 13 [1,7,12,11,10,0,4,9,6,0,2,3] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step282278 : Forces 13 101 13 [1,7,0,11,10,12,4,9,6,0,2,3] [] Required := by
  refine priced 9996 [(417,p 0xc98a48c520628e3c518828c2),(416,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step282279 : Forces 13 101 13 [1,7,0,11,10,0,4,9,6,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step193664 : Forces 13 101 12 [1,7,0,11,10,0,4,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step282276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282277⟩, True.intro⟩, True.intro⟩, step282278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193665 : Forces 13 101 12 [1,7,0,0,10,11,4,9,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step193666 : Forces 13 101 12 [1,7,0,0,10,0,4,9,6,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121423 : Forces 13 101 11 [1,7,0,0,10,0,4,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step193662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193663⟩, step193664⟩, True.intro⟩, step193665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121424 : Forces 13 101 11 [1,7,0,0,0,10,4,9,6,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0xc98a48c520628e44f2c418820c2),(270,p 0x64c52452903cb24418820c2),(270,p 0x3262923cb24318818c2),(3514,p 0x59218c6)] ?_
  decide +kernel

theorem step121425 : Forces 13 101 11 [1,7,0,0,0,0,4,9,6,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step66269 : Forces 13 101 10 [1,7,0,0,0,0,4,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step121420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121421⟩, step121422⟩, step121423⟩, step121424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66270 : Forces 13 101 10 [1,7,0,0,0,0,4,0,6,9,2,3] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step31289 : Forces 13 101 9 [1,7,0,0,0,0,4,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step66264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66265⟩, step66266⟩, step66267⟩, step66268⟩, True.intro⟩, step66269⟩, True.intro⟩, step66270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14202 : Forces 13 101 8 [1,7,0,0,0,0,4,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step31289
  decide +kernel

end Pure13L101
