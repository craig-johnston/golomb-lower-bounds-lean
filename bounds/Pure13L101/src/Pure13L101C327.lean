import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26610 : Forces 13 101 9 [1,4,0,7,0,2,0,0,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step26611 : Forces 13 101 9 [1,4,8,7,0,2,0,0,0,0,6,3] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step26612 : Forces 13 101 9 [1,4,0,7,8,2,0,0,0,0,6,3] [] Required := by
  refine priced 9999 [(152,p 0x32cb2a94730939441c834618830c2),(681,p 0x32cae992730839441c834618830c2),(606,p 0xcaa89e39cc),(455,p 0xaa64210)] ?_
  decide +kernel

theorem step177177 : Forces 13 101 12 [1,4,0,7,0,2,8,0,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step177178 : Forces 13 101 12 [1,4,11,7,0,2,8,0,0,0,6,3] [] Required := by
  refine priced 5 [(1,p 0x32ba6420e21061e3148),(1,p 0x264210)] ?_
  decide +kernel

theorem step177179 : Forces 13 101 12 [1,4,0,7,11,2,8,0,0,0,6,3] [] Required := by
  refine priced 9998 [(769,p 0xcb29928389418420a2c418820c2),(769,p 0x6574c841c420c24418820c2),(1539,p 0xaa64210)] ?_
  decide +kernel

theorem step265091 : Forces 13 101 13 [1,4,0,7,0,2,8,11,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step265092 : Forces 13 101 13 [1,4,12,7,0,2,8,11,0,0,6,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step265093 : Forces 13 101 13 [1,4,0,7,12,2,8,11,0,0,6,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step355018 : Forces 13 101 14 [1,4,0,7,0,2,8,11,12,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355019 : Forces 13 101 14 [1,4,13,7,0,2,8,11,12,0,6,3] [] Required := by
  refine priced 5 [(1,p 0x1929491e3148)] ?_
  decide +kernel

theorem step355020 : Forces 13 101 14 [1,4,0,7,13,2,8,11,12,0,6,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step355021 : Forces 13 101 14 [1,4,0,7,0,2,8,11,12,13,6,3] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step265094 : Forces 13 101 13 [1,4,0,7,0,2,8,11,12,0,6,3] [] Required := by
  refine splitGap ?_ step355018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355019⟩, True.intro⟩, step355020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265095 : Forces 13 101 13 [1,4,0,7,0,2,8,11,0,12,6,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step177180 : Forces 13 101 12 [1,4,0,7,0,2,8,11,0,0,6,3] [] Required := by
  refine splitGap ?_ step265091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265092⟩, True.intro⟩, step265093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265094⟩, step265095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265096 : Forces 13 101 13 [1,4,0,7,0,2,8,0,11,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step265097 : Forces 13 101 13 [1,4,12,7,0,2,8,0,11,0,6,3] [] Required := by
  refine priced 10 [(1,p 0x193149264a0e21061e3148),(1,p 0x19294926420e21061e3148)] ?_
  decide +kernel

theorem step355022 : Forces 13 101 14 [1,4,0,7,12,2,8,0,11,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step355023 : Forces 13 101 14 [1,4,13,7,12,2,8,0,11,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step355024 : Forces 13 101 14 [1,4,0,7,12,2,8,13,11,0,6,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step355025 : Forces 13 101 14 [1,4,0,7,12,2,8,0,11,13,6,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step265098 : Forces 13 101 13 [1,4,0,7,12,2,8,0,11,0,6,3] [] Required := by
  refine splitGap ?_ step355022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355024⟩, True.intro⟩, step355025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355026 : Forces 13 101 14 [1,4,0,7,0,2,8,12,11,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355027 : Forces 13 101 14 [1,4,13,7,0,2,8,12,11,0,6,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step355028 : Forces 13 101 14 [1,4,0,7,13,2,8,12,11,0,6,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step355029 : Forces 13 101 14 [1,4,0,7,0,2,8,12,11,13,6,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step265099 : Forces 13 101 13 [1,4,0,7,0,2,8,12,11,0,6,3] [] Required := by
  refine splitGap ?_ step355026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355027⟩, True.intro⟩, step355028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355030 : Forces 13 101 14 [1,4,0,7,0,2,8,0,11,12,6,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step355031 : Forces 13 101 14 [1,4,13,7,0,2,8,0,11,12,6,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step355032 : Forces 13 101 14 [1,4,0,7,13,2,8,0,11,12,6,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step355033 : Forces 13 101 14 [1,4,0,7,0,2,8,13,11,12,6,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step265100 : Forces 13 101 13 [1,4,0,7,0,2,8,0,11,12,6,3] [] Required := by
  refine splitGap ?_ step355030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355031⟩, True.intro⟩, step355032⟩, True.intro⟩, True.intro⟩, step355033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177181 : Forces 13 101 12 [1,4,0,7,0,2,8,0,11,0,6,3] [] Required := by
  refine splitGap ?_ step265096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265097⟩, True.intro⟩, step265098⟩, True.intro⟩, True.intro⟩, step265099⟩, True.intro⟩, step265100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265101 : Forces 13 101 13 [1,4,0,7,0,2,8,0,0,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step265102 : Forces 13 101 13 [1,4,12,7,0,2,8,0,0,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step265103 : Forces 13 101 13 [1,4,0,7,12,2,8,0,0,11,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x174c841c420c24418820c2),(3333,p 0x264210)] ?_
  decide +kernel

theorem step265104 : Forces 13 101 13 [1,4,0,7,0,2,8,12,0,11,6,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step355034 : Forces 13 101 14 [1,4,0,7,0,2,8,0,12,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step355035 : Forces 13 101 14 [1,4,13,7,0,2,8,0,12,11,6,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step355036 : Forces 13 101 14 [1,4,0,7,13,2,8,0,12,11,6,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step355037 : Forces 13 101 14 [1,4,0,7,0,2,8,13,12,11,6,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step265105 : Forces 13 101 13 [1,4,0,7,0,2,8,0,12,11,6,3] [] Required := by
  refine splitGap ?_ step355034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355035⟩, True.intro⟩, step355036⟩, True.intro⟩, True.intro⟩, step355037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177182 : Forces 13 101 12 [1,4,0,7,0,2,8,0,0,11,6,3] [] Required := by
  refine splitGap ?_ step265101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265102⟩, True.intro⟩, step265103⟩, True.intro⟩, True.intro⟩, step265104⟩, step265105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110298 : Forces 13 101 11 [1,4,0,7,0,2,8,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step177177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177178⟩, True.intro⟩, step177179⟩, True.intro⟩, True.intro⟩, step177180⟩, step177181⟩, step177182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58051 : Forces 13 101 10 [1,4,0,7,0,2,8,0,0,0,6,3] [] Required := by
  refine advance 5 7 ?_ step110298
  decide +kernel

theorem step26613 : Forces 13 101 9 [1,4,0,7,0,2,8,0,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step58051
  decide +kernel

theorem step110299 : Forces 13 101 11 [1,4,0,7,0,2,0,8,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110300 : Forces 13 101 11 [1,4,10,7,0,2,0,8,0,0,6,3] [] Required := by
  refine priced 8 [(1,p 0x32b92941120e61a3148),(1,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step110301 : Forces 13 101 11 [1,4,0,7,10,2,0,8,0,0,6,3] [] Required := by
  refine priced 9998 [(556,p 0x1964c4a0a94730939441c834618830c2),(277,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step177183 : Forces 13 101 12 [1,4,0,7,0,2,10,8,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step177184 : Forces 13 101 12 [1,4,11,7,0,2,10,8,0,0,6,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step177185 : Forces 13 101 12 [1,4,0,7,11,2,10,8,0,0,6,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step355038 : Forces 13 101 14 [1,4,0,7,0,2,10,8,11,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355039 : Forces 13 101 14 [1,4,13,7,0,2,10,8,11,0,6,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step355040 : Forces 13 101 14 [1,4,0,7,13,2,10,8,11,0,6,3] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step355041 : Forces 13 101 14 [1,4,0,7,0,2,10,8,11,13,6,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step265106 : Forces 13 101 13 [1,4,0,7,0,2,10,8,11,0,6,3] [] Required := by
  refine splitGap ?_ step355038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355039⟩, True.intro⟩, step355040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177186 : Forces 13 101 12 [1,4,0,7,0,2,10,8,11,0,6,3] [] Required := by
  refine advance 5 7 ?_ step265106
  decide +kernel

theorem step177187 : Forces 13 101 12 [1,4,0,7,0,2,10,8,0,11,6,3] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step110302 : Forces 13 101 11 [1,4,0,7,0,2,10,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step177183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177184⟩, True.intro⟩, step177185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177186⟩, step177187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177188 : Forces 13 101 12 [1,4,0,7,0,2,0,8,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177189 : Forces 13 101 12 [1,4,11,7,0,2,0,8,10,0,6,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step177190 : Forces 13 101 12 [1,4,0,7,11,2,0,8,10,0,6,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step265107 : Forces 13 101 13 [1,4,0,7,0,2,11,8,10,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step265108 : Forces 13 101 13 [1,4,12,7,0,2,11,8,10,0,6,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step265109 : Forces 13 101 13 [1,4,0,7,12,2,11,8,10,0,6,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step265110 : Forces 13 101 13 [1,4,0,7,0,2,11,8,10,12,6,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step177191 : Forces 13 101 12 [1,4,0,7,0,2,11,8,10,0,6,3] [] Required := by
  refine splitGap ?_ step265107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265108⟩, True.intro⟩, step265109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265111 : Forces 13 101 13 [1,4,0,7,0,2,0,8,10,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265112 : Forces 13 101 13 [1,4,12,7,0,2,0,8,10,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step265113 : Forces 13 101 13 [1,4,0,7,12,2,0,8,10,11,6,3] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step265114 : Forces 13 101 13 [1,4,0,7,0,2,12,8,10,11,6,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step177192 : Forces 13 101 12 [1,4,0,7,0,2,0,8,10,11,6,3] [] Required := by
  refine splitGap ?_ step265111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265112⟩, True.intro⟩, step265113⟩, True.intro⟩, step265114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110303 : Forces 13 101 11 [1,4,0,7,0,2,0,8,10,0,6,3] [] Required := by
  refine splitGap ?_ step177188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177189⟩, True.intro⟩, step177190⟩, True.intro⟩, step177191⟩, True.intro⟩, True.intro⟩, step177192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177193 : Forces 13 101 12 [1,4,0,7,0,2,0,8,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177194 : Forces 13 101 12 [1,4,11,7,0,2,0,8,0,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step265115 : Forces 13 101 13 [1,4,0,7,11,2,0,8,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step265116 : Forces 13 101 13 [1,4,12,7,11,2,0,8,0,10,6,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step265117 : Forces 13 101 13 [1,4,0,7,11,2,12,8,0,10,6,3] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step265118 : Forces 13 101 13 [1,4,0,7,11,2,0,8,12,10,6,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step177195 : Forces 13 101 12 [1,4,0,7,11,2,0,8,0,10,6,3] [] Required := by
  refine splitGap ?_ step265115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265117⟩, True.intro⟩, step265118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177196 : Forces 13 101 12 [1,4,0,7,0,2,11,8,0,10,6,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step177197 : Forces 13 101 12 [1,4,0,7,0,2,0,8,11,10,6,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step110304 : Forces 13 101 11 [1,4,0,7,0,2,0,8,0,10,6,3] [] Required := by
  refine splitGap ?_ step177193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177194⟩, True.intro⟩, step177195⟩, True.intro⟩, step177196⟩, True.intro⟩, step177197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58052 : Forces 13 101 10 [1,4,0,7,0,2,0,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step110299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110300⟩, True.intro⟩, step110301⟩, True.intro⟩, step110302⟩, True.intro⟩, step110303⟩, step110304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26614 : Forces 13 101 9 [1,4,0,7,0,2,0,8,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step58052
  decide +kernel

theorem step110305 : Forces 13 101 11 [1,4,0,7,0,2,0,0,8,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110306 : Forces 13 101 11 [1,4,10,7,0,2,0,0,8,0,6,3] [] Required := by
  refine priced 4 [(1,p 0x3252924d120e61a3148)] ?_
  decide +kernel

theorem step177198 : Forces 13 101 12 [1,4,0,7,10,2,0,0,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step177199 : Forces 13 101 12 [1,4,11,7,10,2,0,0,8,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step406873 : Forces 13 101 15 [1,4,0,7,10,2,11,0,8,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406874 : Forces 13 101 15 [1,4,14,7,10,2,11,0,8,0,6,3] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step406875 : Forces 13 101 15 [1,4,0,7,10,2,11,14,8,0,6,3] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520528e3c618830c2)] ?_
  decide +kernel

theorem step406876 : Forces 13 101 15 [1,4,0,7,10,2,11,0,8,14,6,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step355042 : Forces 13 101 14 [1,4,0,7,10,2,11,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step406873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406875⟩, True.intro⟩, step406876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265119 : Forces 13 101 13 [1,4,0,7,10,2,11,0,8,0,6,3] [] Required := by
  refine advance 5 7 ?_ step355042
  decide +kernel

theorem step177200 : Forces 13 101 12 [1,4,0,7,10,2,11,0,8,0,6,3] [] Required := by
  refine advance 4 6 ?_ step265119
  decide +kernel

theorem step177201 : Forces 13 101 12 [1,4,0,7,10,2,0,11,8,0,6,3] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step177202 : Forces 13 101 12 [1,4,0,7,10,2,0,0,8,11,6,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step110307 : Forces 13 101 11 [1,4,0,7,10,2,0,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step177198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177200⟩, step177201⟩, True.intro⟩, step177202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177203 : Forces 13 101 12 [1,4,0,7,0,2,10,0,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step177204 : Forces 13 101 12 [1,4,11,7,0,2,10,0,8,0,6,3] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step406877 : Forces 13 101 15 [1,4,0,7,11,2,10,0,8,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406878 : Forces 13 101 15 [1,4,14,7,11,2,10,0,8,0,6,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step406879 : Forces 13 101 15 [1,4,0,7,11,2,10,14,8,0,6,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40a51c528c3c618830c2)] ?_
  decide +kernel

theorem step406880 : Forces 13 101 15 [1,4,0,7,11,2,10,0,8,14,6,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step355043 : Forces 13 101 14 [1,4,0,7,11,2,10,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step406877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406879⟩, True.intro⟩, step406880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265120 : Forces 13 101 13 [1,4,0,7,11,2,10,0,8,0,6,3] [] Required := by
  refine advance 4 6 ?_ step355043
  decide +kernel

theorem step177205 : Forces 13 101 12 [1,4,0,7,11,2,10,0,8,0,6,3] [] Required := by
  refine advance 5 7 ?_ step265120
  decide +kernel

theorem step355044 : Forces 13 101 14 [1,4,0,7,0,2,10,11,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355045 : Forces 13 101 14 [1,4,13,7,0,2,10,11,8,0,6,3] [] Required := by
  refine priced 5 [(1,p 0x192d491e3148)] ?_
  decide +kernel

theorem step355046 : Forces 13 101 14 [1,4,0,7,13,2,10,11,8,0,6,3] [] Required := by
  refine priced 25 [(1,p 0x19314918a40a51c528c3c618830c2),(2,p 0x64c524529024418820c2)] ?_
  decide +kernel

theorem step355047 : Forces 13 101 14 [1,4,0,7,0,2,10,11,8,13,6,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step265121 : Forces 13 101 13 [1,4,0,7,0,2,10,11,8,0,6,3] [] Required := by
  refine splitGap ?_ step355044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355045⟩, True.intro⟩, step355046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177206 : Forces 13 101 12 [1,4,0,7,0,2,10,11,8,0,6,3] [] Required := by
  refine advance 5 7 ?_ step265121
  decide +kernel

theorem step355048 : Forces 13 101 14 [1,4,0,7,0,2,10,0,8,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step355049 : Forces 13 101 14 [1,4,13,7,0,2,10,0,8,11,6,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step355050 : Forces 13 101 14 [1,4,0,7,13,2,10,0,8,11,6,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step355051 : Forces 13 101 14 [1,4,0,7,0,2,10,13,8,11,6,3] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step265122 : Forces 13 101 13 [1,4,0,7,0,2,10,0,8,11,6,3] [] Required := by
  refine splitGap ?_ step355048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355049⟩, True.intro⟩, step355050⟩, True.intro⟩, True.intro⟩, step355051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177207 : Forces 13 101 12 [1,4,0,7,0,2,10,0,8,11,6,3] [] Required := by
  refine advance 5 7 ?_ step265122
  decide +kernel

theorem step110308 : Forces 13 101 11 [1,4,0,7,0,2,10,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step177203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177204⟩, True.intro⟩, step177205⟩, True.intro⟩, True.intro⟩, step177206⟩, True.intro⟩, step177207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177208 : Forces 13 101 12 [1,4,0,7,0,2,0,10,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177209 : Forces 13 101 12 [1,4,11,7,0,2,0,10,8,0,6,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step177210 : Forces 13 101 12 [1,4,0,7,11,2,0,10,8,0,6,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step265123 : Forces 13 101 13 [1,4,0,7,0,2,11,10,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step265124 : Forces 13 101 13 [1,4,12,7,0,2,11,10,8,0,6,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step265125 : Forces 13 101 13 [1,4,0,7,12,2,11,10,8,0,6,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step265126 : Forces 13 101 13 [1,4,0,7,0,2,11,10,8,12,6,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step177211 : Forces 13 101 12 [1,4,0,7,0,2,11,10,8,0,6,3] [] Required := by
  refine splitGap ?_ step265123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265124⟩, True.intro⟩, step265125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265127 : Forces 13 101 13 [1,4,0,7,0,2,0,10,8,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265128 : Forces 13 101 13 [1,4,12,7,0,2,0,10,8,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step265129 : Forces 13 101 13 [1,4,0,7,12,2,0,10,8,11,6,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step265130 : Forces 13 101 13 [1,4,0,7,0,2,12,10,8,11,6,3] [] Required := by
  refine priced 10 [(1,p 0x1e314824418820c2),(1,p 0x1e314824318818c2)] ?_
  decide +kernel

theorem step177212 : Forces 13 101 12 [1,4,0,7,0,2,0,10,8,11,6,3] [] Required := by
  refine splitGap ?_ step265127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265128⟩, True.intro⟩, step265129⟩, True.intro⟩, step265130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110309 : Forces 13 101 11 [1,4,0,7,0,2,0,10,8,0,6,3] [] Required := by
  refine splitGap ?_ step177208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177209⟩, True.intro⟩, step177210⟩, True.intro⟩, step177211⟩, True.intro⟩, True.intro⟩, step177212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177213 : Forces 13 101 12 [1,4,0,7,0,2,0,0,8,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177214 : Forces 13 101 12 [1,4,11,7,0,2,0,0,8,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step177215 : Forces 13 101 12 [1,4,0,7,11,2,0,0,8,10,6,3] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step265131 : Forces 13 101 13 [1,4,0,7,0,2,11,0,8,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step265132 : Forces 13 101 13 [1,4,12,7,0,2,11,0,8,10,6,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step265133 : Forces 13 101 13 [1,4,0,7,12,2,11,0,8,10,6,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step265134 : Forces 13 101 13 [1,4,0,7,0,2,11,12,8,10,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(833,p 0x314a)] ?_
  decide +kernel

theorem step177216 : Forces 13 101 12 [1,4,0,7,0,2,11,0,8,10,6,3] [] Required := by
  refine splitGap ?_ step265131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265132⟩, True.intro⟩, step265133⟩, True.intro⟩, True.intro⟩, step265134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177217 : Forces 13 101 12 [1,4,0,7,0,2,0,11,8,10,6,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step110310 : Forces 13 101 11 [1,4,0,7,0,2,0,0,8,10,6,3] [] Required := by
  refine splitGap ?_ step177213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177214⟩, True.intro⟩, step177215⟩, True.intro⟩, step177216⟩, step177217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58053 : Forces 13 101 10 [1,4,0,7,0,2,0,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step110305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110306⟩, True.intro⟩, step110307⟩, True.intro⟩, step110308⟩, step110309⟩, True.intro⟩, step110310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26615 : Forces 13 101 9 [1,4,0,7,0,2,0,0,8,0,6,3] [] Required := by
  refine advance 10 12 ?_ step58053
  decide +kernel

theorem step110311 : Forces 13 101 11 [1,4,0,7,0,2,0,0,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110312 : Forces 13 101 11 [1,4,10,7,0,2,0,0,0,8,6,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step110313 : Forces 13 101 11 [1,4,0,7,10,2,0,0,0,8,6,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step177218 : Forces 13 101 12 [1,4,0,7,0,2,10,0,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step177219 : Forces 13 101 12 [1,4,11,7,0,2,10,0,0,8,6,3] [] Required := by
  refine priced 5 [(1,p 0xba6420e21061e3148),(1,p 0x264210)] ?_
  decide +kernel

theorem step177220 : Forces 13 101 12 [1,4,0,7,11,2,10,0,0,8,6,3] [] Required := by
  refine priced 1 [(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step355052 : Forces 13 101 14 [1,4,0,7,0,2,10,11,0,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step355053 : Forces 13 101 14 [1,4,13,7,0,2,10,11,0,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step444943 : Forces 13 101 17 [1,4,0,7,13,2,10,11,0,8,6,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444944 : Forces 13 101 17 [1,4,16,7,13,2,10,11,0,8,6,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step450517 : Forces 13 101 19 [1,4,0,7,13,2,10,11,16,8,6,3] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450518 : Forces 13 101 19 [1,4,18,7,13,2,10,11,16,8,6,3] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step449357 : Forces 13 101 18 [1,4,0,7,13,2,10,11,16,8,6,3] [] Required := by
  refine splitGap ?_ step450517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444945 : Forces 13 101 17 [1,4,0,7,13,2,10,11,16,8,6,3] [] Required := by
  refine advance 9 12 ?_ step449357
  decide +kernel

theorem step433386 : Forces 13 101 16 [1,4,0,7,13,2,10,11,0,8,6,3] [] Required := by
  refine splitGap ?_ step444943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406881 : Forces 13 101 15 [1,4,0,7,13,2,10,11,0,8,6,3] [] Required := by
  refine advance 4 6 ?_ step433386
  decide +kernel

theorem step355054 : Forces 13 101 14 [1,4,0,7,13,2,10,11,0,8,6,3] [] Required := by
  refine advance 9 11 ?_ step406881
  decide +kernel

theorem step355055 : Forces 13 101 14 [1,4,0,7,0,2,10,11,13,8,6,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step265135 : Forces 13 101 13 [1,4,0,7,0,2,10,11,0,8,6,3] [] Required := by
  refine splitGap ?_ step355052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355053⟩, True.intro⟩, step355054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177221 : Forces 13 101 12 [1,4,0,7,0,2,10,11,0,8,6,3] [] Required := by
  refine advance 5 7 ?_ step265135
  decide +kernel

theorem step355056 : Forces 13 101 14 [1,4,0,7,0,2,10,0,11,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step355057 : Forces 13 101 14 [1,4,13,7,0,2,10,0,11,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step355058 : Forces 13 101 14 [1,4,0,7,13,2,10,0,11,8,6,3] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step355059 : Forces 13 101 14 [1,4,0,7,0,2,10,13,11,8,6,3] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step265136 : Forces 13 101 13 [1,4,0,7,0,2,10,0,11,8,6,3] [] Required := by
  refine splitGap ?_ step355056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355057⟩, True.intro⟩, step355058⟩, True.intro⟩, True.intro⟩, step355059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177222 : Forces 13 101 12 [1,4,0,7,0,2,10,0,11,8,6,3] [] Required := by
  refine advance 5 7 ?_ step265136
  decide +kernel

theorem step110314 : Forces 13 101 11 [1,4,0,7,0,2,10,0,0,8,6,3] [] Required := by
  refine splitGap ?_ step177218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177219⟩, True.intro⟩, step177220⟩, True.intro⟩, True.intro⟩, step177221⟩, step177222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177223 : Forces 13 101 12 [1,4,0,7,0,2,0,10,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177224 : Forces 13 101 12 [1,4,11,7,0,2,0,10,0,8,6,3] [] Required := by
  refine priced 16 [(1,p 0xc96941120e61a3148),(3,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step265137 : Forces 13 101 13 [1,4,0,7,11,2,0,10,0,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step265138 : Forces 13 101 13 [1,4,12,7,11,2,0,10,0,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step265139 : Forces 13 101 13 [1,4,0,7,11,2,12,10,0,8,6,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step265140 : Forces 13 101 13 [1,4,0,7,11,2,0,10,12,8,6,3] [] Required := by
  refine collision 3 6 8 10 20 ?_
  decide +kernel

theorem step177225 : Forces 13 101 12 [1,4,0,7,11,2,0,10,0,8,6,3] [] Required := by
  refine splitGap ?_ step265137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265139⟩, True.intro⟩, step265140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265141 : Forces 13 101 13 [1,4,0,7,0,2,11,10,0,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step265142 : Forces 13 101 13 [1,4,12,7,0,2,11,10,0,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step265143 : Forces 13 101 13 [1,4,0,7,12,2,11,10,0,8,6,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step433387 : Forces 13 101 16 [1,4,0,7,0,2,11,10,12,8,6,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step433388 : Forces 13 101 16 [1,4,15,7,0,2,11,10,12,8,6,3] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step433389 : Forces 13 101 16 [1,4,0,7,15,2,11,10,12,8,6,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step406882 : Forces 13 101 15 [1,4,0,7,0,2,11,10,12,8,6,3] [] Required := by
  refine splitGap ?_ step433387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433388⟩, True.intro⟩, step433389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355060 : Forces 13 101 14 [1,4,0,7,0,2,11,10,12,8,6,3] [] Required := by
  refine advance 9 11 ?_ step406882
  decide +kernel

theorem step265144 : Forces 13 101 13 [1,4,0,7,0,2,11,10,12,8,6,3] [] Required := by
  refine advance 5 7 ?_ step355060
  decide +kernel

theorem step177226 : Forces 13 101 12 [1,4,0,7,0,2,11,10,0,8,6,3] [] Required := by
  refine splitGap ?_ step265141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265142⟩, True.intro⟩, step265143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265145 : Forces 13 101 13 [1,4,0,7,0,2,0,10,11,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265146 : Forces 13 101 13 [1,4,12,7,0,2,0,10,11,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step265147 : Forces 13 101 13 [1,4,0,7,12,2,0,10,11,8,6,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step265148 : Forces 13 101 13 [1,4,0,7,0,2,12,10,11,8,6,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step177227 : Forces 13 101 12 [1,4,0,7,0,2,0,10,11,8,6,3] [] Required := by
  refine splitGap ?_ step265145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265146⟩, True.intro⟩, step265147⟩, True.intro⟩, step265148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110315 : Forces 13 101 11 [1,4,0,7,0,2,0,10,0,8,6,3] [] Required := by
  refine splitGap ?_ step177223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177224⟩, True.intro⟩, step177225⟩, True.intro⟩, step177226⟩, True.intro⟩, step177227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177228 : Forces 13 101 12 [1,4,0,7,0,2,0,0,10,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177229 : Forces 13 101 12 [1,4,11,7,0,2,0,0,10,8,6,3] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step177230 : Forces 13 101 12 [1,4,0,7,11,2,0,0,10,8,6,3] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step265149 : Forces 13 101 13 [1,4,0,7,0,2,11,0,10,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step265150 : Forces 13 101 13 [1,4,12,7,0,2,11,0,10,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step265151 : Forces 13 101 13 [1,4,0,7,12,2,11,0,10,8,6,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step265152 : Forces 13 101 13 [1,4,0,7,0,2,11,12,10,8,6,3] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step177231 : Forces 13 101 12 [1,4,0,7,0,2,11,0,10,8,6,3] [] Required := by
  refine splitGap ?_ step265149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265150⟩, True.intro⟩, step265151⟩, True.intro⟩, True.intro⟩, step265152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265153 : Forces 13 101 13 [1,4,0,7,0,2,0,11,10,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265154 : Forces 13 101 13 [1,4,12,7,0,2,0,11,10,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step265155 : Forces 13 101 13 [1,4,0,7,12,2,0,11,10,8,6,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step265156 : Forces 13 101 13 [1,4,0,7,0,2,12,11,10,8,6,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step177232 : Forces 13 101 12 [1,4,0,7,0,2,0,11,10,8,6,3] [] Required := by
  refine splitGap ?_ step265153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265154⟩, True.intro⟩, step265155⟩, True.intro⟩, step265156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110316 : Forces 13 101 11 [1,4,0,7,0,2,0,0,10,8,6,3] [] Required := by
  refine splitGap ?_ step177228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177229⟩, True.intro⟩, step177230⟩, True.intro⟩, step177231⟩, step177232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58054 : Forces 13 101 10 [1,4,0,7,0,2,0,0,0,8,6,3] [] Required := by
  refine splitGap ?_ step110311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110312⟩, True.intro⟩, step110313⟩, True.intro⟩, step110314⟩, step110315⟩, step110316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26616 : Forces 13 101 9 [1,4,0,7,0,2,0,0,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step58054
  decide +kernel

theorem step12060 : Forces 13 101 8 [1,4,0,7,0,2,0,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step26610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26611⟩, True.intro⟩, step26612⟩, True.intro⟩, step26613⟩, step26614⟩, step26615⟩, step26616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12061 : Forces 13 101 8 [1,4,0,0,7,2,0,0,0,0,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step12062 : Forces 13 101 8 [1,4,0,0,0,2,7,0,0,0,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

end Pure13L101
