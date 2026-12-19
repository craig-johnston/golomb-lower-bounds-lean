import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62761 : Forces 13 101 10 [1,3,0,6,0,0,0,0,8,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step62762 : Forces 13 101 10 [1,3,9,6,0,0,0,0,8,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x3262925d34cf18a40a51852882942),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step115966 : Forces 13 101 11 [1,3,0,6,9,0,0,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step115967 : Forces 13 101 11 [1,3,10,6,9,0,0,0,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step184408 : Forces 13 101 12 [1,3,0,6,9,10,0,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step184409 : Forces 13 101 12 [1,3,11,6,9,10,0,0,8,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step272178 : Forces 13 101 13 [1,3,0,6,9,10,11,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272179 : Forces 13 101 13 [1,3,12,6,9,10,11,0,8,0,2,5] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step359744 : Forces 13 101 14 [1,3,0,6,9,10,11,12,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359745 : Forces 13 101 14 [1,3,13,6,9,10,11,12,8,0,2,5] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step359746 : Forces 13 101 14 [1,3,0,6,9,10,11,12,8,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step272180 : Forces 13 101 13 [1,3,0,6,9,10,11,12,8,0,2,5] [] Required := by
  refine splitGap ?_ step359744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272181 : Forces 13 101 13 [1,3,0,6,9,10,11,0,8,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step184410 : Forces 13 101 12 [1,3,0,6,9,10,11,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step272178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272180⟩, True.intro⟩, step272181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184411 : Forces 13 101 12 [1,3,0,6,9,10,0,11,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step184412 : Forces 13 101 12 [1,3,0,6,9,10,0,0,8,11,2,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step115968 : Forces 13 101 11 [1,3,0,6,9,10,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step184408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184410⟩, step184411⟩, True.intro⟩, step184412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184413 : Forces 13 101 12 [1,3,0,6,9,0,10,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step184414 : Forces 13 101 12 [1,3,11,6,9,0,10,0,8,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step272182 : Forces 13 101 13 [1,3,0,6,9,11,10,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272183 : Forces 13 101 13 [1,3,12,6,9,11,10,0,8,0,2,5] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step272184 : Forces 13 101 13 [1,3,0,6,9,11,10,12,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step272185 : Forces 13 101 13 [1,3,0,6,9,11,10,0,8,12,2,5] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step184415 : Forces 13 101 12 [1,3,0,6,9,11,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step272182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272184⟩, True.intro⟩, step272185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272186 : Forces 13 101 13 [1,3,0,6,9,0,10,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272187 : Forces 13 101 13 [1,3,12,6,9,0,10,11,8,0,2,5] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step272188 : Forces 13 101 13 [1,3,0,6,9,12,10,11,8,0,2,5] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step272189 : Forces 13 101 13 [1,3,0,6,9,0,10,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184416 : Forces 13 101 12 [1,3,0,6,9,0,10,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step272186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272187⟩, True.intro⟩, True.intro⟩, step272188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184417 : Forces 13 101 12 [1,3,0,6,9,0,10,0,8,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step115969 : Forces 13 101 11 [1,3,0,6,9,0,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step184413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184414⟩, True.intro⟩, True.intro⟩, step184415⟩, True.intro⟩, step184416⟩, True.intro⟩, step184417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184418 : Forces 13 101 12 [1,3,0,6,9,0,0,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step184419 : Forces 13 101 12 [1,3,11,6,9,0,0,10,8,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step272190 : Forces 13 101 13 [1,3,0,6,9,11,0,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272191 : Forces 13 101 13 [1,3,12,6,9,11,0,10,8,0,2,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step359747 : Forces 13 101 14 [1,3,0,6,9,11,12,10,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359748 : Forces 13 101 14 [1,3,13,6,9,11,12,10,8,0,2,5] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step359749 : Forces 13 101 14 [1,3,0,6,9,11,12,10,8,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step272192 : Forces 13 101 13 [1,3,0,6,9,11,12,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step359747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272193 : Forces 13 101 13 [1,3,0,6,9,11,0,10,8,12,2,5] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step184420 : Forces 13 101 12 [1,3,0,6,9,11,0,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step272190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272192⟩, True.intro⟩, True.intro⟩, step272193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272194 : Forces 13 101 13 [1,3,0,6,9,0,11,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272195 : Forces 13 101 13 [1,3,12,6,9,0,11,10,8,0,2,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step272196 : Forces 13 101 13 [1,3,0,6,9,12,11,10,8,0,2,5] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step272197 : Forces 13 101 13 [1,3,0,6,9,0,11,10,8,12,2,5] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step184421 : Forces 13 101 12 [1,3,0,6,9,0,11,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step272194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272195⟩, True.intro⟩, True.intro⟩, step272196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184422 : Forces 13 101 12 [1,3,0,6,9,0,0,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step115970 : Forces 13 101 11 [1,3,0,6,9,0,0,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step184418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184419⟩, True.intro⟩, True.intro⟩, step184420⟩, step184421⟩, True.intro⟩, True.intro⟩, step184422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115971 : Forces 13 101 11 [1,3,0,6,9,0,0,0,8,10,2,5] [] Required := by
  refine priced 9 [(1,p 0x65344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step62763 : Forces 13 101 10 [1,3,0,6,9,0,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step115966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115967⟩, True.intro⟩, True.intro⟩, step115968⟩, step115969⟩, step115970⟩, True.intro⟩, step115971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115972 : Forces 13 101 11 [1,3,0,6,0,9,0,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115973 : Forces 13 101 11 [1,3,10,6,0,9,0,0,8,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step184423 : Forces 13 101 12 [1,3,0,6,10,9,0,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step184424 : Forces 13 101 12 [1,3,11,6,10,9,0,0,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step272198 : Forces 13 101 13 [1,3,0,6,10,9,11,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272199 : Forces 13 101 13 [1,3,12,6,10,9,11,0,8,0,2,5] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step272200 : Forces 13 101 13 [1,3,0,6,10,9,11,12,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step272201 : Forces 13 101 13 [1,3,0,6,10,9,11,0,8,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step184425 : Forces 13 101 12 [1,3,0,6,10,9,11,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step272198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272200⟩, True.intro⟩, step272201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184426 : Forces 13 101 12 [1,3,0,6,10,9,0,11,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step184427 : Forces 13 101 12 [1,3,0,6,10,9,0,0,8,11,2,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step115974 : Forces 13 101 11 [1,3,0,6,10,9,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step184423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184425⟩, step184426⟩, True.intro⟩, step184427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184428 : Forces 13 101 12 [1,3,0,6,0,9,10,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step184429 : Forces 13 101 12 [1,3,11,6,0,9,10,0,8,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step272202 : Forces 13 101 13 [1,3,0,6,11,9,10,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272203 : Forces 13 101 13 [1,3,12,6,11,9,10,0,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step272204 : Forces 13 101 13 [1,3,0,6,11,9,10,12,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step272205 : Forces 13 101 13 [1,3,0,6,11,9,10,0,8,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184430 : Forces 13 101 12 [1,3,0,6,11,9,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step272202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272204⟩, True.intro⟩, step272205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184431 : Forces 13 101 12 [1,3,0,6,0,9,10,11,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step184432 : Forces 13 101 12 [1,3,0,6,0,9,10,0,8,11,2,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step115975 : Forces 13 101 11 [1,3,0,6,0,9,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step184428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184429⟩, True.intro⟩, step184430⟩, True.intro⟩, True.intro⟩, step184431⟩, True.intro⟩, step184432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184433 : Forces 13 101 12 [1,3,0,6,0,9,0,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step184434 : Forces 13 101 12 [1,3,11,6,0,9,0,10,8,0,2,5] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(1379,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step272206 : Forces 13 101 13 [1,3,0,6,11,9,0,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272207 : Forces 13 101 13 [1,3,12,6,11,9,0,10,8,0,2,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step359750 : Forces 13 101 14 [1,3,0,6,11,9,12,10,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359751 : Forces 13 101 14 [1,3,13,6,11,9,12,10,8,0,2,5] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step359752 : Forces 13 101 14 [1,3,0,6,11,9,12,10,8,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step272208 : Forces 13 101 13 [1,3,0,6,11,9,12,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step359750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272209 : Forces 13 101 13 [1,3,0,6,11,9,0,10,8,12,2,5] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step184435 : Forces 13 101 12 [1,3,0,6,11,9,0,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step272206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272208⟩, True.intro⟩, True.intro⟩, step272209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272210 : Forces 13 101 13 [1,3,0,6,0,9,11,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step272211 : Forces 13 101 13 [1,3,12,6,0,9,11,10,8,0,2,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step272212 : Forces 13 101 13 [1,3,0,6,12,9,11,10,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step272213 : Forces 13 101 13 [1,3,0,6,0,9,11,10,8,12,2,5] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step184436 : Forces 13 101 12 [1,3,0,6,0,9,11,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step272210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272211⟩, True.intro⟩, step272212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184437 : Forces 13 101 12 [1,3,0,6,0,9,0,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step115976 : Forces 13 101 11 [1,3,0,6,0,9,0,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step184433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184434⟩, True.intro⟩, step184435⟩, True.intro⟩, step184436⟩, True.intro⟩, True.intro⟩, step184437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115977 : Forces 13 101 11 [1,3,0,6,0,9,0,0,8,10,2,5] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e394824418820c2),(834,p 0x4d11ce61a314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step62764 : Forces 13 101 10 [1,3,0,6,0,9,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step115972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115973⟩, True.intro⟩, step115974⟩, True.intro⟩, step115975⟩, step115976⟩, True.intro⟩, step115977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115978 : Forces 13 101 11 [1,3,0,6,0,0,9,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step115979 : Forces 13 101 11 [1,3,10,6,0,0,9,0,8,0,2,5] [] Required := by
  refine priced 9998 [(1111,p 0x1931492a4a0e4cf18a40a51852882942),(370,p 0x3262924c941c79a2948),(741,p 0x8420318c)] ?_
  decide +kernel

theorem step184438 : Forces 13 101 12 [1,3,0,6,10,0,9,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step184439 : Forces 13 101 12 [1,3,11,6,10,0,9,0,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step272214 : Forces 13 101 13 [1,3,0,6,10,11,9,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272215 : Forces 13 101 13 [1,3,12,6,10,11,9,0,8,0,2,5] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step272216 : Forces 13 101 13 [1,3,0,6,10,11,9,12,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step272217 : Forces 13 101 13 [1,3,0,6,10,11,9,0,8,12,2,5] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step184440 : Forces 13 101 12 [1,3,0,6,10,11,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step272214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272216⟩, True.intro⟩, step272217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272218 : Forces 13 101 13 [1,3,0,6,10,0,9,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272219 : Forces 13 101 13 [1,3,12,6,10,0,9,11,8,0,2,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step272220 : Forces 13 101 13 [1,3,0,6,10,12,9,11,8,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step272221 : Forces 13 101 13 [1,3,0,6,10,0,9,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184441 : Forces 13 101 12 [1,3,0,6,10,0,9,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step272218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272219⟩, True.intro⟩, True.intro⟩, step272220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272222 : Forces 13 101 13 [1,3,0,6,10,0,9,0,8,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step272223 : Forces 13 101 13 [1,3,12,6,10,0,9,0,8,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step272224 : Forces 13 101 13 [1,3,0,6,10,12,9,0,8,11,2,5] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step272225 : Forces 13 101 13 [1,3,0,6,10,0,9,12,8,11,2,5] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step184442 : Forces 13 101 12 [1,3,0,6,10,0,9,0,8,11,2,5] [] Required := by
  refine splitGap ?_ step272222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272223⟩, True.intro⟩, True.intro⟩, step272224⟩, True.intro⟩, step272225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115980 : Forces 13 101 11 [1,3,0,6,10,0,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step184438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184439⟩, True.intro⟩, True.intro⟩, step184440⟩, True.intro⟩, step184441⟩, True.intro⟩, step184442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184443 : Forces 13 101 12 [1,3,0,6,0,10,9,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step184444 : Forces 13 101 12 [1,3,11,6,0,10,9,0,8,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step272226 : Forces 13 101 13 [1,3,0,6,11,10,9,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step272227 : Forces 13 101 13 [1,3,12,6,11,10,9,0,8,0,2,5] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step272228 : Forces 13 101 13 [1,3,0,6,11,10,9,12,8,0,2,5] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step272229 : Forces 13 101 13 [1,3,0,6,11,10,9,0,8,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184445 : Forces 13 101 12 [1,3,0,6,11,10,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step272226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272228⟩, True.intro⟩, step272229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184446 : Forces 13 101 12 [1,3,0,6,0,10,9,11,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step184447 : Forces 13 101 12 [1,3,0,6,0,10,9,0,8,11,2,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step115981 : Forces 13 101 11 [1,3,0,6,0,10,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step184443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184444⟩, True.intro⟩, step184445⟩, True.intro⟩, True.intro⟩, step184446⟩, True.intro⟩, step184447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184448 : Forces 13 101 12 [1,3,0,6,0,0,9,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step184449 : Forces 13 101 12 [1,3,11,6,0,0,9,10,8,0,2,5] [] Required := by
  refine priced 3 [(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step272230 : Forces 13 101 13 [1,3,0,6,11,0,9,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272231 : Forces 13 101 13 [1,3,12,6,11,0,9,10,8,0,2,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step359753 : Forces 13 101 14 [1,3,0,6,11,12,9,10,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359754 : Forces 13 101 14 [1,3,13,6,11,12,9,10,8,0,2,5] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step359755 : Forces 13 101 14 [1,3,0,6,11,12,9,10,8,13,2,5] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step272232 : Forces 13 101 13 [1,3,0,6,11,12,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step359753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272233 : Forces 13 101 13 [1,3,0,6,11,0,9,10,8,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184450 : Forces 13 101 12 [1,3,0,6,11,0,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step272230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272231⟩, True.intro⟩, True.intro⟩, step272232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272234 : Forces 13 101 13 [1,3,0,6,0,11,9,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step272235 : Forces 13 101 13 [1,3,12,6,0,11,9,10,8,0,2,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step272236 : Forces 13 101 13 [1,3,0,6,12,11,9,10,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step272237 : Forces 13 101 13 [1,3,0,6,0,11,9,10,8,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184451 : Forces 13 101 12 [1,3,0,6,0,11,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step272234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272235⟩, True.intro⟩, step272236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184452 : Forces 13 101 12 [1,3,0,6,0,0,9,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step115982 : Forces 13 101 11 [1,3,0,6,0,0,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step184448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184449⟩, True.intro⟩, step184450⟩, step184451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115983 : Forces 13 101 11 [1,3,0,6,0,0,9,0,8,10,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x4c841c79a294824418820c2),(5000,p 0x21081a294a)] ?_
  decide +kernel

theorem step62765 : Forces 13 101 10 [1,3,0,6,0,0,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step115978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115979⟩, True.intro⟩, step115980⟩, step115981⟩, True.intro⟩, step115982⟩, True.intro⟩, step115983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115984 : Forces 13 101 11 [1,3,0,6,0,0,0,9,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step115985 : Forces 13 101 11 [1,3,10,6,0,0,0,9,8,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step184453 : Forces 13 101 12 [1,3,0,6,10,0,0,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step184454 : Forces 13 101 12 [1,3,11,6,10,0,0,9,8,0,2,5] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step272238 : Forces 13 101 13 [1,3,0,6,10,11,0,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272239 : Forces 13 101 13 [1,3,12,6,10,11,0,9,8,0,2,5] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step272240 : Forces 13 101 13 [1,3,0,6,10,11,12,9,8,0,2,5] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step272241 : Forces 13 101 13 [1,3,0,6,10,11,0,9,8,12,2,5] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step184455 : Forces 13 101 12 [1,3,0,6,10,11,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step272238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272240⟩, True.intro⟩, True.intro⟩, step272241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272242 : Forces 13 101 13 [1,3,0,6,10,0,11,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272243 : Forces 13 101 13 [1,3,12,6,10,0,11,9,8,0,2,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step272244 : Forces 13 101 13 [1,3,0,6,10,12,11,9,8,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step272245 : Forces 13 101 13 [1,3,0,6,10,0,11,9,8,12,2,5] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step184456 : Forces 13 101 12 [1,3,0,6,10,0,11,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step272242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272243⟩, True.intro⟩, True.intro⟩, step272244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184457 : Forces 13 101 12 [1,3,0,6,10,0,0,9,8,11,2,5] [] Required := by
  refine priced 9999 [(667,p 0x134c831439882c518828c2),(666,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step115986 : Forces 13 101 11 [1,3,0,6,10,0,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step184453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184454⟩, True.intro⟩, True.intro⟩, step184455⟩, step184456⟩, True.intro⟩, True.intro⟩, step184457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184458 : Forces 13 101 12 [1,3,0,6,0,10,0,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step184459 : Forces 13 101 12 [1,3,11,6,0,10,0,9,8,0,2,5] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step184460 : Forces 13 101 12 [1,3,0,6,11,10,0,9,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step272246 : Forces 13 101 13 [1,3,0,6,0,10,11,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step272247 : Forces 13 101 13 [1,3,12,6,0,10,11,9,8,0,2,5] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step272248 : Forces 13 101 13 [1,3,0,6,12,10,11,9,8,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step272249 : Forces 13 101 13 [1,3,0,6,0,10,11,9,8,12,2,5] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step184461 : Forces 13 101 12 [1,3,0,6,0,10,11,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step272246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272247⟩, True.intro⟩, step272248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184462 : Forces 13 101 12 [1,3,0,6,0,10,0,9,8,11,2,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step115987 : Forces 13 101 11 [1,3,0,6,0,10,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step184458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184459⟩, True.intro⟩, step184460⟩, True.intro⟩, step184461⟩, True.intro⟩, True.intro⟩, step184462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184463 : Forces 13 101 12 [1,3,0,6,0,0,10,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step184464 : Forces 13 101 12 [1,3,11,6,0,0,10,9,8,0,2,5] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step184465 : Forces 13 101 12 [1,3,0,6,11,0,10,9,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step272250 : Forces 13 101 13 [1,3,0,6,0,11,10,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step272251 : Forces 13 101 13 [1,3,12,6,0,11,10,9,8,0,2,5] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step359756 : Forces 13 101 14 [1,3,0,6,12,11,10,9,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359757 : Forces 13 101 14 [1,3,13,6,12,11,10,9,8,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step359758 : Forces 13 101 14 [1,3,0,6,12,11,10,9,8,13,2,5] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step272252 : Forces 13 101 13 [1,3,0,6,12,11,10,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step359756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272253 : Forces 13 101 13 [1,3,0,6,0,11,10,9,8,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184466 : Forces 13 101 12 [1,3,0,6,0,11,10,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step272250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272251⟩, True.intro⟩, step272252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184467 : Forces 13 101 12 [1,3,0,6,0,0,10,9,8,11,2,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step115988 : Forces 13 101 11 [1,3,0,6,0,0,10,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step184463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184464⟩, True.intro⟩, step184465⟩, step184466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115989 : Forces 13 101 11 [1,3,0,6,0,0,0,9,8,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step62766 : Forces 13 101 10 [1,3,0,6,0,0,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step115984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115985⟩, True.intro⟩, step115986⟩, step115987⟩, step115988⟩, True.intro⟩, True.intro⟩, step115989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62767 : Forces 13 101 10 [1,3,0,6,0,0,0,0,8,9,2,5] [] Required := by
  refine priced 10002 [(417,p 0xba679a314824418820c2),(833,p 0x9a279a314824418820c2),(417,p 0x9a279a294824418820c2),(3750,p 0x2279a294a)] ?_
  decide +kernel

theorem step29498 : Forces 13 101 9 [1,3,0,6,0,0,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step62761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62762⟩, True.intro⟩, step62763⟩, step62764⟩, step62765⟩, step62766⟩, True.intro⟩, step62767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29499 : Forces 13 101 9 [1,3,0,6,0,0,0,0,0,8,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x2e9a279a294824418820c2),(3333,p 0x9a279a294a),(1667,p 0x2279a294a)] ?_
  decide +kernel

theorem step29500 : Forces 13 101 9 [1,3,0,0,6,0,0,0,0,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step29501 : Forces 13 101 9 [1,3,8,0,6,0,0,0,0,0,2,5] [] Required := by
  refine priced 9998 [(833,p 0x6594d344731468a41852082902),(2500,p 0x174d13c63182108),(2500,p 0x2689e318c)] ?_
  decide +kernel

end Pure13L101
