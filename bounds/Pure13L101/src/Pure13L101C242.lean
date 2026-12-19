import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25333 : Forces 13 101 9 [1,4,0,2,0,0,0,0,7,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step25334 : Forces 13 101 9 [1,4,8,2,0,0,0,0,7,0,6,3] [] Required := by
  refine priced 3 [(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step25335 : Forces 13 101 9 [1,4,0,2,8,0,0,0,7,0,6,3] [] Required := by
  refine priced 10001 [(556,p 0x3262926534c831439882c518828c2),(555,p 0x32629255344731439882c518828c2),(1111,p 0xa52889e318c)] ?_
  decide +kernel

theorem step107979 : Forces 13 101 11 [1,4,0,2,0,8,0,0,7,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107980 : Forces 13 101 11 [1,4,10,2,0,8,0,0,7,0,6,3] [] Required := by
  refine priced 5 [(1,p 0x325a924d11ce61a2948),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step174319 : Forces 13 101 12 [1,4,0,2,10,8,0,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step174320 : Forces 13 101 12 [1,4,11,2,10,8,0,0,7,0,6,3] [] Required := by
  refine collision 0 4 4 6 18 ?_
  decide +kernel

theorem step353179 : Forces 13 101 14 [1,4,0,2,10,8,11,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step353180 : Forces 13 101 14 [1,4,13,2,10,8,11,0,7,0,6,3] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step353181 : Forces 13 101 14 [1,4,0,2,10,8,11,13,7,0,6,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step353182 : Forces 13 101 14 [1,4,0,2,10,8,11,0,7,13,6,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step262531 : Forces 13 101 13 [1,4,0,2,10,8,11,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step353179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353181⟩, True.intro⟩, step353182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174321 : Forces 13 101 12 [1,4,0,2,10,8,11,0,7,0,6,3] [] Required := by
  refine advance 3 5 ?_ step262531
  decide +kernel

theorem step174322 : Forces 13 101 12 [1,4,0,2,10,8,0,11,7,0,6,3] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step174323 : Forces 13 101 12 [1,4,0,2,10,8,0,0,7,11,6,3] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step107981 : Forces 13 101 11 [1,4,0,2,10,8,0,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step174319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174321⟩, step174322⟩, True.intro⟩, step174323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174324 : Forces 13 101 12 [1,4,0,2,0,8,10,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step174325 : Forces 13 101 12 [1,4,11,2,0,8,10,0,7,0,6,3] [] Required := by
  refine collision 0 4 5 7 18 ?_
  decide +kernel

theorem step262532 : Forces 13 101 13 [1,4,0,2,11,8,10,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step262533 : Forces 13 101 13 [1,4,12,2,11,8,10,0,7,0,6,3] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step262534 : Forces 13 101 13 [1,4,0,2,11,8,10,12,7,0,6,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step262535 : Forces 13 101 13 [1,4,0,2,11,8,10,0,7,12,6,3] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step174326 : Forces 13 101 12 [1,4,0,2,11,8,10,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step262532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262534⟩, True.intro⟩, step262535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174327 : Forces 13 101 12 [1,4,0,2,0,8,10,11,7,0,6,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step174328 : Forces 13 101 12 [1,4,0,2,0,8,10,0,7,11,6,3] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step107982 : Forces 13 101 11 [1,4,0,2,0,8,10,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step174324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174325⟩, True.intro⟩, step174326⟩, True.intro⟩, True.intro⟩, step174327⟩, True.intro⟩, step174328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174329 : Forces 13 101 12 [1,4,0,2,0,8,0,10,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174330 : Forces 13 101 12 [1,4,11,2,0,8,0,10,7,0,6,3] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step262536 : Forces 13 101 13 [1,4,0,2,11,8,0,10,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step262537 : Forces 13 101 13 [1,4,12,2,11,8,0,10,7,0,6,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step262538 : Forces 13 101 13 [1,4,0,2,11,8,12,10,7,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step262539 : Forces 13 101 13 [1,4,0,2,11,8,0,10,7,12,6,3] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step174331 : Forces 13 101 12 [1,4,0,2,11,8,0,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step262536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262538⟩, True.intro⟩, True.intro⟩, step262539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262540 : Forces 13 101 13 [1,4,0,2,0,8,11,10,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262541 : Forces 13 101 13 [1,4,12,2,0,8,11,10,7,0,6,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step262542 : Forces 13 101 13 [1,4,0,2,12,8,11,10,7,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step262543 : Forces 13 101 13 [1,4,0,2,0,8,11,10,7,12,6,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step174332 : Forces 13 101 12 [1,4,0,2,0,8,11,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step262540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262541⟩, True.intro⟩, step262542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174333 : Forces 13 101 12 [1,4,0,2,0,8,0,10,7,11,6,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step107983 : Forces 13 101 11 [1,4,0,2,0,8,0,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step174329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174330⟩, True.intro⟩, step174331⟩, True.intro⟩, step174332⟩, True.intro⟩, True.intro⟩, step174333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174334 : Forces 13 101 12 [1,4,0,2,0,8,0,0,7,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174335 : Forces 13 101 12 [1,4,11,2,0,8,0,0,7,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step174336 : Forces 13 101 12 [1,4,0,2,11,8,0,0,7,10,6,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step174337 : Forces 13 101 12 [1,4,0,2,0,8,11,0,7,10,6,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step174338 : Forces 13 101 12 [1,4,0,2,0,8,0,11,7,10,6,3] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step107984 : Forces 13 101 11 [1,4,0,2,0,8,0,0,7,10,6,3] [] Required := by
  refine splitGap ?_ step174334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174335⟩, True.intro⟩, step174336⟩, True.intro⟩, step174337⟩, step174338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56094 : Forces 13 101 10 [1,4,0,2,0,8,0,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step107979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107980⟩, True.intro⟩, step107981⟩, True.intro⟩, step107982⟩, step107983⟩, True.intro⟩, step107984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25336 : Forces 13 101 9 [1,4,0,2,0,8,0,0,7,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56094
  decide +kernel

theorem step107985 : Forces 13 101 11 [1,4,0,2,0,0,8,0,7,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step107986 : Forces 13 101 11 [1,4,10,2,0,0,8,0,7,0,6,3] [] Required := by
  refine priced 5 [(1,p 0x325a924c841c79a2948),(2,p 0x21081a294a)] ?_
  decide +kernel

theorem step174339 : Forces 13 101 12 [1,4,0,2,10,0,8,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step174340 : Forces 13 101 12 [1,4,11,2,10,0,8,0,7,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step353183 : Forces 13 101 14 [1,4,0,2,10,11,8,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step353184 : Forces 13 101 14 [1,4,13,2,10,11,8,0,7,0,6,3] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step353185 : Forces 13 101 14 [1,4,0,2,10,11,8,13,7,0,6,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step353186 : Forces 13 101 14 [1,4,0,2,10,11,8,0,7,13,6,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step262544 : Forces 13 101 13 [1,4,0,2,10,11,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step353183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353185⟩, True.intro⟩, step353186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174341 : Forces 13 101 12 [1,4,0,2,10,11,8,0,7,0,6,3] [] Required := by
  refine advance 3 5 ?_ step262544
  decide +kernel

theorem step174342 : Forces 13 101 12 [1,4,0,2,10,0,8,11,7,0,6,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520528e4c831441882c518828c2),(370,p 0x64c524529044731439882c518828c2)] ?_
  decide +kernel

theorem step174343 : Forces 13 101 12 [1,4,0,2,10,0,8,0,7,11,6,3] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step107987 : Forces 13 101 11 [1,4,0,2,10,0,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step174339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174340⟩, True.intro⟩, True.intro⟩, step174341⟩, True.intro⟩, step174342⟩, True.intro⟩, step174343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174344 : Forces 13 101 12 [1,4,0,2,0,10,8,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step174345 : Forces 13 101 12 [1,4,11,2,0,10,8,0,7,0,6,3] [] Required := by
  refine collision 0 4 5 7 18 ?_
  decide +kernel

theorem step262545 : Forces 13 101 13 [1,4,0,2,11,10,8,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step262546 : Forces 13 101 13 [1,4,12,2,11,10,8,0,7,0,6,3] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step405947 : Forces 13 101 15 [1,4,0,2,11,10,8,12,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405948 : Forces 13 101 15 [1,4,14,2,11,10,8,12,7,0,6,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step405949 : Forces 13 101 15 [1,4,0,2,11,10,8,12,7,14,6,3] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step353187 : Forces 13 101 14 [1,4,0,2,11,10,8,12,7,0,6,3] [] Required := by
  refine splitGap ?_ step405947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262547 : Forces 13 101 13 [1,4,0,2,11,10,8,12,7,0,6,3] [] Required := by
  refine advance 3 5 ?_ step353187
  decide +kernel

theorem step262548 : Forces 13 101 13 [1,4,0,2,11,10,8,0,7,12,6,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step174346 : Forces 13 101 12 [1,4,0,2,11,10,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step262545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262547⟩, True.intro⟩, step262548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174347 : Forces 13 101 12 [1,4,0,2,0,10,8,11,7,0,6,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step174348 : Forces 13 101 12 [1,4,0,2,0,10,8,0,7,11,6,3] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step107988 : Forces 13 101 11 [1,4,0,2,0,10,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step174344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174345⟩, True.intro⟩, step174346⟩, True.intro⟩, True.intro⟩, step174347⟩, True.intro⟩, step174348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174349 : Forces 13 101 12 [1,4,0,2,0,0,8,10,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step174350 : Forces 13 101 12 [1,4,11,2,0,0,8,10,7,0,6,3] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step174351 : Forces 13 101 12 [1,4,0,2,11,0,8,10,7,0,6,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520528e4c8314418834518828c2),(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x64c5245a904c731439882c518828c2)] ?_
  decide +kernel

theorem step262549 : Forces 13 101 13 [1,4,0,2,0,11,8,10,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262550 : Forces 13 101 13 [1,4,12,2,0,11,8,10,7,0,6,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step262551 : Forces 13 101 13 [1,4,0,2,12,11,8,10,7,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step262552 : Forces 13 101 13 [1,4,0,2,0,11,8,10,7,12,6,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step174352 : Forces 13 101 12 [1,4,0,2,0,11,8,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step262549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262550⟩, True.intro⟩, step262551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174353 : Forces 13 101 12 [1,4,0,2,0,0,8,10,7,11,6,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step107989 : Forces 13 101 11 [1,4,0,2,0,0,8,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step174349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174350⟩, True.intro⟩, step174351⟩, step174352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174354 : Forces 13 101 12 [1,4,0,2,0,0,8,0,7,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step174355 : Forces 13 101 12 [1,4,11,2,0,0,8,0,7,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step174356 : Forces 13 101 12 [1,4,0,2,11,0,8,0,7,10,6,3] [] Required := by
  refine priced 16 [(1,p 0x32520e4c731439882c518828c2),(1,p 0x2a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step174357 : Forces 13 101 12 [1,4,0,2,0,11,8,0,7,10,6,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step174358 : Forces 13 101 12 [1,4,0,2,0,0,8,11,7,10,6,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step107990 : Forces 13 101 11 [1,4,0,2,0,0,8,0,7,10,6,3] [] Required := by
  refine splitGap ?_ step174354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174355⟩, True.intro⟩, step174356⟩, step174357⟩, True.intro⟩, step174358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56095 : Forces 13 101 10 [1,4,0,2,0,0,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step107985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107986⟩, True.intro⟩, step107987⟩, step107988⟩, True.intro⟩, step107989⟩, True.intro⟩, step107990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25337 : Forces 13 101 9 [1,4,0,2,0,0,8,0,7,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56095
  decide +kernel

theorem step107991 : Forces 13 101 11 [1,4,0,2,0,0,0,8,7,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step107992 : Forces 13 101 11 [1,4,10,2,0,0,0,8,7,0,6,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step107993 : Forces 13 101 11 [1,4,0,2,10,0,0,8,7,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step174359 : Forces 13 101 12 [1,4,0,2,0,10,0,8,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174360 : Forces 13 101 12 [1,4,11,2,0,10,0,8,7,0,6,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step174361 : Forces 13 101 12 [1,4,0,2,11,10,0,8,7,0,6,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730839441c834518828c2),(527,p 0xc98a48c520992730739439c82c518828c2)] ?_
  decide +kernel

theorem step262553 : Forces 13 101 13 [1,4,0,2,0,10,11,8,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262554 : Forces 13 101 13 [1,4,12,2,0,10,11,8,7,0,6,3] [] Required := by
  refine collision 0 4 6 8 19 ?_
  decide +kernel

theorem step262555 : Forces 13 101 13 [1,4,0,2,12,10,11,8,7,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step262556 : Forces 13 101 13 [1,4,0,2,0,10,11,8,7,12,6,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step174362 : Forces 13 101 12 [1,4,0,2,0,10,11,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step262553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262554⟩, True.intro⟩, step262555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174363 : Forces 13 101 12 [1,4,0,2,0,10,0,8,7,11,6,3] [] Required := by
  refine priced 25 [(1,p 0x1524e622414834518828c2),(1,p 0x1524e61e39482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step107994 : Forces 13 101 11 [1,4,0,2,0,10,0,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step174359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174360⟩, True.intro⟩, step174361⟩, True.intro⟩, step174362⟩, True.intro⟩, True.intro⟩, step174363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174364 : Forces 13 101 12 [1,4,0,2,0,0,10,8,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step174365 : Forces 13 101 12 [1,4,11,2,0,0,10,8,7,0,6,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step174366 : Forces 13 101 12 [1,4,0,2,11,0,10,8,7,0,6,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520528e4c8314418834518828c2),(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x64c5245a904c731439882c518828c2)] ?_
  decide +kernel

theorem step262557 : Forces 13 101 13 [1,4,0,2,0,11,10,8,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262558 : Forces 13 101 13 [1,4,12,2,0,11,10,8,7,0,6,3] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step262559 : Forces 13 101 13 [1,4,0,2,12,11,10,8,7,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step262560 : Forces 13 101 13 [1,4,0,2,0,11,10,8,7,12,6,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step174367 : Forces 13 101 12 [1,4,0,2,0,11,10,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step262557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262558⟩, True.intro⟩, step262559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174368 : Forces 13 101 12 [1,4,0,2,0,0,10,8,7,11,6,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step107995 : Forces 13 101 11 [1,4,0,2,0,0,10,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step174364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174365⟩, True.intro⟩, step174366⟩, step174367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107996 : Forces 13 101 11 [1,4,0,2,0,0,0,8,7,10,6,3] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step56096 : Forces 13 101 10 [1,4,0,2,0,0,0,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step107991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107992⟩, True.intro⟩, step107993⟩, step107994⟩, step107995⟩, True.intro⟩, True.intro⟩, step107996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25338 : Forces 13 101 9 [1,4,0,2,0,0,0,8,7,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56096
  decide +kernel

theorem step25339 : Forces 13 101 9 [1,4,0,2,0,0,0,0,7,8,6,3] [] Required := by
  refine priced 7 [(1,p 0xba689e39482c418820c2)] ?_
  decide +kernel

theorem step11440 : Forces 13 101 8 [1,4,0,2,0,0,0,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step25333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25334⟩, True.intro⟩, step25335⟩, step25336⟩, step25337⟩, step25338⟩, True.intro⟩, step25339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25340 : Forces 13 101 9 [1,4,0,2,0,0,0,0,0,7,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step25341 : Forces 13 101 9 [1,4,8,2,0,0,0,0,0,7,6,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step25342 : Forces 13 101 9 [1,4,0,2,8,0,0,0,0,7,6,3] [] Required := by
  refine priced 9 [(1,p 0x195d344731439882c518828c2),(1,p 0x9a279a318a),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step107997 : Forces 13 101 11 [1,4,0,2,0,8,0,0,0,7,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107998 : Forces 13 101 11 [1,4,10,2,0,8,0,0,0,7,6,3] [] Required := by
  refine collision 1 4 9 12 16 ?_
  decide +kernel

theorem step107999 : Forces 13 101 11 [1,4,0,2,10,8,0,0,0,7,6,3] [] Required := by
  refine priced 9 [(1,p 0xcaa890730739439c82c518828c2),(3,p 0x9a239ce)] ?_
  decide +kernel

theorem step174369 : Forces 13 101 12 [1,4,0,2,0,8,10,0,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step174370 : Forces 13 101 12 [1,4,11,2,0,8,10,0,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step174371 : Forces 13 101 12 [1,4,0,2,11,8,10,0,0,7,6,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262561 : Forces 13 101 13 [1,4,0,2,0,8,10,11,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262562 : Forces 13 101 13 [1,4,12,2,0,8,10,11,0,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step433017 : Forces 13 101 16 [1,4,0,2,12,8,10,11,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433018 : Forces 13 101 16 [1,4,15,2,12,8,10,11,0,7,6,3] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step433019 : Forces 13 101 16 [1,4,0,2,12,8,10,11,15,7,6,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step405950 : Forces 13 101 15 [1,4,0,2,12,8,10,11,0,7,6,3] [] Required := by
  refine splitGap ?_ step433017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353188 : Forces 13 101 14 [1,4,0,2,12,8,10,11,0,7,6,3] [] Required := by
  refine advance 3 5 ?_ step405950
  decide +kernel

theorem step262563 : Forces 13 101 13 [1,4,0,2,12,8,10,11,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step353188
  decide +kernel

theorem step405951 : Forces 13 101 15 [1,4,0,2,0,8,10,11,12,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step405952 : Forces 13 101 15 [1,4,14,2,0,8,10,11,12,7,6,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step405953 : Forces 13 101 15 [1,4,0,2,14,8,10,11,12,7,6,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step353189 : Forces 13 101 14 [1,4,0,2,0,8,10,11,12,7,6,3] [] Required := by
  refine splitGap ?_ step405951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405952⟩, True.intro⟩, step405953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262564 : Forces 13 101 13 [1,4,0,2,0,8,10,11,12,7,6,3] [] Required := by
  refine advance 9 11 ?_ step353189
  decide +kernel

theorem step174372 : Forces 13 101 12 [1,4,0,2,0,8,10,11,0,7,6,3] [] Required := by
  refine splitGap ?_ step262561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262562⟩, True.intro⟩, step262563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174373 : Forces 13 101 12 [1,4,0,2,0,8,10,0,11,7,6,3] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step108000 : Forces 13 101 11 [1,4,0,2,0,8,10,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step174369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174370⟩, True.intro⟩, step174371⟩, True.intro⟩, True.intro⟩, step174372⟩, step174373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174374 : Forces 13 101 12 [1,4,0,2,0,8,0,10,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174375 : Forces 13 101 12 [1,4,11,2,0,8,0,10,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step174376 : Forces 13 101 12 [1,4,0,2,11,8,0,10,0,7,6,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262565 : Forces 13 101 13 [1,4,0,2,0,8,11,10,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262566 : Forces 13 101 13 [1,4,12,2,0,8,11,10,0,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step433020 : Forces 13 101 16 [1,4,0,2,12,8,11,10,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433021 : Forces 13 101 16 [1,4,15,2,12,8,11,10,0,7,6,3] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step433022 : Forces 13 101 16 [1,4,0,2,12,8,11,10,15,7,6,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step405954 : Forces 13 101 15 [1,4,0,2,12,8,11,10,0,7,6,3] [] Required := by
  refine splitGap ?_ step433020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353190 : Forces 13 101 14 [1,4,0,2,12,8,11,10,0,7,6,3] [] Required := by
  refine advance 3 5 ?_ step405954
  decide +kernel

theorem step262567 : Forces 13 101 13 [1,4,0,2,12,8,11,10,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step353190
  decide +kernel

theorem step262568 : Forces 13 101 13 [1,4,0,2,0,8,11,10,12,7,6,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step174377 : Forces 13 101 12 [1,4,0,2,0,8,11,10,0,7,6,3] [] Required := by
  refine splitGap ?_ step262565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262566⟩, True.intro⟩, step262567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262569 : Forces 13 101 13 [1,4,0,2,0,8,0,10,11,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262570 : Forces 13 101 13 [1,4,12,2,0,8,0,10,11,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step262571 : Forces 13 101 13 [1,4,0,2,12,8,0,10,11,7,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] ?_
  decide +kernel

theorem step405955 : Forces 13 101 15 [1,4,0,2,0,8,12,10,11,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step405956 : Forces 13 101 15 [1,4,14,2,0,8,12,10,11,7,6,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step405957 : Forces 13 101 15 [1,4,0,2,14,8,12,10,11,7,6,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step353191 : Forces 13 101 14 [1,4,0,2,0,8,12,10,11,7,6,3] [] Required := by
  refine splitGap ?_ step405955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405956⟩, True.intro⟩, step405957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262572 : Forces 13 101 13 [1,4,0,2,0,8,12,10,11,7,6,3] [] Required := by
  refine advance 9 11 ?_ step353191
  decide +kernel

theorem step174378 : Forces 13 101 12 [1,4,0,2,0,8,0,10,11,7,6,3] [] Required := by
  refine splitGap ?_ step262569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262570⟩, True.intro⟩, step262571⟩, True.intro⟩, step262572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108001 : Forces 13 101 11 [1,4,0,2,0,8,0,10,0,7,6,3] [] Required := by
  refine splitGap ?_ step174374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174375⟩, True.intro⟩, step174376⟩, True.intro⟩, step174377⟩, True.intro⟩, step174378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174379 : Forces 13 101 12 [1,4,0,2,0,8,0,0,10,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174380 : Forces 13 101 12 [1,4,11,2,0,8,0,0,10,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step174381 : Forces 13 101 12 [1,4,0,2,11,8,0,0,10,7,6,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262573 : Forces 13 101 13 [1,4,0,2,0,8,11,0,10,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step262574 : Forces 13 101 13 [1,4,12,2,0,8,11,0,10,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step262575 : Forces 13 101 13 [1,4,0,2,12,8,11,0,10,7,6,3] [] Required := by
  refine priced 10003 [(1429,p 0x54941c420c2c418820c2),(1428,p 0x4210)] ?_
  decide +kernel

theorem step262576 : Forces 13 101 13 [1,4,0,2,0,8,11,12,10,7,6,3] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step174382 : Forces 13 101 12 [1,4,0,2,0,8,11,0,10,7,6,3] [] Required := by
  refine splitGap ?_ step262573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262574⟩, True.intro⟩, step262575⟩, True.intro⟩, True.intro⟩, step262576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174383 : Forces 13 101 12 [1,4,0,2,0,8,0,11,10,7,6,3] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step108002 : Forces 13 101 11 [1,4,0,2,0,8,0,0,10,7,6,3] [] Required := by
  refine splitGap ?_ step174379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174380⟩, True.intro⟩, step174381⟩, True.intro⟩, step174382⟩, step174383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56097 : Forces 13 101 10 [1,4,0,2,0,8,0,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step107997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107998⟩, True.intro⟩, step107999⟩, True.intro⟩, step108000⟩, step108001⟩, step108002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25343 : Forces 13 101 9 [1,4,0,2,0,8,0,0,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step56097
  decide +kernel

theorem step108003 : Forces 13 101 11 [1,4,0,2,0,0,8,0,0,7,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step108004 : Forces 13 101 11 [1,4,10,2,0,0,8,0,0,7,6,3] [] Required := by
  refine collision 1 4 9 12 16 ?_
  decide +kernel

theorem step108005 : Forces 13 101 11 [1,4,0,2,10,0,8,0,0,7,6,3] [] Required := by
  refine priced 9 [(1,p 0xcaa4a0e44731439882c518828c2),(2,p 0x4c8420318c)] ?_
  decide +kernel

theorem step174384 : Forces 13 101 12 [1,4,0,2,0,10,8,0,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step174385 : Forces 13 101 12 [1,4,11,2,0,10,8,0,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step174386 : Forces 13 101 12 [1,4,0,2,11,10,8,0,0,7,6,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262577 : Forces 13 101 13 [1,4,0,2,0,10,8,11,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262578 : Forces 13 101 13 [1,4,12,2,0,10,8,11,0,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step433023 : Forces 13 101 16 [1,4,0,2,12,10,8,11,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433024 : Forces 13 101 16 [1,4,15,2,12,10,8,11,0,7,6,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step433025 : Forces 13 101 16 [1,4,0,2,12,10,8,11,15,7,6,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step405958 : Forces 13 101 15 [1,4,0,2,12,10,8,11,0,7,6,3] [] Required := by
  refine splitGap ?_ step433023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353192 : Forces 13 101 14 [1,4,0,2,12,10,8,11,0,7,6,3] [] Required := by
  refine advance 3 5 ?_ step405958
  decide +kernel

theorem step262579 : Forces 13 101 13 [1,4,0,2,12,10,8,11,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step353192
  decide +kernel

theorem step262580 : Forces 13 101 13 [1,4,0,2,0,10,8,11,12,7,6,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step174387 : Forces 13 101 12 [1,4,0,2,0,10,8,11,0,7,6,3] [] Required := by
  refine splitGap ?_ step262577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262578⟩, True.intro⟩, step262579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174388 : Forces 13 101 12 [1,4,0,2,0,10,8,0,11,7,6,3] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step108006 : Forces 13 101 11 [1,4,0,2,0,10,8,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step174384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174385⟩, True.intro⟩, step174386⟩, True.intro⟩, True.intro⟩, step174387⟩, step174388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174389 : Forces 13 101 12 [1,4,0,2,0,0,8,10,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step174390 : Forces 13 101 12 [1,4,11,2,0,0,8,10,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step174391 : Forces 13 101 12 [1,4,0,2,11,0,8,10,0,7,6,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262581 : Forces 13 101 13 [1,4,0,2,0,11,8,10,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262582 : Forces 13 101 13 [1,4,12,2,0,11,8,10,0,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step433026 : Forces 13 101 16 [1,4,0,2,12,11,8,10,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433027 : Forces 13 101 16 [1,4,15,2,12,11,8,10,0,7,6,3] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step433028 : Forces 13 101 16 [1,4,0,2,12,11,8,10,15,7,6,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step405959 : Forces 13 101 15 [1,4,0,2,12,11,8,10,0,7,6,3] [] Required := by
  refine splitGap ?_ step433026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353193 : Forces 13 101 14 [1,4,0,2,12,11,8,10,0,7,6,3] [] Required := by
  refine advance 3 5 ?_ step405959
  decide +kernel

theorem step262583 : Forces 13 101 13 [1,4,0,2,12,11,8,10,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step353193
  decide +kernel

theorem step262584 : Forces 13 101 13 [1,4,0,2,0,11,8,10,12,7,6,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step174392 : Forces 13 101 12 [1,4,0,2,0,11,8,10,0,7,6,3] [] Required := by
  refine splitGap ?_ step262581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262582⟩, True.intro⟩, step262583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174393 : Forces 13 101 12 [1,4,0,2,0,0,8,10,11,7,6,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step108007 : Forces 13 101 11 [1,4,0,2,0,0,8,10,0,7,6,3] [] Required := by
  refine splitGap ?_ step174389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174390⟩, True.intro⟩, step174391⟩, step174392⟩, True.intro⟩, True.intro⟩, step174393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174394 : Forces 13 101 12 [1,4,0,2,0,0,8,0,10,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step174395 : Forces 13 101 12 [1,4,11,2,0,0,8,0,10,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step174396 : Forces 13 101 12 [1,4,0,2,11,0,8,0,10,7,6,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262585 : Forces 13 101 13 [1,4,0,2,0,11,8,0,10,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step262586 : Forces 13 101 13 [1,4,12,2,0,11,8,0,10,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step262587 : Forces 13 101 13 [1,4,0,2,12,11,8,0,10,7,6,3] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step262588 : Forces 13 101 13 [1,4,0,2,0,11,8,12,10,7,6,3] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step174397 : Forces 13 101 12 [1,4,0,2,0,11,8,0,10,7,6,3] [] Required := by
  refine splitGap ?_ step262585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262586⟩, True.intro⟩, step262587⟩, True.intro⟩, True.intro⟩, step262588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174398 : Forces 13 101 12 [1,4,0,2,0,0,8,11,10,7,6,3] [] Required := by
  refine priced 16 [(1,p 0x99e39482c518828c2),(1,p 0x99e39482c418820c2)] ?_
  decide +kernel

theorem step108008 : Forces 13 101 11 [1,4,0,2,0,0,8,0,10,7,6,3] [] Required := by
  refine splitGap ?_ step174394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174395⟩, True.intro⟩, step174396⟩, step174397⟩, True.intro⟩, step174398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56098 : Forces 13 101 10 [1,4,0,2,0,0,8,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step108003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108004⟩, True.intro⟩, step108005⟩, step108006⟩, True.intro⟩, step108007⟩, step108008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25344 : Forces 13 101 9 [1,4,0,2,0,0,8,0,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step56098
  decide +kernel

theorem step108009 : Forces 13 101 11 [1,4,0,2,0,0,0,8,0,7,6,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step108010 : Forces 13 101 11 [1,4,10,2,0,0,0,8,0,7,6,3] [] Required := by
  refine collision 1 4 9 12 16 ?_
  decide +kernel

theorem step108011 : Forces 13 101 11 [1,4,0,2,10,0,0,8,0,7,6,3] [] Required := by
  refine priced 9 [(1,p 0xc98941344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step174399 : Forces 13 101 12 [1,4,0,2,0,10,0,8,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174400 : Forces 13 101 12 [1,4,11,2,0,10,0,8,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step174401 : Forces 13 101 12 [1,4,0,2,11,10,0,8,0,7,6,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262589 : Forces 13 101 13 [1,4,0,2,0,10,11,8,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262590 : Forces 13 101 13 [1,4,12,2,0,10,11,8,0,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step433029 : Forces 13 101 16 [1,4,0,2,12,10,11,8,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433030 : Forces 13 101 16 [1,4,15,2,12,10,11,8,0,7,6,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step433031 : Forces 13 101 16 [1,4,0,2,12,10,11,8,15,7,6,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step405960 : Forces 13 101 15 [1,4,0,2,12,10,11,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step433029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353194 : Forces 13 101 14 [1,4,0,2,12,10,11,8,0,7,6,3] [] Required := by
  refine advance 3 5 ?_ step405960
  decide +kernel

theorem step262591 : Forces 13 101 13 [1,4,0,2,12,10,11,8,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step353194
  decide +kernel

theorem step262592 : Forces 13 101 13 [1,4,0,2,0,10,11,8,12,7,6,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step174402 : Forces 13 101 12 [1,4,0,2,0,10,11,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step262589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262590⟩, True.intro⟩, step262591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174403 : Forces 13 101 12 [1,4,0,2,0,10,0,8,11,7,6,3] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step108012 : Forces 13 101 11 [1,4,0,2,0,10,0,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step174399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174400⟩, True.intro⟩, step174401⟩, True.intro⟩, step174402⟩, True.intro⟩, step174403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174404 : Forces 13 101 12 [1,4,0,2,0,0,10,8,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step174405 : Forces 13 101 12 [1,4,11,2,0,0,10,8,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step174406 : Forces 13 101 12 [1,4,0,2,11,0,10,8,0,7,6,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262593 : Forces 13 101 13 [1,4,0,2,0,11,10,8,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262594 : Forces 13 101 13 [1,4,12,2,0,11,10,8,0,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step433032 : Forces 13 101 16 [1,4,0,2,12,11,10,8,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433033 : Forces 13 101 16 [1,4,15,2,12,11,10,8,0,7,6,3] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step433034 : Forces 13 101 16 [1,4,0,2,12,11,10,8,15,7,6,3] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step405961 : Forces 13 101 15 [1,4,0,2,12,11,10,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step433032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353195 : Forces 13 101 14 [1,4,0,2,12,11,10,8,0,7,6,3] [] Required := by
  refine advance 3 5 ?_ step405961
  decide +kernel

theorem step262595 : Forces 13 101 13 [1,4,0,2,12,11,10,8,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step353195
  decide +kernel

theorem step262596 : Forces 13 101 13 [1,4,0,2,0,11,10,8,12,7,6,3] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step174407 : Forces 13 101 12 [1,4,0,2,0,11,10,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step262593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262594⟩, True.intro⟩, step262595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174408 : Forces 13 101 12 [1,4,0,2,0,0,10,8,11,7,6,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step108013 : Forces 13 101 11 [1,4,0,2,0,0,10,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step174404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174405⟩, True.intro⟩, step174406⟩, step174407⟩, True.intro⟩, True.intro⟩, step174408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108014 : Forces 13 101 11 [1,4,0,2,0,0,0,8,10,7,6,3] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step56099 : Forces 13 101 10 [1,4,0,2,0,0,0,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step108009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108010⟩, True.intro⟩, step108011⟩, step108012⟩, step108013⟩, True.intro⟩, step108014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25345 : Forces 13 101 9 [1,4,0,2,0,0,0,8,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step56099
  decide +kernel

theorem step25346 : Forces 13 101 9 [1,4,0,2,0,0,0,0,8,7,6,3] [] Required := by
  refine priced 7 [(1,p 0xba689e39482c418820c2)] ?_
  decide +kernel

theorem step11441 : Forces 13 101 8 [1,4,0,2,0,0,0,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step25340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25341⟩, True.intro⟩, step25342⟩, step25343⟩, step25344⟩, step25345⟩, step25346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step483 : Forces 13 101 5 [1,0,4,2,0,0,0,0,0,0,0,3] [] Required := by
  refine priced 10004 [(198,p 0x32cb2cb2ba2414820a31a3082),(39,p 0x32cb2cae99e39481ca3162882),(237,p 0x32cb2baa89e314818a3162882),(40,p 0x32cb2ba689e314818a3122082),(277,p 0x32cb29a689e314814a3122082),(39,p 0x32cb29a689a314814a3122082),(296,p 0x32caa9a289a294814a3122082),(317,p 0x196554d144d14a4122082)] ?_
  decide +kernel

theorem step484 : Forces 13 101 5 [1,0,0,2,4,0,0,0,0,0,0,3] [] Required := by
  refine priced 10000 [(270,p 0x32cb2cae990628831079a3082),(361,p 0x32cb2ca699062873105962882),(270,p 0x32cb2ca689062873105962882),(90,p 0x32cb29a688e62873105962882),(180,p 0x32c92948f18c60a1082),(30,p 0x3262941ce70a1082),(180,p 0x3252941ce70a1082)] ?_
  decide +kernel

theorem step1676 : Forces 13 101 6 [1,0,0,2,0,4,0,0,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc4472905962882),(1,p 0x32cb29a641cc3c62904922082),(1,p 0x32ca69a239cc34529038e1882)] ?_
  decide +kernel

end Pure13L101
