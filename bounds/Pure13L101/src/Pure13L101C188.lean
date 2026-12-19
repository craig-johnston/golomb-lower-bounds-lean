import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24573 : Forces 13 101 9 [1,2,0,0,0,6,0,0,7,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24574 : Forces 13 101 9 [1,2,8,0,0,6,0,0,7,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x325a924d11ce61a58841842082102),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step106503 : Forces 13 101 11 [1,2,0,8,0,6,0,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106504 : Forces 13 101 11 [1,2,10,8,0,6,0,0,7,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x325a924d11ce61a2948),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step172334 : Forces 13 101 12 [1,2,0,8,10,6,0,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step172335 : Forces 13 101 12 [1,2,11,8,10,6,0,0,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step260272 : Forces 13 101 13 [1,2,0,8,10,6,11,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260273 : Forces 13 101 13 [1,2,12,8,10,6,11,0,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step352058 : Forces 13 101 14 [1,2,0,8,10,6,11,12,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352059 : Forces 13 101 14 [1,2,13,8,10,6,11,12,7,0,5,4] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step352060 : Forces 13 101 14 [1,2,0,8,10,6,11,12,7,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step260274 : Forces 13 101 13 [1,2,0,8,10,6,11,12,7,0,5,4] [] Required := by
  refine splitGap ?_ step352058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260275 : Forces 13 101 13 [1,2,0,8,10,6,11,0,7,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step172336 : Forces 13 101 12 [1,2,0,8,10,6,11,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step260272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260274⟩, True.intro⟩, step260275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172337 : Forces 13 101 12 [1,2,0,8,10,6,0,11,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step172338 : Forces 13 101 12 [1,2,0,8,10,6,0,0,7,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106505 : Forces 13 101 11 [1,2,0,8,10,6,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step172334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172336⟩, step172337⟩, True.intro⟩, step172338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172339 : Forces 13 101 12 [1,2,0,8,0,6,10,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step260276 : Forces 13 101 13 [1,2,11,8,0,6,10,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step260277 : Forces 13 101 13 [1,2,11,8,12,6,10,0,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step260278 : Forces 13 101 13 [1,2,11,8,0,6,10,12,7,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step260279 : Forces 13 101 13 [1,2,11,8,0,6,10,0,7,12,5,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step172340 : Forces 13 101 12 [1,2,11,8,0,6,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step260276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260277⟩, True.intro⟩, True.intro⟩, step260278⟩, True.intro⟩, step260279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260280 : Forces 13 101 13 [1,2,0,8,11,6,10,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260281 : Forces 13 101 13 [1,2,12,8,11,6,10,0,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step260282 : Forces 13 101 13 [1,2,0,8,11,6,10,12,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step260283 : Forces 13 101 13 [1,2,0,8,11,6,10,0,7,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step172341 : Forces 13 101 12 [1,2,0,8,11,6,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step260280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260282⟩, True.intro⟩, step260283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260284 : Forces 13 101 13 [1,2,0,8,0,6,10,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step352061 : Forces 13 101 14 [1,2,12,8,0,6,10,11,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step352062 : Forces 13 101 14 [1,2,12,8,13,6,10,11,7,0,5,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step352063 : Forces 13 101 14 [1,2,12,8,0,6,10,11,7,13,5,4] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step260285 : Forces 13 101 13 [1,2,12,8,0,6,10,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step352061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260286 : Forces 13 101 13 [1,2,0,8,12,6,10,11,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step260287 : Forces 13 101 13 [1,2,0,8,0,6,10,11,7,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step172342 : Forces 13 101 12 [1,2,0,8,0,6,10,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step260284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260285⟩, True.intro⟩, step260286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172343 : Forces 13 101 12 [1,2,0,8,0,6,10,0,7,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106506 : Forces 13 101 11 [1,2,0,8,0,6,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step172339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172340⟩, True.intro⟩, step172341⟩, True.intro⟩, True.intro⟩, step172342⟩, True.intro⟩, step172343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172344 : Forces 13 101 12 [1,2,0,8,0,6,0,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step260288 : Forces 13 101 13 [1,2,11,8,0,6,0,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step260289 : Forces 13 101 13 [1,2,11,8,12,6,0,10,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step260290 : Forces 13 101 13 [1,2,11,8,0,6,12,10,7,0,5,4] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step260291 : Forces 13 101 13 [1,2,11,8,0,6,0,10,7,12,5,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step172345 : Forces 13 101 12 [1,2,11,8,0,6,0,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step260288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260289⟩, True.intro⟩, step260290⟩, True.intro⟩, True.intro⟩, step260291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172346 : Forces 13 101 12 [1,2,0,8,11,6,0,10,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step172347 : Forces 13 101 12 [1,2,0,8,0,6,11,10,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step172348 : Forces 13 101 12 [1,2,0,8,0,6,0,10,7,11,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106507 : Forces 13 101 11 [1,2,0,8,0,6,0,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step172344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172345⟩, True.intro⟩, step172346⟩, True.intro⟩, step172347⟩, True.intro⟩, True.intro⟩, step172348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172349 : Forces 13 101 12 [1,2,0,8,0,6,0,0,7,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step172350 : Forces 13 101 12 [1,2,11,8,0,6,0,0,7,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step172351 : Forces 13 101 12 [1,2,0,8,11,6,0,0,7,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step172352 : Forces 13 101 12 [1,2,0,8,0,6,11,0,7,10,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step172353 : Forces 13 101 12 [1,2,0,8,0,6,0,11,7,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106508 : Forces 13 101 11 [1,2,0,8,0,6,0,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step172349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172350⟩, True.intro⟩, step172351⟩, True.intro⟩, step172352⟩, step172353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55001 : Forces 13 101 10 [1,2,0,8,0,6,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step106503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106504⟩, True.intro⟩, step106505⟩, True.intro⟩, step106506⟩, step106507⟩, True.intro⟩, step106508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24575 : Forces 13 101 9 [1,2,0,8,0,6,0,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55001
  decide +kernel

theorem step106509 : Forces 13 101 11 [1,2,0,0,8,6,0,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step106510 : Forces 13 101 11 [1,2,10,0,8,6,0,0,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step172354 : Forces 13 101 12 [1,2,0,10,8,6,0,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step172355 : Forces 13 101 12 [1,2,11,10,8,6,0,0,7,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step260292 : Forces 13 101 13 [1,2,0,10,8,6,11,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260293 : Forces 13 101 13 [1,2,12,10,8,6,11,0,7,0,5,4] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step352064 : Forces 13 101 14 [1,2,0,10,8,6,11,12,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352065 : Forces 13 101 14 [1,2,13,10,8,6,11,12,7,0,5,4] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step352066 : Forces 13 101 14 [1,2,0,10,8,6,11,12,7,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step260294 : Forces 13 101 13 [1,2,0,10,8,6,11,12,7,0,5,4] [] Required := by
  refine splitGap ?_ step352064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260295 : Forces 13 101 13 [1,2,0,10,8,6,11,0,7,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step172356 : Forces 13 101 12 [1,2,0,10,8,6,11,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step260292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260294⟩, True.intro⟩, step260295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172357 : Forces 13 101 12 [1,2,0,10,8,6,0,11,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step172358 : Forces 13 101 12 [1,2,0,10,8,6,0,0,7,11,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step106511 : Forces 13 101 11 [1,2,0,10,8,6,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step172354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172356⟩, step172357⟩, True.intro⟩, step172358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172359 : Forces 13 101 12 [1,2,0,0,8,6,10,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step172360 : Forces 13 101 12 [1,2,11,0,8,6,10,0,7,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step260296 : Forces 13 101 13 [1,2,0,11,8,6,10,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260297 : Forces 13 101 13 [1,2,12,11,8,6,10,0,7,0,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step260298 : Forces 13 101 13 [1,2,0,11,8,6,10,12,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step260299 : Forces 13 101 13 [1,2,0,11,8,6,10,0,7,12,5,4] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step172361 : Forces 13 101 12 [1,2,0,11,8,6,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step260296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260298⟩, True.intro⟩, step260299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260300 : Forces 13 101 13 [1,2,0,0,8,6,10,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step260301 : Forces 13 101 13 [1,2,12,0,8,6,10,11,7,0,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step352067 : Forces 13 101 14 [1,2,0,12,8,6,10,11,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352068 : Forces 13 101 14 [1,2,13,12,8,6,10,11,7,0,5,4] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step352069 : Forces 13 101 14 [1,2,0,12,8,6,10,11,7,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step260302 : Forces 13 101 13 [1,2,0,12,8,6,10,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step352067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260303 : Forces 13 101 13 [1,2,0,0,8,6,10,11,7,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step172362 : Forces 13 101 12 [1,2,0,0,8,6,10,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step260300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260301⟩, step260302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172363 : Forces 13 101 12 [1,2,0,0,8,6,10,0,7,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106512 : Forces 13 101 11 [1,2,0,0,8,6,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step172359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172360⟩, step172361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172362⟩, True.intro⟩, step172363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172364 : Forces 13 101 12 [1,2,0,0,8,6,0,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step172365 : Forces 13 101 12 [1,2,11,0,8,6,0,10,7,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step260304 : Forces 13 101 13 [1,2,0,11,8,6,0,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step260305 : Forces 13 101 13 [1,2,12,11,8,6,0,10,7,0,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step352070 : Forces 13 101 14 [1,2,0,11,8,6,12,10,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352071 : Forces 13 101 14 [1,2,13,11,8,6,12,10,7,0,5,4] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step352072 : Forces 13 101 14 [1,2,0,11,8,6,12,10,7,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step260306 : Forces 13 101 13 [1,2,0,11,8,6,12,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step352070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260307 : Forces 13 101 13 [1,2,0,11,8,6,0,10,7,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step172366 : Forces 13 101 12 [1,2,0,11,8,6,0,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step260304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260306⟩, True.intro⟩, True.intro⟩, step260307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172367 : Forces 13 101 12 [1,2,0,0,8,6,11,10,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step260308 : Forces 13 101 13 [1,2,0,0,8,6,0,10,7,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step260309 : Forces 13 101 13 [1,2,12,0,8,6,0,10,7,11,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step260310 : Forces 13 101 13 [1,2,0,12,8,6,0,10,7,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step260311 : Forces 13 101 13 [1,2,0,0,8,6,12,10,7,11,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step172368 : Forces 13 101 12 [1,2,0,0,8,6,0,10,7,11,5,4] [] Required := by
  refine splitGap ?_ step260308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260309⟩, step260310⟩, True.intro⟩, True.intro⟩, step260311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106513 : Forces 13 101 11 [1,2,0,0,8,6,0,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step172364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172365⟩, step172366⟩, True.intro⟩, True.intro⟩, step172367⟩, True.intro⟩, True.intro⟩, step172368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172369 : Forces 13 101 12 [1,2,0,0,8,6,0,0,7,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step172370 : Forces 13 101 12 [1,2,11,0,8,6,0,0,7,10,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step172371 : Forces 13 101 12 [1,2,0,11,8,6,0,0,7,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step172372 : Forces 13 101 12 [1,2,0,0,8,6,11,0,7,10,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step260312 : Forces 13 101 13 [1,2,0,0,8,6,0,11,7,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step260313 : Forces 13 101 13 [1,2,12,0,8,6,0,11,7,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step260314 : Forces 13 101 13 [1,2,0,12,8,6,0,11,7,10,5,4] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step260315 : Forces 13 101 13 [1,2,0,0,8,6,12,11,7,10,5,4] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step172373 : Forces 13 101 12 [1,2,0,0,8,6,0,11,7,10,5,4] [] Required := by
  refine splitGap ?_ step260312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260313⟩, step260314⟩, True.intro⟩, True.intro⟩, step260315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106514 : Forces 13 101 11 [1,2,0,0,8,6,0,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step172369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172370⟩, step172371⟩, True.intro⟩, True.intro⟩, step172372⟩, step172373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55002 : Forces 13 101 10 [1,2,0,0,8,6,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step106509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106510⟩, step106511⟩, True.intro⟩, True.intro⟩, step106512⟩, step106513⟩, True.intro⟩, step106514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24576 : Forces 13 101 9 [1,2,0,0,8,6,0,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55002
  decide +kernel

theorem step106515 : Forces 13 101 11 [1,2,0,0,0,6,8,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step106516 : Forces 13 101 11 [1,2,10,0,0,6,8,0,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step172374 : Forces 13 101 12 [1,2,0,10,0,6,8,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step172375 : Forces 13 101 12 [1,2,11,10,0,6,8,0,7,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step260316 : Forces 13 101 13 [1,2,0,10,11,6,8,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260317 : Forces 13 101 13 [1,2,12,10,11,6,8,0,7,0,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step260318 : Forces 13 101 13 [1,2,0,10,11,6,8,12,7,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260319 : Forces 13 101 13 [1,2,0,10,11,6,8,0,7,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step172376 : Forces 13 101 12 [1,2,0,10,11,6,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step260316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260318⟩, True.intro⟩, step260319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260320 : Forces 13 101 13 [1,2,0,10,0,6,8,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260321 : Forces 13 101 13 [1,2,12,10,0,6,8,11,7,0,5,4] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step260322 : Forces 13 101 13 [1,2,0,10,12,6,8,11,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step260323 : Forces 13 101 13 [1,2,0,10,0,6,8,11,7,12,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step172377 : Forces 13 101 12 [1,2,0,10,0,6,8,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step260320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260321⟩, True.intro⟩, step260322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260324 : Forces 13 101 13 [1,2,0,10,0,6,8,0,7,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step260325 : Forces 13 101 13 [1,2,12,10,0,6,8,0,7,11,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step260326 : Forces 13 101 13 [1,2,0,10,12,6,8,0,7,11,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step260327 : Forces 13 101 13 [1,2,0,10,0,6,8,12,7,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step172378 : Forces 13 101 12 [1,2,0,10,0,6,8,0,7,11,5,4] [] Required := by
  refine splitGap ?_ step260324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260325⟩, True.intro⟩, step260326⟩, True.intro⟩, True.intro⟩, step260327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106517 : Forces 13 101 11 [1,2,0,10,0,6,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step172374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172375⟩, True.intro⟩, step172376⟩, True.intro⟩, True.intro⟩, step172377⟩, True.intro⟩, step172378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172379 : Forces 13 101 12 [1,2,0,0,10,6,8,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step172380 : Forces 13 101 12 [1,2,11,0,10,6,8,0,7,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step260328 : Forces 13 101 13 [1,2,0,11,10,6,8,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260329 : Forces 13 101 13 [1,2,12,11,10,6,8,0,7,0,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step260330 : Forces 13 101 13 [1,2,0,11,10,6,8,12,7,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260331 : Forces 13 101 13 [1,2,0,11,10,6,8,0,7,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step172381 : Forces 13 101 12 [1,2,0,11,10,6,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step260328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260330⟩, True.intro⟩, step260331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260332 : Forces 13 101 13 [1,2,0,0,10,6,8,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step260333 : Forces 13 101 13 [1,2,12,0,10,6,8,11,7,0,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step352073 : Forces 13 101 14 [1,2,0,12,10,6,8,11,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352074 : Forces 13 101 14 [1,2,13,12,10,6,8,11,7,0,5,4] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step352075 : Forces 13 101 14 [1,2,0,12,10,6,8,11,7,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step260334 : Forces 13 101 13 [1,2,0,12,10,6,8,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step352073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260335 : Forces 13 101 13 [1,2,0,0,10,6,8,11,7,12,5,4] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step172382 : Forces 13 101 12 [1,2,0,0,10,6,8,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step260332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260333⟩, step260334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172383 : Forces 13 101 12 [1,2,0,0,10,6,8,0,7,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106518 : Forces 13 101 11 [1,2,0,0,10,6,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step172379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172380⟩, step172381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172382⟩, True.intro⟩, step172383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172384 : Forces 13 101 12 [1,2,0,0,0,6,8,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step172385 : Forces 13 101 12 [1,2,11,0,0,6,8,10,7,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step260336 : Forces 13 101 13 [1,2,0,11,0,6,8,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260337 : Forces 13 101 13 [1,2,12,11,0,6,8,10,7,0,5,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step260338 : Forces 13 101 13 [1,2,0,11,12,6,8,10,7,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step260339 : Forces 13 101 13 [1,2,0,11,0,6,8,10,7,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step172386 : Forces 13 101 12 [1,2,0,11,0,6,8,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step260336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260337⟩, True.intro⟩, step260338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172387 : Forces 13 101 12 [1,2,0,0,11,6,8,10,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step172388 : Forces 13 101 12 [1,2,0,0,0,6,8,10,7,11,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step106519 : Forces 13 101 11 [1,2,0,0,0,6,8,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step172384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172385⟩, step172386⟩, step172387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172389 : Forces 13 101 12 [1,2,0,0,0,6,8,0,7,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step172390 : Forces 13 101 12 [1,2,11,0,0,6,8,0,7,10,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step260340 : Forces 13 101 13 [1,2,0,11,0,6,8,0,7,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step260341 : Forces 13 101 13 [1,2,12,11,0,6,8,0,7,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step260342 : Forces 13 101 13 [1,2,0,11,12,6,8,0,7,10,5,4] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step260343 : Forces 13 101 13 [1,2,0,11,0,6,8,12,7,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step172391 : Forces 13 101 12 [1,2,0,11,0,6,8,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step260340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260341⟩, True.intro⟩, step260342⟩, True.intro⟩, True.intro⟩, step260343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172392 : Forces 13 101 12 [1,2,0,0,11,6,8,0,7,10,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step172393 : Forces 13 101 12 [1,2,0,0,0,6,8,11,7,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step106520 : Forces 13 101 11 [1,2,0,0,0,6,8,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step172389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172390⟩, step172391⟩, step172392⟩, True.intro⟩, True.intro⟩, step172393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55003 : Forces 13 101 10 [1,2,0,0,0,6,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step106515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106516⟩, step106517⟩, step106518⟩, True.intro⟩, True.intro⟩, step106519⟩, True.intro⟩, step106520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24577 : Forces 13 101 9 [1,2,0,0,0,6,8,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55003
  decide +kernel

theorem step106521 : Forces 13 101 11 [1,2,0,0,0,6,0,8,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step106522 : Forces 13 101 11 [1,2,10,0,0,6,0,8,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step172394 : Forces 13 101 12 [1,2,0,10,0,6,0,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step260344 : Forces 13 101 13 [1,2,11,10,0,6,0,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step260345 : Forces 13 101 13 [1,2,11,10,12,6,0,8,7,0,5,4] [] Required := by
  refine priced 9999 [(1111,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step444642 : Forces 13 101 17 [1,2,11,10,0,6,12,8,7,0,5,4] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step444643 : Forces 13 101 17 [1,2,11,10,16,6,12,8,7,0,5,4] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step444644 : Forces 13 101 17 [1,2,11,10,0,6,12,8,7,16,5,4] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step432725 : Forces 13 101 16 [1,2,11,10,0,6,12,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step444642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405365 : Forces 13 101 15 [1,2,11,10,0,6,12,8,7,0,5,4] [] Required := by
  refine advance 7 9 ?_ step432725
  decide +kernel

theorem step352076 : Forces 13 101 14 [1,2,11,10,0,6,12,8,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step405365
  decide +kernel

theorem step260346 : Forces 13 101 13 [1,2,11,10,0,6,12,8,7,0,5,4] [] Required := by
  refine advance 1 3 ?_ step352076
  decide +kernel

theorem step260347 : Forces 13 101 13 [1,2,11,10,0,6,0,8,7,12,5,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step172395 : Forces 13 101 12 [1,2,11,10,0,6,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step260344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260345⟩, True.intro⟩, step260346⟩, True.intro⟩, True.intro⟩, step260347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260348 : Forces 13 101 13 [1,2,0,10,11,6,0,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step260349 : Forces 13 101 13 [1,2,12,10,11,6,0,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step260350 : Forces 13 101 13 [1,2,0,10,11,6,12,8,7,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260351 : Forces 13 101 13 [1,2,0,10,11,6,0,8,7,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step172396 : Forces 13 101 12 [1,2,0,10,11,6,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step260348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260350⟩, True.intro⟩, True.intro⟩, step260351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260352 : Forces 13 101 13 [1,2,0,10,0,6,11,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260353 : Forces 13 101 13 [1,2,12,10,0,6,11,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step352077 : Forces 13 101 14 [1,2,0,10,12,6,11,8,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352078 : Forces 13 101 14 [1,2,13,10,12,6,11,8,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step352079 : Forces 13 101 14 [1,2,0,10,12,6,11,8,7,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step260354 : Forces 13 101 13 [1,2,0,10,12,6,11,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step352077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260355 : Forces 13 101 13 [1,2,0,10,0,6,11,8,7,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step172397 : Forces 13 101 12 [1,2,0,10,0,6,11,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step260352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260353⟩, True.intro⟩, step260354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172398 : Forces 13 101 12 [1,2,0,10,0,6,0,8,7,11,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106523 : Forces 13 101 11 [1,2,0,10,0,6,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step172394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172395⟩, True.intro⟩, step172396⟩, True.intro⟩, step172397⟩, True.intro⟩, True.intro⟩, step172398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172399 : Forces 13 101 12 [1,2,0,0,10,6,0,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step172400 : Forces 13 101 12 [1,2,11,0,10,6,0,8,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step260356 : Forces 13 101 13 [1,2,0,11,10,6,0,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step260357 : Forces 13 101 13 [1,2,12,11,10,6,0,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step260358 : Forces 13 101 13 [1,2,0,11,10,6,12,8,7,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260359 : Forces 13 101 13 [1,2,0,11,10,6,0,8,7,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step172401 : Forces 13 101 12 [1,2,0,11,10,6,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step260356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260358⟩, True.intro⟩, True.intro⟩, step260359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260360 : Forces 13 101 13 [1,2,0,0,10,6,11,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step260361 : Forces 13 101 13 [1,2,12,0,10,6,11,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step352080 : Forces 13 101 14 [1,2,0,12,10,6,11,8,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352081 : Forces 13 101 14 [1,2,13,12,10,6,11,8,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step352082 : Forces 13 101 14 [1,2,0,12,10,6,11,8,7,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step260362 : Forces 13 101 13 [1,2,0,12,10,6,11,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step352080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260363 : Forces 13 101 13 [1,2,0,0,10,6,11,8,7,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step172402 : Forces 13 101 12 [1,2,0,0,10,6,11,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step260360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260361⟩, step260362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172403 : Forces 13 101 12 [1,2,0,0,10,6,0,8,7,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step106524 : Forces 13 101 11 [1,2,0,0,10,6,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step172399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172400⟩, step172401⟩, True.intro⟩, True.intro⟩, step172402⟩, True.intro⟩, True.intro⟩, step172403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172404 : Forces 13 101 12 [1,2,0,0,0,6,10,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step172405 : Forces 13 101 12 [1,2,11,0,0,6,10,8,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step260364 : Forces 13 101 13 [1,2,0,11,0,6,10,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260365 : Forces 13 101 13 [1,2,12,11,0,6,10,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step260366 : Forces 13 101 13 [1,2,0,11,12,6,10,8,7,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step260367 : Forces 13 101 13 [1,2,0,11,0,6,10,8,7,12,5,4] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step172406 : Forces 13 101 12 [1,2,0,11,0,6,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step260364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260365⟩, True.intro⟩, step260366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260368 : Forces 13 101 13 [1,2,0,0,11,6,10,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step260369 : Forces 13 101 13 [1,2,12,0,11,6,10,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step352083 : Forces 13 101 14 [1,2,0,12,11,6,10,8,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352084 : Forces 13 101 14 [1,2,13,12,11,6,10,8,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step352085 : Forces 13 101 14 [1,2,0,12,11,6,10,8,7,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step260370 : Forces 13 101 13 [1,2,0,12,11,6,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step352083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260371 : Forces 13 101 13 [1,2,0,0,11,6,10,8,7,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step172407 : Forces 13 101 12 [1,2,0,0,11,6,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step260368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260369⟩, step260370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172408 : Forces 13 101 12 [1,2,0,0,0,6,10,8,7,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106525 : Forces 13 101 11 [1,2,0,0,0,6,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step172404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172405⟩, step172406⟩, step172407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106526 : Forces 13 101 11 [1,2,0,0,0,6,0,8,7,10,5,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step55004 : Forces 13 101 10 [1,2,0,0,0,6,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step106521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106522⟩, step106523⟩, step106524⟩, True.intro⟩, step106525⟩, True.intro⟩, True.intro⟩, step106526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24578 : Forces 13 101 9 [1,2,0,0,0,6,0,8,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55004
  decide +kernel

theorem step24579 : Forces 13 101 9 [1,2,0,0,0,6,0,0,7,8,5,4] [] Required := by
  refine priced 10000 [(417,p 0xba641cc3cd24418820c2),(833,p 0xaa641cc3cd24418820c2),(417,p 0x9a239cc3cd1c318818c2),(416,p 0x99e39cc34d1c318818c2)] ?_
  decide +kernel

theorem step11059 : Forces 13 101 8 [1,2,0,0,0,6,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step24573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24574⟩, step24575⟩, step24576⟩, True.intro⟩, step24577⟩, step24578⟩, True.intro⟩, step24579⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
