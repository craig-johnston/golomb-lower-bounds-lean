import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38147 : Forces 14 118 11 [1,7,0,0,4,0,6,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step72194 : Forces 14 118 12 [1,7,10,0,4,0,6,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step72195 : Forces 14 118 12 [1,7,10,11,4,0,6,9,0,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step72196 : Forces 14 118 12 [1,7,10,0,4,11,6,9,0,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step119267 : Forces 14 118 13 [1,7,10,0,4,0,6,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119268 : Forces 14 118 13 [1,7,10,12,4,0,6,9,11,0,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step119269 : Forces 14 118 13 [1,7,10,0,4,12,6,9,11,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step153523 : Forces 14 118 14 [1,7,10,0,4,0,6,9,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153524 : Forces 14 118 14 [1,7,10,13,4,0,6,9,11,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step153525 : Forces 14 118 14 [1,7,10,0,4,13,6,9,11,12,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step153526 : Forces 14 118 14 [1,7,10,0,4,0,6,9,11,12,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step119270 : Forces 14 118 13 [1,7,10,0,4,0,6,9,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step153523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153524⟩, True.intro⟩, step153525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119271 : Forces 14 118 13 [1,7,10,0,4,0,6,9,11,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72197 : Forces 14 118 12 [1,7,10,0,4,0,6,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step119267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119268⟩, True.intro⟩, step119269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119270⟩, step119271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119272 : Forces 14 118 13 [1,7,10,0,4,0,6,9,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119273 : Forces 14 118 13 [1,7,10,12,4,0,6,9,0,11,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x366ad46ca4a0524e4c83143988),(715,p 0x1b316a2a4a50252722398a)] ?_
  decide +kernel

theorem step119274 : Forces 14 118 13 [1,7,10,0,4,12,6,9,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step153527 : Forces 14 118 14 [1,7,10,0,4,0,6,9,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153528 : Forces 14 118 14 [1,7,10,13,4,0,6,9,12,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step153529 : Forces 14 118 14 [1,7,10,0,4,13,6,9,12,11,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step153530 : Forces 14 118 14 [1,7,10,0,4,0,6,9,12,11,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step119275 : Forces 14 118 13 [1,7,10,0,4,0,6,9,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step153527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153528⟩, True.intro⟩, step153529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119276 : Forces 14 118 13 [1,7,10,0,4,0,6,9,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72198 : Forces 14 118 12 [1,7,10,0,4,0,6,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step119272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119273⟩, True.intro⟩, step119274⟩, True.intro⟩, True.intro⟩, step119275⟩, True.intro⟩, step119276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119277 : Forces 14 118 13 [1,7,10,0,4,0,6,9,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c831478c41852082902),(2,p 0x1b54a4a04a4e44731468841842082102),(2,p 0xaa64a503c63142108)] ?_
  decide +kernel

theorem step119278 : Forces 14 118 13 [1,7,10,12,4,0,6,9,0,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step119279 : Forces 14 118 13 [1,7,10,0,4,12,6,9,0,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step153531 : Forces 14 118 14 [1,7,10,0,4,0,6,9,12,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step153532 : Forces 14 118 14 [1,7,10,13,4,0,6,9,12,0,11,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step153533 : Forces 14 118 14 [1,7,10,0,4,13,6,9,12,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step153534 : Forces 14 118 14 [1,7,10,0,4,0,6,9,12,13,11,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step119280 : Forces 14 118 13 [1,7,10,0,4,0,6,9,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step153531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153532⟩, True.intro⟩, step153533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119281 : Forces 14 118 13 [1,7,10,0,4,0,6,9,0,12,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x15252812938f1cc5162906)] ?_
  decide +kernel

theorem step72199 : Forces 14 118 12 [1,7,10,0,4,0,6,9,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step119277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119278⟩, True.intro⟩, step119279⟩, True.intro⟩, True.intro⟩, step119280⟩, step119281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38148 : Forces 14 118 11 [1,7,10,0,4,0,6,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72195⟩, True.intro⟩, step72196⟩, True.intro⟩, True.intro⟩, step72197⟩, step72198⟩, step72199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38149 : Forces 14 118 11 [1,7,0,10,4,0,6,9,0,0,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0x6db6cb4a0524e4c9314418834518828c2),(545,p 0x6db6ca4a0524e4c831439882c518828c2),(364,p 0x6db5ca4a04a4e44831439882c518828c2),(182,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step38150 : Forces 14 118 11 [1,7,0,0,4,10,6,9,0,0,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x6db64a4a0524e252612928f34518828c2),(869,p 0x1b6d5292812938d2c318818c2),(435,p 0xdaaa92940b1c318818c2)] ?_
  decide +kernel

theorem step72200 : Forces 14 118 12 [1,7,0,0,4,0,6,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step72201 : Forces 14 118 12 [1,7,11,0,4,0,6,9,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step72202 : Forces 14 118 12 [1,7,0,11,4,0,6,9,10,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step72203 : Forces 14 118 12 [1,7,0,0,4,11,6,9,10,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step72204 : Forces 14 118 12 [1,7,0,0,4,0,6,9,10,11,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step119282 : Forces 14 118 13 [1,7,0,0,4,0,6,9,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step119283 : Forces 14 118 13 [1,7,12,0,4,0,6,9,10,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step119284 : Forces 14 118 13 [1,7,0,12,4,0,6,9,10,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step119285 : Forces 14 118 13 [1,7,0,0,4,12,6,9,10,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step119286 : Forces 14 118 13 [1,7,0,0,4,0,6,9,10,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step72205 : Forces 14 118 12 [1,7,0,0,4,0,6,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step119282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119283⟩, step119284⟩, True.intro⟩, step119285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38151 : Forces 14 118 11 [1,7,0,0,4,0,6,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step72200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72201⟩, step72202⟩, True.intro⟩, step72203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72204⟩, step72205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72206 : Forces 14 118 12 [1,7,0,0,4,0,6,9,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step119287 : Forces 14 118 13 [1,7,11,0,4,0,6,9,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119288 : Forces 14 118 13 [1,7,11,12,4,0,6,9,0,10,0,3,2] [] Required := by
  refine priced 10001 [(36,p 0x1b356a366a5035272a518a20c40e61863083182),(572,p 0x6cd5a8d96940a49c99062873103186),(15,p 0x366ad46ca4a0524e4483143188),(483,p 0x366ad454a4a04a4e4473143188),(16,p 0x1b356a2a5250252722398a),(102,p 0xd9ab51525281e398a),(89,p 0x25291a318a)] ?_
  decide +kernel

theorem step119289 : Forces 14 118 13 [1,7,11,0,4,12,6,9,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step153535 : Forces 14 118 14 [1,7,11,0,4,0,6,9,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153536 : Forces 14 118 14 [1,7,11,13,4,0,6,9,12,10,0,3,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step153537 : Forces 14 118 14 [1,7,11,0,4,13,6,9,12,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step153538 : Forces 14 118 14 [1,7,11,0,4,0,6,9,12,10,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step119290 : Forces 14 118 13 [1,7,11,0,4,0,6,9,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step153535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153536⟩, True.intro⟩, step153537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119291 : Forces 14 118 13 [1,7,11,0,4,0,6,9,0,10,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step72207 : Forces 14 118 12 [1,7,11,0,4,0,6,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step119287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119288⟩, True.intro⟩, step119289⟩, True.intro⟩, True.intro⟩, step119290⟩, True.intro⟩, step119291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72208 : Forces 14 118 12 [1,7,0,11,4,0,6,9,0,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step72209 : Forces 14 118 12 [1,7,0,0,4,11,6,9,0,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step72210 : Forces 14 118 12 [1,7,0,0,4,0,6,9,11,10,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step72211 : Forces 14 118 12 [1,7,0,0,4,0,6,9,0,10,11,3,2] [] Required := by
  refine priced 10000 [(833,p 0xd94940a49c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step38152 : Forces 14 118 11 [1,7,0,0,4,0,6,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72207⟩, step72208⟩, True.intro⟩, step72209⟩, True.intro⟩, True.intro⟩, step72210⟩, True.intro⟩, step72211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38153 : Forces 14 118 11 [1,7,0,0,4,0,6,9,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step20544 : Forces 14 118 10 [1,7,0,0,4,0,6,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38148⟩, step38149⟩, True.intro⟩, step38150⟩, True.intro⟩, True.intro⟩, step38151⟩, step38152⟩, step38153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38154 : Forces 14 118 11 [1,7,0,0,4,0,6,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step72212 : Forces 14 118 12 [1,7,10,0,4,0,6,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step72213 : Forces 14 118 12 [1,7,10,11,4,0,6,0,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step72214 : Forces 14 118 12 [1,7,10,0,4,11,6,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step72215 : Forces 14 118 12 [1,7,10,0,4,0,6,11,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step119292 : Forces 14 118 13 [1,7,10,0,4,0,6,0,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step119293 : Forces 14 118 13 [1,7,10,12,4,0,6,0,9,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step119294 : Forces 14 118 13 [1,7,10,0,4,12,6,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step119295 : Forces 14 118 13 [1,7,10,0,4,0,6,12,9,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step119296 : Forces 14 118 13 [1,7,10,0,4,0,6,0,9,11,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72216 : Forces 14 118 12 [1,7,10,0,4,0,6,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step119292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119293⟩, True.intro⟩, step119294⟩, True.intro⟩, step119295⟩, True.intro⟩, True.intro⟩, step119296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119297 : Forces 14 118 13 [1,7,10,0,4,0,6,0,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step119298 : Forces 14 118 13 [1,7,10,12,4,0,6,0,9,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step119299 : Forces 14 118 13 [1,7,10,0,4,12,6,0,9,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step119300 : Forces 14 118 13 [1,7,10,0,4,0,6,12,9,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step119301 : Forces 14 118 13 [1,7,10,0,4,0,6,0,9,12,11,3,2] [] Required := by
  refine priced 10000 [(833,p 0x2a520e44831468a41852082902),(834,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step72217 : Forces 14 118 12 [1,7,10,0,4,0,6,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step119297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119298⟩, True.intro⟩, step119299⟩, True.intro⟩, step119300⟩, True.intro⟩, step119301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38155 : Forces 14 118 11 [1,7,10,0,4,0,6,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step72212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72213⟩, True.intro⟩, step72214⟩, True.intro⟩, step72215⟩, True.intro⟩, step72216⟩, step72217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38156 : Forces 14 118 11 [1,7,0,10,4,0,6,0,9,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6db35492a520e4c8314398834518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step38157 : Forces 14 118 11 [1,7,0,0,4,10,6,0,9,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492a520e250612828f34518828c2),(1,p 0x1b5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step72218 : Forces 14 118 12 [1,7,0,0,4,0,6,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step72219 : Forces 14 118 12 [1,7,11,0,4,0,6,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step72220 : Forces 14 118 12 [1,7,0,11,4,0,6,10,9,0,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x36d9aa48a520528e4c9314418834518828c2),(625,p 0x36d9aa48a520528e4c831439882c518828c2),(313,p 0x1b6cb524529044831439882c518828c2)] ?_
  decide +kernel

theorem step72221 : Forces 14 118 12 [1,7,0,0,4,11,6,10,9,0,0,3,2] [] Required := by
  refine priced 9997 [(282,p 0x36d9aa48d520528e294614a2913c618830c2),(113,p 0x1b6cd5246290294714a3113c618830c2),(735,p 0x36c94a48d24318818c2),(565,p 0x36a94a48b1c318818c2),(226,p 0xa52818c6)] ?_
  decide +kernel

theorem step72222 : Forces 14 118 12 [1,7,0,0,4,0,6,10,9,11,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step72223 : Forces 14 118 12 [1,7,0,0,4,0,6,10,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step38158 : Forces 14 118 11 [1,7,0,0,4,0,6,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step72218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72219⟩, step72220⟩, True.intro⟩, step72221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72222⟩, step72223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72224 : Forces 14 118 12 [1,7,0,0,4,0,6,0,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step72225 : Forces 14 118 12 [1,7,11,0,4,0,6,0,9,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step72226 : Forces 14 118 12 [1,7,0,11,4,0,6,0,9,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step72227 : Forces 14 118 12 [1,7,0,0,4,11,6,0,9,10,0,3,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad435692a520e250612828f2c518828c2),(454,p 0x366ad435692a520e250610828f2c518828c2),(455,p 0x6cb5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step72228 : Forces 14 118 12 [1,7,0,0,4,0,6,11,9,10,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step72229 : Forces 14 118 12 [1,7,0,0,4,0,6,0,9,10,11,3,2] [] Required := by
  refine priced 13 [(1,p 0x5ca41c990628f34518828c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step38159 : Forces 14 118 11 [1,7,0,0,4,0,6,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step72224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72225⟩, step72226⟩, True.intro⟩, step72227⟩, True.intro⟩, step72228⟩, True.intro⟩, True.intro⟩, step72229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72230 : Forces 14 118 12 [1,7,0,0,4,0,6,0,9,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step119302 : Forces 14 118 13 [1,7,11,0,4,0,6,0,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step119303 : Forces 14 118 13 [1,7,11,12,4,0,6,0,9,0,10,3,2] [] Required := by
  refine priced 5000 [(769,p 0xd96a493250722398a),(385,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step119304 : Forces 14 118 13 [1,7,11,0,4,12,6,0,9,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step119305 : Forces 14 118 13 [1,7,11,0,4,0,6,12,9,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step119306 : Forces 14 118 13 [1,7,11,0,4,0,6,0,9,12,10,3,2] [] Required := by
  refine priced 10000 [(833,p 0x2a520e44831468a41852082902),(834,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step72231 : Forces 14 118 12 [1,7,11,0,4,0,6,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step119302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119303⟩, True.intro⟩, step119304⟩, True.intro⟩, step119305⟩, True.intro⟩, step119306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72232 : Forces 14 118 12 [1,7,0,11,4,0,6,0,9,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step72233 : Forces 14 118 12 [1,7,0,0,4,11,6,0,9,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step119307 : Forces 14 118 13 [1,7,0,0,4,0,6,11,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step119308 : Forces 14 118 13 [1,7,12,0,4,0,6,11,9,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step170108 : Forces 14 118 15 [1,7,0,12,4,0,6,11,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step170109 : Forces 14 118 15 [1,7,14,12,4,0,6,11,9,0,10,3,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step170110 : Forces 14 118 15 [1,7,0,12,4,14,6,11,9,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step170111 : Forces 14 118 15 [1,7,0,12,4,0,6,11,9,14,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step153539 : Forces 14 118 14 [1,7,0,12,4,0,6,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step170108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170109⟩, True.intro⟩, True.intro⟩, step170110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119309 : Forces 14 118 13 [1,7,0,12,4,0,6,11,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step153539
  decide +kernel

theorem step119310 : Forces 14 118 13 [1,7,0,0,4,12,6,11,9,0,10,3,2] [] Required := by
  refine priced 2 [(1,p 0x294a1618c6),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step119311 : Forces 14 118 13 [1,7,0,0,4,0,6,11,9,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step72234 : Forces 14 118 12 [1,7,0,0,4,0,6,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step119307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119308⟩, step119309⟩, True.intro⟩, step119310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72235 : Forces 14 118 12 [1,7,0,0,4,0,6,0,9,11,10,3,2] [] Required := by
  refine priced 13 [(1,p 0x5ca41c990628f34518828c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step38160 : Forces 14 118 11 [1,7,0,0,4,0,6,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step72230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72231⟩, step72232⟩, True.intro⟩, step72233⟩, True.intro⟩, step72234⟩, True.intro⟩, step72235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20545 : Forces 14 118 10 [1,7,0,0,4,0,6,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step38154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38155⟩, step38156⟩, True.intro⟩, step38157⟩, True.intro⟩, step38158⟩, True.intro⟩, step38159⟩, step38160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38161 : Forces 14 118 11 [1,7,0,0,4,0,6,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step72236 : Forces 14 118 12 [1,7,10,0,4,0,6,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step72237 : Forces 14 118 12 [1,7,10,11,4,0,6,0,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step72238 : Forces 14 118 12 [1,7,10,0,4,11,6,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step72239 : Forces 14 118 12 [1,7,10,0,4,0,6,11,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step119312 : Forces 14 118 13 [1,7,10,0,4,0,6,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step119313 : Forces 14 118 13 [1,7,10,12,4,0,6,0,11,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step119314 : Forces 14 118 13 [1,7,10,0,4,12,6,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step119315 : Forces 14 118 13 [1,7,10,0,4,0,6,12,11,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step119316 : Forces 14 118 13 [1,7,10,0,4,0,6,0,11,9,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72240 : Forces 14 118 12 [1,7,10,0,4,0,6,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step119312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119313⟩, True.intro⟩, step119314⟩, True.intro⟩, step119315⟩, True.intro⟩, True.intro⟩, step119316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72241 : Forces 14 118 12 [1,7,10,0,4,0,6,0,0,9,11,3,2] [] Required := by
  refine priced 10002 [(323,p 0xdaa520e44831468a41852082902),(645,p 0x55325071e398a2c520c2104),(645,p 0x2a992838f1cc5162106),(645,p 0x2a990838f1cc5162106)] ?_
  decide +kernel

theorem step38162 : Forces 14 118 11 [1,7,10,0,4,0,6,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step72236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72237⟩, True.intro⟩, step72238⟩, True.intro⟩, step72239⟩, step72240⟩, True.intro⟩, step72241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38163 : Forces 14 118 11 [1,7,0,10,4,0,6,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(645,p 0x6cd5a8dae520e4c8314398834518828c2),(323,p 0x6cd5a8caa520e44831439882c518828c2),(161,p 0x366ad455121071e398a24318818c2)] ?_
  decide +kernel

theorem step72242 : Forces 14 118 12 [1,7,0,0,4,10,6,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step119317 : Forces 14 118 13 [1,7,11,0,4,10,6,0,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step119318 : Forces 14 118 13 [1,7,11,12,4,10,6,0,0,9,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step119319 : Forces 14 118 13 [1,7,11,0,4,10,6,12,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step119320 : Forces 14 118 13 [1,7,11,0,4,10,6,0,12,9,0,3,2] [] Required := by
  refine priced 9999 [(816,p 0x1b356a1ab495290712830941478c41852082902),(408,p 0x3662d44c841c2908),(205,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step119321 : Forces 14 118 13 [1,7,11,0,4,10,6,0,0,9,12,3,2] [] Required := by
  refine priced 2 [(1,p 0x1544841c2908)] ?_
  decide +kernel

theorem step72243 : Forces 14 118 12 [1,7,11,0,4,10,6,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step119317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119319⟩, step119320⟩, True.intro⟩, step119321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72244 : Forces 14 118 12 [1,7,0,11,4,10,6,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x1b356a36b948389418420a34518828c2),(185,p 0x1b356a32a928388418420a34518828c2),(185,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step72245 : Forces 14 118 12 [1,7,0,0,4,10,6,11,0,9,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x366ad46ca4a0524e252612928f34518828c2),(953,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step72246 : Forces 14 118 12 [1,7,0,0,4,10,6,0,11,9,0,3,2] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step72247 : Forces 14 118 12 [1,7,0,0,4,10,6,0,0,9,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step38164 : Forces 14 118 11 [1,7,0,0,4,10,6,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step72242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72243⟩, step72244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72245⟩, step72246⟩, True.intro⟩, step72247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72248 : Forces 14 118 12 [1,7,0,0,4,0,6,10,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step119322 : Forces 14 118 13 [1,7,11,0,4,0,6,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119323 : Forces 14 118 13 [1,7,11,12,4,0,6,10,0,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step119324 : Forces 14 118 13 [1,7,11,0,4,12,6,10,0,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step153540 : Forces 14 118 14 [1,7,11,0,4,0,6,10,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153541 : Forces 14 118 14 [1,7,11,13,4,0,6,10,12,9,0,3,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step153542 : Forces 14 118 14 [1,7,11,0,4,13,6,10,12,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step153543 : Forces 14 118 14 [1,7,11,0,4,0,6,10,12,9,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step119325 : Forces 14 118 13 [1,7,11,0,4,0,6,10,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step153540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153541⟩, True.intro⟩, step153542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119326 : Forces 14 118 13 [1,7,11,0,4,0,6,10,0,9,12,3,2] [] Required := by
  refine priced 4 [(1,p 0x15252812938f1cc5162906)] ?_
  decide +kernel

theorem step72249 : Forces 14 118 12 [1,7,11,0,4,0,6,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step119322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119323⟩, True.intro⟩, step119324⟩, True.intro⟩, True.intro⟩, step119325⟩, True.intro⟩, step119326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72250 : Forces 14 118 12 [1,7,0,11,4,0,6,10,0,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step119327 : Forces 14 118 13 [1,7,0,0,4,11,6,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step153544 : Forces 14 118 14 [1,7,12,0,4,11,6,10,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153545 : Forces 14 118 14 [1,7,12,13,4,11,6,10,0,9,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step153546 : Forces 14 118 14 [1,7,12,0,4,11,6,10,13,9,0,3,2] [] Required := by
  refine priced 9999 [(625,p 0x366ad435691ab40c59c88e41862083102),(208,p 0x1b356a162106)] ?_
  decide +kernel

theorem step153547 : Forces 14 118 14 [1,7,12,0,4,11,6,10,0,9,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step119328 : Forces 14 118 13 [1,7,12,0,4,11,6,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step153544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153546⟩, True.intro⟩, step153547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119329 : Forces 14 118 13 [1,7,0,12,4,11,6,10,0,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step119330 : Forces 14 118 13 [1,7,0,0,4,11,6,10,12,9,0,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step119331 : Forces 14 118 13 [1,7,0,0,4,11,6,10,0,9,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step72251 : Forces 14 118 12 [1,7,0,0,4,11,6,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step119327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119328⟩, step119329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119330⟩, True.intro⟩, step119331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72252 : Forces 14 118 12 [1,7,0,0,4,0,6,10,11,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0992628f2c518828c2)] ?_
  decide +kernel

theorem step72253 : Forces 14 118 12 [1,7,0,0,4,0,6,10,0,9,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step38165 : Forces 14 118 11 [1,7,0,0,4,0,6,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step72248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72249⟩, step72250⟩, True.intro⟩, step72251⟩, True.intro⟩, True.intro⟩, step72252⟩, True.intro⟩, step72253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72254 : Forces 14 118 12 [1,7,0,0,4,0,6,0,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step72255 : Forces 14 118 12 [1,7,11,0,4,0,6,0,10,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step72256 : Forces 14 118 12 [1,7,0,11,4,0,6,0,10,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step72257 : Forces 14 118 12 [1,7,0,0,4,11,6,0,10,9,0,3,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad435692a520e250612828f2c518828c2),(454,p 0x366ad435692a520e250610828f2c518828c2),(455,p 0x6cb5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step72258 : Forces 14 118 12 [1,7,0,0,4,0,6,11,10,9,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step72259 : Forces 14 118 12 [1,7,0,0,4,0,6,0,10,9,11,3,2] [] Required := by
  refine priced 13 [(1,p 0x5ca41c990628f34518828c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step38166 : Forces 14 118 11 [1,7,0,0,4,0,6,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step72254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72255⟩, step72256⟩, True.intro⟩, step72257⟩, True.intro⟩, step72258⟩, True.intro⟩, True.intro⟩, step72259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38167 : Forces 14 118 11 [1,7,0,0,4,0,6,0,0,9,10,3,2] [] Required := by
  refine priced 9998 [(526,p 0x1b5ca41c990628f2c518828c2),(263,p 0x1954941c890628f2c518828c2),(790,p 0x154c841c78e628b1c318818c2),(526,p 0x21081218c6)] ?_
  decide +kernel

theorem step20546 : Forces 14 118 10 [1,7,0,0,4,0,6,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step38161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38162⟩, step38163⟩, True.intro⟩, step38164⟩, True.intro⟩, step38165⟩, step38166⟩, True.intro⟩, step38167⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
