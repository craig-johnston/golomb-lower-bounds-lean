import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9562 : Forces 16 158 12 [1,3,0,0,0,8,0,10,0,0,6,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167d92d282e51cc4cf34618830c2),(4,p 0x3e7b166d92d282a49cc44f34518828c2),(4,p 0x3e63165d729282641cc3cb24418820c2),(2,p 0x63185494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step9563 : Forces 16 158 12 [1,3,11,0,0,8,0,10,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step15366 : Forces 16 158 13 [1,3,0,11,0,8,0,10,0,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3ec96941728e626394834618830c2),(4,p 0x1f3d8b36c96941524e622394834518828c2),(4,p 0x1f318b2eb94941320e61e294824418820c2),(2,p 0xc630a92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step15367 : Forces 16 158 13 [1,3,12,11,0,8,0,10,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step15368 : Forces 16 158 13 [1,3,0,11,12,8,0,10,0,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(34,p 0xf9ec59f64b4a0b94730939441c83c718838c2),(326,p 0xf9ec59f64b4a0b94730939439c834618830c2),(34,p 0xf9ec59b64b4a0a92730939439c834618830c2),(411,p 0xf9ec59b64b4a0a92730839439c834518828c2),(34,p 0xf9ec5995cb4a0a92730839439c834518828c2),(120,p 0x63185d325282239cc24418820c2)] ?_
  decide +kernel

theorem step19155 : Forces 16 158 14 [1,3,0,11,0,8,12,10,0,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f64b4a05a4e292626394834618830c2),(4,p 0xf9ec59b64b4a0524e252622394834518828c2),(4,p 0x7cc62cbae525025271e294824418820c2),(2,p 0x63185494a4294a1c318818c2)] ?_
  decide +kernel

theorem step19156 : Forces 16 158 14 [1,3,13,11,0,8,12,10,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19157 : Forces 16 158 14 [1,3,0,11,13,8,12,10,0,0,6,0,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e7b167d92d2816938a4984a4a34618830c2),(4,p 0x1f3d8b36c96940a49c4a4c34518828c2),(4,p 0xf98c5975ca4a04a4e24418820c2),(2,p 0x318c2a4a521c318818c2)] ?_
  decide +kernel

theorem step23019 : Forces 16 158 16 [1,3,0,11,0,8,12,10,13,0,6,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step23020 : Forces 16 158 16 [1,3,15,11,0,8,12,10,13,0,6,0,9,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step23021 : Forces 16 158 16 [1,3,0,11,15,8,12,10,13,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step23022 : Forces 16 158 16 [1,3,0,11,0,8,12,10,13,15,6,0,9,5,2] [] Required := by
  refine priced 9999 [(533,p 0x7cf62c7b14318926414834618830c2),(267,p 0x3e7b16318a1e314824418820c2),(667,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step23023 : Forces 16 158 16 [1,3,0,11,0,8,12,10,13,0,6,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 35 ?_
  decide +kernel

theorem step21124 : Forces 16 158 15 [1,3,0,11,0,8,12,10,13,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step23019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23020⟩, True.intro⟩, step23021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23022⟩, True.intro⟩, step23023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19158 : Forces 16 158 14 [1,3,0,11,0,8,12,10,13,0,6,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step21124
  decide +kernel

theorem step19159 : Forces 16 158 14 [1,3,0,11,0,8,12,10,0,13,6,0,9,5,2] [] Required := by
  refine priced 9998 [(645,p 0x7cf62c7b1464b4a05a4e292622414834618830c2),(161,p 0x7cf62c63145cb4a04a4e25261e314824418820c2),(162,p 0x18c6094a4294a1c318818c2),(806,p 0x94a418c6)] ?_
  decide +kernel

theorem step19160 : Forces 16 158 14 [1,3,0,11,0,8,12,10,0,0,6,13,9,5,2] [] Required := by
  refine collision 6 8 11 13 22 ?_
  decide +kernel

theorem step15369 : Forces 16 158 13 [1,3,0,11,0,8,12,10,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19156⟩, True.intro⟩, step19157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19158⟩, step19159⟩, True.intro⟩, step19160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19161 : Forces 16 158 14 [1,3,0,11,0,8,0,10,12,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19162 : Forces 16 158 14 [1,3,13,11,0,8,0,10,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19163 : Forces 16 158 14 [1,3,0,11,13,8,0,10,12,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(388,p 0x7cf62cf98a48b520b94730939439c834618830c2),(232,p 0x7cf62cd98a48b520a92730939439c834618830c2),(233,p 0x7cf62cc98a48b520a92730839439c834518828c2),(77,p 0x631854a52439ce1c318818c2)] ?_
  decide +kernel

theorem step23024 : Forces 16 158 16 [1,3,0,11,0,8,13,10,12,0,6,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step23025 : Forces 16 158 16 [1,3,15,11,0,8,13,10,12,0,6,0,9,5,2] [] Required := by
  refine priced 8 [(1,p 0x1f358b2e5a9229481e3148),(1,p 0xc98c59729491a2948)] ?_
  decide +kernel

theorem step23026 : Forces 16 158 16 [1,3,0,11,15,8,13,10,12,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step23027 : Forces 16 158 16 [1,3,0,11,0,8,13,10,12,15,6,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step23028 : Forces 16 158 16 [1,3,0,11,0,8,13,10,12,0,6,15,9,5,2] [] Required := by
  refine collision 5 8 11 15 31 ?_
  decide +kernel

theorem step21125 : Forces 16 158 15 [1,3,0,11,0,8,13,10,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step23024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23025⟩, True.intro⟩, step23026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23027⟩, True.intro⟩, step23028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19164 : Forces 16 158 14 [1,3,0,11,0,8,13,10,12,0,6,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step21125
  decide +kernel

theorem step19165 : Forces 16 158 14 [1,3,0,11,0,8,0,10,12,13,6,0,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x3e7b163d8a18c49728e622394834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step19166 : Forces 16 158 14 [1,3,0,11,0,8,0,10,12,0,6,13,9,5,2] [] Required := by
  refine collision 7 9 11 13 22 ?_
  decide +kernel

theorem step15370 : Forces 16 158 13 [1,3,0,11,0,8,0,10,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19162⟩, True.intro⟩, step19163⟩, True.intro⟩, step19164⟩, True.intro⟩, True.intro⟩, step19165⟩, True.intro⟩, step19166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15371 : Forces 16 158 13 [1,3,0,11,0,8,0,10,0,12,6,0,9,5,2] [] Required := by
  refine priced 42 [(3,p 0xf9ec58f628c96941728e622394834618830c2),(1,p 0x6cc62cb94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step15372 : Forces 16 158 13 [1,3,0,11,0,8,0,10,0,0,6,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3ec96941728e626394834618830c2),(4,p 0x36c96941524e622394834518828c2),(4,p 0x2eb94941320e61e294824418820c2),(2,p 0xa92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step9564 : Forces 16 158 12 [1,3,0,11,0,8,0,10,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15367⟩, True.intro⟩, step15368⟩, True.intro⟩, step15369⟩, True.intro⟩, step15370⟩, step15371⟩, True.intro⟩, step15372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9565 : Forces 16 158 12 [1,3,0,0,11,8,0,10,0,0,6,0,9,5,2] [] Required := by
  refine priced 99 [(5,p 0x1f3d8b3ec96941728e612728f34618830c2),(1,p 0x1f3d8b36c96941524e612728f34618830c2),(2,p 0x1f3d8b32b96941324e610728d2c518828c2),(2,p 0xc98c5974c94a088e73091c318818c2),(1,p 0x631855325280e73891c318818c2)] ?_
  decide +kernel

theorem step9566 : Forces 16 158 12 [1,3,0,0,0,8,11,10,0,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(122,p 0x1f3d8b3ec96940b49c5a4c4d134618830c2),(122,p 0x1f3d8b36b96940a49c4a4c44f2c518828c2),(244,p 0x1f3d8b32b96940a49c4a4c44f2c518828c2),(488,p 0x1f3d8b32b96940a49c4a4c44f2c418820c2),(609,p 0x318c2e4a522c91c318818c2)] ?_
  decide +kernel

theorem step15373 : Forces 16 158 13 [1,3,0,0,0,8,0,10,11,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step15374 : Forces 16 158 13 [1,3,12,0,0,8,0,10,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step19167 : Forces 16 158 14 [1,3,0,12,0,8,0,10,11,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19168 : Forces 16 158 14 [1,3,13,12,0,8,0,10,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19169 : Forces 16 158 14 [1,3,0,12,13,8,0,10,11,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step19170 : Forces 16 158 14 [1,3,0,12,0,8,13,10,11,0,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step19171 : Forces 16 158 14 [1,3,0,12,0,8,0,10,11,13,6,0,9,5,2] [] Required := by
  refine priced 10005 [(230,p 0x7cf62c7b14358918c4172ce626414834618830c2),(345,p 0x3e7b163d8a18c49728e626394834618830c2),(345,p 0xf9ac59320e61a314824418820c2),(344,p 0x739c294a1c318818c2)] ?_
  decide +kernel

theorem step19172 : Forces 16 158 14 [1,3,0,12,0,8,0,10,11,0,6,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step15375 : Forces 16 158 13 [1,3,0,12,0,8,0,10,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19168⟩, True.intro⟩, step19169⟩, True.intro⟩, step19170⟩, True.intro⟩, True.intro⟩, step19171⟩, True.intro⟩, step19172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15376 : Forces 16 158 13 [1,3,0,0,12,8,0,10,11,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(268,p 0xf9ec59f314916a41728e612728f34618830c2),(403,p 0xf9ec59d314916a41724e612728f34618830c2),(134,p 0xf9ec5992d4916a41324e610728d2c418820c2),(135,p 0xc98c58b52888e73091c318818c2),(201,p 0x6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step15377 : Forces 16 158 13 [1,3,0,0,0,8,12,10,11,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(272,p 0xf9ec59f314916a40b51c5a8c4d134618830c2),(136,p 0x7cf62cc96a48b520528e44f2c518828c2),(136,p 0x7cf62cc96a48b520528e44d24418820c2),(612,p 0x3e6b165cb52452903cd24418820c2),(341,p 0xc6305a943491c318818c2)] ?_
  decide +kernel

theorem step15378 : Forces 16 158 13 [1,3,0,0,0,8,0,10,11,12,6,0,9,5,2] [] Required := by
  refine priced 10004 [(333,p 0xf9ec58f6286b1231882e59cc4cf34618830c2),(334,p 0x7cf62c7b1431892e51cc4cf34618830c2),(166,p 0x318c2239cc2c91c318818c2),(500,p 0xc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step15379 : Forces 16 158 13 [1,3,0,0,0,8,0,10,11,0,6,12,9,5,2] [] Required := by
  refine collision 7 9 11 13 21 ?_
  decide +kernel

theorem step9567 : Forces 16 158 12 [1,3,0,0,0,8,0,10,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15374⟩, step15375⟩, step15376⟩, True.intro⟩, step15377⟩, True.intro⟩, True.intro⟩, step15378⟩, True.intro⟩, step15379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9568 : Forces 16 158 12 [1,3,0,0,0,8,0,10,0,11,6,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x1f3d8b1ec5192d282e51cc44f34618830c2),(370,p 0x18c61525282239cc2c91c318818c2)] ?_
  decide +kernel

theorem step9569 : Forces 16 158 12 [1,3,0,0,0,8,0,10,0,0,6,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7d92d282e51cc4cf34618830c2),(4,p 0x6d92d282a49cc44f34518828c2),(4,p 0x5d729282641cc3cb24418820c2),(2,p 0x5494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step4412 : Forces 16 158 11 [1,3,0,0,0,8,0,10,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step9562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9563⟩, step9564⟩, step9565⟩, True.intro⟩, step9566⟩, True.intro⟩, step9567⟩, step9568⟩, True.intro⟩, step9569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9570 : Forces 16 158 12 [1,3,0,0,0,8,0,0,10,0,6,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step9571 : Forces 16 158 12 [1,3,11,0,0,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step15380 : Forces 16 158 13 [1,3,0,11,0,8,0,0,10,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step15381 : Forces 16 158 13 [1,3,12,11,0,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step15382 : Forces 16 158 13 [1,3,0,11,12,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 68 [(3,p 0xf9ec59f31492eb94730939439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834518828c2),(1,p 0xf9cc5972d492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step19173 : Forces 16 158 14 [1,3,0,11,0,8,12,0,10,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19174 : Forces 16 158 14 [1,3,13,11,0,8,12,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19175 : Forces 16 158 14 [1,3,0,11,13,8,12,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step23029 : Forces 16 158 16 [1,3,0,11,0,8,12,13,10,0,6,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step23030 : Forces 16 158 16 [1,3,15,11,0,8,12,13,10,0,6,0,9,5,2] [] Required := by
  refine priced 8 [(1,p 0x1f358b2e5a9229481e3148),(1,p 0xc98c59729491a2948)] ?_
  decide +kernel

theorem step23031 : Forces 16 158 16 [1,3,0,11,15,8,12,13,10,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step23032 : Forces 16 158 16 [1,3,0,11,0,8,12,13,10,15,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step23033 : Forces 16 158 16 [1,3,0,11,0,8,12,13,10,0,6,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 35 ?_
  decide +kernel

theorem step21126 : Forces 16 158 15 [1,3,0,11,0,8,12,13,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step23029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23030⟩, True.intro⟩, step23031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23032⟩, True.intro⟩, step23033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19176 : Forces 16 158 14 [1,3,0,11,0,8,12,13,10,0,6,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step21126
  decide +kernel

theorem step19177 : Forces 16 158 14 [1,3,0,11,0,8,12,0,10,13,6,0,9,5,2] [] Required := by
  refine priced 10002 [(714,p 0x7cf62c7b1431892e5a0e290622394834618830c2),(80,p 0x3e7b16318a2e4a0e25061e314824418820c2),(317,p 0x8420294a1c318818c2),(476,p 0x4210)] ?_
  decide +kernel

theorem step19178 : Forces 16 158 14 [1,3,0,11,0,8,12,0,10,0,6,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step15383 : Forces 16 158 13 [1,3,0,11,0,8,12,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19174⟩, True.intro⟩, step19175⟩, True.intro⟩, True.intro⟩, step19176⟩, True.intro⟩, step19177⟩, True.intro⟩, step19178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19179 : Forces 16 158 14 [1,3,0,11,0,8,0,12,10,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19180 : Forces 16 158 14 [1,3,13,11,0,8,0,12,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19181 : Forces 16 158 14 [1,3,0,11,13,8,0,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(388,p 0x7cf62cf98a48b520b94730939439c834618830c2),(232,p 0x7cf62cd98a48b520a92730939439c834618830c2),(233,p 0x7cf62cc98a48b520a92730839439c834518828c2),(77,p 0x631854a52439ce1c318818c2)] ?_
  decide +kernel

theorem step23034 : Forces 16 158 16 [1,3,0,11,0,8,13,12,10,0,6,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step23035 : Forces 16 158 16 [1,3,15,11,0,8,13,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 8 [(1,p 0x1f358b2e5a9229481e3148),(1,p 0xc98c59729491a2948)] ?_
  decide +kernel

theorem step23036 : Forces 16 158 16 [1,3,0,11,15,8,13,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(435,p 0xf9ec59f314916a40b51c528c34618830c2),(217,p 0x7cf62cd98a48b520528e34618830c2),(218,p 0x7cf62cc96a48b520528e34518828c2)] ?_
  decide +kernel

theorem step23037 : Forces 16 158 16 [1,3,0,11,0,8,13,12,10,15,6,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step23038 : Forces 16 158 16 [1,3,0,11,0,8,13,12,10,0,6,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 35 ?_
  decide +kernel

theorem step21127 : Forces 16 158 15 [1,3,0,11,0,8,13,12,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step23034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23035⟩, True.intro⟩, step23036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23037⟩, True.intro⟩, step23038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19182 : Forces 16 158 14 [1,3,0,11,0,8,13,12,10,0,6,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step21127
  decide +kernel

theorem step19183 : Forces 16 158 14 [1,3,0,11,0,8,0,12,10,13,6,0,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x3e7b163d8a18c49728e622394834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step19184 : Forces 16 158 14 [1,3,0,11,0,8,0,12,10,0,6,13,9,5,2] [] Required := by
  refine collision 7 9 11 13 22 ?_
  decide +kernel

theorem step15384 : Forces 16 158 13 [1,3,0,11,0,8,0,12,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19180⟩, True.intro⟩, step19181⟩, True.intro⟩, step19182⟩, True.intro⟩, True.intro⟩, step19183⟩, True.intro⟩, step19184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15385 : Forces 16 158 13 [1,3,0,11,0,8,0,0,10,12,6,0,9,5,2] [] Required := by
  refine priced 10002 [(175,p 0xf9ec58f6286b125d72ce626394834618830c2),(351,p 0xf9ec58f6286b125d72ce622394834618830c2),(176,p 0xf9ec58f62863125d728e622394834618830c2),(175,p 0x3263164d11ce61a294824418820c2),(176,p 0x133c7398294a1c318818c2)] ?_
  decide +kernel

theorem step15386 : Forces 16 158 13 [1,3,0,11,0,8,0,0,10,0,6,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step9572 : Forces 16 158 12 [1,3,0,11,0,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15381⟩, True.intro⟩, step15382⟩, True.intro⟩, step15383⟩, step15384⟩, True.intro⟩, step15385⟩, True.intro⟩, step15386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9573 : Forces 16 158 12 [1,3,0,0,11,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(435,p 0x1f3d8b3e62925d728e612728f34618830c2),(261,p 0x1f3d8b3662925d524e612728f34618830c2),(87,p 0x1f3d8b325a925d324e610728d2c418820c2),(347,p 0x3263162d4a2678e73091c318818c2)] ?_
  decide +kernel

theorem step15387 : Forces 16 158 13 [1,3,0,0,0,8,11,0,10,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step15388 : Forces 16 158 13 [1,3,12,0,0,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step19185 : Forces 16 158 14 [1,3,0,12,0,8,11,0,10,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19186 : Forces 16 158 14 [1,3,13,12,0,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19187 : Forces 16 158 14 [1,3,0,12,13,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step23039 : Forces 16 158 16 [1,3,0,12,0,8,11,13,10,0,6,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step23040 : Forces 16 158 16 [1,3,15,12,0,8,11,13,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step23041 : Forces 16 158 16 [1,3,0,12,15,8,11,13,10,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step25867 : Forces 16 158 18 [1,3,0,12,0,8,11,13,10,15,6,0,9,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25868 : Forces 16 158 18 [1,3,17,12,0,8,11,13,10,15,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step25869 : Forces 16 158 18 [1,3,0,12,17,8,11,13,10,15,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step25870 : Forces 16 158 18 [1,3,0,12,0,8,11,13,10,15,6,17,9,5,2] [] Required := by
  refine collision 8 11 11 14 31 ?_
  decide +kernel

theorem step24862 : Forces 16 158 17 [1,3,0,12,0,8,11,13,10,15,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25868⟩, True.intro⟩, step25869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23042 : Forces 16 158 16 [1,3,0,12,0,8,11,13,10,15,6,0,9,5,2] [] Required := by
  refine advance 12 15 ?_ step24862
  decide +kernel

theorem step23043 : Forces 16 158 16 [1,3,0,12,0,8,11,13,10,0,6,15,9,5,2] [] Required := by
  refine collision 6 8 11 13 24 ?_
  decide +kernel

theorem step21128 : Forces 16 158 15 [1,3,0,12,0,8,11,13,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step23039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23040⟩, True.intro⟩, step23041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23042⟩, True.intro⟩, step23043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19188 : Forces 16 158 14 [1,3,0,12,0,8,11,13,10,0,6,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step21128
  decide +kernel

theorem step19189 : Forces 16 158 14 [1,3,0,12,0,8,11,0,10,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step19190 : Forces 16 158 14 [1,3,0,12,0,8,11,0,10,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step15389 : Forces 16 158 13 [1,3,0,12,0,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19186⟩, True.intro⟩, step19187⟩, True.intro⟩, True.intro⟩, step19188⟩, True.intro⟩, step19189⟩, True.intro⟩, step19190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15390 : Forces 16 158 13 [1,3,0,0,12,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 5001 [(294,p 0xf9ec59f31492e5a0e290612828f34618830c2),(59,p 0xf9ec5992d492e4a0e250610828f2c518828c2),(59,p 0xf9ec5972d492a4a0e250610828d2c418820c2),(176,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step19191 : Forces 16 158 14 [1,3,0,0,0,8,11,12,10,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a40b51c528c4cf34618830c2),(4,p 0x7cf62cd98a48b520528e44f34518828c2),(4,p 0x3e63165cb52452903cb24418820c2),(2,p 0xc63052942c91c318818c2)] ?_
  decide +kernel

theorem step19192 : Forces 16 158 14 [1,3,13,0,0,8,11,12,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19193 : Forces 16 158 14 [1,3,0,13,0,8,11,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf98a48b5205a8e2d4626414834618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(848,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xb528294a1c318818c2)] ?_
  decide +kernel

theorem step19194 : Forces 16 158 14 [1,3,0,0,13,8,11,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x3e7b167cc5245a902d4714a30f34618830c2),(1,p 0x1f3d8b3662922d4814a38f34518828c2),(1,p 0x318c14a5091c318818c2)] ?_
  decide +kernel

theorem step19195 : Forces 16 158 14 [1,3,0,0,0,8,11,12,10,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step19196 : Forces 16 158 14 [1,3,0,0,0,8,11,12,10,0,6,13,9,5,2] [] Required := by
  refine collision 7 9 11 13 22 ?_
  decide +kernel

theorem step15391 : Forces 16 158 13 [1,3,0,0,0,8,11,12,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19192⟩, step19193⟩, step19194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19195⟩, True.intro⟩, step19196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15392 : Forces 16 158 13 [1,3,0,0,0,8,11,0,10,12,6,0,9,5,2] [] Required := by
  refine priced 9999 [(215,p 0xf9ec58f6287b1264b41c5a0c4d134618830c2),(430,p 0xf9ec58f62863125cb41c520c4cf34618830c2),(108,p 0x318c26420e2c91c318818c2),(645,p 0xc63042102c91c318818c2)] ?_
  decide +kernel

theorem step15393 : Forces 16 158 13 [1,3,0,0,0,8,11,0,10,0,6,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step9574 : Forces 16 158 12 [1,3,0,0,0,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15388⟩, step15389⟩, step15390⟩, True.intro⟩, True.intro⟩, step15391⟩, True.intro⟩, step15392⟩, True.intro⟩, step15393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15394 : Forces 16 158 13 [1,3,0,0,0,8,0,11,10,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step15395 : Forces 16 158 13 [1,3,12,0,0,8,0,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step19197 : Forces 16 158 14 [1,3,0,12,0,8,0,11,10,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19198 : Forces 16 158 14 [1,3,13,12,0,8,0,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19199 : Forces 16 158 14 [1,3,0,12,13,8,0,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step19200 : Forces 16 158 14 [1,3,0,12,0,8,13,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step19201 : Forces 16 158 14 [1,3,0,12,0,8,0,11,10,13,6,0,9,5,2] [] Required := by
  refine priced 10005 [(230,p 0x7cf62c7b14358918c4172ce626414834618830c2),(345,p 0x3e7b163d8a18c49728e626394834618830c2),(345,p 0xf9ac59320e61a314824418820c2),(344,p 0x739c294a1c318818c2)] ?_
  decide +kernel

theorem step19202 : Forces 16 158 14 [1,3,0,12,0,8,0,11,10,0,6,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step15396 : Forces 16 158 13 [1,3,0,12,0,8,0,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19198⟩, True.intro⟩, step19199⟩, True.intro⟩, step19200⟩, True.intro⟩, True.intro⟩, step19201⟩, True.intro⟩, step19202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15397 : Forces 16 158 13 [1,3,0,0,12,8,0,11,10,0,6,0,9,5,2] [] Required := by
  refine priced 61 [(3,p 0xf9ec59f314916a41728e612728f34618830c2),(1,p 0xf9ec59b314916a41524e612728f34618830c2),(1,p 0xf9ec5992d4916a41324e610728d2c418820c2),(1,p 0x18c60a52878e73091c318818c2),(1,p 0x6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step15398 : Forces 16 158 13 [1,3,0,0,0,8,12,11,10,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(148,p 0xf9ec59f314916a40b51c5a8c4d134618830c2),(445,p 0x7cf62cc96a48b520528e44f2c518828c2),(296,p 0x3e7b165cb5245a903cd24418820c2),(222,p 0x3e6b165cb5245a903cd24418820c2),(370,p 0x318c2e52923491c318818c2)] ?_
  decide +kernel

theorem step15399 : Forces 16 158 13 [1,3,0,0,0,8,0,11,10,12,6,0,9,5,2] [] Required := by
  refine priced 10004 [(333,p 0xf9ec58f6286b1231882e59cc4cf34618830c2),(334,p 0x7cf62c7b1431892e51cc4cf34618830c2),(166,p 0x318c2239cc2c91c318818c2),(500,p 0xc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step15400 : Forces 16 158 13 [1,3,0,0,0,8,0,11,10,0,6,12,9,5,2] [] Required := by
  refine collision 7 9 11 13 21 ?_
  decide +kernel

theorem step9575 : Forces 16 158 12 [1,3,0,0,0,8,0,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15395⟩, step15396⟩, step15397⟩, True.intro⟩, step15398⟩, True.intro⟩, True.intro⟩, step15399⟩, True.intro⟩, step15400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9576 : Forces 16 158 12 [1,3,0,0,0,8,0,0,10,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(256,p 0x1f3d8b1ec50f624cae59cc4d134618830c2),(385,p 0x1f3d8b1ec50c624bae51cc4cf34618830c2),(128,p 0xc63099e39cc2c91c318818c2),(513,p 0x318c2239ce2c91c318818c2),(128,p 0x2239ce2c91c318818c2),(257,p 0x739c2108)] ?_
  decide +kernel

theorem step9577 : Forces 16 158 12 [1,3,0,0,0,8,0,0,10,0,6,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524bae51cc4cf34618830c2),(4,p 0x6cc524baa49cc44f34518828c2),(4,p 0x5cb524aa641cc3cb24418820c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step4413 : Forces 16 158 11 [1,3,0,0,0,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step9570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9571⟩, step9572⟩, step9573⟩, True.intro⟩, step9574⟩, step9575⟩, True.intro⟩, step9576⟩, True.intro⟩, step9577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4414 : Forces 16 158 11 [1,3,0,0,0,8,0,0,0,10,6,0,9,5,2] [] Required := by
  refine collision 9 11 12 15 16 ?_
  decide +kernel

theorem step4415 : Forces 16 158 11 [1,3,0,0,0,8,0,0,0,0,6,10,9,5,2] [] Required := by
  refine collision 10 12 12 15 16 ?_
  decide +kernel

theorem step1689 : Forces 16 158 10 [1,3,0,0,0,0,8,0,0,0,6,0,0,5,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7cf62cfb2b9683954cf34618830c2),(4,p 0x1f7cf62cdb2b94839344f34518828c2),(4,p 0x1f7cc62cbaea9283913cb24418820c2),(2,p 0x1f318c2a990840d2c91c318818c2)] ?_
  decide +kernel

end Pure16L158
