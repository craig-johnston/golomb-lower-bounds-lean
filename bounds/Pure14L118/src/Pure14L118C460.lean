import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32309 : Forces 14 118 11 [1,3,0,0,8,0,6,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step32310 : Forces 14 118 11 [1,3,10,0,8,0,6,9,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2ea9294863182108)] ?_
  decide +kernel

theorem step60468 : Forces 14 118 12 [1,3,0,10,8,0,6,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step60469 : Forces 14 118 12 [1,3,11,10,8,0,6,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step104242 : Forces 14 118 13 [1,3,0,10,8,11,6,9,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step104243 : Forces 14 118 13 [1,3,12,10,8,11,6,9,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step104244 : Forces 14 118 13 [1,3,0,10,8,11,6,9,12,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x36d98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step144196 : Forces 14 118 14 [1,3,0,10,8,11,6,9,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144197 : Forces 14 118 14 [1,3,13,10,8,11,6,9,0,12,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step144198 : Forces 14 118 14 [1,3,0,10,8,11,6,9,13,12,0,5,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step144199 : Forces 14 118 14 [1,3,0,10,8,11,6,9,0,12,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step104245 : Forces 14 118 13 [1,3,0,10,8,11,6,9,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step144196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144198⟩, True.intro⟩, step144199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104246 : Forces 14 118 13 [1,3,0,10,8,11,6,9,0,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60470 : Forces 14 118 12 [1,3,0,10,8,11,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step104242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104244⟩, step104245⟩, step104246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104247 : Forces 14 118 13 [1,3,0,10,8,0,6,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step104248 : Forces 14 118 13 [1,3,12,10,8,0,6,9,11,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step104249 : Forces 14 118 13 [1,3,0,10,8,12,6,9,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step104250 : Forces 14 118 13 [1,3,0,10,8,0,6,9,11,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step144200 : Forces 14 118 14 [1,3,0,10,8,0,6,9,11,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144201 : Forces 14 118 14 [1,3,13,10,8,0,6,9,11,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144202 : Forces 14 118 14 [1,3,0,10,8,13,6,9,11,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step144203 : Forces 14 118 14 [1,3,0,10,8,0,6,9,11,13,12,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step104251 : Forces 14 118 13 [1,3,0,10,8,0,6,9,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step144200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144201⟩, True.intro⟩, True.intro⟩, step144202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60471 : Forces 14 118 12 [1,3,0,10,8,0,6,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step104247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104248⟩, True.intro⟩, True.intro⟩, step104249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104250⟩, step104251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104252 : Forces 14 118 13 [1,3,0,10,8,0,6,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104253 : Forces 14 118 13 [1,3,12,10,8,0,6,9,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step104254 : Forces 14 118 13 [1,3,0,10,8,12,6,9,0,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step104255 : Forces 14 118 13 [1,3,0,10,8,0,6,9,12,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step144204 : Forces 14 118 14 [1,3,0,10,8,0,6,9,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step144205 : Forces 14 118 14 [1,3,13,10,8,0,6,9,0,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144206 : Forces 14 118 14 [1,3,0,10,8,13,6,9,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step144207 : Forces 14 118 14 [1,3,0,10,8,0,6,9,13,11,12,5,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step104256 : Forces 14 118 13 [1,3,0,10,8,0,6,9,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step144204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144205⟩, True.intro⟩, True.intro⟩, step144206⟩, True.intro⟩, True.intro⟩, step144207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60472 : Forces 14 118 12 [1,3,0,10,8,0,6,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step104252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104253⟩, True.intro⟩, True.intro⟩, step104254⟩, True.intro⟩, True.intro⟩, step104255⟩, True.intro⟩, step104256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60473 : Forces 14 118 12 [1,3,0,10,8,0,6,9,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32311 : Forces 14 118 11 [1,3,0,10,8,0,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60469⟩, True.intro⟩, True.intro⟩, step60470⟩, True.intro⟩, True.intro⟩, step60471⟩, step60472⟩, step60473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60474 : Forces 14 118 12 [1,3,0,0,8,10,6,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step60475 : Forces 14 118 12 [1,3,11,0,8,10,6,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step104257 : Forces 14 118 13 [1,3,0,11,8,10,6,9,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step104258 : Forces 14 118 13 [1,3,12,11,8,10,6,9,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step104259 : Forces 14 118 13 [1,3,0,11,8,10,6,9,12,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x36d98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step144208 : Forces 14 118 14 [1,3,0,11,8,10,6,9,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144209 : Forces 14 118 14 [1,3,13,11,8,10,6,9,0,12,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step144210 : Forces 14 118 14 [1,3,0,11,8,10,6,9,13,12,0,5,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step144211 : Forces 14 118 14 [1,3,0,11,8,10,6,9,0,12,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step104260 : Forces 14 118 13 [1,3,0,11,8,10,6,9,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step144208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144210⟩, True.intro⟩, step144211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104261 : Forces 14 118 13 [1,3,0,11,8,10,6,9,0,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60476 : Forces 14 118 12 [1,3,0,11,8,10,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step104257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104259⟩, step104260⟩, step104261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104262 : Forces 14 118 13 [1,3,0,0,8,10,6,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step104263 : Forces 14 118 13 [1,3,12,0,8,10,6,9,11,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step104264 : Forces 14 118 13 [1,3,0,12,8,10,6,9,11,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step144212 : Forces 14 118 14 [1,3,0,0,8,10,6,9,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step144213 : Forces 14 118 14 [1,3,13,0,8,10,6,9,11,12,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step144214 : Forces 14 118 14 [1,3,0,13,8,10,6,9,11,12,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step144215 : Forces 14 118 14 [1,3,0,0,8,10,6,9,11,12,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step104265 : Forces 14 118 13 [1,3,0,0,8,10,6,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step144212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144213⟩, step144214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104266 : Forces 14 118 13 [1,3,0,0,8,10,6,9,11,0,12,5,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48d1c318818c2)] ?_
  decide +kernel

theorem step60477 : Forces 14 118 12 [1,3,0,0,8,10,6,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step104262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104263⟩, step104264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104265⟩, step104266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104267 : Forces 14 118 13 [1,3,0,0,8,10,6,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step104268 : Forces 14 118 13 [1,3,12,0,8,10,6,9,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step144216 : Forces 14 118 14 [1,3,0,12,8,10,6,9,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144217 : Forces 14 118 14 [1,3,13,12,8,10,6,9,0,11,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step144218 : Forces 14 118 14 [1,3,0,12,8,10,6,9,13,11,0,5,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step144219 : Forces 14 118 14 [1,3,0,12,8,10,6,9,0,11,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104269 : Forces 14 118 13 [1,3,0,12,8,10,6,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step144216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144218⟩, True.intro⟩, step144219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144220 : Forces 14 118 14 [1,3,0,0,8,10,6,9,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step144221 : Forces 14 118 14 [1,3,13,0,8,10,6,9,12,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step144222 : Forces 14 118 14 [1,3,0,13,8,10,6,9,12,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step144223 : Forces 14 118 14 [1,3,0,0,8,10,6,9,12,11,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step104270 : Forces 14 118 13 [1,3,0,0,8,10,6,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step144220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144221⟩, step144222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104271 : Forces 14 118 13 [1,3,0,0,8,10,6,9,0,11,12,5,2] [] Required := by
  refine priced 4 [(1,p 0x15252812938d24318818c2)] ?_
  decide +kernel

theorem step60478 : Forces 14 118 12 [1,3,0,0,8,10,6,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step104267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104268⟩, step104269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104270⟩, True.intro⟩, step104271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60479 : Forces 14 118 12 [1,3,0,0,8,10,6,9,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32312 : Forces 14 118 11 [1,3,0,0,8,10,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60475⟩, step60476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60477⟩, step60478⟩, step60479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60480 : Forces 14 118 12 [1,3,0,0,8,0,6,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step60481 : Forces 14 118 12 [1,3,11,0,8,0,6,9,10,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step60482 : Forces 14 118 12 [1,3,0,11,8,0,6,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step60483 : Forces 14 118 12 [1,3,0,0,8,11,6,9,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step104272 : Forces 14 118 13 [1,3,0,0,8,0,6,9,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step104273 : Forces 14 118 13 [1,3,12,0,8,0,6,9,10,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step104274 : Forces 14 118 13 [1,3,0,12,8,0,6,9,10,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step144224 : Forces 14 118 14 [1,3,0,0,8,12,6,9,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step166280 : Forces 14 118 15 [1,3,13,0,8,12,6,9,10,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step166281 : Forces 14 118 15 [1,3,13,14,8,12,6,9,10,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step166282 : Forces 14 118 15 [1,3,13,0,8,12,6,9,10,11,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step144225 : Forces 14 118 14 [1,3,13,0,8,12,6,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step166280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144226 : Forces 14 118 14 [1,3,0,13,8,12,6,9,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step144227 : Forces 14 118 14 [1,3,0,0,8,12,6,9,10,11,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104275 : Forces 14 118 13 [1,3,0,0,8,12,6,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step144224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144225⟩, step144226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104276 : Forces 14 118 13 [1,3,0,0,8,0,6,9,10,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60484 : Forces 14 118 12 [1,3,0,0,8,0,6,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step104272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104273⟩, step104274⟩, True.intro⟩, step104275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104277 : Forces 14 118 13 [1,3,0,0,8,0,6,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step104278 : Forces 14 118 13 [1,3,12,0,8,0,6,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step144228 : Forces 14 118 14 [1,3,0,12,8,0,6,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144229 : Forces 14 118 14 [1,3,13,12,8,0,6,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step144230 : Forces 14 118 14 [1,3,0,12,8,13,6,9,10,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step144231 : Forces 14 118 14 [1,3,0,12,8,0,6,9,10,13,11,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step104279 : Forces 14 118 13 [1,3,0,12,8,0,6,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step144228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144229⟩, True.intro⟩, True.intro⟩, step144230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104280 : Forces 14 118 13 [1,3,0,0,8,12,6,9,10,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step104281 : Forces 14 118 13 [1,3,0,0,8,0,6,9,10,12,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step60485 : Forces 14 118 12 [1,3,0,0,8,0,6,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step104277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104278⟩, step104279⟩, True.intro⟩, step104280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32313 : Forces 14 118 11 [1,3,0,0,8,0,6,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step60480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60481⟩, step60482⟩, True.intro⟩, step60483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60484⟩, step60485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60486 : Forces 14 118 12 [1,3,0,0,8,0,6,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step60487 : Forces 14 118 12 [1,3,11,0,8,0,6,9,0,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step104282 : Forces 14 118 13 [1,3,0,11,8,0,6,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104283 : Forces 14 118 13 [1,3,12,11,8,0,6,9,0,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step144232 : Forces 14 118 14 [1,3,0,11,8,12,6,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144233 : Forces 14 118 14 [1,3,13,11,8,12,6,9,0,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step144234 : Forces 14 118 14 [1,3,0,11,8,12,6,9,13,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step144235 : Forces 14 118 14 [1,3,0,11,8,12,6,9,0,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104284 : Forces 14 118 13 [1,3,0,11,8,12,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step144232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144234⟩, True.intro⟩, step144235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104285 : Forces 14 118 13 [1,3,0,11,8,0,6,9,12,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step104286 : Forces 14 118 13 [1,3,0,11,8,0,6,9,0,10,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60488 : Forces 14 118 12 [1,3,0,11,8,0,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step104282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104283⟩, True.intro⟩, True.intro⟩, step104284⟩, True.intro⟩, True.intro⟩, step104285⟩, True.intro⟩, step104286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104287 : Forces 14 118 13 [1,3,0,0,8,11,6,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step104288 : Forces 14 118 13 [1,3,12,0,8,11,6,9,0,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step144236 : Forces 14 118 14 [1,3,0,12,8,11,6,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144237 : Forces 14 118 14 [1,3,13,12,8,11,6,9,0,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step144238 : Forces 14 118 14 [1,3,0,12,8,11,6,9,13,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step144239 : Forces 14 118 14 [1,3,0,12,8,11,6,9,0,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104289 : Forces 14 118 13 [1,3,0,12,8,11,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step144236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144238⟩, True.intro⟩, step144239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144240 : Forces 14 118 14 [1,3,0,0,8,11,6,9,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step144241 : Forces 14 118 14 [1,3,13,0,8,11,6,9,12,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step144242 : Forces 14 118 14 [1,3,0,13,8,11,6,9,12,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step144243 : Forces 14 118 14 [1,3,0,0,8,11,6,9,12,10,13,5,2] [] Required := by
  refine priced 58 [(4,p 0xf34518828c2),(2,p 0xd24418820c2),(2,p 0x91c318818c2)] ?_
  decide +kernel

theorem step104290 : Forces 14 118 13 [1,3,0,0,8,11,6,9,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step144240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144241⟩, step144242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104291 : Forces 14 118 13 [1,3,0,0,8,11,6,9,0,10,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60489 : Forces 14 118 12 [1,3,0,0,8,11,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step104287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104288⟩, step104289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104290⟩, True.intro⟩, step104291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104292 : Forces 14 118 13 [1,3,0,0,8,0,6,9,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step104293 : Forces 14 118 13 [1,3,12,0,8,0,6,9,11,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step104294 : Forces 14 118 13 [1,3,0,12,8,0,6,9,11,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step104295 : Forces 14 118 13 [1,3,0,0,8,12,6,9,11,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step104296 : Forces 14 118 13 [1,3,0,0,8,0,6,9,11,10,12,5,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step60490 : Forces 14 118 12 [1,3,0,0,8,0,6,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step104292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104293⟩, step104294⟩, True.intro⟩, step104295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104297 : Forces 14 118 13 [1,3,0,0,8,0,6,9,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step104298 : Forces 14 118 13 [1,3,12,0,8,0,6,9,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step144244 : Forces 14 118 14 [1,3,0,12,8,0,6,9,0,10,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step144245 : Forces 14 118 14 [1,3,13,12,8,0,6,9,0,10,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step144246 : Forces 14 118 14 [1,3,0,12,8,13,6,9,0,10,11,5,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step144247 : Forces 14 118 14 [1,3,0,12,8,0,6,9,13,10,11,5,2] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step104299 : Forces 14 118 13 [1,3,0,12,8,0,6,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step144244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144245⟩, True.intro⟩, True.intro⟩, step144246⟩, True.intro⟩, True.intro⟩, step144247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104300 : Forces 14 118 13 [1,3,0,0,8,12,6,9,0,10,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step104301 : Forces 14 118 13 [1,3,0,0,8,0,6,9,12,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step60491 : Forces 14 118 12 [1,3,0,0,8,0,6,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step104297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104298⟩, step104299⟩, True.intro⟩, step104300⟩, True.intro⟩, True.intro⟩, step104301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32314 : Forces 14 118 11 [1,3,0,0,8,0,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step60486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60487⟩, step60488⟩, True.intro⟩, step60489⟩, True.intro⟩, True.intro⟩, step60490⟩, True.intro⟩, step60491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32315 : Forces 14 118 11 [1,3,0,0,8,0,6,9,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step17436 : Forces 14 118 10 [1,3,0,0,8,0,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32310⟩, step32311⟩, True.intro⟩, step32312⟩, True.intro⟩, True.intro⟩, step32313⟩, step32314⟩, step32315⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
