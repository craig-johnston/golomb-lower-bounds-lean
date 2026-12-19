import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31567 : Forces 14 118 11 [1,3,0,6,0,0,8,0,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step31568 : Forces 14 118 11 [1,3,10,6,0,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step31569 : Forces 14 118 11 [1,3,0,6,10,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step58020 : Forces 14 118 12 [1,3,0,6,0,10,8,0,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e250622394834518828c2),(2,p 0x36aaa4a0e21061e314824418820c2),(2,p 0x5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step58021 : Forces 14 118 12 [1,3,11,6,0,10,8,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step99371 : Forces 14 118 13 [1,3,0,6,11,10,8,0,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6b948389418420a34518828c2),(2,p 0x6d554941c420c24418820c2),(2,p 0x2a9a6420e1c318818c2)] ?_
  decide +kernel

theorem step99372 : Forces 14 118 13 [1,3,12,6,11,10,8,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140256 : Forces 14 118 14 [1,3,0,6,11,10,8,12,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step140257 : Forces 14 118 14 [1,3,13,6,11,10,8,12,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step175835 : Forces 14 118 16 [1,3,0,6,11,10,8,12,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175836 : Forces 14 118 16 [1,3,15,6,11,10,8,12,13,0,9,5,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step175837 : Forces 14 118 16 [1,3,0,6,11,10,8,12,13,15,9,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step165216 : Forces 14 118 15 [1,3,0,6,11,10,8,12,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step175835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140258 : Forces 14 118 14 [1,3,0,6,11,10,8,12,13,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165216
  decide +kernel

theorem step140259 : Forces 14 118 14 [1,3,0,6,11,10,8,12,0,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step99373 : Forces 14 118 13 [1,3,0,6,11,10,8,12,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step140256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140258⟩, step140259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140260 : Forces 14 118 14 [1,3,0,6,11,10,8,0,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step140261 : Forces 14 118 14 [1,3,13,6,11,10,8,0,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140262 : Forces 14 118 14 [1,3,0,6,11,10,8,13,12,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step140263 : Forces 14 118 14 [1,3,0,6,11,10,8,0,12,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step99374 : Forces 14 118 13 [1,3,0,6,11,10,8,0,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step140260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140262⟩, True.intro⟩, step140263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99375 : Forces 14 118 13 [1,3,0,6,11,10,8,0,0,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step58022 : Forces 14 118 12 [1,3,0,6,11,10,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step99371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99373⟩, step99374⟩, step99375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99376 : Forces 14 118 13 [1,3,0,6,0,10,8,11,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99377 : Forces 14 118 13 [1,3,12,6,0,10,8,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step99378 : Forces 14 118 13 [1,3,0,6,12,10,8,11,0,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step140264 : Forces 14 118 14 [1,3,0,6,0,10,8,11,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140265 : Forces 14 118 14 [1,3,13,6,0,10,8,11,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140266 : Forces 14 118 14 [1,3,0,6,13,10,8,11,12,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step140267 : Forces 14 118 14 [1,3,0,6,0,10,8,11,12,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step99379 : Forces 14 118 13 [1,3,0,6,0,10,8,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step140264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140265⟩, True.intro⟩, step140266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140268 : Forces 14 118 14 [1,3,0,6,0,10,8,11,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step140269 : Forces 14 118 14 [1,3,13,6,0,10,8,11,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140270 : Forces 14 118 14 [1,3,0,6,13,10,8,11,0,12,9,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step140271 : Forces 14 118 14 [1,3,0,6,0,10,8,11,13,12,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step99380 : Forces 14 118 13 [1,3,0,6,0,10,8,11,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step140268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140269⟩, True.intro⟩, step140270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58023 : Forces 14 118 12 [1,3,0,6,0,10,8,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step99376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99377⟩, True.intro⟩, step99378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99379⟩, step99380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99381 : Forces 14 118 13 [1,3,0,6,0,10,8,0,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99382 : Forces 14 118 13 [1,3,12,6,0,10,8,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step99383 : Forces 14 118 13 [1,3,0,6,12,10,8,0,11,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step140272 : Forces 14 118 14 [1,3,0,6,0,10,8,12,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140273 : Forces 14 118 14 [1,3,13,6,0,10,8,12,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140274 : Forces 14 118 14 [1,3,0,6,13,10,8,12,11,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step175838 : Forces 14 118 16 [1,3,0,6,0,10,8,12,11,13,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step175839 : Forces 14 118 16 [1,3,15,6,0,10,8,12,11,13,9,5,2] [] Required := by
  refine collision 1 4 8 10 24 ?_
  decide +kernel

theorem step175840 : Forces 14 118 16 [1,3,0,6,15,10,8,12,11,13,9,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step165217 : Forces 14 118 15 [1,3,0,6,0,10,8,12,11,13,9,5,2] [] Required := by
  refine splitGap ?_ step175838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175839⟩, True.intro⟩, step175840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140275 : Forces 14 118 14 [1,3,0,6,0,10,8,12,11,13,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165217
  decide +kernel

theorem step99384 : Forces 14 118 13 [1,3,0,6,0,10,8,12,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step140272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140273⟩, True.intro⟩, step140274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99385 : Forces 14 118 13 [1,3,0,6,0,10,8,0,11,12,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step58024 : Forces 14 118 12 [1,3,0,6,0,10,8,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step99381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99382⟩, True.intro⟩, step99383⟩, True.intro⟩, True.intro⟩, step99384⟩, True.intro⟩, step99385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58025 : Forces 14 118 12 [1,3,0,6,0,10,8,0,0,11,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xba64a0e21061e314824418820c2),(1666,p 0x4c8420294a)] ?_
  decide +kernel

theorem step31570 : Forces 14 118 11 [1,3,0,6,0,10,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step58020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58021⟩, True.intro⟩, step58022⟩, True.intro⟩, True.intro⟩, step58023⟩, step58024⟩, step58025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58026 : Forces 14 118 12 [1,3,0,6,0,0,8,10,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step58027 : Forces 14 118 12 [1,3,11,6,0,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step99386 : Forces 14 118 13 [1,3,0,6,11,0,8,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step99387 : Forces 14 118 13 [1,3,12,6,11,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140276 : Forces 14 118 14 [1,3,0,6,11,12,8,10,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step140277 : Forces 14 118 14 [1,3,13,6,11,12,8,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140278 : Forces 14 118 14 [1,3,0,6,11,12,8,10,13,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step140279 : Forces 14 118 14 [1,3,0,6,11,12,8,10,0,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step99388 : Forces 14 118 13 [1,3,0,6,11,12,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step140276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140278⟩, step140279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140280 : Forces 14 118 14 [1,3,0,6,11,0,8,10,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140281 : Forces 14 118 14 [1,3,13,6,11,0,8,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140282 : Forces 14 118 14 [1,3,0,6,11,13,8,10,12,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step140283 : Forces 14 118 14 [1,3,0,6,11,0,8,10,12,13,9,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step99389 : Forces 14 118 13 [1,3,0,6,11,0,8,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step140280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140281⟩, True.intro⟩, True.intro⟩, step140282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140284 : Forces 14 118 14 [1,3,0,6,11,0,8,10,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step140285 : Forces 14 118 14 [1,3,13,6,11,0,8,10,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140286 : Forces 14 118 14 [1,3,0,6,11,13,8,10,0,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step140287 : Forces 14 118 14 [1,3,0,6,11,0,8,10,13,12,9,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step99390 : Forces 14 118 13 [1,3,0,6,11,0,8,10,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step140284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140285⟩, True.intro⟩, True.intro⟩, step140286⟩, True.intro⟩, True.intro⟩, step140287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58028 : Forces 14 118 12 [1,3,0,6,11,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step99386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99387⟩, True.intro⟩, True.intro⟩, step99388⟩, True.intro⟩, True.intro⟩, step99389⟩, step99390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99391 : Forces 14 118 13 [1,3,0,6,0,11,8,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99392 : Forces 14 118 13 [1,3,12,6,0,11,8,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step99393 : Forces 14 118 13 [1,3,0,6,12,11,8,10,0,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step140288 : Forces 14 118 14 [1,3,0,6,0,11,8,10,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140289 : Forces 14 118 14 [1,3,13,6,0,11,8,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140290 : Forces 14 118 14 [1,3,0,6,13,11,8,10,12,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step140291 : Forces 14 118 14 [1,3,0,6,0,11,8,10,12,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step99394 : Forces 14 118 13 [1,3,0,6,0,11,8,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step140288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140289⟩, True.intro⟩, step140290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140292 : Forces 14 118 14 [1,3,0,6,0,11,8,10,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step140293 : Forces 14 118 14 [1,3,13,6,0,11,8,10,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140294 : Forces 14 118 14 [1,3,0,6,13,11,8,10,0,12,9,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step140295 : Forces 14 118 14 [1,3,0,6,0,11,8,10,13,12,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step99395 : Forces 14 118 13 [1,3,0,6,0,11,8,10,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step140292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140293⟩, True.intro⟩, step140294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58029 : Forces 14 118 12 [1,3,0,6,0,11,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step99391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99392⟩, True.intro⟩, step99393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99394⟩, step99395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99396 : Forces 14 118 13 [1,3,0,6,0,0,8,10,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step99397 : Forces 14 118 13 [1,3,12,6,0,0,8,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step99398 : Forces 14 118 13 [1,3,0,6,12,0,8,10,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step140296 : Forces 14 118 14 [1,3,0,6,0,12,8,10,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140297 : Forces 14 118 14 [1,3,13,6,0,12,8,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step175841 : Forces 14 118 16 [1,3,0,6,13,12,8,10,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175842 : Forces 14 118 16 [1,3,15,6,13,12,8,10,11,0,9,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step175843 : Forces 14 118 16 [1,3,0,6,13,12,8,10,11,15,9,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step165218 : Forces 14 118 15 [1,3,0,6,13,12,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step175841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140298 : Forces 14 118 14 [1,3,0,6,13,12,8,10,11,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165218
  decide +kernel

theorem step140299 : Forces 14 118 14 [1,3,0,6,0,12,8,10,11,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step99399 : Forces 14 118 13 [1,3,0,6,0,12,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step140296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140297⟩, True.intro⟩, step140298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99400 : Forces 14 118 13 [1,3,0,6,0,0,8,10,11,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step58030 : Forces 14 118 12 [1,3,0,6,0,0,8,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step99396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99397⟩, True.intro⟩, step99398⟩, step99399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99401 : Forces 14 118 13 [1,3,0,6,0,0,8,10,0,11,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step99402 : Forces 14 118 13 [1,3,12,6,0,0,8,10,0,11,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step99403 : Forces 14 118 13 [1,3,0,6,12,0,8,10,0,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step99404 : Forces 14 118 13 [1,3,0,6,0,12,8,10,0,11,9,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step99405 : Forces 14 118 13 [1,3,0,6,0,0,8,10,12,11,9,5,2] [] Required := by
  refine priced 10002 [(638,p 0x9a239482c518828c2),(426,p 0x99e39482c418820c2),(213,p 0x89a294824418820c2)] ?_
  decide +kernel

theorem step58031 : Forces 14 118 12 [1,3,0,6,0,0,8,10,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step99401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99402⟩, True.intro⟩, step99403⟩, step99404⟩, True.intro⟩, True.intro⟩, step99405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31571 : Forces 14 118 11 [1,3,0,6,0,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step58026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58027⟩, True.intro⟩, step58028⟩, step58029⟩, True.intro⟩, True.intro⟩, step58030⟩, step58031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58032 : Forces 14 118 12 [1,3,0,6,0,0,8,0,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step58033 : Forces 14 118 12 [1,3,11,6,0,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step99406 : Forces 14 118 13 [1,3,0,6,11,0,8,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step99407 : Forces 14 118 13 [1,3,12,6,11,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140300 : Forces 14 118 14 [1,3,0,6,11,12,8,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step140301 : Forces 14 118 14 [1,3,13,6,11,12,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140302 : Forces 14 118 14 [1,3,0,6,11,12,8,13,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step140303 : Forces 14 118 14 [1,3,0,6,11,12,8,0,10,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step99408 : Forces 14 118 13 [1,3,0,6,11,12,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step140300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140302⟩, True.intro⟩, step140303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140304 : Forces 14 118 14 [1,3,0,6,11,0,8,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140305 : Forces 14 118 14 [1,3,13,6,11,0,8,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140306 : Forces 14 118 14 [1,3,0,6,11,13,8,12,10,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step140307 : Forces 14 118 14 [1,3,0,6,11,0,8,12,10,13,9,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step99409 : Forces 14 118 13 [1,3,0,6,11,0,8,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step140304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140305⟩, True.intro⟩, True.intro⟩, step140306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99410 : Forces 14 118 13 [1,3,0,6,11,0,8,0,10,12,9,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step58034 : Forces 14 118 12 [1,3,0,6,11,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step99406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99407⟩, True.intro⟩, True.intro⟩, step99408⟩, True.intro⟩, step99409⟩, True.intro⟩, step99410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99411 : Forces 14 118 13 [1,3,0,6,0,11,8,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99412 : Forces 14 118 13 [1,3,12,6,0,11,8,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140308 : Forces 14 118 14 [1,3,0,6,12,11,8,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step140309 : Forces 14 118 14 [1,3,13,6,12,11,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140310 : Forces 14 118 14 [1,3,0,6,12,11,8,13,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step140311 : Forces 14 118 14 [1,3,0,6,12,11,8,0,10,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step99413 : Forces 14 118 13 [1,3,0,6,12,11,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step140308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140310⟩, True.intro⟩, step140311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140312 : Forces 14 118 14 [1,3,0,6,0,11,8,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140313 : Forces 14 118 14 [1,3,13,6,0,11,8,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140314 : Forces 14 118 14 [1,3,0,6,13,11,8,12,10,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step140315 : Forces 14 118 14 [1,3,0,6,0,11,8,12,10,13,9,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step99414 : Forces 14 118 13 [1,3,0,6,0,11,8,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step140312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140313⟩, True.intro⟩, step140314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99415 : Forces 14 118 13 [1,3,0,6,0,11,8,0,10,12,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step58035 : Forces 14 118 12 [1,3,0,6,0,11,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step99411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99412⟩, True.intro⟩, step99413⟩, True.intro⟩, True.intro⟩, step99414⟩, True.intro⟩, step99415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99416 : Forces 14 118 13 [1,3,0,6,0,0,8,11,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step99417 : Forces 14 118 13 [1,3,12,6,0,0,8,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140316 : Forces 14 118 14 [1,3,0,6,12,0,8,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140317 : Forces 14 118 14 [1,3,13,6,12,0,8,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140318 : Forces 14 118 14 [1,3,0,6,12,13,8,11,10,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step140319 : Forces 14 118 14 [1,3,0,6,12,0,8,11,10,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step99418 : Forces 14 118 13 [1,3,0,6,12,0,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step140316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140317⟩, True.intro⟩, True.intro⟩, step140318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140320 : Forces 14 118 14 [1,3,0,6,0,12,8,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140321 : Forces 14 118 14 [1,3,13,6,0,12,8,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140322 : Forces 14 118 14 [1,3,0,6,13,12,8,11,10,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step140323 : Forces 14 118 14 [1,3,0,6,0,12,8,11,10,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step99419 : Forces 14 118 13 [1,3,0,6,0,12,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step140320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140321⟩, True.intro⟩, step140322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99420 : Forces 14 118 13 [1,3,0,6,0,0,8,11,10,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step58036 : Forces 14 118 12 [1,3,0,6,0,0,8,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step99416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99417⟩, True.intro⟩, step99418⟩, step99419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58037 : Forces 14 118 12 [1,3,0,6,0,0,8,0,10,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step31572 : Forces 14 118 11 [1,3,0,6,0,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step58032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58033⟩, True.intro⟩, step58034⟩, step58035⟩, True.intro⟩, step58036⟩, True.intro⟩, step58037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58038 : Forces 14 118 12 [1,3,0,6,0,0,8,0,0,10,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b5ca41c9a2394834518828c2),(2,p 0x1554941c89e314824418820c2),(2,p 0x4d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step58039 : Forces 14 118 12 [1,3,11,6,0,0,8,0,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step99421 : Forces 14 118 13 [1,3,0,6,11,0,8,0,0,10,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdae520e4c8314398834518828c2),(2,p 0xaaa4a0e447314318824418820c2),(2,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step99422 : Forces 14 118 13 [1,3,12,6,11,0,8,0,0,10,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step99423 : Forces 14 118 13 [1,3,0,6,11,12,8,0,0,10,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x1b54941c420c2c518828c2),(1,p 0x1b54941c420c2c418820c2)] ?_
  decide +kernel

theorem step140324 : Forces 14 118 14 [1,3,0,6,11,0,8,12,0,10,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step140325 : Forces 14 118 14 [1,3,13,6,11,0,8,12,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140326 : Forces 14 118 14 [1,3,0,6,11,13,8,12,0,10,9,5,2] [] Required := by
  refine collision 4 6 9 12 24 ?_
  decide +kernel

theorem step140327 : Forces 14 118 14 [1,3,0,6,11,0,8,12,13,10,9,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step99424 : Forces 14 118 13 [1,3,0,6,11,0,8,12,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step140324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140325⟩, True.intro⟩, True.intro⟩, step140326⟩, True.intro⟩, True.intro⟩, step140327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99425 : Forces 14 118 13 [1,3,0,6,11,0,8,0,12,10,9,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step58040 : Forces 14 118 12 [1,3,0,6,11,0,8,0,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step99421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99422⟩, True.intro⟩, True.intro⟩, step99423⟩, True.intro⟩, step99424⟩, step99425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58041 : Forces 14 118 12 [1,3,0,6,0,11,8,0,0,10,9,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step58042 : Forces 14 118 12 [1,3,0,6,0,0,8,11,0,10,9,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step58043 : Forces 14 118 12 [1,3,0,6,0,0,8,0,11,10,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step31573 : Forces 14 118 11 [1,3,0,6,0,0,8,0,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step58038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58039⟩, True.intro⟩, step58040⟩, step58041⟩, True.intro⟩, step58042⟩, step58043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17279 : Forces 14 118 10 [1,3,0,6,0,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step31567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31568⟩, True.intro⟩, step31569⟩, step31570⟩, True.intro⟩, step31571⟩, step31572⟩, step31573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17280 : Forces 14 118 10 [1,3,0,6,0,0,0,8,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step17281 : Forces 14 118 10 [1,3,9,6,0,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xdb6a94941544d18a40a51852882942),(541,p 0xdb6a94941344d14a40a51852882942),(270,p 0xdaea9494133cd14a40a51852882942),(541,p 0x1b55529282679a2948),(810,p 0x6d54c94a089e314a)] ?_
  decide +kernel

end Pure14L118
