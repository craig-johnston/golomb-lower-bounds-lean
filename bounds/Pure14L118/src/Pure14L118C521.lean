import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33002 : Forces 14 118 11 [1,3,0,0,0,0,9,8,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step33003 : Forces 14 118 11 [1,3,10,0,0,0,9,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step62916 : Forces 14 118 12 [1,3,0,10,0,0,9,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step62917 : Forces 14 118 12 [1,3,11,10,0,0,9,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step109233 : Forces 14 118 13 [1,3,0,10,11,0,9,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step109234 : Forces 14 118 13 [1,3,12,10,11,0,9,8,6,0,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0x36d98a48a520528e4c83143188),(322,p 0x36d96a48a520528e4c83143188),(323,p 0x36d96a48a520528e4473143188),(967,p 0x6d529491e318a)] ?_
  decide +kernel

theorem step109235 : Forces 14 118 13 [1,3,0,10,11,12,9,8,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step148359 : Forces 14 118 14 [1,3,0,10,11,0,9,8,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step148360 : Forces 14 118 14 [1,3,13,10,11,0,9,8,6,12,0,5,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step148361 : Forces 14 118 14 [1,3,0,10,11,13,9,8,6,12,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48d5a05ace34618830c2),(1,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step148362 : Forces 14 118 14 [1,3,0,10,11,0,9,8,6,12,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step109236 : Forces 14 118 13 [1,3,0,10,11,0,9,8,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step148359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148360⟩, True.intro⟩, True.intro⟩, step148361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109237 : Forces 14 118 13 [1,3,0,10,11,0,9,8,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step62918 : Forces 14 118 12 [1,3,0,10,11,0,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109234⟩, True.intro⟩, True.intro⟩, step109235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109236⟩, step109237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109238 : Forces 14 118 13 [1,3,0,10,0,11,9,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step109239 : Forces 14 118 13 [1,3,12,10,0,11,9,8,6,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x6d529491a2948),(1,p 0x1754a524294a)] ?_
  decide +kernel

theorem step109240 : Forces 14 118 13 [1,3,0,10,12,11,9,8,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step148363 : Forces 14 118 14 [1,3,0,10,0,11,9,8,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148364 : Forces 14 118 14 [1,3,13,10,0,11,9,8,6,12,0,5,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step148365 : Forces 14 118 14 [1,3,0,10,13,11,9,8,6,12,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step148366 : Forces 14 118 14 [1,3,0,10,0,11,9,8,6,12,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step109241 : Forces 14 118 13 [1,3,0,10,0,11,9,8,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step148363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148364⟩, True.intro⟩, step148365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109242 : Forces 14 118 13 [1,3,0,10,0,11,9,8,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step62919 : Forces 14 118 12 [1,3,0,10,0,11,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109239⟩, True.intro⟩, step109240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109241⟩, step109242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62920 : Forces 14 118 12 [1,3,0,10,0,0,9,8,6,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step109243 : Forces 14 118 13 [1,3,0,10,0,0,9,8,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step109244 : Forces 14 118 13 [1,3,12,10,0,0,9,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step148367 : Forces 14 118 14 [1,3,0,10,12,0,9,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step148368 : Forces 14 118 14 [1,3,13,10,12,0,9,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step148369 : Forces 14 118 14 [1,3,0,10,12,13,9,8,6,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step148370 : Forces 14 118 14 [1,3,0,10,12,0,9,8,6,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step109245 : Forces 14 118 13 [1,3,0,10,12,0,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148368⟩, True.intro⟩, True.intro⟩, step148369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148371 : Forces 14 118 14 [1,3,0,10,0,12,9,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step148372 : Forces 14 118 14 [1,3,13,10,0,12,9,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step148373 : Forces 14 118 14 [1,3,0,10,13,12,9,8,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step148374 : Forces 14 118 14 [1,3,0,10,0,12,9,8,6,13,11,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step109246 : Forces 14 118 13 [1,3,0,10,0,12,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148372⟩, True.intro⟩, step148373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109247 : Forces 14 118 13 [1,3,0,10,0,0,9,8,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62921 : Forces 14 118 12 [1,3,0,10,0,0,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step109243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109244⟩, True.intro⟩, step109245⟩, step109246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33004 : Forces 14 118 11 [1,3,0,10,0,0,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62917⟩, True.intro⟩, step62918⟩, step62919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62920⟩, step62921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62922 : Forces 14 118 12 [1,3,0,0,10,0,9,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step62923 : Forces 14 118 12 [1,3,11,0,10,0,9,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step109248 : Forces 14 118 13 [1,3,0,11,10,0,9,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step109249 : Forces 14 118 13 [1,3,12,11,10,0,9,8,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step109250 : Forces 14 118 13 [1,3,0,11,10,12,9,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step148375 : Forces 14 118 14 [1,3,0,11,10,0,9,8,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step148376 : Forces 14 118 14 [1,3,13,11,10,0,9,8,6,12,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step148377 : Forces 14 118 14 [1,3,0,11,10,13,9,8,6,12,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step148378 : Forces 14 118 14 [1,3,0,11,10,0,9,8,6,12,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step109251 : Forces 14 118 13 [1,3,0,11,10,0,9,8,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step148375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148376⟩, True.intro⟩, True.intro⟩, step148377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109252 : Forces 14 118 13 [1,3,0,11,10,0,9,8,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step62924 : Forces 14 118 12 [1,3,0,11,10,0,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109249⟩, True.intro⟩, True.intro⟩, step109250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109251⟩, step109252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109253 : Forces 14 118 13 [1,3,0,0,10,11,9,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step109254 : Forces 14 118 13 [1,3,12,0,10,11,9,8,6,0,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x36a94a48a52058841842082102),(2857,p 0x1954a5242108)] ?_
  decide +kernel

theorem step148379 : Forces 14 118 14 [1,3,0,12,10,11,9,8,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step148380 : Forces 14 118 14 [1,3,13,12,10,11,9,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step148381 : Forces 14 118 14 [1,3,0,12,10,11,9,8,6,13,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48d5a05ace34618830c2),(1,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step148382 : Forces 14 118 14 [1,3,0,12,10,11,9,8,6,0,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step109255 : Forces 14 118 13 [1,3,0,12,10,11,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step148379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148381⟩, step148382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109256 : Forces 14 118 13 [1,3,0,0,10,11,9,8,6,12,0,5,2] [] Required := by
  refine priced 9999 [(175,p 0x6cd5a86ad2356816b39134618830c2),(702,p 0x366ad4356918b40f2c518828c2),(527,p 0x91c318818c2)] ?_
  decide +kernel

theorem step109257 : Forces 14 118 13 [1,3,0,0,10,11,9,8,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step62925 : Forces 14 118 12 [1,3,0,0,10,11,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109254⟩, step109255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109256⟩, step109257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62926 : Forces 14 118 12 [1,3,0,0,10,0,9,8,6,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step109258 : Forces 14 118 13 [1,3,0,0,10,0,9,8,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step109259 : Forces 14 118 13 [1,3,12,0,10,0,9,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step148383 : Forces 14 118 14 [1,3,0,12,10,0,9,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step148384 : Forces 14 118 14 [1,3,13,12,10,0,9,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step148385 : Forces 14 118 14 [1,3,0,12,10,13,9,8,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step148386 : Forces 14 118 14 [1,3,0,12,10,0,9,8,6,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step109260 : Forces 14 118 13 [1,3,0,12,10,0,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148384⟩, True.intro⟩, True.intro⟩, step148385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148387 : Forces 14 118 14 [1,3,0,0,10,12,9,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step148388 : Forces 14 118 14 [1,3,13,0,10,12,9,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step148389 : Forces 14 118 14 [1,3,0,13,10,12,9,8,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step148390 : Forces 14 118 14 [1,3,0,0,10,12,9,8,6,13,11,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step109261 : Forces 14 118 13 [1,3,0,0,10,12,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148388⟩, step148389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109262 : Forces 14 118 13 [1,3,0,0,10,0,9,8,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62927 : Forces 14 118 12 [1,3,0,0,10,0,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step109258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109259⟩, step109260⟩, True.intro⟩, step109261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33005 : Forces 14 118 11 [1,3,0,0,10,0,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62923⟩, step62924⟩, True.intro⟩, step62925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62926⟩, step62927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62928 : Forces 14 118 12 [1,3,0,0,0,10,9,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step62929 : Forces 14 118 12 [1,3,11,0,0,10,9,8,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step109263 : Forces 14 118 13 [1,3,0,11,0,10,9,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step109264 : Forces 14 118 13 [1,3,12,11,0,10,9,8,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step109265 : Forces 14 118 13 [1,3,0,11,12,10,9,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step148391 : Forces 14 118 14 [1,3,0,11,0,10,9,8,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148392 : Forces 14 118 14 [1,3,13,11,0,10,9,8,6,12,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step148393 : Forces 14 118 14 [1,3,0,11,13,10,9,8,6,12,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step148394 : Forces 14 118 14 [1,3,0,11,0,10,9,8,6,12,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step109266 : Forces 14 118 13 [1,3,0,11,0,10,9,8,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step148391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148392⟩, True.intro⟩, step148393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109267 : Forces 14 118 13 [1,3,0,11,0,10,9,8,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62930 : Forces 14 118 12 [1,3,0,11,0,10,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109264⟩, True.intro⟩, step109265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109266⟩, step109267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109268 : Forces 14 118 13 [1,3,0,0,11,10,9,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step109269 : Forces 14 118 13 [1,3,12,0,11,10,9,8,6,0,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x36a94a48a52058841842082102),(2857,p 0x1954a5242108)] ?_
  decide +kernel

theorem step109270 : Forces 14 118 13 [1,3,0,12,11,10,9,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step109271 : Forces 14 118 13 [1,3,0,0,11,10,9,8,6,12,0,5,2] [] Required := by
  refine priced 9999 [(175,p 0x6cd5a86ad2356816b39134618830c2),(702,p 0x366ad4356918b40f2c518828c2),(527,p 0x91c318818c2)] ?_
  decide +kernel

theorem step109272 : Forces 14 118 13 [1,3,0,0,11,10,9,8,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62931 : Forces 14 118 12 [1,3,0,0,11,10,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step109268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109269⟩, step109270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109271⟩, step109272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62932 : Forces 14 118 12 [1,3,0,0,0,10,9,8,6,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step109273 : Forces 14 118 13 [1,3,0,0,0,10,9,8,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step109274 : Forces 14 118 13 [1,3,12,0,0,10,9,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step148395 : Forces 14 118 14 [1,3,0,12,0,10,9,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step148396 : Forces 14 118 14 [1,3,13,12,0,10,9,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step148397 : Forces 14 118 14 [1,3,0,12,13,10,9,8,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step148398 : Forces 14 118 14 [1,3,0,12,0,10,9,8,6,13,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step109275 : Forces 14 118 13 [1,3,0,12,0,10,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148396⟩, True.intro⟩, step148397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148399 : Forces 14 118 14 [1,3,0,0,12,10,9,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step148400 : Forces 14 118 14 [1,3,13,0,12,10,9,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step177120 : Forces 14 118 16 [1,3,0,13,12,10,9,8,6,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177121 : Forces 14 118 16 [1,3,15,13,12,10,9,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step177122 : Forces 14 118 16 [1,3,0,13,12,10,9,8,6,15,11,5,2] [] Required := by
  refine collision 5 9 9 13 33 ?_
  decide +kernel

theorem step167088 : Forces 14 118 15 [1,3,0,13,12,10,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step177120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148401 : Forces 14 118 14 [1,3,0,13,12,10,9,8,6,0,11,5,2] [] Required := by
  refine advance 7 9 ?_ step167088
  decide +kernel

theorem step148402 : Forces 14 118 14 [1,3,0,0,12,10,9,8,6,13,11,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step109276 : Forces 14 118 13 [1,3,0,0,12,10,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step148399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148400⟩, step148401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109277 : Forces 14 118 13 [1,3,0,0,0,10,9,8,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62933 : Forces 14 118 12 [1,3,0,0,0,10,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step109273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109274⟩, step109275⟩, step109276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33006 : Forces 14 118 11 [1,3,0,0,0,10,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62929⟩, step62930⟩, step62931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62932⟩, step62933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33007 : Forces 14 118 11 [1,3,0,0,0,0,9,8,6,10,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad4356916b41544f2c518828c2),(333,p 0x366ad4356916b41544d2c518828c2),(333,p 0xd2c91c318818c2)] ?_
  decide +kernel

theorem step33008 : Forces 14 118 11 [1,3,0,0,0,0,9,8,6,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step17573 : Forces 14 118 10 [1,3,0,0,0,0,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step33002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33003⟩, step33004⟩, step33005⟩, step33006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33007⟩, step33008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17574 : Forces 14 118 10 [1,3,0,0,0,0,0,8,6,9,0,5,2] [] Required := by
  refine priced 9996 [(288,p 0xd9ab50d5a46ad05554cf34618830c2),(65,p 0xd9ab50d5a46ad055544d2c518828c2),(512,p 0xd9ab50d5a45ad055544d2c518828c2),(64,p 0xd9ab50d5a45ad05533cd2c518828c2),(257,p 0x3cd2c91c318818c2)] ?_
  decide +kernel

theorem step17575 : Forces 14 118 10 [1,3,0,0,0,0,0,8,6,0,9,5,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

end Pure14L118
