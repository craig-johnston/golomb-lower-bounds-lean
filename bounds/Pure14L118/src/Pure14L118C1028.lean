import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42933 : Forces 14 118 11 [3,1,0,0,0,0,8,0,6,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step42934 : Forces 14 118 11 [3,1,10,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step82056 : Forces 14 118 12 [3,1,0,10,0,0,8,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step82057 : Forces 14 118 12 [3,1,11,10,0,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 3 [(1,p 0x2e52924c841c79a2948)] ?_
  decide +kernel

theorem step130346 : Forces 14 118 13 [3,1,0,10,11,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130347 : Forces 14 118 13 [3,1,12,10,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159353 : Forces 14 118 14 [3,1,0,10,11,12,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159354 : Forces 14 118 14 [3,1,13,10,11,12,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159355 : Forces 14 118 14 [3,1,0,10,11,12,8,13,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step159356 : Forces 14 118 14 [3,1,0,10,11,12,8,0,6,13,9,5,2] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step130348 : Forces 14 118 13 [3,1,0,10,11,12,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159355⟩, True.intro⟩, step159356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159357 : Forces 14 118 14 [3,1,0,10,11,0,8,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159358 : Forces 14 118 14 [3,1,13,10,11,0,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159359 : Forces 14 118 14 [3,1,0,10,11,13,8,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step159360 : Forces 14 118 14 [3,1,0,10,11,0,8,12,6,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step130349 : Forces 14 118 13 [3,1,0,10,11,0,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159358⟩, True.intro⟩, True.intro⟩, step159359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130350 : Forces 14 118 13 [3,1,0,10,11,0,8,0,6,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step82058 : Forces 14 118 12 [3,1,0,10,11,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130347⟩, True.intro⟩, True.intro⟩, step130348⟩, True.intro⟩, step130349⟩, True.intro⟩, step130350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130351 : Forces 14 118 13 [3,1,0,10,0,11,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130352 : Forces 14 118 13 [3,1,12,10,0,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159361 : Forces 14 118 14 [3,1,0,10,12,11,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159362 : Forces 14 118 14 [3,1,13,10,12,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159363 : Forces 14 118 14 [3,1,0,10,12,11,8,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step159364 : Forces 14 118 14 [3,1,0,10,12,11,8,0,6,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step130353 : Forces 14 118 13 [3,1,0,10,12,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159363⟩, True.intro⟩, step159364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159365 : Forces 14 118 14 [3,1,0,10,0,11,8,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159366 : Forces 14 118 14 [3,1,13,10,0,11,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180406 : Forces 14 118 16 [3,1,0,10,13,11,8,12,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180407 : Forces 14 118 16 [3,1,15,10,13,11,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180408 : Forces 14 118 16 [3,1,0,10,13,11,8,12,6,15,9,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step172975 : Forces 14 118 15 [3,1,0,10,13,11,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step180406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159367 : Forces 14 118 14 [3,1,0,10,13,11,8,12,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172975
  decide +kernel

theorem step159368 : Forces 14 118 14 [3,1,0,10,0,11,8,12,6,13,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step130354 : Forces 14 118 13 [3,1,0,10,0,11,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159366⟩, True.intro⟩, step159367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130355 : Forces 14 118 13 [3,1,0,10,0,11,8,0,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82059 : Forces 14 118 12 [3,1,0,10,0,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130352⟩, True.intro⟩, step130353⟩, True.intro⟩, True.intro⟩, step130354⟩, True.intro⟩, step130355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130356 : Forces 14 118 13 [3,1,0,10,0,0,8,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step130357 : Forces 14 118 13 [3,1,12,10,0,0,8,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159369 : Forces 14 118 14 [3,1,0,10,12,0,8,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159370 : Forces 14 118 14 [3,1,13,10,12,0,8,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159371 : Forces 14 118 14 [3,1,0,10,12,13,8,11,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step159372 : Forces 14 118 14 [3,1,0,10,12,0,8,11,6,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step130358 : Forces 14 118 13 [3,1,0,10,12,0,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159370⟩, True.intro⟩, True.intro⟩, step159371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159373 : Forces 14 118 14 [3,1,0,10,0,12,8,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159374 : Forces 14 118 14 [3,1,13,10,0,12,8,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159375 : Forces 14 118 14 [3,1,0,10,13,12,8,11,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step159376 : Forces 14 118 14 [3,1,0,10,0,12,8,11,6,13,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step130359 : Forces 14 118 13 [3,1,0,10,0,12,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159374⟩, True.intro⟩, step159375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130360 : Forces 14 118 13 [3,1,0,10,0,0,8,11,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step82060 : Forces 14 118 12 [3,1,0,10,0,0,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130357⟩, True.intro⟩, step130358⟩, step130359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82061 : Forces 14 118 12 [3,1,0,10,0,0,8,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step42935 : Forces 14 118 11 [3,1,0,10,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step82056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82057⟩, True.intro⟩, step82058⟩, step82059⟩, True.intro⟩, step82060⟩, True.intro⟩, step82061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82062 : Forces 14 118 12 [3,1,0,0,10,0,8,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step82063 : Forces 14 118 12 [3,1,11,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1b35492a4a0e44731468a41852082902),(2500,p 0x294a1284063182108)] ?_
  decide +kernel

theorem step130361 : Forces 14 118 13 [3,1,0,11,10,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130362 : Forces 14 118 13 [3,1,12,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159377 : Forces 14 118 14 [3,1,0,11,10,12,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159378 : Forces 14 118 14 [3,1,13,11,10,12,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159379 : Forces 14 118 14 [3,1,0,11,10,12,8,13,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step159380 : Forces 14 118 14 [3,1,0,11,10,12,8,0,6,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step130363 : Forces 14 118 13 [3,1,0,11,10,12,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159379⟩, True.intro⟩, step159380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159381 : Forces 14 118 14 [3,1,0,11,10,0,8,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159382 : Forces 14 118 14 [3,1,13,11,10,0,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159383 : Forces 14 118 14 [3,1,0,11,10,13,8,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step159384 : Forces 14 118 14 [3,1,0,11,10,0,8,12,6,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step130364 : Forces 14 118 13 [3,1,0,11,10,0,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159382⟩, True.intro⟩, True.intro⟩, step159383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130365 : Forces 14 118 13 [3,1,0,11,10,0,8,0,6,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step82064 : Forces 14 118 12 [3,1,0,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130362⟩, True.intro⟩, True.intro⟩, step130363⟩, True.intro⟩, step130364⟩, True.intro⟩, step130365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130366 : Forces 14 118 13 [3,1,0,0,10,11,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130367 : Forces 14 118 13 [3,1,12,0,10,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159385 : Forces 14 118 14 [3,1,0,12,10,11,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159386 : Forces 14 118 14 [3,1,13,12,10,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159387 : Forces 14 118 14 [3,1,0,12,10,11,8,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step159388 : Forces 14 118 14 [3,1,0,12,10,11,8,0,6,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step130368 : Forces 14 118 13 [3,1,0,12,10,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159387⟩, True.intro⟩, step159388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159389 : Forces 14 118 14 [3,1,0,0,10,11,8,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step159390 : Forces 14 118 14 [3,1,13,0,10,11,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180409 : Forces 14 118 16 [3,1,0,13,10,11,8,12,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180410 : Forces 14 118 16 [3,1,15,13,10,11,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180411 : Forces 14 118 16 [3,1,0,13,10,11,8,12,6,15,9,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step172976 : Forces 14 118 15 [3,1,0,13,10,11,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step180409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159391 : Forces 14 118 14 [3,1,0,13,10,11,8,12,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172976
  decide +kernel

theorem step159392 : Forces 14 118 14 [3,1,0,0,10,11,8,12,6,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step130369 : Forces 14 118 13 [3,1,0,0,10,11,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159390⟩, step159391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130370 : Forces 14 118 13 [3,1,0,0,10,11,8,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step82065 : Forces 14 118 12 [3,1,0,0,10,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130367⟩, step130368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130369⟩, True.intro⟩, step130370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82066 : Forces 14 118 12 [3,1,0,0,10,0,8,11,6,0,9,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1b354916a40a51c990628f2c518828c2),(1333,p 0x54a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step82067 : Forces 14 118 12 [3,1,0,0,10,0,8,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step42936 : Forces 14 118 11 [3,1,0,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step82062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82063⟩, step82064⟩, True.intro⟩, step82065⟩, True.intro⟩, step82066⟩, True.intro⟩, step82067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82068 : Forces 14 118 12 [3,1,0,0,0,10,8,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step82069 : Forces 14 118 12 [3,1,11,0,0,10,8,0,6,0,9,5,2] [] Required := by
  refine priced 8 [(1,p 0xb94a49321071a58841842082102),(1,p 0xb94a49321071a2108),(1,p 0x529421081a2108),(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step130371 : Forces 14 118 13 [3,1,0,11,0,10,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130372 : Forces 14 118 13 [3,1,12,11,0,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159393 : Forces 14 118 14 [3,1,0,11,12,10,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159394 : Forces 14 118 14 [3,1,13,11,12,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180412 : Forces 14 118 16 [3,1,0,11,12,10,8,13,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180413 : Forces 14 118 16 [3,1,15,11,12,10,8,13,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180414 : Forces 14 118 16 [3,1,0,11,12,10,8,13,6,15,9,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step172977 : Forces 14 118 15 [3,1,0,11,12,10,8,13,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step180412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159395 : Forces 14 118 14 [3,1,0,11,12,10,8,13,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172977
  decide +kernel

theorem step159396 : Forces 14 118 14 [3,1,0,11,12,10,8,0,6,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step130373 : Forces 14 118 13 [3,1,0,11,12,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159395⟩, True.intro⟩, step159396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130374 : Forces 14 118 13 [3,1,0,11,0,10,8,12,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step130375 : Forces 14 118 13 [3,1,0,11,0,10,8,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step82070 : Forces 14 118 12 [3,1,0,11,0,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130372⟩, True.intro⟩, step130373⟩, True.intro⟩, True.intro⟩, step130374⟩, True.intro⟩, step130375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130376 : Forces 14 118 13 [3,1,0,0,11,10,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130377 : Forces 14 118 13 [3,1,12,0,11,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159397 : Forces 14 118 14 [3,1,0,12,11,10,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159398 : Forces 14 118 14 [3,1,13,12,11,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159399 : Forces 14 118 14 [3,1,0,12,11,10,8,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step159400 : Forces 14 118 14 [3,1,0,12,11,10,8,0,6,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step130378 : Forces 14 118 13 [3,1,0,12,11,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159399⟩, True.intro⟩, step159400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130379 : Forces 14 118 13 [3,1,0,0,11,10,8,12,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step130380 : Forces 14 118 13 [3,1,0,0,11,10,8,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step82071 : Forces 14 118 12 [3,1,0,0,11,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130377⟩, step130378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130379⟩, True.intro⟩, step130380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130381 : Forces 14 118 13 [3,1,0,0,0,10,8,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step130382 : Forces 14 118 13 [3,1,12,0,0,10,8,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159401 : Forces 14 118 14 [3,1,0,12,0,10,8,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159402 : Forces 14 118 14 [3,1,13,12,0,10,8,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159403 : Forces 14 118 14 [3,1,0,12,13,10,8,11,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step159404 : Forces 14 118 14 [3,1,0,12,0,10,8,11,6,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step130383 : Forces 14 118 13 [3,1,0,12,0,10,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159402⟩, True.intro⟩, step159403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130384 : Forces 14 118 13 [3,1,0,0,12,10,8,11,6,0,9,5,2] [] Required := by
  refine priced 10003 [(667,p 0x366a922d4814a38f2c518828c2),(1333,p 0xa94a48b1c318818c2),(667,p 0x2108)] ?_
  decide +kernel

theorem step130385 : Forces 14 118 13 [3,1,0,0,0,10,8,11,6,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step82072 : Forces 14 118 12 [3,1,0,0,0,10,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130382⟩, step130383⟩, step130384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82073 : Forces 14 118 12 [3,1,0,0,0,10,8,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step42937 : Forces 14 118 11 [3,1,0,0,0,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step82068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82069⟩, step82070⟩, step82071⟩, True.intro⟩, True.intro⟩, step82072⟩, True.intro⟩, step82073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42938 : Forces 14 118 11 [3,1,0,0,0,0,8,10,6,0,9,5,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step42939 : Forces 14 118 11 [3,1,0,0,0,0,8,0,6,10,9,5,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step22638 : Forces 14 118 10 [3,1,0,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step42933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42934⟩, step42935⟩, step42936⟩, step42937⟩, True.intro⟩, step42938⟩, True.intro⟩, step42939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22639 : Forces 14 118 10 [3,1,0,0,0,0,0,8,6,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step22640 : Forces 14 118 10 [3,1,9,0,0,0,0,8,6,0,0,5,2] [] Required := by
  refine priced 2 [(1,p 0x5d529491e6962108),(1,p 0x2d6b1e6962108)] ?_
  decide +kernel

theorem step42940 : Forces 14 118 11 [3,1,0,9,0,0,0,8,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step42941 : Forces 14 118 11 [3,1,10,9,0,0,0,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step82074 : Forces 14 118 12 [3,1,0,9,10,0,0,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step82075 : Forces 14 118 12 [3,1,11,9,10,0,0,8,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step82076 : Forces 14 118 12 [3,1,0,9,10,11,0,8,6,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x36d9aa48d520a94730939441c834618830c2),(351,p 0x36d9aa48d520a92730939439c834618830c2),(526,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step82077 : Forces 14 118 12 [3,1,0,9,10,0,11,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step82078 : Forces 14 118 12 [3,1,0,9,10,0,0,8,6,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step130386 : Forces 14 118 13 [3,1,0,9,10,0,0,8,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step130387 : Forces 14 118 13 [3,1,12,9,10,0,0,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step130388 : Forces 14 118 13 [3,1,0,9,10,12,0,8,6,0,11,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step159405 : Forces 14 118 14 [3,1,0,9,10,0,12,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159406 : Forces 14 118 14 [3,1,13,9,10,0,12,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step159407 : Forces 14 118 14 [3,1,0,9,10,13,12,8,6,0,11,5,2] [] Required := by
  refine priced 41 [(3,p 0xd9aa48d520528e34618830c2),(1,p 0x2a529224418818c2)] ?_
  decide +kernel

theorem step159408 : Forces 14 118 14 [3,1,0,9,10,0,12,8,6,13,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step130389 : Forces 14 118 13 [3,1,0,9,10,0,12,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step159405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159406⟩, True.intro⟩, True.intro⟩, step159407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130390 : Forces 14 118 13 [3,1,0,9,10,0,0,8,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step82079 : Forces 14 118 12 [3,1,0,9,10,0,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step130386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130387⟩, True.intro⟩, True.intro⟩, step130388⟩, step130389⟩, True.intro⟩, True.intro⟩, step130390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42942 : Forces 14 118 11 [3,1,0,9,10,0,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step82074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82075⟩, True.intro⟩, True.intro⟩, step82076⟩, step82077⟩, True.intro⟩, True.intro⟩, step82078⟩, step82079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82080 : Forces 14 118 12 [3,1,0,9,0,10,0,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82081 : Forces 14 118 12 [3,1,11,9,0,10,0,8,6,0,0,5,2] [] Required := by
  refine priced 10002 [(435,p 0x1b5ca52452904c839878c520528c2944),(435,p 0x6d7294914a41320e61a3148),(1304,p 0x6d7294914a4111ce61a2948),(435,p 0x6d5294914a4111ce61a2948)] ?_
  decide +kernel

theorem step82082 : Forces 14 118 12 [3,1,0,9,11,10,0,8,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step130391 : Forces 14 118 13 [3,1,0,9,0,10,11,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130392 : Forces 14 118 13 [3,1,12,9,0,10,11,8,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step130393 : Forces 14 118 13 [3,1,0,9,12,10,11,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step130394 : Forces 14 118 13 [3,1,0,9,0,10,11,8,6,12,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x6cd5a86ad22d6822394834518828c2),(555,p 0x366ad431691e31482c518820c2)] ?_
  decide +kernel

theorem step130395 : Forces 14 118 13 [3,1,0,9,0,10,11,8,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step82083 : Forces 14 118 12 [3,1,0,9,0,10,11,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130392⟩, True.intro⟩, step130393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130394⟩, step130395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82084 : Forces 14 118 12 [3,1,0,9,0,10,0,8,6,11,0,5,2] [] Required := by
  refine priced 10003 [(185,p 0x366ad435691ab41528e626414834618830c2),(371,p 0x366ad435691ab41528e622394834618830c2),(370,p 0x1b356a16b49324e61e314824418820c2),(185,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step130396 : Forces 14 118 13 [3,1,0,9,0,10,0,8,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130397 : Forces 14 118 13 [3,1,12,9,0,10,0,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step130398 : Forces 14 118 13 [3,1,0,9,12,10,0,8,6,0,11,5,2] [] Required := by
  refine priced 41 [(3,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x1529492639cc24418818c2)] ?_
  decide +kernel

theorem step159409 : Forces 14 118 14 [3,1,0,9,0,10,12,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159410 : Forces 14 118 14 [3,1,13,9,0,10,12,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step159411 : Forces 14 118 14 [3,1,0,9,13,10,12,8,6,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step159412 : Forces 14 118 14 [3,1,0,9,0,10,12,8,6,13,11,5,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step130399 : Forces 14 118 13 [3,1,0,9,0,10,12,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step159409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159410⟩, True.intro⟩, step159411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130400 : Forces 14 118 13 [3,1,0,9,0,10,0,8,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step82085 : Forces 14 118 12 [3,1,0,9,0,10,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step130396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130397⟩, True.intro⟩, step130398⟩, True.intro⟩, step130399⟩, True.intro⟩, True.intro⟩, step130400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42943 : Forces 14 118 11 [3,1,0,9,0,10,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step82080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82081⟩, True.intro⟩, step82082⟩, True.intro⟩, step82083⟩, True.intro⟩, True.intro⟩, step82084⟩, step82085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82086 : Forces 14 118 12 [3,1,0,9,0,0,10,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step82087 : Forces 14 118 12 [3,1,11,9,0,0,10,8,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step130401 : Forces 14 118 13 [3,1,0,9,11,0,10,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step130402 : Forces 14 118 13 [3,1,12,9,11,0,10,8,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step130403 : Forces 14 118 13 [3,1,0,9,11,12,10,8,6,0,0,5,2] [] Required := by
  refine priced 3333 [(263,p 0x36d9aa48c520528e34618828c2),(88,p 0xdaa529224418818c2)] ?_
  decide +kernel

theorem step130404 : Forces 14 118 13 [3,1,0,9,11,0,10,8,6,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step159413 : Forces 14 118 14 [3,1,0,9,11,0,10,8,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159414 : Forces 14 118 14 [3,1,13,9,11,0,10,8,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step159415 : Forces 14 118 14 [3,1,0,9,11,13,10,8,6,0,12,5,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step159416 : Forces 14 118 14 [3,1,0,9,11,0,10,8,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step130405 : Forces 14 118 13 [3,1,0,9,11,0,10,8,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step159413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159414⟩, True.intro⟩, True.intro⟩, step159415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82088 : Forces 14 118 12 [3,1,0,9,11,0,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130402⟩, True.intro⟩, True.intro⟩, step130403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130404⟩, step130405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130406 : Forces 14 118 13 [3,1,0,9,0,11,10,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130407 : Forces 14 118 13 [3,1,12,9,0,11,10,8,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step130408 : Forces 14 118 13 [3,1,0,9,12,11,10,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step130409 : Forces 14 118 13 [3,1,0,9,0,11,10,8,6,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step159417 : Forces 14 118 14 [3,1,0,9,0,11,10,8,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159418 : Forces 14 118 14 [3,1,13,9,0,11,10,8,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step159419 : Forces 14 118 14 [3,1,0,9,13,11,10,8,6,0,12,5,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step159420 : Forces 14 118 14 [3,1,0,9,0,11,10,8,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step130410 : Forces 14 118 13 [3,1,0,9,0,11,10,8,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step159417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159418⟩, True.intro⟩, step159419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82089 : Forces 14 118 12 [3,1,0,9,0,11,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130407⟩, True.intro⟩, step130408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130409⟩, step130410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82090 : Forces 14 118 12 [3,1,0,9,0,0,10,8,6,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step82091 : Forces 14 118 12 [3,1,0,9,0,0,10,8,6,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step42944 : Forces 14 118 11 [3,1,0,9,0,0,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step82086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82087⟩, True.intro⟩, step82088⟩, step82089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82090⟩, step82091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42945 : Forces 14 118 11 [3,1,0,9,0,0,0,8,6,10,0,5,2] [] Required := by
  refine priced 10002 [(62,p 0x6cd5a86ad235682eaa6414834618828c2),(63,p 0x6cd5a86ad235682aaa2394834518828c2),(625,p 0x6cd5a86ad22d682a9a2394834518828c2),(63,p 0x6cd5a86ad22d682a9a239482c518828c2),(312,p 0x1b316a2689a294824418820c2)] ?_
  decide +kernel

theorem step82092 : Forces 14 118 12 [3,1,0,9,0,0,0,8,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step82093 : Forces 14 118 12 [3,1,11,9,0,0,0,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step130411 : Forces 14 118 13 [3,1,0,9,11,0,0,8,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step130412 : Forces 14 118 13 [3,1,12,9,11,0,0,8,6,0,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x366a922d482a99062873103186),(2,p 0x1b294914a4134473143188),(2,p 0xa52889e318a)] ?_
  decide +kernel

theorem step159421 : Forces 14 118 14 [3,1,0,9,11,12,0,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159422 : Forces 14 118 14 [3,1,13,9,11,12,0,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step184726 : Forces 14 118 17 [3,1,0,9,11,12,13,8,6,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184727 : Forces 14 118 17 [3,1,16,9,11,12,13,8,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step184728 : Forces 14 118 17 [3,1,0,9,11,12,13,8,6,16,10,5,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step180415 : Forces 14 118 16 [3,1,0,9,11,12,13,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step184726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172978 : Forces 14 118 15 [3,1,0,9,11,12,13,8,6,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step180415
  decide +kernel

theorem step159423 : Forces 14 118 14 [3,1,0,9,11,12,13,8,6,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step172978
  decide +kernel

theorem step159424 : Forces 14 118 14 [3,1,0,9,11,12,0,8,6,13,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step130413 : Forces 14 118 13 [3,1,0,9,11,12,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step159421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159423⟩, True.intro⟩, True.intro⟩, step159424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130414 : Forces 14 118 13 [3,1,0,9,11,0,12,8,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step130415 : Forces 14 118 13 [3,1,0,9,11,0,0,8,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step82094 : Forces 14 118 12 [3,1,0,9,11,0,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step130411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130412⟩, True.intro⟩, True.intro⟩, step130413⟩, step130414⟩, True.intro⟩, True.intro⟩, step130415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130416 : Forces 14 118 13 [3,1,0,9,0,11,0,8,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130417 : Forces 14 118 13 [3,1,12,9,0,11,0,8,6,0,10,5,2] [] Required := by
  refine priced 5 [(1,p 0x2a5292447398314a),(1,p 0xa94a48739c294a),(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step159425 : Forces 14 118 14 [3,1,0,9,12,11,0,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159426 : Forces 14 118 14 [3,1,13,9,12,11,0,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step159427 : Forces 14 118 14 [3,1,0,9,12,11,13,8,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step159428 : Forces 14 118 14 [3,1,0,9,12,11,0,8,6,13,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step130418 : Forces 14 118 13 [3,1,0,9,12,11,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step159425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159427⟩, True.intro⟩, True.intro⟩, step159428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159429 : Forces 14 118 14 [3,1,0,9,0,11,12,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159430 : Forces 14 118 14 [3,1,13,9,0,11,12,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step184729 : Forces 14 118 17 [3,1,0,9,13,11,12,8,6,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184730 : Forces 14 118 17 [3,1,16,9,13,11,12,8,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step184731 : Forces 14 118 17 [3,1,0,9,13,11,12,8,6,16,10,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step180416 : Forces 14 118 16 [3,1,0,9,13,11,12,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step184729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172979 : Forces 14 118 15 [3,1,0,9,13,11,12,8,6,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step180416
  decide +kernel

theorem step159431 : Forces 14 118 14 [3,1,0,9,13,11,12,8,6,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step172979
  decide +kernel

theorem step159432 : Forces 14 118 14 [3,1,0,9,0,11,12,8,6,13,10,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step130419 : Forces 14 118 13 [3,1,0,9,0,11,12,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step159429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159430⟩, True.intro⟩, step159431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130420 : Forces 14 118 13 [3,1,0,9,0,11,0,8,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step82095 : Forces 14 118 12 [3,1,0,9,0,11,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step130416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130417⟩, True.intro⟩, step130418⟩, True.intro⟩, step130419⟩, True.intro⟩, True.intro⟩, step130420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130421 : Forces 14 118 13 [3,1,0,9,0,0,11,8,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step130422 : Forces 14 118 13 [3,1,12,9,0,0,11,8,6,0,10,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step159433 : Forces 14 118 14 [3,1,0,9,12,0,11,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159434 : Forces 14 118 14 [3,1,13,9,12,0,11,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step159435 : Forces 14 118 14 [3,1,0,9,12,13,11,8,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step159436 : Forces 14 118 14 [3,1,0,9,12,0,11,8,6,13,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step130423 : Forces 14 118 13 [3,1,0,9,12,0,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step159433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159434⟩, True.intro⟩, True.intro⟩, step159435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159437 : Forces 14 118 14 [3,1,0,9,0,12,11,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159438 : Forces 14 118 14 [3,1,13,9,0,12,11,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step159439 : Forces 14 118 14 [3,1,0,9,13,12,11,8,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step159440 : Forces 14 118 14 [3,1,0,9,0,12,11,8,6,13,10,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step130424 : Forces 14 118 13 [3,1,0,9,0,12,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step159437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159438⟩, True.intro⟩, step159439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130425 : Forces 14 118 13 [3,1,0,9,0,0,11,8,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step82096 : Forces 14 118 12 [3,1,0,9,0,0,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step130421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130422⟩, True.intro⟩, step130423⟩, step130424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82097 : Forces 14 118 12 [3,1,0,9,0,0,0,8,6,11,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step42946 : Forces 14 118 11 [3,1,0,9,0,0,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step82092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82093⟩, True.intro⟩, step82094⟩, step82095⟩, step82096⟩, True.intro⟩, True.intro⟩, step82097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22641 : Forces 14 118 10 [3,1,0,9,0,0,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step42940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42941⟩, True.intro⟩, step42942⟩, step42943⟩, step42944⟩, True.intro⟩, True.intro⟩, step42945⟩, step42946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42947 : Forces 14 118 11 [3,1,0,0,9,0,0,8,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step42948 : Forces 14 118 11 [3,1,10,0,9,0,0,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step82098 : Forces 14 118 12 [3,1,0,10,9,0,0,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step82099 : Forces 14 118 12 [3,1,11,10,9,0,0,8,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step82100 : Forces 14 118 12 [3,1,0,10,9,11,0,8,6,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x36d9aa48d520a94730939441c834618830c2),(351,p 0x36d9aa48d520a92730939439c834618830c2),(526,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step82101 : Forces 14 118 12 [3,1,0,10,9,0,11,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step82102 : Forces 14 118 12 [3,1,0,10,9,0,0,8,6,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step82103 : Forces 14 118 12 [3,1,0,10,9,0,0,8,6,0,11,5,2] [] Required := by
  refine priced 9999 [(513,p 0x1b35491aa4154c9314418834618830c2),(256,p 0x1b354916a4154c831439882c518828c2),(513,p 0x294a22318c1c318818c2)] ?_
  decide +kernel

theorem step42949 : Forces 14 118 11 [3,1,0,10,9,0,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step82098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82099⟩, True.intro⟩, True.intro⟩, step82100⟩, step82101⟩, True.intro⟩, True.intro⟩, step82102⟩, step82103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42950 : Forces 14 118 11 [3,1,0,0,9,10,0,8,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa41528e612729134618830c2),(1,p 0x6db35491aa41524e612728f34618830c2),(3,p 0x1b54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step42951 : Forces 14 118 11 [3,1,0,0,9,0,10,8,6,0,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x6db354916a40a51c992628f2c518828c2),(385,p 0x1b54a52478c628b24418818c2),(384,p 0x1b54a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step42952 : Forces 14 118 11 [3,1,0,0,9,0,0,8,6,10,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x6cd5a86ad235682aa92628f34618830c2),(1,p 0x6cd5a86ad22d682a992628f34518828c2),(1,p 0x6cd5a86ad22d682a992628d2c518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step42953 : Forces 14 118 11 [3,1,0,0,9,0,0,8,6,0,10,5,2] [] Required := by
  refine priced 10004 [(345,p 0x366a9235482a992629134618828c2),(345,p 0x366a9235482a992628f2c518828c2),(1034,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step22642 : Forces 14 118 10 [3,1,0,0,9,0,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step42947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42948⟩, step42949⟩, True.intro⟩, step42950⟩, step42951⟩, True.intro⟩, True.intro⟩, step42952⟩, step42953⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
