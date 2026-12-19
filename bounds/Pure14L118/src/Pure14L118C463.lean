import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32330 : Forces 14 118 11 [1,3,0,0,8,0,6,0,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step32331 : Forces 14 118 11 [1,3,10,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step60564 : Forces 14 118 12 [1,3,0,10,8,0,6,0,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step60565 : Forces 14 118 12 [1,3,11,10,8,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step104457 : Forces 14 118 13 [1,3,0,10,8,11,6,0,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6b948389418420a34518828c2),(2,p 0x6d554941c420c24418820c2),(2,p 0x2a9a6420e1c318818c2)] ?_
  decide +kernel

theorem step104458 : Forces 14 118 13 [1,3,12,10,8,11,6,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step104459 : Forces 14 118 13 [1,3,0,10,8,11,6,12,0,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step144344 : Forces 14 118 14 [1,3,0,10,8,11,6,0,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step144345 : Forces 14 118 14 [1,3,13,10,8,11,6,0,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step144346 : Forces 14 118 14 [1,3,0,10,8,11,6,13,12,0,9,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step144347 : Forces 14 118 14 [1,3,0,10,8,11,6,0,12,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step104460 : Forces 14 118 13 [1,3,0,10,8,11,6,0,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step144344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144346⟩, True.intro⟩, step144347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144348 : Forces 14 118 14 [1,3,0,10,8,11,6,0,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36b948389418420a34518828c2),(2,p 0x1554941c420c24418820c2),(2,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step144349 : Forces 14 118 14 [1,3,13,10,8,11,6,0,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step144350 : Forces 14 118 14 [1,3,0,10,8,11,6,13,0,12,9,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step144351 : Forces 14 118 14 [1,3,0,10,8,11,6,0,13,12,9,5,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step104461 : Forces 14 118 13 [1,3,0,10,8,11,6,0,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step144348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144350⟩, step144351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60566 : Forces 14 118 12 [1,3,0,10,8,11,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step104457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104459⟩, step104460⟩, step104461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104462 : Forces 14 118 13 [1,3,0,10,8,0,6,11,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104463 : Forces 14 118 13 [1,3,12,10,8,0,6,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step104464 : Forces 14 118 13 [1,3,0,10,8,12,6,11,0,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step144352 : Forces 14 118 14 [1,3,0,10,8,0,6,11,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144353 : Forces 14 118 14 [1,3,13,10,8,0,6,11,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176553 : Forces 14 118 16 [1,3,0,10,8,13,6,11,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176554 : Forces 14 118 16 [1,3,15,10,8,13,6,11,12,0,9,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step176555 : Forces 14 118 16 [1,3,0,10,8,13,6,11,12,15,9,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step166294 : Forces 14 118 15 [1,3,0,10,8,13,6,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step176553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144354 : Forces 14 118 14 [1,3,0,10,8,13,6,11,12,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166294
  decide +kernel

theorem step144355 : Forces 14 118 14 [1,3,0,10,8,0,6,11,12,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step104465 : Forces 14 118 13 [1,3,0,10,8,0,6,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step144352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144353⟩, True.intro⟩, True.intro⟩, step144354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144356 : Forces 14 118 14 [1,3,0,10,8,0,6,11,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step144357 : Forces 14 118 14 [1,3,13,10,8,0,6,11,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step144358 : Forces 14 118 14 [1,3,0,10,8,13,6,11,0,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step144359 : Forces 14 118 14 [1,3,0,10,8,0,6,11,13,12,9,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step104466 : Forces 14 118 13 [1,3,0,10,8,0,6,11,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step144356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144357⟩, True.intro⟩, True.intro⟩, step144358⟩, True.intro⟩, True.intro⟩, step144359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60567 : Forces 14 118 12 [1,3,0,10,8,0,6,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step104462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104463⟩, True.intro⟩, True.intro⟩, step104464⟩, True.intro⟩, True.intro⟩, step104465⟩, step104466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104467 : Forces 14 118 13 [1,3,0,10,8,0,6,0,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step104468 : Forces 14 118 13 [1,3,12,10,8,0,6,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step104469 : Forces 14 118 13 [1,3,0,10,8,12,6,0,11,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step104470 : Forces 14 118 13 [1,3,0,10,8,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step104471 : Forces 14 118 13 [1,3,0,10,8,0,6,0,11,12,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x2a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step60568 : Forces 14 118 12 [1,3,0,10,8,0,6,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step104467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104468⟩, True.intro⟩, True.intro⟩, step104469⟩, True.intro⟩, step104470⟩, True.intro⟩, step104471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104472 : Forces 14 118 13 [1,3,0,10,8,0,6,0,0,11,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdae520e4c8314398834518828c2),(2,p 0xaaa4a0e447314318824418820c2),(2,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step104473 : Forces 14 118 13 [1,3,12,10,8,0,6,0,0,11,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step104474 : Forces 14 118 13 [1,3,0,10,8,12,6,0,0,11,9,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step104475 : Forces 14 118 13 [1,3,0,10,8,0,6,12,0,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step104476 : Forces 14 118 13 [1,3,0,10,8,0,6,0,12,11,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x2a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step60569 : Forces 14 118 12 [1,3,0,10,8,0,6,0,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step104472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104473⟩, True.intro⟩, True.intro⟩, step104474⟩, True.intro⟩, step104475⟩, step104476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32332 : Forces 14 118 11 [1,3,0,10,8,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step60564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60565⟩, True.intro⟩, True.intro⟩, step60566⟩, True.intro⟩, step60567⟩, step60568⟩, step60569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32333 : Forces 14 118 11 [1,3,0,0,8,10,6,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step32334 : Forces 14 118 11 [1,3,0,0,8,0,6,10,0,0,9,5,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step60570 : Forces 14 118 12 [1,3,0,0,8,0,6,0,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step60571 : Forces 14 118 12 [1,3,11,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step104477 : Forces 14 118 13 [1,3,0,11,8,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step104478 : Forces 14 118 13 [1,3,12,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step144360 : Forces 14 118 14 [1,3,0,11,8,12,6,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step144361 : Forces 14 118 14 [1,3,13,11,8,12,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step144362 : Forces 14 118 14 [1,3,0,11,8,12,6,13,10,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step144363 : Forces 14 118 14 [1,3,0,11,8,12,6,0,10,13,9,5,2] [] Required := by
  refine collision 3 7 8 12 37 ?_
  decide +kernel

theorem step104479 : Forces 14 118 13 [1,3,0,11,8,12,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step144360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144362⟩, True.intro⟩, step144363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144364 : Forces 14 118 14 [1,3,0,11,8,0,6,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144365 : Forces 14 118 14 [1,3,13,11,8,0,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step144366 : Forces 14 118 14 [1,3,0,11,8,13,6,12,10,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step144367 : Forces 14 118 14 [1,3,0,11,8,0,6,12,10,13,9,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step104480 : Forces 14 118 13 [1,3,0,11,8,0,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step144364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144365⟩, True.intro⟩, True.intro⟩, step144366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104481 : Forces 14 118 13 [1,3,0,11,8,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x2a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step60572 : Forces 14 118 12 [1,3,0,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step104477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104478⟩, True.intro⟩, True.intro⟩, step104479⟩, True.intro⟩, step104480⟩, True.intro⟩, step104481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104482 : Forces 14 118 13 [1,3,0,0,8,11,6,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step104483 : Forces 14 118 13 [1,3,12,0,8,11,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step144368 : Forces 14 118 14 [1,3,0,12,8,11,6,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step144369 : Forces 14 118 14 [1,3,13,12,8,11,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step144370 : Forces 14 118 14 [1,3,0,12,8,11,6,13,10,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step144371 : Forces 14 118 14 [1,3,0,12,8,11,6,0,10,13,9,5,2] [] Required := by
  refine collision 3 7 8 12 37 ?_
  decide +kernel

theorem step104484 : Forces 14 118 13 [1,3,0,12,8,11,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step144368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144370⟩, True.intro⟩, step144371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144372 : Forces 14 118 14 [1,3,0,0,8,11,6,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step144373 : Forces 14 118 14 [1,3,13,0,8,11,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176556 : Forces 14 118 16 [1,3,0,13,8,11,6,12,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176557 : Forces 14 118 16 [1,3,15,13,8,11,6,12,10,0,9,5,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step176558 : Forces 14 118 16 [1,3,0,13,8,11,6,12,10,15,9,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step166295 : Forces 14 118 15 [1,3,0,13,8,11,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step176556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144374 : Forces 14 118 14 [1,3,0,13,8,11,6,12,10,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166295
  decide +kernel

theorem step144375 : Forces 14 118 14 [1,3,0,0,8,11,6,12,10,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step104485 : Forces 14 118 13 [1,3,0,0,8,11,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step144372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144373⟩, step144374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104486 : Forces 14 118 13 [1,3,0,0,8,11,6,0,10,12,9,5,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step60573 : Forces 14 118 12 [1,3,0,0,8,11,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step104482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104483⟩, step104484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104485⟩, True.intro⟩, step104486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104487 : Forces 14 118 13 [1,3,0,0,8,0,6,11,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step104488 : Forces 14 118 13 [1,3,12,0,8,0,6,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step144376 : Forces 14 118 14 [1,3,0,12,8,0,6,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144377 : Forces 14 118 14 [1,3,13,12,8,0,6,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step144378 : Forces 14 118 14 [1,3,0,12,8,13,6,11,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step144379 : Forces 14 118 14 [1,3,0,12,8,0,6,11,10,13,9,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step104489 : Forces 14 118 13 [1,3,0,12,8,0,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step144376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144377⟩, True.intro⟩, True.intro⟩, step144378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144380 : Forces 14 118 14 [1,3,0,0,8,12,6,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step144381 : Forces 14 118 14 [1,3,13,0,8,12,6,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step144382 : Forces 14 118 14 [1,3,0,13,8,12,6,11,10,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step144383 : Forces 14 118 14 [1,3,0,0,8,12,6,11,10,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step104490 : Forces 14 118 13 [1,3,0,0,8,12,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step144380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144381⟩, step144382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104491 : Forces 14 118 13 [1,3,0,0,8,0,6,11,10,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step60574 : Forces 14 118 12 [1,3,0,0,8,0,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step104487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104488⟩, step104489⟩, True.intro⟩, step104490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60575 : Forces 14 118 12 [1,3,0,0,8,0,6,0,10,11,9,5,2] [] Required := by
  refine priced 10001 [(526,p 0x5ca41c990628f2c518828c2),(527,p 0x54941c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step32335 : Forces 14 118 11 [1,3,0,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step60570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60571⟩, step60572⟩, True.intro⟩, step60573⟩, True.intro⟩, step60574⟩, True.intro⟩, step60575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60576 : Forces 14 118 12 [1,3,0,0,8,0,6,0,0,10,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b5ca41c990628f34518828c2),(2,p 0x1554941c88e628d24418820c2),(2,p 0x134c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step60577 : Forces 14 118 12 [1,3,11,0,8,0,6,0,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step60578 : Forces 14 118 12 [1,3,0,11,8,0,6,0,0,10,9,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step60579 : Forces 14 118 12 [1,3,0,0,8,11,6,0,0,10,9,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step104492 : Forces 14 118 13 [1,3,0,0,8,0,6,11,0,10,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step104493 : Forces 14 118 13 [1,3,12,0,8,0,6,11,0,10,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step144384 : Forces 14 118 14 [1,3,0,12,8,0,6,11,0,10,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step144385 : Forces 14 118 14 [1,3,13,12,8,0,6,11,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step144386 : Forces 14 118 14 [1,3,0,12,8,13,6,11,0,10,9,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step144387 : Forces 14 118 14 [1,3,0,12,8,0,6,11,13,10,9,5,2] [] Required := by
  refine collision 7 9 9 12 24 ?_
  decide +kernel

theorem step104494 : Forces 14 118 13 [1,3,0,12,8,0,6,11,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step144384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144385⟩, True.intro⟩, True.intro⟩, step144386⟩, True.intro⟩, True.intro⟩, step144387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104495 : Forces 14 118 13 [1,3,0,0,8,12,6,11,0,10,9,5,2] [] Required := by
  refine collision 4 7 9 13 26 ?_
  decide +kernel

theorem step104496 : Forces 14 118 13 [1,3,0,0,8,0,6,11,12,10,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step60580 : Forces 14 118 12 [1,3,0,0,8,0,6,11,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step104492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104493⟩, step104494⟩, True.intro⟩, step104495⟩, True.intro⟩, True.intro⟩, step104496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60581 : Forces 14 118 12 [1,3,0,0,8,0,6,0,11,10,9,5,2] [] Required := by
  refine priced 10001 [(526,p 0x5ca41c990628f2c518828c2),(527,p 0x54941c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step32336 : Forces 14 118 11 [1,3,0,0,8,0,6,0,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step60576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60577⟩, step60578⟩, True.intro⟩, step60579⟩, True.intro⟩, step60580⟩, step60581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17439 : Forces 14 118 10 [1,3,0,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32331⟩, step32332⟩, True.intro⟩, step32333⟩, True.intro⟩, step32334⟩, step32335⟩, step32336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17440 : Forces 14 118 10 [1,3,0,0,0,8,6,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step17441 : Forces 14 118 10 [1,3,9,0,0,8,6,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x175532108162108)] ?_
  decide +kernel

theorem step32337 : Forces 14 118 11 [1,3,0,9,0,8,6,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32338 : Forces 14 118 11 [1,3,10,9,0,8,6,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step60582 : Forces 14 118 12 [1,3,0,9,10,8,6,0,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db6b948389418420a34518828c2),(2,p 0x1b6d554941c420c24418820c2),(2,p 0xdaa9a6420e1c318818c2)] ?_
  decide +kernel

theorem step60583 : Forces 14 118 12 [1,3,11,9,10,8,6,0,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step60584 : Forces 14 118 12 [1,3,0,9,10,8,6,11,0,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xdb6b94940949c4a4c2c418820c2),(1,p 0xdb6a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step104497 : Forces 14 118 13 [1,3,0,9,10,8,6,0,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step104498 : Forces 14 118 13 [1,3,12,9,10,8,6,0,11,0,0,5,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step104499 : Forces 14 118 13 [1,3,0,9,10,8,6,12,11,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step144388 : Forces 14 118 14 [1,3,0,9,10,8,6,0,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step144389 : Forces 14 118 14 [1,3,13,9,10,8,6,0,11,12,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step144390 : Forces 14 118 14 [1,3,0,9,10,8,6,13,11,12,0,5,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step144391 : Forces 14 118 14 [1,3,0,9,10,8,6,0,11,12,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step104500 : Forces 14 118 13 [1,3,0,9,10,8,6,0,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step144388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144390⟩, True.intro⟩, True.intro⟩, step144391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104501 : Forces 14 118 13 [1,3,0,9,10,8,6,0,11,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60585 : Forces 14 118 12 [1,3,0,9,10,8,6,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step104497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104499⟩, True.intro⟩, step104500⟩, step104501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104502 : Forces 14 118 13 [1,3,0,9,10,8,6,0,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step104503 : Forces 14 118 13 [1,3,12,9,10,8,6,0,0,11,0,5,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step104504 : Forces 14 118 13 [1,3,0,9,10,8,6,12,0,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step144392 : Forces 14 118 14 [1,3,0,9,10,8,6,0,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step144393 : Forces 14 118 14 [1,3,13,9,10,8,6,0,12,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step144394 : Forces 14 118 14 [1,3,0,9,10,8,6,13,12,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step144395 : Forces 14 118 14 [1,3,0,9,10,8,6,0,12,11,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step104505 : Forces 14 118 13 [1,3,0,9,10,8,6,0,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step144392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144394⟩, True.intro⟩, True.intro⟩, step144395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104506 : Forces 14 118 13 [1,3,0,9,10,8,6,0,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60586 : Forces 14 118 12 [1,3,0,9,10,8,6,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step104502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104504⟩, step104505⟩, True.intro⟩, step104506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60587 : Forces 14 118 12 [1,3,0,9,10,8,6,0,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32339 : Forces 14 118 11 [1,3,0,9,10,8,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60584⟩, step60585⟩, step60586⟩, step60587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60588 : Forces 14 118 12 [1,3,0,9,0,8,6,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step60589 : Forces 14 118 12 [1,3,11,9,0,8,6,10,0,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step60590 : Forces 14 118 12 [1,3,0,9,11,8,6,10,0,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xdb6b94940949c4a4c2c418820c2),(1,p 0xdb6a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step104507 : Forces 14 118 13 [1,3,0,9,0,8,6,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step104508 : Forces 14 118 13 [1,3,12,9,0,8,6,10,11,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step104509 : Forces 14 118 13 [1,3,0,9,12,8,6,10,11,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step144396 : Forces 14 118 14 [1,3,0,9,0,8,6,10,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144397 : Forces 14 118 14 [1,3,13,9,0,8,6,10,11,12,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step144398 : Forces 14 118 14 [1,3,0,9,13,8,6,10,11,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step144399 : Forces 14 118 14 [1,3,0,9,0,8,6,10,11,12,13,5,2] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step104510 : Forces 14 118 13 [1,3,0,9,0,8,6,10,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step144396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144397⟩, True.intro⟩, step144398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144400 : Forces 14 118 14 [1,3,0,9,0,8,6,10,11,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step144401 : Forces 14 118 14 [1,3,13,9,0,8,6,10,11,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144402 : Forces 14 118 14 [1,3,0,9,13,8,6,10,11,0,12,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step144403 : Forces 14 118 14 [1,3,0,9,0,8,6,10,11,13,12,5,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step104511 : Forces 14 118 13 [1,3,0,9,0,8,6,10,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step144400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144401⟩, True.intro⟩, step144402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60591 : Forces 14 118 12 [1,3,0,9,0,8,6,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step104507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104508⟩, True.intro⟩, step104509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104510⟩, step104511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104512 : Forces 14 118 13 [1,3,0,9,0,8,6,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step104513 : Forces 14 118 13 [1,3,12,9,0,8,6,10,0,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step104514 : Forces 14 118 13 [1,3,0,9,12,8,6,10,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step144404 : Forces 14 118 14 [1,3,0,9,0,8,6,10,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144405 : Forces 14 118 14 [1,3,13,9,0,8,6,10,12,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step144406 : Forces 14 118 14 [1,3,0,9,13,8,6,10,12,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step144407 : Forces 14 118 14 [1,3,0,9,0,8,6,10,12,11,13,5,2] [] Required := by
  refine collision 5 8 9 11 24 ?_
  decide +kernel

theorem step104515 : Forces 14 118 13 [1,3,0,9,0,8,6,10,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step144404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144405⟩, True.intro⟩, step144406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144408 : Forces 14 118 14 [1,3,0,9,0,8,6,10,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step144409 : Forces 14 118 14 [1,3,13,9,0,8,6,10,0,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144410 : Forces 14 118 14 [1,3,0,9,13,8,6,10,0,11,12,5,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step144411 : Forces 14 118 14 [1,3,0,9,0,8,6,10,13,11,12,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step104516 : Forces 14 118 13 [1,3,0,9,0,8,6,10,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step144408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144409⟩, True.intro⟩, step144410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60592 : Forces 14 118 12 [1,3,0,9,0,8,6,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step104512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104513⟩, True.intro⟩, step104514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104515⟩, True.intro⟩, step104516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60593 : Forces 14 118 12 [1,3,0,9,0,8,6,10,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32340 : Forces 14 118 11 [1,3,0,9,0,8,6,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60589⟩, True.intro⟩, step60590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60591⟩, step60592⟩, step60593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60594 : Forces 14 118 12 [1,3,0,9,0,8,6,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step60595 : Forces 14 118 12 [1,3,11,9,0,8,6,0,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step104517 : Forces 14 118 13 [1,3,0,9,11,8,6,0,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step104518 : Forces 14 118 13 [1,3,12,9,11,8,6,0,10,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step104519 : Forces 14 118 13 [1,3,0,9,11,8,6,12,10,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step144412 : Forces 14 118 14 [1,3,0,9,11,8,6,0,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step144413 : Forces 14 118 14 [1,3,13,9,11,8,6,0,10,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step144414 : Forces 14 118 14 [1,3,0,9,11,8,6,13,10,12,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step144415 : Forces 14 118 14 [1,3,0,9,11,8,6,0,10,12,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104520 : Forces 14 118 13 [1,3,0,9,11,8,6,0,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step144412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144414⟩, True.intro⟩, True.intro⟩, step144415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104521 : Forces 14 118 13 [1,3,0,9,11,8,6,0,10,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60596 : Forces 14 118 12 [1,3,0,9,11,8,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step104517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104519⟩, True.intro⟩, step104520⟩, step104521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104522 : Forces 14 118 13 [1,3,0,9,0,8,6,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step104523 : Forces 14 118 13 [1,3,12,9,0,8,6,11,10,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step104524 : Forces 14 118 13 [1,3,0,9,12,8,6,11,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step144416 : Forces 14 118 14 [1,3,0,9,0,8,6,11,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144417 : Forces 14 118 14 [1,3,13,9,0,8,6,11,10,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step144418 : Forces 14 118 14 [1,3,0,9,13,8,6,11,10,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step144419 : Forces 14 118 14 [1,3,0,9,0,8,6,11,10,12,13,5,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step104525 : Forces 14 118 13 [1,3,0,9,0,8,6,11,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step144416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144417⟩, True.intro⟩, step144418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104526 : Forces 14 118 13 [1,3,0,9,0,8,6,11,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step60597 : Forces 14 118 12 [1,3,0,9,0,8,6,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step104522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104523⟩, True.intro⟩, step104524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104525⟩, step104526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104527 : Forces 14 118 13 [1,3,0,9,0,8,6,0,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step104528 : Forces 14 118 13 [1,3,12,9,0,8,6,0,10,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step104529 : Forces 14 118 13 [1,3,0,9,12,8,6,0,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step144420 : Forces 14 118 14 [1,3,0,9,0,8,6,12,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144421 : Forces 14 118 14 [1,3,13,9,0,8,6,12,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step144422 : Forces 14 118 14 [1,3,0,9,13,8,6,12,10,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step144423 : Forces 14 118 14 [1,3,0,9,0,8,6,12,10,11,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step104530 : Forces 14 118 13 [1,3,0,9,0,8,6,12,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step144420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144421⟩, True.intro⟩, step144422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144424 : Forces 14 118 14 [1,3,0,9,0,8,6,0,10,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step144425 : Forces 14 118 14 [1,3,13,9,0,8,6,0,10,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144426 : Forces 14 118 14 [1,3,0,9,13,8,6,0,10,11,12,5,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step144427 : Forces 14 118 14 [1,3,0,9,0,8,6,13,10,11,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step104531 : Forces 14 118 13 [1,3,0,9,0,8,6,0,10,11,12,5,2] [] Required := by
  refine splitGap ?_ step144424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144425⟩, True.intro⟩, step144426⟩, True.intro⟩, True.intro⟩, step144427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60598 : Forces 14 118 12 [1,3,0,9,0,8,6,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step104527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104528⟩, True.intro⟩, step104529⟩, True.intro⟩, True.intro⟩, step104530⟩, True.intro⟩, True.intro⟩, step104531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104532 : Forces 14 118 13 [1,3,0,9,0,8,6,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step104533 : Forces 14 118 13 [1,3,12,9,0,8,6,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step144428 : Forces 14 118 14 [1,3,0,9,12,8,6,0,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step144429 : Forces 14 118 14 [1,3,13,9,12,8,6,0,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step144430 : Forces 14 118 14 [1,3,0,9,12,8,6,13,10,0,11,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step144431 : Forces 14 118 14 [1,3,0,9,12,8,6,0,10,13,11,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step104534 : Forces 14 118 13 [1,3,0,9,12,8,6,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step144428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144430⟩, True.intro⟩, step144431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104535 : Forces 14 118 13 [1,3,0,9,0,8,6,12,10,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step144432 : Forces 14 118 14 [1,3,0,9,0,8,6,0,10,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step144433 : Forces 14 118 14 [1,3,13,9,0,8,6,0,10,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step144434 : Forces 14 118 14 [1,3,0,9,13,8,6,0,10,12,11,5,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step144435 : Forces 14 118 14 [1,3,0,9,0,8,6,13,10,12,11,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step104536 : Forces 14 118 13 [1,3,0,9,0,8,6,0,10,12,11,5,2] [] Required := by
  refine splitGap ?_ step144432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144433⟩, True.intro⟩, step144434⟩, True.intro⟩, True.intro⟩, step144435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60599 : Forces 14 118 12 [1,3,0,9,0,8,6,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step104532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104533⟩, True.intro⟩, step104534⟩, True.intro⟩, True.intro⟩, step104535⟩, True.intro⟩, step104536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32341 : Forces 14 118 11 [1,3,0,9,0,8,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step60594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60595⟩, True.intro⟩, step60596⟩, True.intro⟩, True.intro⟩, step60597⟩, True.intro⟩, step60598⟩, step60599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60600 : Forces 14 118 12 [1,3,0,9,0,8,6,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step60601 : Forces 14 118 12 [1,3,11,9,0,8,6,0,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step104537 : Forces 14 118 13 [1,3,0,9,11,8,6,0,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step104538 : Forces 14 118 13 [1,3,12,9,11,8,6,0,0,10,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step144436 : Forces 14 118 14 [1,3,0,9,11,8,6,12,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144437 : Forces 14 118 14 [1,3,13,9,11,8,6,12,0,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step144438 : Forces 14 118 14 [1,3,0,9,11,8,6,12,13,10,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step144439 : Forces 14 118 14 [1,3,0,9,11,8,6,12,0,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104539 : Forces 14 118 13 [1,3,0,9,11,8,6,12,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step144436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144438⟩, True.intro⟩, step144439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144440 : Forces 14 118 14 [1,3,0,9,11,8,6,0,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step144441 : Forces 14 118 14 [1,3,13,9,11,8,6,0,12,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step144442 : Forces 14 118 14 [1,3,0,9,11,8,6,13,12,10,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step144443 : Forces 14 118 14 [1,3,0,9,11,8,6,0,12,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104540 : Forces 14 118 13 [1,3,0,9,11,8,6,0,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step144440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144442⟩, True.intro⟩, True.intro⟩, step144443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104541 : Forces 14 118 13 [1,3,0,9,11,8,6,0,0,10,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60602 : Forces 14 118 12 [1,3,0,9,11,8,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step104537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104539⟩, step104540⟩, True.intro⟩, step104541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104542 : Forces 14 118 13 [1,3,0,9,0,8,6,11,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step104543 : Forces 14 118 13 [1,3,12,9,0,8,6,11,0,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step144444 : Forces 14 118 14 [1,3,0,9,12,8,6,11,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144445 : Forces 14 118 14 [1,3,13,9,12,8,6,11,0,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step144446 : Forces 14 118 14 [1,3,0,9,12,8,6,11,13,10,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a85ad22c418820c2)] ?_
  decide +kernel

theorem step144447 : Forces 14 118 14 [1,3,0,9,12,8,6,11,0,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104544 : Forces 14 118 13 [1,3,0,9,12,8,6,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step144444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144446⟩, True.intro⟩, step144447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144448 : Forces 14 118 14 [1,3,0,9,0,8,6,11,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144449 : Forces 14 118 14 [1,3,13,9,0,8,6,11,12,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step144450 : Forces 14 118 14 [1,3,0,9,13,8,6,11,12,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step144451 : Forces 14 118 14 [1,3,0,9,0,8,6,11,12,10,13,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step104545 : Forces 14 118 13 [1,3,0,9,0,8,6,11,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step144448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144449⟩, True.intro⟩, step144450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104546 : Forces 14 118 13 [1,3,0,9,0,8,6,11,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step60603 : Forces 14 118 12 [1,3,0,9,0,8,6,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step104542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104543⟩, True.intro⟩, step104544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104545⟩, True.intro⟩, step104546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104547 : Forces 14 118 13 [1,3,0,9,0,8,6,0,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step104548 : Forces 14 118 13 [1,3,12,9,0,8,6,0,11,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step104549 : Forces 14 118 13 [1,3,0,9,12,8,6,0,11,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step144452 : Forces 14 118 14 [1,3,0,9,0,8,6,12,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144453 : Forces 14 118 14 [1,3,13,9,0,8,6,12,11,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step144454 : Forces 14 118 14 [1,3,0,9,13,8,6,12,11,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step144455 : Forces 14 118 14 [1,3,0,9,0,8,6,12,11,10,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step104550 : Forces 14 118 13 [1,3,0,9,0,8,6,12,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step144452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144453⟩, True.intro⟩, step144454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104551 : Forces 14 118 13 [1,3,0,9,0,8,6,0,11,10,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step60604 : Forces 14 118 12 [1,3,0,9,0,8,6,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step104547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104548⟩, True.intro⟩, step104549⟩, True.intro⟩, True.intro⟩, step104550⟩, True.intro⟩, True.intro⟩, step104551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60605 : Forces 14 118 12 [1,3,0,9,0,8,6,0,0,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0xbaa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step32342 : Forces 14 118 11 [1,3,0,9,0,8,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step60600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60601⟩, True.intro⟩, step60602⟩, True.intro⟩, True.intro⟩, step60603⟩, step60604⟩, True.intro⟩, step60605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60606 : Forces 14 118 12 [1,3,0,9,0,8,6,0,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e250622394834518828c2),(2,p 0x36aaa4a0e21061e314824418820c2),(2,p 0x5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step60607 : Forces 14 118 12 [1,3,11,9,0,8,6,0,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step104552 : Forces 14 118 13 [1,3,0,9,11,8,6,0,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6b948389418420a34518828c2),(2,p 0x6d554941c420c24418820c2),(2,p 0x2a9a6420e1c318818c2)] ?_
  decide +kernel

theorem step104553 : Forces 14 118 13 [1,3,12,9,11,8,6,0,0,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step104554 : Forces 14 118 13 [1,3,0,9,11,8,6,12,0,0,10,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5494a04a4e24418820c2),(1666,p 0x2a4a52),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step144456 : Forces 14 118 14 [1,3,0,9,11,8,6,0,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step144457 : Forces 14 118 14 [1,3,13,9,11,8,6,0,12,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step144458 : Forces 14 118 14 [1,3,0,9,11,8,6,13,12,0,10,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step144459 : Forces 14 118 14 [1,3,0,9,11,8,6,0,12,13,10,5,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step104555 : Forces 14 118 13 [1,3,0,9,11,8,6,0,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step144456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144458⟩, True.intro⟩, step144459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104556 : Forces 14 118 13 [1,3,0,9,11,8,6,0,0,12,10,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x174c941c420c24418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step60608 : Forces 14 118 12 [1,3,0,9,11,8,6,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step104552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104554⟩, step104555⟩, step104556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60609 : Forces 14 118 12 [1,3,0,9,0,8,6,11,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step104557 : Forces 14 118 13 [1,3,0,9,0,8,6,0,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step104558 : Forces 14 118 13 [1,3,12,9,0,8,6,0,11,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step144460 : Forces 14 118 14 [1,3,0,9,12,8,6,0,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step144461 : Forces 14 118 14 [1,3,13,9,12,8,6,0,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182488 : Forces 14 118 17 [1,3,0,9,12,8,6,13,11,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182489 : Forces 14 118 17 [1,3,16,9,12,8,6,13,11,0,10,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step182490 : Forces 14 118 17 [1,3,0,9,12,8,6,13,11,16,10,5,2] [] Required := by
  refine collision 4 7 9 11 26 ?_
  decide +kernel

theorem step176559 : Forces 14 118 16 [1,3,0,9,12,8,6,13,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step182488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166296 : Forces 14 118 15 [1,3,0,9,12,8,6,13,11,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176559
  decide +kernel

theorem step144462 : Forces 14 118 14 [1,3,0,9,12,8,6,13,11,0,10,5,2] [] Required := by
  refine advance 5 7 ?_ step166296
  decide +kernel

theorem step144463 : Forces 14 118 14 [1,3,0,9,12,8,6,0,11,13,10,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x4c941c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step104559 : Forces 14 118 13 [1,3,0,9,12,8,6,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step144460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144462⟩, True.intro⟩, step144463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144464 : Forces 14 118 14 [1,3,0,9,0,8,6,12,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step144465 : Forces 14 118 14 [1,3,13,9,0,8,6,12,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182491 : Forces 14 118 17 [1,3,0,9,13,8,6,12,11,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182492 : Forces 14 118 17 [1,3,16,9,13,8,6,12,11,0,10,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step182493 : Forces 14 118 17 [1,3,0,9,13,8,6,12,11,16,10,5,2] [] Required := by
  refine collision 5 8 9 11 26 ?_
  decide +kernel

theorem step176560 : Forces 14 118 16 [1,3,0,9,13,8,6,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step182491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166297 : Forces 14 118 15 [1,3,0,9,13,8,6,12,11,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176560
  decide +kernel

theorem step144466 : Forces 14 118 14 [1,3,0,9,13,8,6,12,11,0,10,5,2] [] Required := by
  refine advance 5 7 ?_ step166297
  decide +kernel

theorem step144467 : Forces 14 118 14 [1,3,0,9,0,8,6,12,11,13,10,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step104560 : Forces 14 118 13 [1,3,0,9,0,8,6,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step144464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144465⟩, True.intro⟩, step144466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104561 : Forces 14 118 13 [1,3,0,9,0,8,6,0,11,12,10,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step60610 : Forces 14 118 12 [1,3,0,9,0,8,6,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step104557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104558⟩, True.intro⟩, step104559⟩, True.intro⟩, True.intro⟩, step104560⟩, True.intro⟩, step104561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60611 : Forces 14 118 12 [1,3,0,9,0,8,6,0,0,11,10,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xba64a0e21061e314824418820c2),(1666,p 0x4c8420294a)] ?_
  decide +kernel

theorem step32343 : Forces 14 118 11 [1,3,0,9,0,8,6,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step60606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60607⟩, True.intro⟩, step60608⟩, True.intro⟩, True.intro⟩, step60609⟩, step60610⟩, step60611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17442 : Forces 14 118 10 [1,3,0,9,0,8,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32338⟩, True.intro⟩, step32339⟩, True.intro⟩, True.intro⟩, step32340⟩, step32341⟩, step32342⟩, step32343⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
