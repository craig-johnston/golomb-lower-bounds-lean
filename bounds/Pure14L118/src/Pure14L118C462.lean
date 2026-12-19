import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32323 : Forces 14 118 11 [1,3,0,0,8,0,6,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step60528 : Forces 14 118 12 [1,3,10,0,8,0,6,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step60529 : Forces 14 118 12 [1,3,10,11,8,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step104382 : Forces 14 118 13 [1,3,10,0,8,11,6,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step104383 : Forces 14 118 13 [1,3,10,12,8,11,6,0,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step104384 : Forces 14 118 13 [1,3,10,0,8,11,6,12,0,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step176535 : Forces 14 118 16 [1,3,10,0,8,11,6,0,12,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step176536 : Forces 14 118 16 [1,3,10,15,8,11,6,0,12,9,0,5,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step176537 : Forces 14 118 16 [1,3,10,0,8,11,6,15,12,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step182483 : Forces 14 118 17 [1,3,10,0,8,11,6,0,12,9,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step182484 : Forces 14 118 17 [1,3,10,16,8,11,6,0,12,9,15,5,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step182485 : Forces 14 118 17 [1,3,10,0,8,11,6,16,12,9,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step176538 : Forces 14 118 16 [1,3,10,0,8,11,6,0,12,9,15,5,2] [] Required := by
  refine splitGap ?_ step182483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166288 : Forces 14 118 15 [1,3,10,0,8,11,6,0,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step176535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176537⟩, True.intro⟩, True.intro⟩, step176538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144288 : Forces 14 118 14 [1,3,10,0,8,11,6,0,12,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166288
  decide +kernel

theorem step104385 : Forces 14 118 13 [1,3,10,0,8,11,6,0,12,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step144288
  decide +kernel

theorem step104386 : Forces 14 118 13 [1,3,10,0,8,11,6,0,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60530 : Forces 14 118 12 [1,3,10,0,8,11,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104384⟩, step104385⟩, True.intro⟩, step104386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104387 : Forces 14 118 13 [1,3,10,0,8,0,6,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step104388 : Forces 14 118 13 [1,3,10,12,8,0,6,11,0,9,0,5,2] [] Required := by
  refine priced 10000 [(189,p 0x366ad46ca4a0524e4c83143988),(377,p 0x366ad464a4a0524e4c83143988),(189,p 0x366ad464a4a0524e4c73143988),(94,p 0x1b356a2a4a50252722398a),(283,p 0x1b316a2a4a50252722398a),(283,p 0x1b316a2a4a5025271e398a),(94,p 0x1b2d6a2a4a5025271e398a)] ?_
  decide +kernel

theorem step176539 : Forces 14 118 16 [1,3,10,0,8,12,6,11,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176540 : Forces 14 118 16 [1,3,10,15,8,12,6,11,0,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step176541 : Forces 14 118 16 [1,3,10,0,8,12,6,11,15,9,0,5,2] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step176542 : Forces 14 118 16 [1,3,10,0,8,12,6,11,0,9,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step166289 : Forces 14 118 15 [1,3,10,0,8,12,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step176539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176541⟩, True.intro⟩, step176542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144289 : Forces 14 118 14 [1,3,10,0,8,12,6,11,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166289
  decide +kernel

theorem step104389 : Forces 14 118 13 [1,3,10,0,8,12,6,11,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step144289
  decide +kernel

theorem step176543 : Forces 14 118 16 [1,3,10,0,8,0,6,11,12,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176544 : Forces 14 118 16 [1,3,10,15,8,0,6,11,12,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step176545 : Forces 14 118 16 [1,3,10,0,8,15,6,11,12,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step176546 : Forces 14 118 16 [1,3,10,0,8,0,6,11,12,9,15,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step166290 : Forces 14 118 15 [1,3,10,0,8,0,6,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step176543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176544⟩, True.intro⟩, step176545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144290 : Forces 14 118 14 [1,3,10,0,8,0,6,11,12,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166290
  decide +kernel

theorem step104390 : Forces 14 118 13 [1,3,10,0,8,0,6,11,12,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step144290
  decide +kernel

theorem step104391 : Forces 14 118 13 [1,3,10,0,8,0,6,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step60531 : Forces 14 118 12 [1,3,10,0,8,0,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104388⟩, True.intro⟩, step104389⟩, True.intro⟩, True.intro⟩, step104390⟩, True.intro⟩, step104391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104392 : Forces 14 118 13 [1,3,10,0,8,0,6,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step104393 : Forces 14 118 13 [1,3,10,12,8,0,6,0,11,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step104394 : Forces 14 118 13 [1,3,10,0,8,12,6,0,11,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step176547 : Forces 14 118 16 [1,3,10,0,8,0,6,12,11,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176548 : Forces 14 118 16 [1,3,10,15,8,0,6,12,11,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step176549 : Forces 14 118 16 [1,3,10,0,8,15,6,12,11,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step176550 : Forces 14 118 16 [1,3,10,0,8,0,6,12,11,9,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step166291 : Forces 14 118 15 [1,3,10,0,8,0,6,12,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step176547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176548⟩, True.intro⟩, step176549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144291 : Forces 14 118 14 [1,3,10,0,8,0,6,12,11,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166291
  decide +kernel

theorem step104395 : Forces 14 118 13 [1,3,10,0,8,0,6,12,11,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step144291
  decide +kernel

theorem step104396 : Forces 14 118 13 [1,3,10,0,8,0,6,0,11,9,12,5,2] [] Required := by
  refine priced 20 [(1,p 0x2a520e44731468a41852082902),(1,p 0x2a520e44731458a41852082902),(3,p 0x22420e3c63142108)] ?_
  decide +kernel

theorem step60532 : Forces 14 118 12 [1,3,10,0,8,0,6,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step104392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104393⟩, True.intro⟩, step104394⟩, True.intro⟩, step104395⟩, True.intro⟩, True.intro⟩, step104396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60533 : Forces 14 118 12 [1,3,10,0,8,0,6,0,0,9,11,5,2] [] Required := by
  refine priced 9999 [(294,p 0xdae520e44831468a41852082902),(882,p 0xaa6420e3c731458841842082102),(1471,p 0xaa6420e3c63142908)] ?_
  decide +kernel

theorem step32324 : Forces 14 118 11 [1,3,10,0,8,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step60528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60529⟩, True.intro⟩, step60530⟩, True.intro⟩, step60531⟩, step60532⟩, True.intro⟩, step60533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60534 : Forces 14 118 12 [1,3,0,10,8,0,6,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398834518828c2),(2,p 0x6cd5a8aaa4a0e447314318824418820c2),(2,p 0x6ad64d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step60535 : Forces 14 118 12 [1,3,11,10,8,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step104397 : Forces 14 118 13 [1,3,0,10,8,11,6,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step104398 : Forces 14 118 13 [1,3,12,10,8,11,6,0,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step104399 : Forces 14 118 13 [1,3,0,10,8,11,6,12,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step104400 : Forces 14 118 13 [1,3,0,10,8,11,6,0,12,9,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab4952907128308414420834518828c2),(527,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step104401 : Forces 14 118 13 [1,3,0,10,8,11,6,0,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60536 : Forces 14 118 12 [1,3,0,10,8,11,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104399⟩, step104400⟩, True.intro⟩, step104401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104402 : Forces 14 118 13 [1,3,0,10,8,0,6,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104403 : Forces 14 118 13 [1,3,12,10,8,0,6,11,0,9,0,5,2] [] Required := by
  refine priced 10000 [(189,p 0x366ad46ca4a0524e4c83143988),(377,p 0x366ad464a4a0524e4c83143988),(189,p 0x366ad464a4a0524e4c73143988),(94,p 0x1b356a2a4a50252722398a),(283,p 0x1b316a2a4a50252722398a),(283,p 0x1b316a2a4a5025271e398a),(94,p 0x1b2d6a2a4a5025271e398a)] ?_
  decide +kernel

theorem step104404 : Forces 14 118 13 [1,3,0,10,8,12,6,11,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step104405 : Forces 14 118 13 [1,3,0,10,8,0,6,11,12,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step104406 : Forces 14 118 13 [1,3,0,10,8,0,6,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step60537 : Forces 14 118 12 [1,3,0,10,8,0,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104403⟩, True.intro⟩, True.intro⟩, step104404⟩, True.intro⟩, True.intro⟩, step104405⟩, True.intro⟩, step104406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60538 : Forces 14 118 12 [1,3,0,10,8,0,6,0,11,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step60539 : Forces 14 118 12 [1,3,0,10,8,0,6,0,0,9,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32325 : Forces 14 118 11 [1,3,0,10,8,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step60534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60535⟩, True.intro⟩, True.intro⟩, step60536⟩, True.intro⟩, step60537⟩, step60538⟩, True.intro⟩, step60539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60540 : Forces 14 118 12 [1,3,0,0,8,10,6,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step104407 : Forces 14 118 13 [1,3,11,0,8,10,6,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step104408 : Forces 14 118 13 [1,3,11,12,8,10,6,0,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step104409 : Forces 14 118 13 [1,3,11,0,8,10,6,12,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step144292 : Forces 14 118 14 [1,3,11,0,8,10,6,0,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step144293 : Forces 14 118 14 [1,3,11,13,8,10,6,0,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step185537 : Forces 14 118 18 [1,3,11,0,8,10,6,13,12,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185538 : Forces 14 118 18 [1,3,11,17,8,10,6,13,12,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step185539 : Forces 14 118 18 [1,3,11,0,8,10,6,13,12,9,17,5,2] [] Required := by
  refine collision 4 7 10 13 24 ?_
  decide +kernel

theorem step182486 : Forces 14 118 17 [1,3,11,0,8,10,6,13,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step185537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176551 : Forces 14 118 16 [1,3,11,0,8,10,6,13,12,9,0,5,2] [] Required := by
  refine advance 5 7 ?_ step182486
  decide +kernel

theorem step166292 : Forces 14 118 15 [1,3,11,0,8,10,6,13,12,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176551
  decide +kernel

theorem step144294 : Forces 14 118 14 [1,3,11,0,8,10,6,13,12,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step166292
  decide +kernel

theorem step144295 : Forces 14 118 14 [1,3,11,0,8,10,6,0,12,9,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step104410 : Forces 14 118 13 [1,3,11,0,8,10,6,0,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step144292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144294⟩, True.intro⟩, True.intro⟩, step144295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104411 : Forces 14 118 13 [1,3,11,0,8,10,6,0,0,9,12,5,2] [] Required := by
  refine priced 10001 [(1429,p 0x5532107162106),(1428,p 0x5512107162106),(1429,p 0x1344841c2108)] ?_
  decide +kernel

theorem step60541 : Forces 14 118 12 [1,3,11,0,8,10,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104409⟩, step104410⟩, True.intro⟩, step104411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104412 : Forces 14 118 13 [1,3,0,11,8,10,6,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step104413 : Forces 14 118 13 [1,3,12,11,8,10,6,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step104414 : Forces 14 118 13 [1,3,0,11,8,10,6,12,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step104415 : Forces 14 118 13 [1,3,0,11,8,10,6,0,12,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step104416 : Forces 14 118 13 [1,3,0,11,8,10,6,0,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60542 : Forces 14 118 12 [1,3,0,11,8,10,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104414⟩, step104415⟩, True.intro⟩, step104416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104417 : Forces 14 118 13 [1,3,0,0,8,10,6,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step104418 : Forces 14 118 13 [1,3,12,0,8,10,6,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step144296 : Forces 14 118 14 [1,3,0,12,8,10,6,11,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144297 : Forces 14 118 14 [1,3,13,12,8,10,6,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step144298 : Forces 14 118 14 [1,3,0,12,8,10,6,11,13,9,0,5,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step144299 : Forces 14 118 14 [1,3,0,12,8,10,6,11,0,9,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104419 : Forces 14 118 13 [1,3,0,12,8,10,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144298⟩, True.intro⟩, step144299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144300 : Forces 14 118 14 [1,3,0,0,8,10,6,11,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step144301 : Forces 14 118 14 [1,3,13,0,8,10,6,11,12,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step144302 : Forces 14 118 14 [1,3,0,13,8,10,6,11,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step144303 : Forces 14 118 14 [1,3,0,0,8,10,6,11,12,9,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step104420 : Forces 14 118 13 [1,3,0,0,8,10,6,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step144300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144301⟩, step144302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104421 : Forces 14 118 13 [1,3,0,0,8,10,6,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step60543 : Forces 14 118 12 [1,3,0,0,8,10,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104418⟩, step104419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104420⟩, True.intro⟩, step104421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104422 : Forces 14 118 13 [1,3,0,0,8,10,6,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step104423 : Forces 14 118 13 [1,3,12,0,8,10,6,0,11,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step104424 : Forces 14 118 13 [1,3,0,12,8,10,6,0,11,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step104425 : Forces 14 118 13 [1,3,0,0,8,10,6,12,11,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step144304 : Forces 14 118 14 [1,3,0,0,8,10,6,0,11,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step144305 : Forces 14 118 14 [1,3,13,0,8,10,6,0,11,9,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144306 : Forces 14 118 14 [1,3,0,13,8,10,6,0,11,9,12,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step144307 : Forces 14 118 14 [1,3,0,0,8,10,6,13,11,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step104426 : Forces 14 118 13 [1,3,0,0,8,10,6,0,11,9,12,5,2] [] Required := by
  refine splitGap ?_ step144304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144305⟩, step144306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60544 : Forces 14 118 12 [1,3,0,0,8,10,6,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step104422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104423⟩, step104424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104425⟩, True.intro⟩, True.intro⟩, step104426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60545 : Forces 14 118 12 [1,3,0,0,8,10,6,0,0,9,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32326 : Forces 14 118 11 [1,3,0,0,8,10,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step60540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60541⟩, step60542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60543⟩, step60544⟩, True.intro⟩, step60545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60546 : Forces 14 118 12 [1,3,0,0,8,0,6,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step104427 : Forces 14 118 13 [1,3,11,0,8,0,6,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step104428 : Forces 14 118 13 [1,3,11,12,8,0,6,10,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step144308 : Forces 14 118 14 [1,3,11,0,8,12,6,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step144309 : Forces 14 118 14 [1,3,11,13,8,12,6,10,0,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step185540 : Forces 14 118 18 [1,3,11,0,8,12,6,10,13,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185541 : Forces 14 118 18 [1,3,11,17,8,12,6,10,13,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step185542 : Forces 14 118 18 [1,3,11,0,8,12,6,10,13,9,17,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step182487 : Forces 14 118 17 [1,3,11,0,8,12,6,10,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step185540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176552 : Forces 14 118 16 [1,3,11,0,8,12,6,10,13,9,0,5,2] [] Required := by
  refine advance 6 8 ?_ step182487
  decide +kernel

theorem step166293 : Forces 14 118 15 [1,3,11,0,8,12,6,10,13,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176552
  decide +kernel

theorem step144310 : Forces 14 118 14 [1,3,11,0,8,12,6,10,13,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step166293
  decide +kernel

theorem step144311 : Forces 14 118 14 [1,3,11,0,8,12,6,10,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104429 : Forces 14 118 13 [1,3,11,0,8,12,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144310⟩, True.intro⟩, step144311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144312 : Forces 14 118 14 [1,3,11,0,8,0,6,10,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step144313 : Forces 14 118 14 [1,3,11,13,8,0,6,10,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step144314 : Forces 14 118 14 [1,3,11,0,8,13,6,10,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step144315 : Forces 14 118 14 [1,3,11,0,8,0,6,10,12,9,13,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step104430 : Forces 14 118 13 [1,3,11,0,8,0,6,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step144312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144313⟩, True.intro⟩, step144314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104431 : Forces 14 118 13 [1,3,11,0,8,0,6,10,0,9,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step60547 : Forces 14 118 12 [1,3,11,0,8,0,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104428⟩, True.intro⟩, step104429⟩, True.intro⟩, True.intro⟩, step104430⟩, True.intro⟩, step104431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104432 : Forces 14 118 13 [1,3,0,11,8,0,6,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104433 : Forces 14 118 13 [1,3,12,11,8,0,6,10,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step144316 : Forces 14 118 14 [1,3,0,11,8,12,6,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144317 : Forces 14 118 14 [1,3,13,11,8,12,6,10,0,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step144318 : Forces 14 118 14 [1,3,0,11,8,12,6,10,13,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step144319 : Forces 14 118 14 [1,3,0,11,8,12,6,10,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104434 : Forces 14 118 13 [1,3,0,11,8,12,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144318⟩, True.intro⟩, step144319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104435 : Forces 14 118 13 [1,3,0,11,8,0,6,10,12,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step104436 : Forces 14 118 13 [1,3,0,11,8,0,6,10,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60548 : Forces 14 118 12 [1,3,0,11,8,0,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104433⟩, True.intro⟩, True.intro⟩, step104434⟩, True.intro⟩, True.intro⟩, step104435⟩, True.intro⟩, step104436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104437 : Forces 14 118 13 [1,3,0,0,8,11,6,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step104438 : Forces 14 118 13 [1,3,12,0,8,11,6,10,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step144320 : Forces 14 118 14 [1,3,0,12,8,11,6,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144321 : Forces 14 118 14 [1,3,13,12,8,11,6,10,0,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step144322 : Forces 14 118 14 [1,3,0,12,8,11,6,10,13,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step144323 : Forces 14 118 14 [1,3,0,12,8,11,6,10,0,9,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104439 : Forces 14 118 13 [1,3,0,12,8,11,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144322⟩, True.intro⟩, step144323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144324 : Forces 14 118 14 [1,3,0,0,8,11,6,10,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step144325 : Forces 14 118 14 [1,3,13,0,8,11,6,10,12,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step144326 : Forces 14 118 14 [1,3,0,13,8,11,6,10,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step144327 : Forces 14 118 14 [1,3,0,0,8,11,6,10,12,9,13,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step104440 : Forces 14 118 13 [1,3,0,0,8,11,6,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step144324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144325⟩, step144326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104441 : Forces 14 118 13 [1,3,0,0,8,11,6,10,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60549 : Forces 14 118 12 [1,3,0,0,8,11,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104438⟩, step104439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104440⟩, True.intro⟩, step104441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104442 : Forces 14 118 13 [1,3,0,0,8,0,6,10,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step104443 : Forces 14 118 13 [1,3,12,0,8,0,6,10,11,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step104444 : Forces 14 118 13 [1,3,0,12,8,0,6,10,11,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step104445 : Forces 14 118 13 [1,3,0,0,8,12,6,10,11,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step104446 : Forces 14 118 13 [1,3,0,0,8,0,6,10,11,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step60550 : Forces 14 118 12 [1,3,0,0,8,0,6,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step104442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104443⟩, step104444⟩, True.intro⟩, step104445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60551 : Forces 14 118 12 [1,3,0,0,8,0,6,10,0,9,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32327 : Forces 14 118 11 [1,3,0,0,8,0,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step60546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60547⟩, step60548⟩, True.intro⟩, step60549⟩, True.intro⟩, True.intro⟩, step60550⟩, True.intro⟩, step60551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60552 : Forces 14 118 12 [1,3,0,0,8,0,6,0,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step104447 : Forces 14 118 13 [1,3,11,0,8,0,6,0,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step104448 : Forces 14 118 13 [1,3,11,12,8,0,6,0,10,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a4a0e4473143188)] ?_
  decide +kernel

theorem step144328 : Forces 14 118 14 [1,3,11,0,8,12,6,0,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step144329 : Forces 14 118 14 [1,3,11,13,8,12,6,0,10,9,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0xd9ab50d5a4a948389418420a),(715,p 0x3662d44c941c420c)] ?_
  decide +kernel

theorem step144330 : Forces 14 118 14 [1,3,11,0,8,12,6,13,10,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step144331 : Forces 14 118 14 [1,3,11,0,8,12,6,0,10,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104449 : Forces 14 118 13 [1,3,11,0,8,12,6,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step144328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144330⟩, True.intro⟩, True.intro⟩, step144331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144332 : Forces 14 118 14 [1,3,11,0,8,0,6,12,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step144333 : Forces 14 118 14 [1,3,11,13,8,0,6,12,10,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step144334 : Forces 14 118 14 [1,3,11,0,8,13,6,12,10,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step144335 : Forces 14 118 14 [1,3,11,0,8,0,6,12,10,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step104450 : Forces 14 118 13 [1,3,11,0,8,0,6,12,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step144332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144333⟩, True.intro⟩, step144334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104451 : Forces 14 118 13 [1,3,11,0,8,0,6,0,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60553 : Forces 14 118 12 [1,3,11,0,8,0,6,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step104447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104448⟩, True.intro⟩, step104449⟩, True.intro⟩, step104450⟩, True.intro⟩, True.intro⟩, step104451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60554 : Forces 14 118 12 [1,3,0,11,8,0,6,0,10,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step60555 : Forces 14 118 12 [1,3,0,0,8,11,6,0,10,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step104452 : Forces 14 118 13 [1,3,0,0,8,0,6,11,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step144336 : Forces 14 118 14 [1,3,12,0,8,0,6,11,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step144337 : Forces 14 118 14 [1,3,12,13,8,0,6,11,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step144338 : Forces 14 118 14 [1,3,12,0,8,13,6,11,10,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step144339 : Forces 14 118 14 [1,3,12,0,8,0,6,11,10,9,13,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step104453 : Forces 14 118 13 [1,3,12,0,8,0,6,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step144336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144337⟩, True.intro⟩, step144338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104454 : Forces 14 118 13 [1,3,0,12,8,0,6,11,10,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step144340 : Forces 14 118 14 [1,3,0,0,8,12,6,11,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step144341 : Forces 14 118 14 [1,3,13,0,8,12,6,11,10,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step144342 : Forces 14 118 14 [1,3,0,13,8,12,6,11,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step144343 : Forces 14 118 14 [1,3,0,0,8,12,6,11,10,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104455 : Forces 14 118 13 [1,3,0,0,8,12,6,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step144340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144341⟩, step144342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104456 : Forces 14 118 13 [1,3,0,0,8,0,6,11,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60556 : Forces 14 118 12 [1,3,0,0,8,0,6,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step104452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104453⟩, step104454⟩, True.intro⟩, step104455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60557 : Forces 14 118 12 [1,3,0,0,8,0,6,0,10,9,11,5,2] [] Required := by
  refine priced 10001 [(526,p 0x5ca41c990628f2c518828c2),(527,p 0x54941c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step32328 : Forces 14 118 11 [1,3,0,0,8,0,6,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step60552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60553⟩, step60554⟩, True.intro⟩, step60555⟩, True.intro⟩, step60556⟩, True.intro⟩, True.intro⟩, step60557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60558 : Forces 14 118 12 [1,3,0,0,8,0,6,0,0,9,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b5ca41c990628f34518828c2),(2,p 0x1554941c88e628d24418820c2),(2,p 0x134c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step60559 : Forces 14 118 12 [1,3,11,0,8,0,6,0,0,9,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step60560 : Forces 14 118 12 [1,3,0,11,8,0,6,0,0,9,10,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step60561 : Forces 14 118 12 [1,3,0,0,8,11,6,0,0,9,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step60562 : Forces 14 118 12 [1,3,0,0,8,0,6,11,0,9,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step60563 : Forces 14 118 12 [1,3,0,0,8,0,6,0,11,9,10,5,2] [] Required := by
  refine priced 10001 [(526,p 0x5ca41c990628f2c518828c2),(527,p 0x54941c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step32329 : Forces 14 118 11 [1,3,0,0,8,0,6,0,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step60558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60559⟩, step60560⟩, True.intro⟩, step60561⟩, True.intro⟩, step60562⟩, step60563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17438 : Forces 14 118 10 [1,3,0,0,8,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32324⟩, step32325⟩, True.intro⟩, step32326⟩, True.intro⟩, step32327⟩, step32328⟩, True.intro⟩, step32329⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
