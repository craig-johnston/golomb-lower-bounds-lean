import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32456 : Forces 14 118 11 [1,3,9,0,0,0,6,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step32457 : Forces 14 118 11 [1,3,9,10,0,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x6cd5a8baa520e44f18a40a51852882942),(1,p 0xd96b5154c841c79a2948),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step61020 : Forces 14 118 12 [1,3,9,0,10,0,6,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step61021 : Forces 14 118 12 [1,3,9,11,10,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step61022 : Forces 14 118 12 [1,3,9,0,10,11,6,0,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step61023 : Forces 14 118 12 [1,3,9,0,10,0,6,11,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1294863182108)] ?_
  decide +kernel

theorem step166345 : Forces 14 118 15 [1,3,9,0,10,0,6,0,11,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step166346 : Forces 14 118 15 [1,3,9,14,10,0,6,0,11,8,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x366ad431692a520e4473143188),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step176634 : Forces 14 118 16 [1,3,9,0,10,14,6,0,11,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step176635 : Forces 14 118 16 [1,3,9,15,10,14,6,0,11,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step182533 : Forces 14 118 17 [1,3,9,0,10,14,6,15,11,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182534 : Forces 14 118 17 [1,3,9,16,10,14,6,15,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step182535 : Forces 14 118 17 [1,3,9,0,10,14,6,15,11,8,16,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step176636 : Forces 14 118 16 [1,3,9,0,10,14,6,15,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step182533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176637 : Forces 14 118 16 [1,3,9,0,10,14,6,0,11,8,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step166347 : Forces 14 118 15 [1,3,9,0,10,14,6,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step176634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176636⟩, True.intro⟩, True.intro⟩, step176637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176638 : Forces 14 118 16 [1,3,9,0,10,0,6,14,11,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176639 : Forces 14 118 16 [1,3,9,15,10,0,6,14,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step176640 : Forces 14 118 16 [1,3,9,0,10,15,6,14,11,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step176641 : Forces 14 118 16 [1,3,9,0,10,0,6,14,11,8,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step166348 : Forces 14 118 15 [1,3,9,0,10,0,6,14,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step176638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176639⟩, True.intro⟩, step176640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166349 : Forces 14 118 15 [1,3,9,0,10,0,6,0,11,8,14,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step145215 : Forces 14 118 14 [1,3,9,0,10,0,6,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step166345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166346⟩, True.intro⟩, step166347⟩, True.intro⟩, step166348⟩, True.intro⟩, True.intro⟩, step166349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105379 : Forces 14 118 13 [1,3,9,0,10,0,6,0,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step145215
  decide +kernel

theorem step61024 : Forces 14 118 12 [1,3,9,0,10,0,6,0,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step105379
  decide +kernel

theorem step61025 : Forces 14 118 12 [1,3,9,0,10,0,6,0,0,8,11,5,2] [] Required := by
  refine priced 9999 [(294,p 0xdae520e44831468a41852082902),(882,p 0xaa6420e3c731458841842082102),(1471,p 0xaa6420e3c63142908)] ?_
  decide +kernel

theorem step32458 : Forces 14 118 11 [1,3,9,0,10,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step61020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61021⟩, True.intro⟩, step61022⟩, True.intro⟩, step61023⟩, step61024⟩, True.intro⟩, step61025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32459 : Forces 14 118 11 [1,3,9,0,0,10,6,0,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step32460 : Forces 14 118 11 [1,3,9,0,0,0,6,10,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c89e58a41842082102),(1666,p 0x25291a294a)] ?_
  decide +kernel

theorem step61026 : Forces 14 118 12 [1,3,9,0,0,0,6,0,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step61027 : Forces 14 118 12 [1,3,9,11,0,0,6,0,10,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4cf18a40a51852882942),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step166350 : Forces 14 118 15 [1,3,9,0,11,0,6,0,10,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step166351 : Forces 14 118 15 [1,3,9,14,11,0,6,0,10,8,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x366ad431692a520e4473143188),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step176642 : Forces 14 118 16 [1,3,9,0,11,14,6,0,10,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step176643 : Forces 14 118 16 [1,3,9,15,11,14,6,0,10,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c420c)] ?_
  decide +kernel

theorem step176644 : Forces 14 118 16 [1,3,9,0,11,14,6,15,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step176645 : Forces 14 118 16 [1,3,9,0,11,14,6,0,10,8,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step166352 : Forces 14 118 15 [1,3,9,0,11,14,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step176642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176644⟩, True.intro⟩, True.intro⟩, step176645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166353 : Forces 14 118 15 [1,3,9,0,11,0,6,14,10,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244731468a41852082902)] ?_
  decide +kernel

theorem step166354 : Forces 14 118 15 [1,3,9,0,11,0,6,0,10,8,14,5,2] [] Required := by
  refine priced 11 [(2,p 0x264a0e3c731458841842082102),(1,p 0x99083873182108)] ?_
  decide +kernel

theorem step145216 : Forces 14 118 14 [1,3,9,0,11,0,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step166350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166351⟩, True.intro⟩, step166352⟩, True.intro⟩, step166353⟩, True.intro⟩, True.intro⟩, step166354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105380 : Forces 14 118 13 [1,3,9,0,11,0,6,0,10,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step145216
  decide +kernel

theorem step61028 : Forces 14 118 12 [1,3,9,0,11,0,6,0,10,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step105380
  decide +kernel

theorem step61029 : Forces 14 118 12 [1,3,9,0,0,11,6,0,10,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step61030 : Forces 14 118 12 [1,3,9,0,0,0,6,11,10,8,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0xd9ab50b5a489e58841842082102),(2857,p 0x6962108),(1428,p 0x294a)] ?_
  decide +kernel

theorem step61031 : Forces 14 118 12 [1,3,9,0,0,0,6,0,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32461 : Forces 14 118 11 [1,3,9,0,0,0,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step61026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61027⟩, step61028⟩, step61029⟩, True.intro⟩, step61030⟩, True.intro⟩, True.intro⟩, step61031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32462 : Forces 14 118 11 [1,3,9,0,0,0,6,0,0,8,10,5,2] [] Required := by
  refine priced 9999 [(370,p 0x1754941c79e58841842082102),(741,p 0x1754941c79a58841842082102),(370,p 0x1544841c79a58841842082102),(2593,p 0x4c84207962108)] ?_
  decide +kernel

theorem step17465 : Forces 14 118 10 [1,3,9,0,0,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32457⟩, step32458⟩, step32459⟩, True.intro⟩, step32460⟩, step32461⟩, True.intro⟩, step32462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32463 : Forces 14 118 11 [1,3,0,9,0,0,6,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a2394834518828c2),(2,p 0xd9ab51554941c89e314824418820c2),(2,p 0x6ad64d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step32464 : Forces 14 118 11 [1,3,10,9,0,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x6cd5a8baa520e44f18a40a51852882942),(1,p 0xd96b5154c841c79a2948),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step61032 : Forces 14 118 12 [1,3,0,9,10,0,6,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398834518828c2),(2,p 0x6cd5a8aaa4a0e447314318824418820c2),(2,p 0x6ad64d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step61033 : Forces 14 118 12 [1,3,11,9,10,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step105381 : Forces 14 118 13 [1,3,0,9,10,11,6,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step105382 : Forces 14 118 13 [1,3,12,9,10,11,6,0,0,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step145217 : Forces 14 118 14 [1,3,0,9,10,11,6,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145218 : Forces 14 118 14 [1,3,13,9,10,11,6,12,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step145219 : Forces 14 118 14 [1,3,0,9,10,11,6,12,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step145220 : Forces 14 118 14 [1,3,0,9,10,11,6,12,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step105383 : Forces 14 118 13 [1,3,0,9,10,11,6,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145219⟩, True.intro⟩, step145220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105384 : Forces 14 118 13 [1,3,0,9,10,11,6,0,12,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105385 : Forces 14 118 13 [1,3,0,9,10,11,6,0,0,8,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61034 : Forces 14 118 12 [1,3,0,9,10,11,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105383⟩, step105384⟩, True.intro⟩, step105385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105386 : Forces 14 118 13 [1,3,0,9,10,0,6,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step105387 : Forces 14 118 13 [1,3,12,9,10,0,6,11,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step145221 : Forces 14 118 14 [1,3,0,9,10,12,6,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145222 : Forces 14 118 14 [1,3,13,9,10,12,6,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145223 : Forces 14 118 14 [1,3,0,9,10,12,6,11,13,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step145224 : Forces 14 118 14 [1,3,0,9,10,12,6,11,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step105388 : Forces 14 118 13 [1,3,0,9,10,12,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145223⟩, True.intro⟩, step145224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105389 : Forces 14 118 13 [1,3,0,9,10,0,6,11,12,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step105390 : Forces 14 118 13 [1,3,0,9,10,0,6,11,0,8,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61035 : Forces 14 118 12 [1,3,0,9,10,0,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105387⟩, True.intro⟩, True.intro⟩, step105388⟩, True.intro⟩, True.intro⟩, step105389⟩, True.intro⟩, step105390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61036 : Forces 14 118 12 [1,3,0,9,10,0,6,0,11,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step61037 : Forces 14 118 12 [1,3,0,9,10,0,6,0,0,8,11,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step32465 : Forces 14 118 11 [1,3,0,9,10,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step61032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61033⟩, True.intro⟩, True.intro⟩, step61034⟩, True.intro⟩, step61035⟩, step61036⟩, True.intro⟩, step61037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61038 : Forces 14 118 12 [1,3,0,9,0,10,6,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step105391 : Forces 14 118 13 [1,3,11,9,0,10,6,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step105392 : Forces 14 118 13 [1,3,11,9,12,10,6,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step145225 : Forces 14 118 14 [1,3,11,9,0,10,6,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step145226 : Forces 14 118 14 [1,3,11,9,13,10,6,12,0,8,0,5,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step185550 : Forces 14 118 18 [1,3,11,9,0,10,6,12,13,8,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step185551 : Forces 14 118 18 [1,3,11,9,17,10,6,12,13,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 33 ?_
  decide +kernel

theorem step185552 : Forces 14 118 18 [1,3,11,9,0,10,6,12,13,8,17,5,2] [] Required := by
  refine collision 0 4 10 13 24 ?_
  decide +kernel

theorem step182536 : Forces 14 118 17 [1,3,11,9,0,10,6,12,13,8,0,5,2] [] Required := by
  refine splitGap ?_ step185550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176646 : Forces 14 118 16 [1,3,11,9,0,10,6,12,13,8,0,5,2] [] Required := by
  refine advance 5 7 ?_ step182536
  decide +kernel

theorem step166355 : Forces 14 118 15 [1,3,11,9,0,10,6,12,13,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176646
  decide +kernel

theorem step145227 : Forces 14 118 14 [1,3,11,9,0,10,6,12,13,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step166355
  decide +kernel

theorem step145228 : Forces 14 118 14 [1,3,11,9,0,10,6,12,0,8,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step105393 : Forces 14 118 13 [1,3,11,9,0,10,6,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145227⟩, True.intro⟩, step145228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105394 : Forces 14 118 13 [1,3,11,9,0,10,6,0,12,8,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step105395 : Forces 14 118 13 [1,3,11,9,0,10,6,0,0,8,12,5,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step61039 : Forces 14 118 12 [1,3,11,9,0,10,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105392⟩, True.intro⟩, True.intro⟩, step105393⟩, step105394⟩, True.intro⟩, step105395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105396 : Forces 14 118 13 [1,3,0,9,11,10,6,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step105397 : Forces 14 118 13 [1,3,12,9,11,10,6,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step145229 : Forces 14 118 14 [1,3,0,9,11,10,6,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145230 : Forces 14 118 14 [1,3,13,9,11,10,6,12,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step145231 : Forces 14 118 14 [1,3,0,9,11,10,6,12,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step145232 : Forces 14 118 14 [1,3,0,9,11,10,6,12,0,8,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step105398 : Forces 14 118 13 [1,3,0,9,11,10,6,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145231⟩, True.intro⟩, step145232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105399 : Forces 14 118 13 [1,3,0,9,11,10,6,0,12,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step105400 : Forces 14 118 13 [1,3,0,9,11,10,6,0,0,8,12,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step61040 : Forces 14 118 12 [1,3,0,9,11,10,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105398⟩, step105399⟩, True.intro⟩, step105400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105401 : Forces 14 118 13 [1,3,0,9,0,10,6,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step105402 : Forces 14 118 13 [1,3,12,9,0,10,6,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step145233 : Forces 14 118 14 [1,3,0,9,12,10,6,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145234 : Forces 14 118 14 [1,3,13,9,12,10,6,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145235 : Forces 14 118 14 [1,3,0,9,12,10,6,11,13,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step145236 : Forces 14 118 14 [1,3,0,9,12,10,6,11,0,8,13,5,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step105403 : Forces 14 118 13 [1,3,0,9,12,10,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145235⟩, True.intro⟩, step145236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145237 : Forces 14 118 14 [1,3,0,9,0,10,6,11,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145238 : Forces 14 118 14 [1,3,13,9,0,10,6,11,12,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145239 : Forces 14 118 14 [1,3,0,9,13,10,6,11,12,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step145240 : Forces 14 118 14 [1,3,0,9,0,10,6,11,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105404 : Forces 14 118 13 [1,3,0,9,0,10,6,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step145237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145238⟩, True.intro⟩, step145239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105405 : Forces 14 118 13 [1,3,0,9,0,10,6,11,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61041 : Forces 14 118 12 [1,3,0,9,0,10,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105402⟩, True.intro⟩, step105403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105404⟩, True.intro⟩, step105405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105406 : Forces 14 118 13 [1,3,0,9,0,10,6,0,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step105407 : Forces 14 118 13 [1,3,12,9,0,10,6,0,11,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step105408 : Forces 14 118 13 [1,3,0,9,12,10,6,0,11,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step145241 : Forces 14 118 14 [1,3,0,9,0,10,6,12,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145242 : Forces 14 118 14 [1,3,13,9,0,10,6,12,11,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step145243 : Forces 14 118 14 [1,3,0,9,13,10,6,12,11,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step145244 : Forces 14 118 14 [1,3,0,9,0,10,6,12,11,8,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step105409 : Forces 14 118 13 [1,3,0,9,0,10,6,12,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step145241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145242⟩, True.intro⟩, step145243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105410 : Forces 14 118 13 [1,3,0,9,0,10,6,0,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61042 : Forces 14 118 12 [1,3,0,9,0,10,6,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step105406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105407⟩, True.intro⟩, step105408⟩, True.intro⟩, True.intro⟩, step105409⟩, True.intro⟩, True.intro⟩, step105410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61043 : Forces 14 118 12 [1,3,0,9,0,10,6,0,0,8,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32466 : Forces 14 118 11 [1,3,0,9,0,10,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step61038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61039⟩, True.intro⟩, step61040⟩, True.intro⟩, True.intro⟩, step61041⟩, step61042⟩, True.intro⟩, step61043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61044 : Forces 14 118 12 [1,3,0,9,0,0,6,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step61045 : Forces 14 118 12 [1,3,11,9,0,0,6,10,0,8,0,5,2] [] Required := by
  refine priced 10001 [(833,p 0x366ad45ca4a0524e44f18a40a51852882942),(417,p 0x6cd5a8a94940949c89e3148),(417,p 0x6cb5a8a94940949c89a2948)] ?_
  decide +kernel

theorem step105411 : Forces 14 118 13 [1,3,0,9,11,0,6,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step105412 : Forces 14 118 13 [1,3,12,9,11,0,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step145245 : Forces 14 118 14 [1,3,0,9,11,12,6,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145246 : Forces 14 118 14 [1,3,13,9,11,12,6,10,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145247 : Forces 14 118 14 [1,3,0,9,11,12,6,10,13,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step145248 : Forces 14 118 14 [1,3,0,9,11,12,6,10,0,8,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step105413 : Forces 14 118 13 [1,3,0,9,11,12,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145247⟩, True.intro⟩, step145248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105414 : Forces 14 118 13 [1,3,0,9,11,0,6,10,12,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step105415 : Forces 14 118 13 [1,3,0,9,11,0,6,10,0,8,12,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step61046 : Forces 14 118 12 [1,3,0,9,11,0,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105412⟩, True.intro⟩, True.intro⟩, step105413⟩, True.intro⟩, True.intro⟩, step105414⟩, True.intro⟩, step105415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105416 : Forces 14 118 13 [1,3,0,9,0,11,6,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step105417 : Forces 14 118 13 [1,3,12,9,0,11,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step145249 : Forces 14 118 14 [1,3,0,9,12,11,6,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145250 : Forces 14 118 14 [1,3,13,9,12,11,6,10,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145251 : Forces 14 118 14 [1,3,0,9,12,11,6,10,13,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step145252 : Forces 14 118 14 [1,3,0,9,12,11,6,10,0,8,13,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step105418 : Forces 14 118 13 [1,3,0,9,12,11,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145251⟩, True.intro⟩, step145252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145253 : Forces 14 118 14 [1,3,0,9,0,11,6,10,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145254 : Forces 14 118 14 [1,3,13,9,0,11,6,10,12,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step145255 : Forces 14 118 14 [1,3,0,9,13,11,6,10,12,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step145256 : Forces 14 118 14 [1,3,0,9,0,11,6,10,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105419 : Forces 14 118 13 [1,3,0,9,0,11,6,10,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step145253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145254⟩, True.intro⟩, step145255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105420 : Forces 14 118 13 [1,3,0,9,0,11,6,10,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step61047 : Forces 14 118 12 [1,3,0,9,0,11,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105417⟩, True.intro⟩, step105418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105419⟩, True.intro⟩, step105420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105421 : Forces 14 118 13 [1,3,0,9,0,0,6,10,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step105422 : Forces 14 118 13 [1,3,12,9,0,0,6,10,11,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step105423 : Forces 14 118 13 [1,3,0,9,12,0,6,10,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step145257 : Forces 14 118 14 [1,3,0,9,0,12,6,10,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145258 : Forces 14 118 14 [1,3,13,9,0,12,6,10,11,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145259 : Forces 14 118 14 [1,3,0,9,13,12,6,10,11,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step145260 : Forces 14 118 14 [1,3,0,9,0,12,6,10,11,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step105424 : Forces 14 118 13 [1,3,0,9,0,12,6,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step145257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145258⟩, True.intro⟩, step145259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105425 : Forces 14 118 13 [1,3,0,9,0,0,6,10,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61048 : Forces 14 118 12 [1,3,0,9,0,0,6,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step105421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105422⟩, True.intro⟩, step105423⟩, step105424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61049 : Forces 14 118 12 [1,3,0,9,0,0,6,10,0,8,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32467 : Forces 14 118 11 [1,3,0,9,0,0,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step61044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61045⟩, True.intro⟩, step61046⟩, step61047⟩, True.intro⟩, True.intro⟩, step61048⟩, True.intro⟩, step61049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61050 : Forces 14 118 12 [1,3,0,9,0,0,6,0,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a2394834518828c2),(2,p 0x366ad454941c89e314824418820c2),(2,p 0x1ab59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step105426 : Forces 14 118 13 [1,3,11,9,0,0,6,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4d11ca40c51852882942),(2,p 0x366ad454941c89e3148),(2,p 0x1ab59321071e314a)] ?_
  decide +kernel

theorem step105427 : Forces 14 118 13 [1,3,11,9,12,0,6,0,10,8,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x6cd5a86ad254a41c99062873103186),(1,p 0x366ad431692a520e4c83143988),(1,p 0x366ad431692a520e4473143188),(1,p 0x366ad42d692a520e4473143188)] ?_
  decide +kernel

theorem step105428 : Forces 14 118 13 [1,3,11,9,0,12,6,0,10,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step105429 : Forces 14 118 13 [1,3,11,9,0,0,6,12,10,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step105430 : Forces 14 118 13 [1,3,11,9,0,0,6,0,10,8,12,5,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step61051 : Forces 14 118 12 [1,3,11,9,0,0,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step105426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105427⟩, step105428⟩, True.intro⟩, step105429⟩, True.intro⟩, True.intro⟩, step105430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61052 : Forces 14 118 12 [1,3,0,9,11,0,6,0,10,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step105431 : Forces 14 118 13 [1,3,0,9,0,11,6,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step145261 : Forces 14 118 14 [1,3,12,9,0,11,6,0,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step145262 : Forces 14 118 14 [1,3,12,9,13,11,6,0,10,8,0,5,2] [] Required := by
  refine collision 1 4 4 6 24 ?_
  decide +kernel

theorem step166356 : Forces 14 118 15 [1,3,12,9,0,11,6,13,10,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step166357 : Forces 14 118 15 [1,3,12,9,14,11,6,13,10,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step166358 : Forces 14 118 15 [1,3,12,9,0,11,6,13,10,8,14,5,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step145263 : Forces 14 118 14 [1,3,12,9,0,11,6,13,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step166356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145264 : Forces 14 118 14 [1,3,12,9,0,11,6,0,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step105432 : Forces 14 118 13 [1,3,12,9,0,11,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step145261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145262⟩, True.intro⟩, True.intro⟩, step145263⟩, True.intro⟩, True.intro⟩, step145264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105433 : Forces 14 118 13 [1,3,0,9,12,11,6,0,10,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105434 : Forces 14 118 13 [1,3,0,9,0,11,6,12,10,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step105435 : Forces 14 118 13 [1,3,0,9,0,11,6,0,10,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step61053 : Forces 14 118 12 [1,3,0,9,0,11,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step105431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105432⟩, True.intro⟩, step105433⟩, True.intro⟩, True.intro⟩, step105434⟩, True.intro⟩, True.intro⟩, step105435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105436 : Forces 14 118 13 [1,3,0,9,0,0,6,11,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step105437 : Forces 14 118 13 [1,3,12,9,0,0,6,11,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step105438 : Forces 14 118 13 [1,3,0,9,12,0,6,11,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step105439 : Forces 14 118 13 [1,3,0,9,0,12,6,11,10,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step105440 : Forces 14 118 13 [1,3,0,9,0,0,6,11,10,8,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61054 : Forces 14 118 12 [1,3,0,9,0,0,6,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step105436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105437⟩, True.intro⟩, step105438⟩, step105439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61055 : Forces 14 118 12 [1,3,0,9,0,0,6,0,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32468 : Forces 14 118 11 [1,3,0,9,0,0,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step61050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61051⟩, True.intro⟩, step61052⟩, step61053⟩, True.intro⟩, step61054⟩, True.intro⟩, True.intro⟩, step61055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61056 : Forces 14 118 12 [1,3,0,9,0,0,6,0,0,8,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b5ca41c9a2394834518828c2),(2,p 0x1554941c89e314824418820c2),(2,p 0x4d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step61057 : Forces 14 118 12 [1,3,11,9,0,0,6,0,0,8,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step105441 : Forces 14 118 13 [1,3,0,9,11,0,6,0,0,8,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdae520e4c8314398834518828c2),(2,p 0xaaa4a0e447314318824418820c2),(2,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105442 : Forces 14 118 13 [1,3,12,9,11,0,6,0,0,8,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step105443 : Forces 14 118 13 [1,3,0,9,11,12,6,0,0,8,10,5,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step105444 : Forces 14 118 13 [1,3,0,9,11,0,6,12,0,8,10,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step105445 : Forces 14 118 13 [1,3,0,9,11,0,6,0,12,8,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step61058 : Forces 14 118 12 [1,3,0,9,11,0,6,0,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step105441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105442⟩, True.intro⟩, True.intro⟩, step105443⟩, True.intro⟩, step105444⟩, step105445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61059 : Forces 14 118 12 [1,3,0,9,0,11,6,0,0,8,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step61060 : Forces 14 118 12 [1,3,0,9,0,0,6,11,0,8,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step61061 : Forces 14 118 12 [1,3,0,9,0,0,6,0,11,8,10,5,2] [] Required := by
  refine priced 9999 [(566,p 0x54a41c9a239482c518828c2),(189,p 0x54a41c99e39482c418820c2),(283,p 0x4c941c89e294824418820c2),(94,p 0x4c941c89e294824318818c2),(377,p 0x4c941c79e294824318818c2)] ?_
  decide +kernel

theorem step32469 : Forces 14 118 11 [1,3,0,9,0,0,6,0,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step61056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61057⟩, True.intro⟩, step61058⟩, step61059⟩, True.intro⟩, step61060⟩, step61061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17466 : Forces 14 118 10 [1,3,0,9,0,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32464⟩, True.intro⟩, step32465⟩, step32466⟩, True.intro⟩, step32467⟩, step32468⟩, True.intro⟩, step32469⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
