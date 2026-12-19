import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6186 : Forces 15 137 11 [1,3,0,0,8,0,0,0,0,6,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32baa990628f34518828c2),(2,p 0x1d2d6a2eaa688e628d24418820c2),(2,p 0x2d6b2a9a278c62891c318818c2)] ?_
  decide +kernel

theorem step6187 : Forces 15 137 11 [1,3,10,0,8,0,0,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step6188 : Forces 15 137 11 [1,3,0,10,8,0,0,0,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(154,p 0xe9cb5195d54c8314398834618830c2),(615,p 0xe9cb5195d54c8314398834518828c2),(154,p 0xe9cb5195554c8314398834518828c2),(462,p 0x5513c631818c6)] ?_
  decide +kernel

theorem step14327 : Forces 15 137 12 [1,3,0,0,8,10,0,0,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e610728f34518828c2),(2,p 0xe96b51755320e60e728d24418820c2),(2,p 0xb5acaa688e73091c318818c2)] ?_
  decide +kernel

theorem step14328 : Forces 15 137 12 [1,3,11,0,8,10,0,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step14329 : Forces 15 137 12 [1,3,0,11,8,10,0,0,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(308,p 0x74e5a8caea94730939441c834618830c2),(77,p 0x74e5a8caea92730839439c834618830c2),(461,p 0x74e5a8caea92730839439c834518828c2),(77,p 0x74e5a8baaa90730739439c834518828c2)] ?_
  decide +kernel

theorem step25522 : Forces 15 137 13 [1,3,0,0,8,10,11,0,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250610828f34518828c2),(2,p 0x3a5ad45d5250710830d24418820c2),(2,p 0x2d6b2a99083891c318818c2)] ?_
  decide +kernel

theorem step25523 : Forces 15 137 13 [1,3,12,0,8,10,11,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step25524 : Forces 15 137 13 [1,3,0,12,8,10,11,0,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d46572907148308414420834618830c2),(454,p 0x1d396a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step33320 : Forces 15 137 14 [1,3,0,0,8,10,11,12,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33321 : Forces 15 137 14 [1,3,13,0,8,10,11,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33322 : Forces 15 137 14 [1,3,0,13,8,10,11,12,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step33323 : Forces 15 137 14 [1,3,0,0,8,10,11,12,13,6,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x74e5a872d2316816b39134618830c2),(2,p 0x16b58b1c318818c2),(1,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step33324 : Forces 15 137 14 [1,3,0,0,8,10,11,12,0,6,13,9,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step25525 : Forces 15 137 13 [1,3,0,0,8,10,11,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33321⟩, step33322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33323⟩, True.intro⟩, step33324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25526 : Forces 15 137 13 [1,3,0,0,8,10,11,0,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step25527 : Forces 15 137 13 [1,3,0,0,8,10,11,0,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step14330 : Forces 15 137 12 [1,3,0,0,8,10,11,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25523⟩, step25524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25525⟩, step25526⟩, True.intro⟩, step25527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25528 : Forces 15 137 13 [1,3,0,0,8,10,0,11,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step25529 : Forces 15 137 13 [1,3,12,0,8,10,0,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step25530 : Forces 15 137 13 [1,3,0,12,8,10,0,11,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3a72d474c4a0a94730939441c834618830c2),(555,p 0x3a72d464b4a0a92730839441c834618830c2),(278,p 0x94a439ce)] ?_
  decide +kernel

theorem step33325 : Forces 15 137 14 [1,3,0,0,8,10,12,11,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33326 : Forces 15 137 14 [1,3,13,0,8,10,12,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33327 : Forces 15 137 14 [1,3,0,13,8,10,12,11,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step33328 : Forces 15 137 14 [1,3,0,0,8,10,12,11,13,6,0,9,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step33329 : Forces 15 137 14 [1,3,0,0,8,10,12,11,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step25531 : Forces 15 137 13 [1,3,0,0,8,10,12,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33326⟩, step33327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33328⟩, True.intro⟩, step33329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25532 : Forces 15 137 13 [1,3,0,0,8,10,0,11,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step25533 : Forces 15 137 13 [1,3,0,0,8,10,0,11,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step14331 : Forces 15 137 12 [1,3,0,0,8,10,0,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25529⟩, step25530⟩, True.intro⟩, True.intro⟩, step25531⟩, True.intro⟩, step25532⟩, True.intro⟩, step25533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14332 : Forces 15 137 12 [1,3,0,0,8,10,0,0,11,6,0,9,5,2] [] Required := by
  refine priced 5002 [(345,p 0x74e5a872d265528e612728f34618830c2),(172,p 0x2d6b2278e73091c318818c2),(345,p 0x111ce71218c6)] ?_
  decide +kernel

theorem step14333 : Forces 15 137 12 [1,3,0,0,8,10,0,0,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e610728f34518828c2),(2,p 0x1755320e60e728d24418820c2),(2,p 0xaa688e73091c318818c2)] ?_
  decide +kernel

theorem step6189 : Forces 15 137 11 [1,3,0,0,8,10,0,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step14327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14328⟩, step14329⟩, True.intro⟩, True.intro⟩, step14330⟩, step14331⟩, step14332⟩, True.intro⟩, step14333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14334 : Forces 15 137 12 [1,3,0,0,8,0,10,0,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c990628f34518828c2),(2,p 0xe96b51754941c88e628d24418820c2),(2,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14335 : Forces 15 137 12 [1,3,11,0,8,0,10,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step14336 : Forces 15 137 12 [1,3,0,11,8,0,10,0,0,6,0,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x74e5a8cae520e4c8314398834518828c2),(1,p 0x74e5a8baa520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step25534 : Forces 15 137 13 [1,3,0,0,8,11,10,0,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250610828f34518828c2),(2,p 0x3a5ad45d5250710830d24418820c2),(2,p 0x2d6b2a99083891c318818c2)] ?_
  decide +kernel

theorem step25535 : Forces 15 137 13 [1,3,12,0,8,11,10,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step25536 : Forces 15 137 13 [1,3,0,12,8,11,10,0,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d46572907148308414420834618830c2),(454,p 0x1d396a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step33330 : Forces 15 137 14 [1,3,0,0,8,11,10,12,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33331 : Forces 15 137 14 [1,3,13,0,8,11,10,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33332 : Forces 15 137 14 [1,3,0,13,8,11,10,12,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step33333 : Forces 15 137 14 [1,3,0,0,8,11,10,12,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step33334 : Forces 15 137 14 [1,3,0,0,8,11,10,12,0,6,13,9,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step25537 : Forces 15 137 13 [1,3,0,0,8,11,10,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33331⟩, step33332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33333⟩, True.intro⟩, step33334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25538 : Forces 15 137 13 [1,3,0,0,8,11,10,0,12,6,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290612828f34618830c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step25539 : Forces 15 137 13 [1,3,0,0,8,11,10,0,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step14337 : Forces 15 137 12 [1,3,0,0,8,11,10,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25535⟩, step25536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25537⟩, step25538⟩, True.intro⟩, step25539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25540 : Forces 15 137 13 [1,3,0,0,8,0,10,11,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step25541 : Forces 15 137 13 [1,3,12,0,8,0,10,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step25542 : Forces 15 137 13 [1,3,0,12,8,0,10,11,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d45cb4a0524e4c831439882c518828c2),(477,p 0x16b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step33335 : Forces 15 137 14 [1,3,0,0,8,12,10,11,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33336 : Forces 15 137 14 [1,3,13,0,8,12,10,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33337 : Forces 15 137 14 [1,3,0,13,8,12,10,11,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step33338 : Forces 15 137 14 [1,3,0,0,8,12,10,11,13,6,0,9,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step33339 : Forces 15 137 14 [1,3,0,0,8,12,10,11,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step25543 : Forces 15 137 13 [1,3,0,0,8,12,10,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33336⟩, step33337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33338⟩, True.intro⟩, step33339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25544 : Forces 15 137 13 [1,3,0,0,8,0,10,11,12,6,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step25545 : Forces 15 137 13 [1,3,0,0,8,0,10,11,0,6,12,9,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step14338 : Forces 15 137 12 [1,3,0,0,8,0,10,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25541⟩, step25542⟩, True.intro⟩, step25543⟩, True.intro⟩, True.intro⟩, step25544⟩, True.intro⟩, step25545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25546 : Forces 15 137 13 [1,3,0,0,8,0,10,0,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step25547 : Forces 15 137 13 [1,3,12,0,8,0,10,0,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step25548 : Forces 15 137 13 [1,3,0,12,8,0,10,0,11,6,0,9,5,2] [] Required := by
  refine priced 40 [(1,p 0x3a72d439692e520e549314418834618830c2),(3,p 0x3a72d42d692a520e44831439882c518828c2),(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step25549 : Forces 15 137 13 [1,3,0,0,8,12,10,0,11,6,0,9,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step25550 : Forces 15 137 13 [1,3,0,0,8,0,10,12,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step25551 : Forces 15 137 13 [1,3,0,0,8,0,10,0,11,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14339 : Forces 15 137 12 [1,3,0,0,8,0,10,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25547⟩, step25548⟩, True.intro⟩, step25549⟩, True.intro⟩, step25550⟩, True.intro⟩, True.intro⟩, step25551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14340 : Forces 15 137 12 [1,3,0,0,8,0,10,0,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c990628f34518828c2),(2,p 0x1754941c88e628d24418820c2),(2,p 0x154c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step6190 : Forces 15 137 11 [1,3,0,0,8,0,10,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step14334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14335⟩, step14336⟩, True.intro⟩, step14337⟩, True.intro⟩, step14338⟩, step14339⟩, True.intro⟩, step14340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14341 : Forces 15 137 12 [1,3,0,0,8,0,0,10,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step14342 : Forces 15 137 12 [1,3,11,0,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step14343 : Forces 15 137 12 [1,3,0,11,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 99 [(1,p 0x74e5a8d969415549314418834618830c2),(6,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74e5a8b9494154c831439882c518828c2),(3,p 0x5ad65494a089a318a1c318818c2)] ?_
  decide +kernel

theorem step25552 : Forces 15 137 13 [1,3,0,0,8,11,0,10,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step25553 : Forces 15 137 13 [1,3,12,0,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step25554 : Forces 15 137 13 [1,3,0,12,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3a72d474c4a0a94730939441c834618830c2),(555,p 0x3a72d464b4a0a92730839441c834618830c2),(278,p 0x94a439ce)] ?_
  decide +kernel

theorem step33340 : Forces 15 137 14 [1,3,0,0,8,11,12,10,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33341 : Forces 15 137 14 [1,3,13,0,8,11,12,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33342 : Forces 15 137 14 [1,3,0,13,8,11,12,10,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step33343 : Forces 15 137 14 [1,3,0,0,8,11,12,10,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step33344 : Forces 15 137 14 [1,3,0,0,8,11,12,10,0,6,13,9,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step25555 : Forces 15 137 13 [1,3,0,0,8,11,12,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33341⟩, step33342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33343⟩, True.intro⟩, step33344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25556 : Forces 15 137 13 [1,3,0,0,8,11,0,10,12,6,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e612728f34618830c2),(666,p 0xb5ac88e730b1c318818c2)] ?_
  decide +kernel

theorem step25557 : Forces 15 137 13 [1,3,0,0,8,11,0,10,0,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step14344 : Forces 15 137 12 [1,3,0,0,8,11,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25553⟩, step25554⟩, True.intro⟩, True.intro⟩, step25555⟩, True.intro⟩, step25556⟩, True.intro⟩, step25557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25558 : Forces 15 137 13 [1,3,0,0,8,0,11,10,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step25559 : Forces 15 137 13 [1,3,12,0,8,0,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step25560 : Forces 15 137 13 [1,3,0,12,8,0,11,10,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d45cb4a0524e4c831439882c518828c2),(477,p 0x16b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step33345 : Forces 15 137 14 [1,3,0,0,8,12,11,10,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33346 : Forces 15 137 14 [1,3,13,0,8,12,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33347 : Forces 15 137 14 [1,3,0,13,8,12,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step33348 : Forces 15 137 14 [1,3,0,0,8,12,11,10,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step33349 : Forces 15 137 14 [1,3,0,0,8,12,11,10,0,6,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step25561 : Forces 15 137 13 [1,3,0,0,8,12,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33346⟩, step33347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33348⟩, True.intro⟩, step33349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25562 : Forces 15 137 13 [1,3,0,0,8,0,11,10,12,6,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step25563 : Forces 15 137 13 [1,3,0,0,8,0,11,10,0,6,12,9,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step14345 : Forces 15 137 12 [1,3,0,0,8,0,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25559⟩, step25560⟩, True.intro⟩, step25561⟩, True.intro⟩, True.intro⟩, step25562⟩, True.intro⟩, step25563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14346 : Forces 15 137 12 [1,3,0,0,8,0,0,10,11,6,0,9,5,2] [] Required := by
  refine priced 10000 [(111,p 0x74e5a872d239682ea94629134618830c2),(56,p 0x74e5a872d231682aa94629134618830c2),(111,p 0x74e5a872d231682aa92628f34618830c2),(444,p 0x74e5a862d22d682a990628f2c518828c2),(889,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step14347 : Forces 15 137 12 [1,3,0,0,8,0,0,10,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step6191 : Forces 15 137 11 [1,3,0,0,8,0,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step14341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14342⟩, step14343⟩, True.intro⟩, step14344⟩, step14345⟩, True.intro⟩, step14346⟩, True.intro⟩, step14347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6192 : Forces 15 137 11 [1,3,0,0,8,0,0,0,10,6,0,9,5,2] [] Required := by
  refine collision 8 10 11 14 16 ?_
  decide +kernel

theorem step6193 : Forces 15 137 11 [1,3,0,0,8,0,0,0,0,6,10,9,5,2] [] Required := by
  refine collision 9 11 11 14 16 ?_
  decide +kernel

theorem step2588 : Forces 15 137 10 [1,3,0,0,8,0,0,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step6186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6187⟩, step6188⟩, True.intro⟩, step6189⟩, step6190⟩, step6191⟩, step6192⟩, True.intro⟩, step6193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2589 : Forces 15 137 10 [1,3,0,0,0,8,0,0,0,6,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a32baa49cc44f34518828c2),(2,p 0x75d2d6a2eaa641cc3cd24418820c2),(2,p 0x1d2d6b2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step6194 : Forces 15 137 11 [1,3,9,0,0,8,0,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d524e62278c41852082902),(2,p 0x3ae96b51755320e61e68841842082102),(2,p 0xe96b5954d11ce61a2108)] ?_
  decide +kernel

theorem step6195 : Forces 15 137 11 [1,3,9,10,0,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(714,p 0x1d74e5a8caea9273111ca40c51852882942),(72,p 0x1d74e5a8baa890730f18a40a51852882942),(285,p 0x3ac96b51755120e61a2948),(358,p 0x3a5ad6553447398314a)] ?_
  decide +kernel

theorem step6196 : Forces 15 137 11 [1,3,9,0,10,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x1d74e5a8baea92730839478c41862083102),(715,p 0xd96b59544739c2108),(2142,p 0x64b5ac9a239ce)] ?_
  decide +kernel

theorem step14348 : Forces 15 137 12 [1,3,9,0,0,8,10,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e25062278c41852082902),(2,p 0x1d74b5a8baa4a0e21061e68841842082102),(2,p 0x3a5ad655321071a2108)] ?_
  decide +kernel

theorem step14349 : Forces 15 137 12 [1,3,9,11,0,8,10,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(3333,p 0xeae5ad455121071a2948),(3334,p 0x2d6b264210)] ?_
  decide +kernel

theorem step14350 : Forces 15 137 12 [1,3,9,0,11,8,10,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(282,p 0xeba72d47572d0714830a41488e41872083902),(281,p 0xeba72d4657290712830841478c41852082902),(141,p 0xeba72d45d5290710830841468a41852082902),(845,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step37590 : Forces 15 137 15 [1,3,9,0,0,8,10,11,0,6,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e25262278c41852082902),(2,p 0x75d2d6a2e525025271e68841842082102),(2,p 0xe96b59525281a2108)] ?_
  decide +kernel

theorem step37591 : Forces 15 137 15 [1,3,9,14,0,8,10,11,0,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeae5ad45494a0314a)] ?_
  decide +kernel

theorem step37592 : Forces 15 137 15 [1,3,9,0,14,8,10,11,0,6,0,0,5,2] [] Required := by
  refine priced 5002 [(345,p 0x3ae9cb5192d2814938a49878c41862083102),(517,p 0x3ab96b50a4a42108)] ?_
  decide +kernel

theorem step37593 : Forces 15 137 15 [1,3,9,0,0,8,10,11,14,6,0,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x1d74e5a85ad22d682278c41862083102),(1666,p 0x1d5cb5a86922106),(1250,p 0x6572d6a162108)] ?_
  decide +kernel

theorem step39966 : Forces 15 137 16 [1,3,9,0,0,8,10,11,0,6,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step39967 : Forces 15 137 16 [1,3,9,15,0,8,10,11,0,6,14,0,5,2] [] Required := by
  refine priced 10002 [(625,p 0x3a7316398a325a5029271493111ca40c51862883142),(938,p 0x3a63165494a0314a)] ?_
  decide +kernel

theorem step39968 : Forces 15 137 16 [1,3,9,0,15,8,10,11,0,6,14,0,5,2] [] Required := by
  refine priced 5002 [(345,p 0x1d398b1cc5192d2814938a49878c41862083102),(517,p 0x1cc60a4a42108)] ?_
  decide +kernel

theorem step39969 : Forces 15 137 16 [1,3,9,0,0,8,10,11,15,6,14,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step39970 : Forces 15 137 16 [1,3,9,0,0,8,10,11,0,6,14,15,5,2] [] Required := by
  refine collision 9 11 11 13 20 ?_
  decide +kernel

theorem step37594 : Forces 15 137 15 [1,3,9,0,0,8,10,11,0,6,14,0,5,2] [] Required := by
  refine splitGap ?_ step39966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39967⟩, step39968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39969⟩, True.intro⟩, True.intro⟩, step39970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37595 : Forces 15 137 15 [1,3,9,0,0,8,10,11,0,6,0,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step33350 : Forces 15 137 14 [1,3,9,0,0,8,10,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step37590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37591⟩, step37592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37593⟩, True.intro⟩, step37594⟩, step37595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25564 : Forces 15 137 13 [1,3,9,0,0,8,10,11,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step33350
  decide +kernel

theorem step14351 : Forces 15 137 12 [1,3,9,0,0,8,10,11,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step25564
  decide +kernel

theorem step14352 : Forces 15 137 12 [1,3,9,0,0,8,10,0,11,6,0,0,5,2] [] Required := by
  refine priced 9998 [(588,p 0xeba72d439692e5a0e29062678c41862083102),(294,p 0x3ab96b51321071a48841842082102),(294,p 0x365ad62508162108),(589,p 0x365ad62108162108),(294,p 0x325ad62108162108)] ?_
  decide +kernel

theorem step14353 : Forces 15 137 12 [1,3,9,0,0,8,10,0,0,6,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6132108162108)] ?_
  decide +kernel

theorem step14354 : Forces 15 137 12 [1,3,9,0,0,8,10,0,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step6197 : Forces 15 137 11 [1,3,9,0,0,8,10,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14349⟩, step14350⟩, True.intro⟩, True.intro⟩, step14351⟩, step14352⟩, True.intro⟩, step14353⟩, step14354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14355 : Forces 15 137 12 [1,3,9,0,0,8,0,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step14356 : Forces 15 137 12 [1,3,9,11,0,8,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(519,p 0xeba72d464b4a0a9473111ca40c51862883142),(130,p 0x1d74e5a8b94941120e61a3148),(909,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step14357 : Forces 15 137 12 [1,3,9,0,11,8,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xeba72d464b4a0a92730839478c41862083102),(1,p 0xeba72d45cb4a0a92730839468c41852082902),(2,p 0x7572d6a2a4a504473982108)] ?_
  decide +kernel

theorem step37596 : Forces 15 137 15 [1,3,9,0,0,8,11,10,0,6,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e25262278c41852082902),(2,p 0x75d2d6a2e525025271e68841842082102),(2,p 0xe96b59525281a2108)] ?_
  decide +kernel

theorem step37597 : Forces 15 137 15 [1,3,9,14,0,8,11,10,0,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeae5ad45494a0314a)] ?_
  decide +kernel

theorem step37598 : Forces 15 137 15 [1,3,9,0,14,8,11,10,0,6,0,0,5,2] [] Required := by
  refine priced 5002 [(345,p 0x3ae9cb5192d2814938a49878c41862083102),(517,p 0x3ab96b50a4a42108)] ?_
  decide +kernel

theorem step37599 : Forces 15 137 15 [1,3,9,0,0,8,11,10,14,6,0,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x1d74e5a85ad22d682278c41862083102),(1666,p 0x1d5cb5a86922106),(1250,p 0x6572d6a162108)] ?_
  decide +kernel

theorem step39971 : Forces 15 137 16 [1,3,9,0,0,8,11,10,0,6,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step39972 : Forces 15 137 16 [1,3,9,15,0,8,11,10,0,6,14,0,5,2] [] Required := by
  refine priced 10002 [(625,p 0x3a7316398a325a5029271493111ca40c51862883142),(938,p 0x3a63165494a0314a)] ?_
  decide +kernel

theorem step41627 : Forces 15 137 17 [1,3,9,0,15,8,11,10,0,6,14,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5192d2814938949878c41852082902),(2,p 0x74e62cb94940949c68841842082102),(2,p 0x73185494a02108)] ?_
  decide +kernel

theorem step41628 : Forces 15 137 17 [1,3,9,16,15,8,11,10,0,6,14,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step42384 : Forces 15 137 18 [1,3,9,0,15,8,11,10,16,6,14,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42385 : Forces 15 137 18 [1,3,9,17,15,8,11,10,16,6,14,0,5,2] [] Required := by
  refine collision 3 5 7 10 32 ?_
  decide +kernel

theorem step42386 : Forces 15 137 18 [1,3,9,0,15,8,11,10,16,6,14,17,5,2] [] Required := by
  refine collision 8 10 11 13 22 ?_
  decide +kernel

theorem step41629 : Forces 15 137 17 [1,3,9,0,15,8,11,10,16,6,14,0,5,2] [] Required := by
  refine splitGap ?_ step42384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41630 : Forces 15 137 17 [1,3,9,0,15,8,11,10,0,6,14,16,5,2] [] Required := by
  refine collision 4 6 11 14 23 ?_
  decide +kernel

theorem step39973 : Forces 15 137 16 [1,3,9,0,15,8,11,10,0,6,14,0,5,2] [] Required := by
  refine splitGap ?_ step41627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41629⟩, True.intro⟩, True.intro⟩, step41630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39974 : Forces 15 137 16 [1,3,9,0,0,8,11,10,15,6,14,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step39975 : Forces 15 137 16 [1,3,9,0,0,8,11,10,0,6,14,15,5,2] [] Required := by
  refine collision 9 11 11 13 20 ?_
  decide +kernel

theorem step37600 : Forces 15 137 15 [1,3,9,0,0,8,11,10,0,6,14,0,5,2] [] Required := by
  refine splitGap ?_ step39971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39972⟩, step39973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39974⟩, True.intro⟩, True.intro⟩, step39975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37601 : Forces 15 137 15 [1,3,9,0,0,8,11,10,0,6,0,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step33351 : Forces 15 137 14 [1,3,9,0,0,8,11,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step37596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37597⟩, step37598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37599⟩, True.intro⟩, step37600⟩, step37601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25565 : Forces 15 137 13 [1,3,9,0,0,8,11,10,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step33351
  decide +kernel

theorem step14358 : Forces 15 137 12 [1,3,9,0,0,8,11,10,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step25565
  decide +kernel

theorem step14359 : Forces 15 137 12 [1,3,9,0,0,8,0,10,11,6,0,0,5,2] [] Required := by
  refine priced 9996 [(361,p 0xeba72d4396918b41728e62678c41862083102),(241,p 0xeba72d4316916b41528e62278c41862083102),(402,p 0x3ab96b5111ce61a48841842082102),(442,p 0x3ab96b5111ce61a2108),(120,p 0xeae5ad41ce7162108)] ?_
  decide +kernel

theorem step14360 : Forces 15 137 12 [1,3,9,0,0,8,0,10,0,6,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step14361 : Forces 15 137 12 [1,3,9,0,0,8,0,10,0,6,0,11,5,2] [] Required := by
  refine priced 73 [(3,p 0x74e5a8b94941320e61e68a41852082902),(2,p 0x74c5a8b94941120e61a58841842082102),(2,p 0x64b5a8a9494111ce61a58841842082102),(11,p 0x2d6b14948f1ce61a2108),(4,p 0x2d6b12948f1ce6162108),(11,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step6198 : Forces 15 137 11 [1,3,9,0,0,8,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14356⟩, step14357⟩, True.intro⟩, step14358⟩, True.intro⟩, step14359⟩, True.intro⟩, step14360⟩, step14361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6199 : Forces 15 137 11 [1,3,9,0,0,8,0,0,10,6,0,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1d74e5a872d25d528e62278c41862083102),(666,p 0x3ab96b5154473986922106)] ?_
  decide +kernel

theorem step6200 : Forces 15 137 11 [1,3,9,0,0,8,0,0,0,6,10,0,5,2] [] Required := by
  refine priced 9998 [(476,p 0x1d398b1cc5195d524e62278c41852082902),(476,p 0x1d398b1cc5195d524e62268a41852082902),(477,p 0x18c61344f1ce6162108)] ?_
  decide +kernel

theorem step6201 : Forces 15 137 11 [1,3,9,0,0,8,0,0,0,6,0,10,5,2] [] Required := by
  refine priced 10000 [(789,p 0xe9cb51755320e61e68a41852082902),(264,p 0xc96b5154d11ce61a58841842082102),(263,p 0xc96b5154d11ce61a2108),(1052,p 0x16b5954d11ce61a2108),(264,p 0x16b59544f1ce6162108)] ?_
  decide +kernel

theorem step2590 : Forces 15 137 10 [1,3,9,0,0,8,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6195⟩, step6196⟩, True.intro⟩, step6197⟩, step6198⟩, step6199⟩, True.intro⟩, step6200⟩, step6201⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
