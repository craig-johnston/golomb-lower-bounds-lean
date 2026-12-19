import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27535 : Forces 14 118 11 [1,3,0,9,5,0,0,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step27536 : Forces 14 118 11 [1,3,10,9,5,0,0,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step27537 : Forces 14 118 11 [1,3,0,9,5,10,0,7,0,0,0,6,2] [] Required := by
  refine priced 87 [(1,p 0x6db6cc4a0a92730939441c834618830c2),(2,p 0x6db6cc4a0a92730839441c834618830c2),(1,p 0x6db6cb4a0a92730839441c834618830c2),(3,p 0x6db6cb4a0a92730839441c834518828c2),(1,p 0x6db5ca4a0990730839441c82c518828c2)] ?_
  decide +kernel

theorem step50854 : Forces 14 118 12 [1,3,0,9,5,0,10,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step50855 : Forces 14 118 12 [1,3,11,9,5,0,10,7,0,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step50856 : Forces 14 118 12 [1,3,0,9,5,11,10,7,0,0,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0xdb6d96940a49c4a4c34518828c2),(172,p 0xdb6b94940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step89484 : Forces 14 118 13 [1,3,0,9,5,0,10,7,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step89485 : Forces 14 118 13 [1,3,12,9,5,0,10,7,11,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step89486 : Forces 14 118 13 [1,3,0,9,5,12,10,7,11,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step89487 : Forces 14 118 13 [1,3,0,9,5,0,10,7,11,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step89488 : Forces 14 118 13 [1,3,0,9,5,0,10,7,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step50857 : Forces 14 118 12 [1,3,0,9,5,0,10,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step89484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89485⟩, True.intro⟩, True.intro⟩, step89486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89487⟩, step89488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50858 : Forces 14 118 12 [1,3,0,9,5,0,10,7,0,11,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step50859 : Forces 14 118 12 [1,3,0,9,5,0,10,7,0,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step27538 : Forces 14 118 11 [1,3,0,9,5,0,10,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step50854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50855⟩, True.intro⟩, True.intro⟩, step50856⟩, True.intro⟩, True.intro⟩, step50857⟩, step50858⟩, step50859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50860 : Forces 14 118 12 [1,3,0,9,5,0,0,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step50861 : Forces 14 118 12 [1,3,11,9,5,0,0,7,10,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step50862 : Forces 14 118 12 [1,3,0,9,5,11,0,7,10,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step89489 : Forces 14 118 13 [1,3,0,9,5,0,11,7,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step89490 : Forces 14 118 13 [1,3,12,9,5,0,11,7,10,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step89491 : Forces 14 118 13 [1,3,0,9,5,12,11,7,10,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step89492 : Forces 14 118 13 [1,3,0,9,5,0,11,7,10,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step89493 : Forces 14 118 13 [1,3,0,9,5,0,11,7,10,0,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step50863 : Forces 14 118 12 [1,3,0,9,5,0,11,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step89489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89490⟩, True.intro⟩, True.intro⟩, step89491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89492⟩, step89493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50864 : Forces 14 118 12 [1,3,0,9,5,0,0,7,10,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step50865 : Forces 14 118 12 [1,3,0,9,5,0,0,7,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step27539 : Forces 14 118 11 [1,3,0,9,5,0,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step50860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50861⟩, True.intro⟩, True.intro⟩, step50862⟩, step50863⟩, True.intro⟩, True.intro⟩, step50864⟩, step50865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27540 : Forces 14 118 11 [1,3,0,9,5,0,0,7,0,10,0,6,2] [] Required := by
  refine priced 10003 [(171,p 0x6cd5a8d9a94154c8314418834618830c2),(256,p 0x6cd5a8d9694154c8314418834518828c2),(342,p 0x6cd5a8d96941544831439882c518828c2),(257,p 0x6cd5a8b94941344831439882c518828c2),(171,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step50866 : Forces 14 118 12 [1,3,0,9,5,0,0,7,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step50867 : Forces 14 118 12 [1,3,11,9,5,0,0,7,0,0,10,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step50868 : Forces 14 118 12 [1,3,0,9,5,11,0,7,0,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step50869 : Forces 14 118 12 [1,3,0,9,5,0,11,7,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step50870 : Forces 14 118 12 [1,3,0,9,5,0,0,7,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step50871 : Forces 14 118 12 [1,3,0,9,5,0,0,7,0,11,10,6,2] [] Required := by
  refine priced 10003 [(526,p 0xd9894154c8314418834518828c2),(176,p 0xd96941344831439882c518828c2),(351,p 0xb94941344831439882c518828c2)] ?_
  decide +kernel

theorem step27541 : Forces 14 118 11 [1,3,0,9,5,0,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step50866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50867⟩, True.intro⟩, True.intro⟩, step50868⟩, step50869⟩, True.intro⟩, step50870⟩, step50871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14441 : Forces 14 118 10 [1,3,0,9,5,0,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step27535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27536⟩, True.intro⟩, True.intro⟩, step27537⟩, step27538⟩, True.intro⟩, step27539⟩, step27540⟩, step27541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27542 : Forces 14 118 11 [1,3,0,0,5,9,0,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step27543 : Forces 14 118 11 [1,3,10,0,5,9,0,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step27544 : Forces 14 118 11 [1,3,0,10,5,9,0,7,0,0,0,6,2] [] Required := by
  refine priced 87 [(1,p 0x6db6cc4a0a92730939441c834618830c2),(2,p 0x6db6cc4a0a92730839441c834618830c2),(1,p 0x6db6cb4a0a92730839441c834618830c2),(3,p 0x6db6cb4a0a92730839441c834518828c2),(1,p 0x6db5ca4a0990730839441c82c518828c2)] ?_
  decide +kernel

theorem step50872 : Forces 14 118 12 [1,3,0,0,5,9,10,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step50873 : Forces 14 118 12 [1,3,11,0,5,9,10,7,0,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step50874 : Forces 14 118 12 [1,3,0,11,5,9,10,7,0,0,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0xdb6d96940a49c4a4c34518828c2),(172,p 0xdb6b94940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step50875 : Forces 14 118 12 [1,3,0,0,5,9,10,7,11,0,0,6,2] [] Required := by
  refine priced 10006 [(278,p 0x36d9aa48d520528e294614a29134618830c2),(278,p 0x1b6cd5246290294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2),(277,p 0x5ad6)] ?_
  decide +kernel

theorem step89494 : Forces 14 118 13 [1,3,0,0,5,9,10,7,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step134221 : Forces 14 118 14 [1,3,12,0,5,9,10,7,0,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step134222 : Forces 14 118 14 [1,3,12,13,5,9,10,7,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step134223 : Forces 14 118 14 [1,3,12,0,5,9,10,7,13,11,0,6,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step134224 : Forces 14 118 14 [1,3,12,0,5,9,10,7,0,11,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step89495 : Forces 14 118 13 [1,3,12,0,5,9,10,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step134221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134223⟩, True.intro⟩, step134224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89496 : Forces 14 118 13 [1,3,0,12,5,9,10,7,0,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step89497 : Forces 14 118 13 [1,3,0,0,5,9,10,7,12,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step89498 : Forces 14 118 13 [1,3,0,0,5,9,10,7,0,11,12,6,2] [] Required := by
  refine collision 4 8 9 13 31 ?_
  decide +kernel

theorem step50876 : Forces 14 118 12 [1,3,0,0,5,9,10,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step89494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89495⟩, step89496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89497⟩, True.intro⟩, step89498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50877 : Forces 14 118 12 [1,3,0,0,5,9,10,7,0,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step27545 : Forces 14 118 11 [1,3,0,0,5,9,10,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step50872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50873⟩, step50874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50875⟩, step50876⟩, step50877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50878 : Forces 14 118 12 [1,3,0,0,5,9,0,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step50879 : Forces 14 118 12 [1,3,11,0,5,9,0,7,10,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step50880 : Forces 14 118 12 [1,3,0,11,5,9,0,7,10,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step89499 : Forces 14 118 13 [1,3,0,0,5,9,11,7,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step89500 : Forces 14 118 13 [1,3,12,0,5,9,11,7,10,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step89501 : Forces 14 118 13 [1,3,0,12,5,9,11,7,10,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step89502 : Forces 14 118 13 [1,3,0,0,5,9,11,7,10,12,0,6,2] [] Required := by
  refine priced 9996 [(694,p 0x6cd5a86ad2356816b39134618830c2),(139,p 0xd96b50b1c318818c2),(417,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step89503 : Forces 14 118 13 [1,3,0,0,5,9,11,7,10,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step50881 : Forces 14 118 12 [1,3,0,0,5,9,11,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step89499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89500⟩, step89501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89502⟩, step89503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50882 : Forces 14 118 12 [1,3,0,0,5,9,0,7,10,11,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step50883 : Forces 14 118 12 [1,3,0,0,5,9,0,7,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step27546 : Forces 14 118 11 [1,3,0,0,5,9,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step50878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50879⟩, step50880⟩, True.intro⟩, True.intro⟩, step50881⟩, True.intro⟩, True.intro⟩, step50882⟩, step50883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50884 : Forces 14 118 12 [1,3,0,0,5,9,0,7,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step50885 : Forces 14 118 12 [1,3,11,0,5,9,0,7,0,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step50886 : Forces 14 118 12 [1,3,0,11,5,9,0,7,0,10,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cc4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step89504 : Forces 14 118 13 [1,3,0,0,5,9,11,7,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step134225 : Forces 14 118 14 [1,3,12,0,5,9,11,7,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step134226 : Forces 14 118 14 [1,3,12,13,5,9,11,7,0,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step134227 : Forces 14 118 14 [1,3,12,0,5,9,11,7,13,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step134228 : Forces 14 118 14 [1,3,12,0,5,9,11,7,0,10,13,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step89505 : Forces 14 118 13 [1,3,12,0,5,9,11,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step134225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134227⟩, True.intro⟩, step134228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89506 : Forces 14 118 13 [1,3,0,12,5,9,11,7,0,10,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab51b2d281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step89507 : Forces 14 118 13 [1,3,0,0,5,9,11,7,12,10,0,6,2] [] Required := by
  refine priced 9996 [(694,p 0x6cd5a86ad2356816b39134618830c2),(139,p 0xd96b50b1c318818c2),(417,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step89508 : Forces 14 118 13 [1,3,0,0,5,9,11,7,0,10,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step50887 : Forces 14 118 12 [1,3,0,0,5,9,11,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step89504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89505⟩, step89506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89507⟩, True.intro⟩, step89508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89509 : Forces 14 118 13 [1,3,0,0,5,9,0,7,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step89510 : Forces 14 118 13 [1,3,12,0,5,9,0,7,11,10,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step89511 : Forces 14 118 13 [1,3,0,12,5,9,0,7,11,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step89512 : Forces 14 118 13 [1,3,0,0,5,9,12,7,11,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step89513 : Forces 14 118 13 [1,3,0,0,5,9,0,7,11,10,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step50888 : Forces 14 118 12 [1,3,0,0,5,9,0,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step89509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89510⟩, step89511⟩, True.intro⟩, True.intro⟩, step89512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89514 : Forces 14 118 13 [1,3,0,0,5,9,0,7,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step134229 : Forces 14 118 14 [1,3,12,0,5,9,0,7,0,10,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step134230 : Forces 14 118 14 [1,3,12,13,5,9,0,7,0,10,11,6,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step134231 : Forces 14 118 14 [1,3,12,0,5,9,13,7,0,10,11,6,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step134232 : Forces 14 118 14 [1,3,12,0,5,9,0,7,13,10,11,6,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step89515 : Forces 14 118 13 [1,3,12,0,5,9,0,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step134229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134230⟩, True.intro⟩, True.intro⟩, step134231⟩, True.intro⟩, step134232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89516 : Forces 14 118 13 [1,3,0,12,5,9,0,7,0,10,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step89517 : Forces 14 118 13 [1,3,0,0,5,9,12,7,0,10,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step89518 : Forces 14 118 13 [1,3,0,0,5,9,0,7,12,10,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step50889 : Forces 14 118 12 [1,3,0,0,5,9,0,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step89514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89515⟩, step89516⟩, True.intro⟩, True.intro⟩, step89517⟩, True.intro⟩, step89518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27547 : Forces 14 118 11 [1,3,0,0,5,9,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step50884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50885⟩, step50886⟩, True.intro⟩, True.intro⟩, step50887⟩, True.intro⟩, step50888⟩, True.intro⟩, step50889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50890 : Forces 14 118 12 [1,3,0,0,5,9,0,7,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step50891 : Forces 14 118 12 [1,3,11,0,5,9,0,7,0,0,10,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step50892 : Forces 14 118 12 [1,3,0,11,5,9,0,7,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step50893 : Forces 14 118 12 [1,3,0,0,5,9,11,7,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step50894 : Forces 14 118 12 [1,3,0,0,5,9,0,7,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step89519 : Forces 14 118 13 [1,3,0,0,5,9,0,7,0,11,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step89520 : Forces 14 118 13 [1,3,12,0,5,9,0,7,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step134233 : Forces 14 118 14 [1,3,0,12,5,9,0,7,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step134234 : Forces 14 118 14 [1,3,13,12,5,9,0,7,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step134235 : Forces 14 118 14 [1,3,0,12,5,9,13,7,0,11,10,6,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step134236 : Forces 14 118 14 [1,3,0,12,5,9,0,7,13,11,10,6,2] [] Required := by
  refine priced 9996 [(556,p 0xa92730939441c834618830c2),(277,p 0x992730839439c834618830c2)] ?_
  decide +kernel

theorem step89521 : Forces 14 118 13 [1,3,0,12,5,9,0,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step134233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134235⟩, True.intro⟩, step134236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89522 : Forces 14 118 13 [1,3,0,0,5,9,12,7,0,11,10,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step134237 : Forces 14 118 14 [1,3,0,0,5,9,0,7,12,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step134238 : Forces 14 118 14 [1,3,13,0,5,9,0,7,12,11,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step134239 : Forces 14 118 14 [1,3,0,13,5,9,0,7,12,11,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step134240 : Forces 14 118 14 [1,3,0,0,5,9,13,7,12,11,10,6,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step89523 : Forces 14 118 13 [1,3,0,0,5,9,0,7,12,11,10,6,2] [] Required := by
  refine splitGap ?_ step134237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134238⟩, step134239⟩, True.intro⟩, True.intro⟩, step134240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50895 : Forces 14 118 12 [1,3,0,0,5,9,0,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step89519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89520⟩, step89521⟩, True.intro⟩, True.intro⟩, step89522⟩, True.intro⟩, step89523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27548 : Forces 14 118 11 [1,3,0,0,5,9,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step50890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50891⟩, step50892⟩, True.intro⟩, True.intro⟩, step50893⟩, True.intro⟩, step50894⟩, step50895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14442 : Forces 14 118 10 [1,3,0,0,5,9,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step27542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27543⟩, step27544⟩, True.intro⟩, True.intro⟩, step27545⟩, True.intro⟩, step27546⟩, step27547⟩, step27548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27549 : Forces 14 118 11 [1,3,0,0,5,0,9,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step50896 : Forces 14 118 12 [1,3,10,0,5,0,9,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step50897 : Forces 14 118 12 [1,3,10,11,5,0,9,7,0,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step50898 : Forces 14 118 12 [1,3,10,0,5,11,9,7,0,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step89524 : Forces 14 118 13 [1,3,10,0,5,0,9,7,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step89525 : Forces 14 118 13 [1,3,10,12,5,0,9,7,11,0,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step89526 : Forces 14 118 13 [1,3,10,0,5,12,9,7,11,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step173934 : Forces 14 118 16 [1,3,10,0,5,0,9,7,11,12,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173935 : Forces 14 118 16 [1,3,10,15,5,0,9,7,11,12,0,6,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step184969 : Forces 14 118 18 [1,3,10,0,5,15,9,7,11,12,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184970 : Forces 14 118 18 [1,3,10,17,5,15,9,7,11,12,0,6,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step184971 : Forces 14 118 18 [1,3,10,0,5,15,9,7,11,12,17,6,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step180933 : Forces 14 118 17 [1,3,10,0,5,15,9,7,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step184969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173936 : Forces 14 118 16 [1,3,10,0,5,15,9,7,11,12,0,6,2] [] Required := by
  refine advance 6 8 ?_ step180933
  decide +kernel

theorem step173937 : Forces 14 118 16 [1,3,10,0,5,0,9,7,11,12,15,6,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step161331 : Forces 14 118 15 [1,3,10,0,5,0,9,7,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step173934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173935⟩, True.intro⟩, step173936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134241 : Forces 14 118 14 [1,3,10,0,5,0,9,7,11,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161331
  decide +kernel

theorem step89527 : Forces 14 118 13 [1,3,10,0,5,0,9,7,11,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134241
  decide +kernel

theorem step89528 : Forces 14 118 13 [1,3,10,0,5,0,9,7,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step50899 : Forces 14 118 12 [1,3,10,0,5,0,9,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step89524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89525⟩, True.intro⟩, step89526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89527⟩, step89528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89529 : Forces 14 118 13 [1,3,10,0,5,0,9,7,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step89530 : Forces 14 118 13 [1,3,10,12,5,0,9,7,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step89531 : Forces 14 118 13 [1,3,10,0,5,12,9,7,0,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step173938 : Forces 14 118 16 [1,3,10,0,5,0,9,7,12,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173939 : Forces 14 118 16 [1,3,10,15,5,0,9,7,12,11,0,6,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step184972 : Forces 14 118 18 [1,3,10,0,5,15,9,7,12,11,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184973 : Forces 14 118 18 [1,3,10,17,5,15,9,7,12,11,0,6,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step184974 : Forces 14 118 18 [1,3,10,0,5,15,9,7,12,11,17,6,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step180934 : Forces 14 118 17 [1,3,10,0,5,15,9,7,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step184972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173940 : Forces 14 118 16 [1,3,10,0,5,15,9,7,12,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step180934
  decide +kernel

theorem step173941 : Forces 14 118 16 [1,3,10,0,5,0,9,7,12,11,15,6,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step161332 : Forces 14 118 15 [1,3,10,0,5,0,9,7,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step173938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173939⟩, True.intro⟩, step173940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134242 : Forces 14 118 14 [1,3,10,0,5,0,9,7,12,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161332
  decide +kernel

theorem step89532 : Forces 14 118 13 [1,3,10,0,5,0,9,7,12,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134242
  decide +kernel

theorem step173942 : Forces 14 118 16 [1,3,10,0,5,0,9,7,0,11,12,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step173943 : Forces 14 118 16 [1,3,10,15,5,0,9,7,0,11,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step173944 : Forces 14 118 16 [1,3,10,0,5,15,9,7,0,11,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step173945 : Forces 14 118 16 [1,3,10,0,5,0,9,7,15,11,12,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step161333 : Forces 14 118 15 [1,3,10,0,5,0,9,7,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step173942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173943⟩, True.intro⟩, step173944⟩, True.intro⟩, True.intro⟩, step173945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134243 : Forces 14 118 14 [1,3,10,0,5,0,9,7,0,11,12,6,2] [] Required := by
  refine advance 0 3 ?_ step161333
  decide +kernel

theorem step89533 : Forces 14 118 13 [1,3,10,0,5,0,9,7,0,11,12,6,2] [] Required := by
  refine advance 1 3 ?_ step134243
  decide +kernel

theorem step50900 : Forces 14 118 12 [1,3,10,0,5,0,9,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step89529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89530⟩, True.intro⟩, step89531⟩, True.intro⟩, True.intro⟩, step89532⟩, True.intro⟩, step89533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50901 : Forces 14 118 12 [1,3,10,0,5,0,9,7,0,0,11,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b5ca4a04a4e44831468a41852082902),(1,p 0x2a99294063182108),(2,p 0x5494a4318c)] ?_
  decide +kernel

theorem step27550 : Forces 14 118 11 [1,3,10,0,5,0,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step50896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50897⟩, True.intro⟩, step50898⟩, True.intro⟩, True.intro⟩, step50899⟩, step50900⟩, step50901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50902 : Forces 14 118 12 [1,3,0,10,5,0,9,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step50903 : Forces 14 118 12 [1,3,11,10,5,0,9,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step50904 : Forces 14 118 12 [1,3,0,10,5,11,9,7,0,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step89534 : Forces 14 118 13 [1,3,0,10,5,0,9,7,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step89535 : Forces 14 118 13 [1,3,12,10,5,0,9,7,11,0,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step89536 : Forces 14 118 13 [1,3,0,10,5,12,9,7,11,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step89537 : Forces 14 118 13 [1,3,0,10,5,0,9,7,11,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step89538 : Forces 14 118 13 [1,3,0,10,5,0,9,7,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step50905 : Forces 14 118 12 [1,3,0,10,5,0,9,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step89534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89535⟩, True.intro⟩, True.intro⟩, step89536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89537⟩, step89538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50906 : Forces 14 118 12 [1,3,0,10,5,0,9,7,0,11,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step89539 : Forces 14 118 13 [1,3,0,10,5,0,9,7,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step89540 : Forces 14 118 13 [1,3,12,10,5,0,9,7,0,0,11,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step89541 : Forces 14 118 13 [1,3,0,10,5,12,9,7,0,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step89542 : Forces 14 118 13 [1,3,0,10,5,0,9,7,12,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step89543 : Forces 14 118 13 [1,3,0,10,5,0,9,7,0,12,11,6,2] [] Required := by
  refine priced 10001 [(556,p 0x6cb4a0524e4c831441882c518828c2),(555,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step50907 : Forces 14 118 12 [1,3,0,10,5,0,9,7,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step89539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89540⟩, True.intro⟩, True.intro⟩, step89541⟩, True.intro⟩, True.intro⟩, step89542⟩, step89543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27551 : Forces 14 118 11 [1,3,0,10,5,0,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step50902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50903⟩, True.intro⟩, True.intro⟩, step50904⟩, True.intro⟩, True.intro⟩, step50905⟩, step50906⟩, step50907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50908 : Forces 14 118 12 [1,3,0,0,5,10,9,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step50909 : Forces 14 118 12 [1,3,11,0,5,10,9,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step50910 : Forces 14 118 12 [1,3,0,11,5,10,9,7,0,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step50911 : Forces 14 118 12 [1,3,0,0,5,10,9,7,11,0,0,6,2] [] Required := by
  refine priced 10006 [(278,p 0x36d9aa48d520528e294614a29134618830c2),(278,p 0x1b6cd5246290294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2),(277,p 0x5ad6)] ?_
  decide +kernel

theorem step89544 : Forces 14 118 13 [1,3,0,0,5,10,9,7,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step89545 : Forces 14 118 13 [1,3,12,0,5,10,9,7,0,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step89546 : Forces 14 118 13 [1,3,0,12,5,10,9,7,0,11,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab51b2d281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step89547 : Forces 14 118 13 [1,3,0,0,5,10,9,7,12,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step89548 : Forces 14 118 13 [1,3,0,0,5,10,9,7,0,11,12,6,2] [] Required := by
  refine collision 4 8 9 13 31 ?_
  decide +kernel

theorem step50912 : Forces 14 118 12 [1,3,0,0,5,10,9,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step89544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89545⟩, step89546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89547⟩, True.intro⟩, step89548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50913 : Forces 14 118 12 [1,3,0,0,5,10,9,7,0,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step27552 : Forces 14 118 11 [1,3,0,0,5,10,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step50908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50909⟩, step50910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50911⟩, step50912⟩, step50913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50914 : Forces 14 118 12 [1,3,0,0,5,0,9,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step89549 : Forces 14 118 13 [1,3,11,0,5,0,9,7,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step89550 : Forces 14 118 13 [1,3,11,12,5,0,9,7,10,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step89551 : Forces 14 118 13 [1,3,11,0,5,12,9,7,10,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step134244 : Forces 14 118 14 [1,3,11,0,5,0,9,7,10,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134245 : Forces 14 118 14 [1,3,11,13,5,0,9,7,10,12,0,6,2] [] Required := by
  refine collision 2 5 7 10 29 ?_
  decide +kernel

theorem step134246 : Forces 14 118 14 [1,3,11,0,5,13,9,7,10,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step134247 : Forces 14 118 14 [1,3,11,0,5,0,9,7,10,12,13,6,2] [] Required := by
  refine priced 11 [(1,p 0x4c831468a41852082902),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step89552 : Forces 14 118 13 [1,3,11,0,5,0,9,7,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step134244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134245⟩, True.intro⟩, step134246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89553 : Forces 14 118 13 [1,3,11,0,5,0,9,7,10,0,12,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step50915 : Forces 14 118 12 [1,3,11,0,5,0,9,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step89549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89550⟩, True.intro⟩, step89551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89552⟩, step89553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50916 : Forces 14 118 12 [1,3,0,11,5,0,9,7,10,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step50917 : Forces 14 118 12 [1,3,0,0,5,11,9,7,10,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step89554 : Forces 14 118 13 [1,3,0,0,5,0,9,7,10,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step89555 : Forces 14 118 13 [1,3,12,0,5,0,9,7,10,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step89556 : Forces 14 118 13 [1,3,0,12,5,0,9,7,10,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step89557 : Forces 14 118 13 [1,3,0,0,5,12,9,7,10,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step89558 : Forces 14 118 13 [1,3,0,0,5,0,9,7,10,11,12,6,2] [] Required := by
  refine priced 9999 [(476,p 0x992628f2c518828c2),(476,p 0x990628d2c518828c2),(477,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step50918 : Forces 14 118 12 [1,3,0,0,5,0,9,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step89554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89555⟩, step89556⟩, True.intro⟩, step89557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50919 : Forces 14 118 12 [1,3,0,0,5,0,9,7,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step27553 : Forces 14 118 11 [1,3,0,0,5,0,9,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step50914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50915⟩, step50916⟩, True.intro⟩, step50917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50918⟩, step50919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50920 : Forces 14 118 12 [1,3,0,0,5,0,9,7,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step89559 : Forces 14 118 13 [1,3,11,0,5,0,9,7,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step89560 : Forces 14 118 13 [1,3,11,12,5,0,9,7,0,10,0,6,2] [] Required := by
  refine priced 10000 [(377,p 0x366ad46cc4a0524e4c83144188),(755,p 0x366ad454a4a0524e4483143188),(189,p 0x1b356a2a5250252722398a)] ?_
  decide +kernel

theorem step134248 : Forces 14 118 14 [1,3,11,0,5,12,9,7,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step134249 : Forces 14 118 14 [1,3,11,13,5,12,9,7,0,10,0,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step186436 : Forces 14 118 19 [1,3,11,0,5,12,9,7,13,10,0,6,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186437 : Forces 14 118 19 [1,3,11,18,5,12,9,7,13,10,0,6,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step186438 : Forces 14 118 19 [1,3,11,0,5,12,9,7,13,10,18,6,2] [] Required := by
  refine collision 4 7 10 13 26 ?_
  decide +kernel

theorem step184975 : Forces 14 118 18 [1,3,11,0,5,12,9,7,13,10,0,6,2] [] Required := by
  refine splitGap ?_ step186436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180935 : Forces 14 118 17 [1,3,11,0,5,12,9,7,13,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step184975
  decide +kernel

theorem step173946 : Forces 14 118 16 [1,3,11,0,5,12,9,7,13,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step180935
  decide +kernel

theorem step161334 : Forces 14 118 15 [1,3,11,0,5,12,9,7,13,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step173946
  decide +kernel

theorem step134250 : Forces 14 118 14 [1,3,11,0,5,12,9,7,13,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step161334
  decide +kernel

theorem step134251 : Forces 14 118 14 [1,3,11,0,5,12,9,7,0,10,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step89561 : Forces 14 118 13 [1,3,11,0,5,12,9,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step134248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134250⟩, True.intro⟩, step134251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134252 : Forces 14 118 14 [1,3,11,0,5,0,9,7,12,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134253 : Forces 14 118 14 [1,3,11,13,5,0,9,7,12,10,0,6,2] [] Required := by
  refine collision 2 5 7 10 29 ?_
  decide +kernel

theorem step134254 : Forces 14 118 14 [1,3,11,0,5,13,9,7,12,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step134255 : Forces 14 118 14 [1,3,11,0,5,0,9,7,12,10,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step89562 : Forces 14 118 13 [1,3,11,0,5,0,9,7,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step134252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134253⟩, True.intro⟩, step134254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134256 : Forces 14 118 14 [1,3,11,0,5,0,9,7,0,10,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step134257 : Forces 14 118 14 [1,3,11,13,5,0,9,7,0,10,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step134258 : Forces 14 118 14 [1,3,11,0,5,13,9,7,0,10,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step134259 : Forces 14 118 14 [1,3,11,0,5,0,9,7,13,10,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step89563 : Forces 14 118 13 [1,3,11,0,5,0,9,7,0,10,12,6,2] [] Required := by
  refine splitGap ?_ step134256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134257⟩, True.intro⟩, step134258⟩, True.intro⟩, True.intro⟩, step134259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50921 : Forces 14 118 12 [1,3,11,0,5,0,9,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step89559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89560⟩, True.intro⟩, step89561⟩, True.intro⟩, True.intro⟩, step89562⟩, True.intro⟩, step89563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50922 : Forces 14 118 12 [1,3,0,11,5,0,9,7,0,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step50923 : Forces 14 118 12 [1,3,0,0,5,11,9,7,0,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step89564 : Forces 14 118 13 [1,3,0,0,5,0,9,7,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step89565 : Forces 14 118 13 [1,3,12,0,5,0,9,7,11,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step89566 : Forces 14 118 13 [1,3,0,12,5,0,9,7,11,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step89567 : Forces 14 118 13 [1,3,0,0,5,12,9,7,11,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step89568 : Forces 14 118 13 [1,3,0,0,5,0,9,7,11,10,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step50924 : Forces 14 118 12 [1,3,0,0,5,0,9,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step89564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89565⟩, step89566⟩, True.intro⟩, step89567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89569 : Forces 14 118 13 [1,3,0,0,5,0,9,7,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step89570 : Forces 14 118 13 [1,3,12,0,5,0,9,7,0,10,11,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step89571 : Forces 14 118 13 [1,3,0,12,5,0,9,7,0,10,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step89572 : Forces 14 118 13 [1,3,0,0,5,12,9,7,0,10,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step89573 : Forces 14 118 13 [1,3,0,0,5,0,9,7,12,10,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step50925 : Forces 14 118 12 [1,3,0,0,5,0,9,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step89569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89570⟩, step89571⟩, True.intro⟩, step89572⟩, True.intro⟩, True.intro⟩, step89573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27554 : Forces 14 118 11 [1,3,0,0,5,0,9,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step50920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50921⟩, step50922⟩, True.intro⟩, step50923⟩, True.intro⟩, True.intro⟩, step50924⟩, True.intro⟩, step50925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27555 : Forces 14 118 11 [1,3,0,0,5,0,9,7,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step14443 : Forces 14 118 10 [1,3,0,0,5,0,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step27549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27550⟩, step27551⟩, True.intro⟩, step27552⟩, True.intro⟩, True.intro⟩, step27553⟩, step27554⟩, step27555⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
