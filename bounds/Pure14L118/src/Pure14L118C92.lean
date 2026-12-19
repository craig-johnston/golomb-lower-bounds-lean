import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24803 : Forces 14 118 11 [1,6,0,0,4,0,9,0,0,8,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step45990 : Forces 14 118 12 [1,6,10,0,4,0,9,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step45991 : Forces 14 118 12 [1,6,10,11,4,0,9,0,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step84592 : Forces 14 118 13 [1,6,10,0,4,11,9,0,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step84593 : Forces 14 118 13 [1,6,10,12,4,11,9,0,0,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step131870 : Forces 14 118 14 [1,6,10,0,4,11,9,12,0,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131871 : Forces 14 118 14 [1,6,10,13,4,11,9,12,0,8,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step131872 : Forces 14 118 14 [1,6,10,0,4,11,9,12,13,8,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step131873 : Forces 14 118 14 [1,6,10,0,4,11,9,12,0,8,13,2,3] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step84594 : Forces 14 118 13 [1,6,10,0,4,11,9,12,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step131870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131872⟩, True.intro⟩, step131873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84595 : Forces 14 118 13 [1,6,10,0,4,11,9,0,12,8,0,2,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step84596 : Forces 14 118 13 [1,6,10,0,4,11,9,0,0,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step45992 : Forces 14 118 12 [1,6,10,0,4,11,9,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84594⟩, step84595⟩, True.intro⟩, step84596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84597 : Forces 14 118 13 [1,6,10,0,4,0,9,11,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84598 : Forces 14 118 13 [1,6,10,12,4,0,9,11,0,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step84599 : Forces 14 118 13 [1,6,10,0,4,12,9,11,0,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step84600 : Forces 14 118 13 [1,6,10,0,4,0,9,11,12,8,0,2,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step84601 : Forces 14 118 13 [1,6,10,0,4,0,9,11,0,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step45993 : Forces 14 118 12 [1,6,10,0,4,0,9,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84598⟩, True.intro⟩, step84599⟩, True.intro⟩, True.intro⟩, step84600⟩, True.intro⟩, step84601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84602 : Forces 14 118 13 [1,6,10,0,4,0,9,0,11,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step84603 : Forces 14 118 13 [1,6,10,12,4,0,9,0,11,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step84604 : Forces 14 118 13 [1,6,10,0,4,12,9,0,11,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step131874 : Forces 14 118 14 [1,6,10,0,4,0,9,12,11,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131875 : Forces 14 118 14 [1,6,10,13,4,0,9,12,11,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step131876 : Forces 14 118 14 [1,6,10,0,4,13,9,12,11,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step131877 : Forces 14 118 14 [1,6,10,0,4,0,9,12,11,8,13,2,3] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step84605 : Forces 14 118 13 [1,6,10,0,4,0,9,12,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step131874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131875⟩, True.intro⟩, step131876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84606 : Forces 14 118 13 [1,6,10,0,4,0,9,0,11,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step45994 : Forces 14 118 12 [1,6,10,0,4,0,9,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step84602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84603⟩, True.intro⟩, step84604⟩, True.intro⟩, step84605⟩, True.intro⟩, True.intro⟩, step84606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45995 : Forces 14 118 12 [1,6,10,0,4,0,9,0,0,8,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step24804 : Forces 14 118 11 [1,6,10,0,4,0,9,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step45990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45991⟩, True.intro⟩, step45992⟩, True.intro⟩, step45993⟩, step45994⟩, True.intro⟩, step45995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24805 : Forces 14 118 11 [1,6,0,10,4,0,9,0,0,8,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a8dae520e4c8314398834518828c2),(257,p 0x6cd5a8baa4a0e44831439882c518828c2),(128,p 0x6ad621081a318a)] ?_
  decide +kernel

theorem step45996 : Forces 14 118 12 [1,6,0,0,4,10,9,0,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step84607 : Forces 14 118 13 [1,6,11,0,4,10,9,0,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step84608 : Forces 14 118 13 [1,6,11,12,4,10,9,0,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step131878 : Forces 14 118 14 [1,6,11,0,4,10,9,12,0,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131879 : Forces 14 118 14 [1,6,11,13,4,10,9,12,0,8,0,2,3] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step131880 : Forces 14 118 14 [1,6,11,0,4,10,9,12,13,8,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step131881 : Forces 14 118 14 [1,6,11,0,4,10,9,12,0,8,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step84609 : Forces 14 118 13 [1,6,11,0,4,10,9,12,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step131878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131880⟩, True.intro⟩, step131881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131882 : Forces 14 118 14 [1,6,11,0,4,10,9,0,12,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step131883 : Forces 14 118 14 [1,6,11,13,4,10,9,0,12,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step173444 : Forces 14 118 16 [1,6,11,0,4,10,9,13,12,8,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step173445 : Forces 14 118 16 [1,6,11,15,4,10,9,13,12,8,0,2,3] [] Required := by
  refine collision 0 4 7 10 33 ?_
  decide +kernel

theorem step173446 : Forces 14 118 16 [1,6,11,0,4,10,9,13,12,8,15,2,3] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step160195 : Forces 14 118 15 [1,6,11,0,4,10,9,13,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step173444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131884 : Forces 14 118 14 [1,6,11,0,4,10,9,13,12,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step160195
  decide +kernel

theorem step131885 : Forces 14 118 14 [1,6,11,0,4,10,9,0,12,8,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step84610 : Forces 14 118 13 [1,6,11,0,4,10,9,0,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step131882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131884⟩, True.intro⟩, True.intro⟩, step131885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84611 : Forces 14 118 13 [1,6,11,0,4,10,9,0,0,8,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step45997 : Forces 14 118 12 [1,6,11,0,4,10,9,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84609⟩, step84610⟩, True.intro⟩, step84611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45998 : Forces 14 118 12 [1,6,0,11,4,10,9,0,0,8,0,2,3] [] Required := by
  refine priced 10001 [(333,p 0x366ad46d72907128308414420834518828c2),(334,p 0x1b356a36b948389418420a34518828c2),(333,p 0x1b356a36a928388418420a34518828c2),(167,p 0xc5ac4210)] ?_
  decide +kernel

theorem step84612 : Forces 14 118 13 [1,6,0,0,4,10,9,11,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step84613 : Forces 14 118 13 [1,6,12,0,4,10,9,11,0,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step84614 : Forces 14 118 13 [1,6,0,12,4,10,9,11,0,8,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(417,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step84615 : Forces 14 118 13 [1,6,0,0,4,10,9,11,12,8,0,2,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step84616 : Forces 14 118 13 [1,6,0,0,4,10,9,11,0,8,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step45999 : Forces 14 118 12 [1,6,0,0,4,10,9,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84613⟩, step84614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84615⟩, True.intro⟩, step84616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46000 : Forces 14 118 12 [1,6,0,0,4,10,9,0,11,8,0,2,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step46001 : Forces 14 118 12 [1,6,0,0,4,10,9,0,0,8,11,2,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step24806 : Forces 14 118 11 [1,6,0,0,4,10,9,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step45996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45997⟩, step45998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45999⟩, step46000⟩, True.intro⟩, step46001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46002 : Forces 14 118 12 [1,6,0,0,4,0,9,10,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step84617 : Forces 14 118 13 [1,6,11,0,4,0,9,10,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84618 : Forces 14 118 13 [1,6,11,12,4,0,9,10,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step131886 : Forces 14 118 14 [1,6,11,0,4,12,9,10,0,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131887 : Forces 14 118 14 [1,6,11,13,4,12,9,10,0,8,0,2,3] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step131888 : Forces 14 118 14 [1,6,11,0,4,12,9,10,13,8,0,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step131889 : Forces 14 118 14 [1,6,11,0,4,12,9,10,0,8,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step84619 : Forces 14 118 13 [1,6,11,0,4,12,9,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step131886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131888⟩, True.intro⟩, step131889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131890 : Forces 14 118 14 [1,6,11,0,4,0,9,10,12,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131891 : Forces 14 118 14 [1,6,11,13,4,0,9,10,12,8,0,2,3] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step131892 : Forces 14 118 14 [1,6,11,0,4,13,9,10,12,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step131893 : Forces 14 118 14 [1,6,11,0,4,0,9,10,12,8,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step84620 : Forces 14 118 13 [1,6,11,0,4,0,9,10,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step131890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131891⟩, True.intro⟩, step131892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84621 : Forces 14 118 13 [1,6,11,0,4,0,9,10,0,8,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46003 : Forces 14 118 12 [1,6,11,0,4,0,9,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84618⟩, True.intro⟩, step84619⟩, True.intro⟩, True.intro⟩, step84620⟩, True.intro⟩, step84621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46004 : Forces 14 118 12 [1,6,0,11,4,0,9,10,0,8,0,2,3] [] Required := by
  refine priced 10003 [(256,p 0x366ad46cb4a0524e4c8314418834518828c2),(257,p 0x366ad46cb4a0524e4c8314398834518828c2),(256,p 0x366ad46ca4a0524e4c8314398834518828c2),(257,p 0x366ad464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step84622 : Forces 14 118 13 [1,6,0,0,4,11,9,10,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step84623 : Forces 14 118 13 [1,6,12,0,4,11,9,10,0,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step84624 : Forces 14 118 13 [1,6,0,12,4,11,9,10,0,8,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(417,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step84625 : Forces 14 118 13 [1,6,0,0,4,11,9,10,12,8,0,2,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step84626 : Forces 14 118 13 [1,6,0,0,4,11,9,10,0,8,12,2,3] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step46005 : Forces 14 118 12 [1,6,0,0,4,11,9,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84623⟩, step84624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84625⟩, True.intro⟩, step84626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46006 : Forces 14 118 12 [1,6,0,0,4,0,9,10,11,8,0,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step46007 : Forces 14 118 12 [1,6,0,0,4,0,9,10,0,8,11,2,3] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step24807 : Forces 14 118 11 [1,6,0,0,4,0,9,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step46002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46003⟩, step46004⟩, True.intro⟩, step46005⟩, True.intro⟩, True.intro⟩, step46006⟩, True.intro⟩, step46007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46008 : Forces 14 118 12 [1,6,0,0,4,0,9,0,10,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step46009 : Forces 14 118 12 [1,6,11,0,4,0,9,0,10,8,0,2,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step46010 : Forces 14 118 12 [1,6,0,11,4,0,9,0,10,8,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step46011 : Forces 14 118 12 [1,6,0,0,4,11,9,0,10,8,0,2,3] [] Required := by
  refine priced 34 [(2,p 0x366ad435692e520e250612828f34518828c2),(1,p 0x366ad435692a520e250610828f2c518828c2),(1,p 0x6cc5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step46012 : Forces 14 118 12 [1,6,0,0,4,0,9,11,10,8,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step46013 : Forces 14 118 12 [1,6,0,0,4,0,9,0,10,8,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24808 : Forces 14 118 11 [1,6,0,0,4,0,9,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step46008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46009⟩, step46010⟩, True.intro⟩, step46011⟩, True.intro⟩, step46012⟩, True.intro⟩, True.intro⟩, step46013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24809 : Forces 14 118 11 [1,6,0,0,4,0,9,0,0,8,10,2,3] [] Required := by
  refine priced 9999 [(526,p 0x1b5ca41c990628f2c518828c2),(263,p 0x1954941c890628f2c518828c2),(132,p 0x154c841c78e628b2c418820c2),(658,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step13171 : Forces 14 118 10 [1,6,0,0,4,0,9,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step24803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24804⟩, step24805⟩, True.intro⟩, step24806⟩, True.intro⟩, step24807⟩, step24808⟩, True.intro⟩, step24809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24810 : Forces 14 118 11 [1,6,0,0,4,0,0,9,0,8,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step46014 : Forces 14 118 12 [1,6,10,0,4,0,0,9,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step46015 : Forces 14 118 12 [1,6,10,11,4,0,0,9,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step84627 : Forces 14 118 13 [1,6,10,0,4,11,0,9,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84628 : Forces 14 118 13 [1,6,10,12,4,11,0,9,0,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step131894 : Forces 14 118 14 [1,6,10,0,4,11,12,9,0,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131895 : Forces 14 118 14 [1,6,10,13,4,11,12,9,0,8,0,2,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step131896 : Forces 14 118 14 [1,6,10,0,4,11,12,9,13,8,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step131897 : Forces 14 118 14 [1,6,10,0,4,11,12,9,0,8,13,2,3] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step84629 : Forces 14 118 13 [1,6,10,0,4,11,12,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step131894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131896⟩, True.intro⟩, step131897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131898 : Forces 14 118 14 [1,6,10,0,4,11,0,9,12,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step131899 : Forces 14 118 14 [1,6,10,13,4,11,0,9,12,8,0,2,3] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step160196 : Forces 14 118 15 [1,6,10,0,4,11,13,9,12,8,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step160197 : Forces 14 118 15 [1,6,10,14,4,11,13,9,12,8,0,2,3] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step160198 : Forces 14 118 15 [1,6,10,0,4,11,13,9,12,8,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step131900 : Forces 14 118 14 [1,6,10,0,4,11,13,9,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step160196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131901 : Forces 14 118 14 [1,6,10,0,4,11,0,9,12,8,13,2,3] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step84630 : Forces 14 118 13 [1,6,10,0,4,11,0,9,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step131898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131899⟩, True.intro⟩, True.intro⟩, step131900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84631 : Forces 14 118 13 [1,6,10,0,4,11,0,9,0,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46016 : Forces 14 118 12 [1,6,10,0,4,11,0,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84628⟩, True.intro⟩, True.intro⟩, step84629⟩, True.intro⟩, step84630⟩, True.intro⟩, step84631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84632 : Forces 14 118 13 [1,6,10,0,4,0,11,9,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84633 : Forces 14 118 13 [1,6,10,12,4,0,11,9,0,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step84634 : Forces 14 118 13 [1,6,10,0,4,12,11,9,0,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step84635 : Forces 14 118 13 [1,6,10,0,4,0,11,9,12,8,0,2,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step84636 : Forces 14 118 13 [1,6,10,0,4,0,11,9,0,8,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46017 : Forces 14 118 12 [1,6,10,0,4,0,11,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84633⟩, True.intro⟩, step84634⟩, True.intro⟩, True.intro⟩, step84635⟩, True.intro⟩, step84636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46018 : Forces 14 118 12 [1,6,10,0,4,0,0,9,11,8,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x366ad4356918b4154c931478c41852082902)] ?_
  decide +kernel

theorem step46019 : Forces 14 118 12 [1,6,10,0,4,0,0,9,0,8,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step24811 : Forces 14 118 11 [1,6,10,0,4,0,0,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step46014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46015⟩, True.intro⟩, step46016⟩, step46017⟩, True.intro⟩, step46018⟩, True.intro⟩, step46019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24812 : Forces 14 118 11 [1,6,0,10,4,0,0,9,0,8,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a8d9694154c8314398834518828c2),(257,p 0x6cd5a8b94941344831439882c518828c2),(128,p 0xd5ac79a318a)] ?_
  decide +kernel

theorem step46020 : Forces 14 118 12 [1,6,0,0,4,10,0,9,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step84637 : Forces 14 118 13 [1,6,11,0,4,10,0,9,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84638 : Forces 14 118 13 [1,6,11,12,4,10,0,9,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step131902 : Forces 14 118 14 [1,6,11,0,4,10,12,9,0,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131903 : Forces 14 118 14 [1,6,11,13,4,10,12,9,0,8,0,2,3] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step131904 : Forces 14 118 14 [1,6,11,0,4,10,12,9,13,8,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step131905 : Forces 14 118 14 [1,6,11,0,4,10,12,9,0,8,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step84639 : Forces 14 118 13 [1,6,11,0,4,10,12,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step131902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131904⟩, True.intro⟩, step131905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84640 : Forces 14 118 13 [1,6,11,0,4,10,0,9,12,8,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(185,p 0x6cd5a888e73073942908)] ?_
  decide +kernel

theorem step84641 : Forces 14 118 13 [1,6,11,0,4,10,0,9,0,8,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46021 : Forces 14 118 12 [1,6,11,0,4,10,0,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84638⟩, True.intro⟩, True.intro⟩, step84639⟩, True.intro⟩, step84640⟩, True.intro⟩, step84641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46022 : Forces 14 118 12 [1,6,0,11,4,10,0,9,0,8,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x366ad46cc4a0a92730939441c834618830c2),(1,p 0x366ad46cb4a0a92730839441c834618830c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step84642 : Forces 14 118 13 [1,6,0,0,4,10,11,9,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step131906 : Forces 14 118 14 [1,6,12,0,4,10,11,9,0,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131907 : Forces 14 118 14 [1,6,12,13,4,10,11,9,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step131908 : Forces 14 118 14 [1,6,12,0,4,10,11,9,13,8,0,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step131909 : Forces 14 118 14 [1,6,12,0,4,10,11,9,0,8,13,2,3] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step84643 : Forces 14 118 13 [1,6,12,0,4,10,11,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step131906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131908⟩, True.intro⟩, step131909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84644 : Forces 14 118 13 [1,6,0,12,4,10,11,9,0,8,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d96940a49c4a4c34518828c2),(527,p 0x366ad46ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step84645 : Forces 14 118 13 [1,6,0,0,4,10,11,9,12,8,0,2,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step84646 : Forces 14 118 13 [1,6,0,0,4,10,11,9,0,8,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step46023 : Forces 14 118 12 [1,6,0,0,4,10,11,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84643⟩, step84644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84645⟩, True.intro⟩, step84646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46024 : Forces 14 118 12 [1,6,0,0,4,10,0,9,11,8,0,2,3] [] Required := by
  refine priced 9998 [(167,p 0x366ad435691ab41528e614729134618830c2),(555,p 0x366ad435691ab41524e612728f34618830c2),(222,p 0xd9ab5111ce60e728b1c318818c2),(667,p 0x739c18c6)] ?_
  decide +kernel

theorem step46025 : Forces 14 118 12 [1,6,0,0,4,10,0,9,0,8,11,2,3] [] Required := by
  refine priced 20 [(1,p 0xd9a941524e612728f34618830c2),(1,p 0xa92941120e60e728d2c318818c2),(1,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step24813 : Forces 14 118 11 [1,6,0,0,4,10,0,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step46020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46021⟩, step46022⟩, True.intro⟩, True.intro⟩, step46023⟩, True.intro⟩, step46024⟩, True.intro⟩, step46025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46026 : Forces 14 118 12 [1,6,0,0,4,0,10,9,0,8,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step84647 : Forces 14 118 13 [1,6,11,0,4,0,10,9,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84648 : Forces 14 118 13 [1,6,11,12,4,0,10,9,0,8,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step131910 : Forces 14 118 14 [1,6,11,0,4,12,10,9,0,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131911 : Forces 14 118 14 [1,6,11,13,4,12,10,9,0,8,0,2,3] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step131912 : Forces 14 118 14 [1,6,11,0,4,12,10,9,13,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step131913 : Forces 14 118 14 [1,6,11,0,4,12,10,9,0,8,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step84649 : Forces 14 118 13 [1,6,11,0,4,12,10,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step131910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131912⟩, True.intro⟩, step131913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131914 : Forces 14 118 14 [1,6,11,0,4,0,10,9,12,8,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131915 : Forces 14 118 14 [1,6,11,13,4,0,10,9,12,8,0,2,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step131916 : Forces 14 118 14 [1,6,11,0,4,13,10,9,12,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step131917 : Forces 14 118 14 [1,6,11,0,4,0,10,9,12,8,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step84650 : Forces 14 118 13 [1,6,11,0,4,0,10,9,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step131914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131915⟩, True.intro⟩, step131916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84651 : Forces 14 118 13 [1,6,11,0,4,0,10,9,0,8,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46027 : Forces 14 118 12 [1,6,11,0,4,0,10,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84648⟩, True.intro⟩, step84649⟩, True.intro⟩, True.intro⟩, step84650⟩, True.intro⟩, step84651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46028 : Forces 14 118 12 [1,6,0,11,4,0,10,9,0,8,0,2,3] [] Required := by
  refine priced 10003 [(256,p 0x366ad46cb4a0524e4c8314418834518828c2),(257,p 0x366ad46cb4a0524e4c8314398834518828c2),(256,p 0x366ad46ca4a0524e4c8314398834518828c2),(257,p 0x366ad464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step84652 : Forces 14 118 13 [1,6,0,0,4,11,10,9,0,8,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step84653 : Forces 14 118 13 [1,6,12,0,4,11,10,9,0,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step84654 : Forces 14 118 13 [1,6,0,12,4,11,10,9,0,8,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d96940a49c4a4c34518828c2),(527,p 0x366ad46ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step84655 : Forces 14 118 13 [1,6,0,0,4,11,10,9,12,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step84656 : Forces 14 118 13 [1,6,0,0,4,11,10,9,0,8,12,2,3] [] Required := by
  refine collision 4 7 9 13 25 ?_
  decide +kernel

theorem step46029 : Forces 14 118 12 [1,6,0,0,4,11,10,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step84652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84653⟩, step84654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84655⟩, True.intro⟩, step84656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46030 : Forces 14 118 12 [1,6,0,0,4,0,10,9,11,8,0,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step46031 : Forces 14 118 12 [1,6,0,0,4,0,10,9,0,8,11,2,3] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step24814 : Forces 14 118 11 [1,6,0,0,4,0,10,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step46026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46027⟩, step46028⟩, True.intro⟩, step46029⟩, True.intro⟩, True.intro⟩, step46030⟩, True.intro⟩, step46031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24815 : Forces 14 118 11 [1,6,0,0,4,0,0,9,10,8,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682aa92628f34518828c2),(454,p 0x6cd5a86ad22d682a990628f34518828c2)] ?_
  decide +kernel

theorem step24816 : Forces 14 118 11 [1,6,0,0,4,0,0,9,0,8,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step13172 : Forces 14 118 10 [1,6,0,0,4,0,0,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step24810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24811⟩, step24812⟩, True.intro⟩, step24813⟩, step24814⟩, True.intro⟩, step24815⟩, True.intro⟩, step24816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13173 : Forces 14 118 10 [1,6,0,0,4,0,0,0,9,8,0,2,3] [] Required := by
  refine priced 10001 [(427,p 0xd9ab50d5a4caa992628f34518828c2),(257,p 0xd9ab50d5a4baa990628f34518828c2),(256,p 0xd9ab50d5a4aaa890628d2c518828c2),(86,p 0x6cc5a89a278e628b1c318818c2),(342,p 0x3c631818c6),(256,p 0x631818c6)] ?_
  decide +kernel

theorem step13174 : Forces 14 118 10 [1,6,0,0,4,0,0,0,0,8,9,2,3] [] Required := by
  refine priced 10004 [(217,p 0x36daa990628f2c518828c2),(653,p 0x36aa6890628f2c518828c2),(652,p 0x2a9a278e628b1c318818c2)] ?_
  decide +kernel

theorem step6234 : Forces 14 118 9 [1,6,0,0,4,0,0,0,0,0,8,2,3] [] Required := by
  refine priced 1 [(1,p 0x55344f18c61218c6)] ?_
  decide +kernel

theorem step2647 : Forces 14 118 8 [1,0,6,0,4,0,0,0,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db6baa990628f1883162882),(2,p 0x36daaaa688e628d1083122082),(2,p 0xdaa9a689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
