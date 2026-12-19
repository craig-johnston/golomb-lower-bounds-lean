import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27633 : Forces 14 118 11 [1,3,0,0,5,0,9,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step51142 : Forces 14 118 12 [1,3,10,0,5,0,9,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step51143 : Forces 14 118 12 [1,3,10,11,5,0,9,0,0,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step89878 : Forces 14 118 13 [1,3,10,0,5,11,9,0,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step89879 : Forces 14 118 13 [1,3,10,12,5,11,9,0,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step174043 : Forces 14 118 16 [1,3,10,0,5,11,9,12,0,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174044 : Forces 14 118 16 [1,3,10,15,5,11,9,12,0,7,0,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step184993 : Forces 14 118 18 [1,3,10,0,5,11,9,12,15,7,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184994 : Forces 14 118 18 [1,3,10,17,5,11,9,12,15,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step184995 : Forces 14 118 18 [1,3,10,0,5,11,9,12,15,7,17,6,2] [] Required := by
  refine collision 4 7 10 13 25 ?_
  decide +kernel

theorem step180975 : Forces 14 118 17 [1,3,10,0,5,11,9,12,15,7,0,6,2] [] Required := by
  refine splitGap ?_ step184993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174045 : Forces 14 118 16 [1,3,10,0,5,11,9,12,15,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step180975
  decide +kernel

theorem step174046 : Forces 14 118 16 [1,3,10,0,5,11,9,12,0,7,15,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step161375 : Forces 14 118 15 [1,3,10,0,5,11,9,12,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step174043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174045⟩, True.intro⟩, step174046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134396 : Forces 14 118 14 [1,3,10,0,5,11,9,12,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161375
  decide +kernel

theorem step89880 : Forces 14 118 13 [1,3,10,0,5,11,9,12,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134396
  decide +kernel

theorem step174047 : Forces 14 118 16 [1,3,10,0,5,11,9,0,12,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174048 : Forces 14 118 16 [1,3,10,15,5,11,9,0,12,7,0,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step184996 : Forces 14 118 18 [1,3,10,0,5,11,9,15,12,7,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184997 : Forces 14 118 18 [1,3,10,17,5,11,9,15,12,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 27 ?_
  decide +kernel

theorem step184998 : Forces 14 118 18 [1,3,10,0,5,11,9,15,12,7,17,6,2] [] Required := by
  refine collision 4 7 10 13 25 ?_
  decide +kernel

theorem step180976 : Forces 14 118 17 [1,3,10,0,5,11,9,15,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step184996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174049 : Forces 14 118 16 [1,3,10,0,5,11,9,15,12,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step180976
  decide +kernel

theorem step174050 : Forces 14 118 16 [1,3,10,0,5,11,9,0,12,7,15,6,2] [] Required := by
  refine priced 11 [(1,p 0x15290710830841478c41852082902),(3,p 0x4210)] ?_
  decide +kernel

theorem step161376 : Forces 14 118 15 [1,3,10,0,5,11,9,0,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step174047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174049⟩, True.intro⟩, True.intro⟩, step174050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134397 : Forces 14 118 14 [1,3,10,0,5,11,9,0,12,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161376
  decide +kernel

theorem step89881 : Forces 14 118 13 [1,3,10,0,5,11,9,0,12,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134397
  decide +kernel

theorem step89882 : Forces 14 118 13 [1,3,10,0,5,11,9,0,0,7,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step51144 : Forces 14 118 12 [1,3,10,0,5,11,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step89878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89880⟩, step89881⟩, True.intro⟩, step89882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89883 : Forces 14 118 13 [1,3,10,0,5,0,9,11,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step89884 : Forces 14 118 13 [1,3,10,12,5,0,9,11,0,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step174051 : Forces 14 118 16 [1,3,10,0,5,12,9,11,0,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174052 : Forces 14 118 16 [1,3,10,15,5,12,9,11,0,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step174053 : Forces 14 118 16 [1,3,10,0,5,12,9,11,15,7,0,6,2] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step174054 : Forces 14 118 16 [1,3,10,0,5,12,9,11,0,7,15,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step161377 : Forces 14 118 15 [1,3,10,0,5,12,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step174051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174053⟩, True.intro⟩, step174054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134398 : Forces 14 118 14 [1,3,10,0,5,12,9,11,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161377
  decide +kernel

theorem step89885 : Forces 14 118 13 [1,3,10,0,5,12,9,11,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134398
  decide +kernel

theorem step89886 : Forces 14 118 13 [1,3,10,0,5,0,9,11,12,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step89887 : Forces 14 118 13 [1,3,10,0,5,0,9,11,0,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step51145 : Forces 14 118 12 [1,3,10,0,5,0,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step89883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89884⟩, True.intro⟩, step89885⟩, True.intro⟩, True.intro⟩, step89886⟩, True.intro⟩, step89887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89888 : Forces 14 118 13 [1,3,10,0,5,0,9,0,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step89889 : Forces 14 118 13 [1,3,10,12,5,0,9,0,11,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step174055 : Forces 14 118 16 [1,3,10,0,5,12,9,0,11,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174056 : Forces 14 118 16 [1,3,10,15,5,12,9,0,11,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step174057 : Forces 14 118 16 [1,3,10,0,5,12,9,15,11,7,0,6,2] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step174058 : Forces 14 118 16 [1,3,10,0,5,12,9,0,11,7,15,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step161378 : Forces 14 118 15 [1,3,10,0,5,12,9,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step174055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174057⟩, True.intro⟩, True.intro⟩, step174058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134399 : Forces 14 118 14 [1,3,10,0,5,12,9,0,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161378
  decide +kernel

theorem step89890 : Forces 14 118 13 [1,3,10,0,5,12,9,0,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134399
  decide +kernel

theorem step89891 : Forces 14 118 13 [1,3,10,0,5,0,9,12,11,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step89892 : Forces 14 118 13 [1,3,10,0,5,0,9,0,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step51146 : Forces 14 118 12 [1,3,10,0,5,0,9,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step89888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89889⟩, True.intro⟩, step89890⟩, True.intro⟩, step89891⟩, True.intro⟩, True.intro⟩, step89892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51147 : Forces 14 118 12 [1,3,10,0,5,0,9,0,0,7,11,6,2] [] Required := by
  refine priced 9999 [(312,p 0xcaa4a0e44831468a41852082902),(1,p 0xcaa4a0e44731458a41852082902),(312,p 0xbaa4a0e44731458a41852082902),(1562,p 0x2a990838f1cc5162106),(1250,p 0x264210)] ?_
  decide +kernel

theorem step27634 : Forces 14 118 11 [1,3,10,0,5,0,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step51142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step51143⟩, True.intro⟩, step51144⟩, True.intro⟩, step51145⟩, step51146⟩, True.intro⟩, step51147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27635 : Forces 14 118 11 [1,3,0,10,5,0,9,0,0,7,0,6,2] [] Required := by
  refine priced 28 [(1,p 0x6cd5a8dae520e4c8314418834518828c2),(1,p 0x6cd5a8dae520e4c831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step51148 : Forces 14 118 12 [1,3,0,0,5,10,9,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step51149 : Forces 14 118 12 [1,3,11,0,5,10,9,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step51150 : Forces 14 118 12 [1,3,0,11,5,10,9,0,0,7,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0x366ad46d72907128308414420834518828c2),(271,p 0x366ad46d5290712830841442082c518828c2),(270,p 0x1b356a36a948389418420a2c518828c2),(270,p 0x1b356a2ea928388418420a2c518828c2)] ?_
  decide +kernel

theorem step89893 : Forces 14 118 13 [1,3,0,0,5,10,9,11,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step89894 : Forces 14 118 13 [1,3,12,0,5,10,9,11,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step134400 : Forces 14 118 14 [1,3,0,12,5,10,9,11,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step134401 : Forces 14 118 14 [1,3,13,12,5,10,9,11,0,7,0,6,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step134402 : Forces 14 118 14 [1,3,0,12,5,10,9,11,13,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step134403 : Forces 14 118 14 [1,3,0,12,5,10,9,11,0,7,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step89895 : Forces 14 118 13 [1,3,0,12,5,10,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step134400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134402⟩, True.intro⟩, step134403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89896 : Forces 14 118 13 [1,3,0,0,5,10,9,11,12,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step89897 : Forces 14 118 13 [1,3,0,0,5,10,9,11,0,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step51151 : Forces 14 118 12 [1,3,0,0,5,10,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step89893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89894⟩, step89895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89896⟩, True.intro⟩, step89897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89898 : Forces 14 118 13 [1,3,0,0,5,10,9,0,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step89899 : Forces 14 118 13 [1,3,12,0,5,10,9,0,11,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step89900 : Forces 14 118 13 [1,3,0,12,5,10,9,0,11,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step134404 : Forces 14 118 14 [1,3,0,0,5,10,9,12,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step161379 : Forces 14 118 15 [1,3,13,0,5,10,9,12,11,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step161380 : Forces 14 118 15 [1,3,13,14,5,10,9,12,11,7,0,6,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step161381 : Forces 14 118 15 [1,3,13,0,5,10,9,12,11,7,14,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step134405 : Forces 14 118 14 [1,3,13,0,5,10,9,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step161379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134406 : Forces 14 118 14 [1,3,0,13,5,10,9,12,11,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step134407 : Forces 14 118 14 [1,3,0,0,5,10,9,12,11,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step89901 : Forces 14 118 13 [1,3,0,0,5,10,9,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step134404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134405⟩, step134406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89902 : Forces 14 118 13 [1,3,0,0,5,10,9,0,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step51152 : Forces 14 118 12 [1,3,0,0,5,10,9,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step89898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89899⟩, step89900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89901⟩, True.intro⟩, True.intro⟩, step89902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51153 : Forces 14 118 12 [1,3,0,0,5,10,9,0,0,7,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step27636 : Forces 14 118 11 [1,3,0,0,5,10,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step51148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51149⟩, step51150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51151⟩, step51152⟩, True.intro⟩, step51153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51154 : Forces 14 118 12 [1,3,0,0,5,0,9,10,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step89903 : Forces 14 118 13 [1,3,11,0,5,0,9,10,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step89904 : Forces 14 118 13 [1,3,11,12,5,0,9,10,0,7,0,6,2] [] Required := by
  refine priced 10000 [(377,p 0x366ad46cc4a0524e4c83144188),(755,p 0x366ad454a4a0524e4483143188),(189,p 0x1b356a2a5250252722398a)] ?_
  decide +kernel

theorem step134408 : Forces 14 118 14 [1,3,11,0,5,12,9,10,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step134409 : Forces 14 118 14 [1,3,11,13,5,12,9,10,0,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step180977 : Forces 14 118 17 [1,3,11,0,5,12,9,10,13,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180978 : Forces 14 118 17 [1,3,11,16,5,12,9,10,13,7,0,6,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step180979 : Forces 14 118 17 [1,3,11,0,5,12,9,10,13,7,16,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step174059 : Forces 14 118 16 [1,3,11,0,5,12,9,10,13,7,0,6,2] [] Required := by
  refine splitGap ?_ step180977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161382 : Forces 14 118 15 [1,3,11,0,5,12,9,10,13,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step174059
  decide +kernel

theorem step134410 : Forces 14 118 14 [1,3,11,0,5,12,9,10,13,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step161382
  decide +kernel

theorem step134411 : Forces 14 118 14 [1,3,11,0,5,12,9,10,0,7,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step89905 : Forces 14 118 13 [1,3,11,0,5,12,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step134408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134410⟩, True.intro⟩, step134411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89906 : Forces 14 118 13 [1,3,11,0,5,0,9,10,12,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step89907 : Forces 14 118 13 [1,3,11,0,5,0,9,10,0,7,12,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step51155 : Forces 14 118 12 [1,3,11,0,5,0,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step89903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89904⟩, True.intro⟩, step89905⟩, True.intro⟩, True.intro⟩, step89906⟩, True.intro⟩, step89907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51156 : Forces 14 118 12 [1,3,0,11,5,0,9,10,0,7,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step89908 : Forces 14 118 13 [1,3,0,0,5,11,9,10,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step89909 : Forces 14 118 13 [1,3,12,0,5,11,9,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step134412 : Forces 14 118 14 [1,3,0,12,5,11,9,10,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step134413 : Forces 14 118 14 [1,3,13,12,5,11,9,10,0,7,0,6,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step134414 : Forces 14 118 14 [1,3,0,12,5,11,9,10,13,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step134415 : Forces 14 118 14 [1,3,0,12,5,11,9,10,0,7,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step89910 : Forces 14 118 13 [1,3,0,12,5,11,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step134412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134414⟩, True.intro⟩, step134415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89911 : Forces 14 118 13 [1,3,0,0,5,11,9,10,12,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step89912 : Forces 14 118 13 [1,3,0,0,5,11,9,10,0,7,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step51157 : Forces 14 118 12 [1,3,0,0,5,11,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step89908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89909⟩, step89910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89911⟩, True.intro⟩, step89912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89913 : Forces 14 118 13 [1,3,0,0,5,0,9,10,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step134416 : Forces 14 118 14 [1,3,12,0,5,0,9,10,11,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134417 : Forces 14 118 14 [1,3,12,13,5,0,9,10,11,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step134418 : Forces 14 118 14 [1,3,12,0,5,13,9,10,11,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step134419 : Forces 14 118 14 [1,3,12,0,5,0,9,10,11,7,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step89914 : Forces 14 118 13 [1,3,12,0,5,0,9,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step134416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134417⟩, True.intro⟩, step134418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89915 : Forces 14 118 13 [1,3,0,12,5,0,9,10,11,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step89916 : Forces 14 118 13 [1,3,0,0,5,12,9,10,11,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step89917 : Forces 14 118 13 [1,3,0,0,5,0,9,10,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step51158 : Forces 14 118 12 [1,3,0,0,5,0,9,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step89913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89914⟩, step89915⟩, True.intro⟩, step89916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51159 : Forces 14 118 12 [1,3,0,0,5,0,9,10,0,7,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step27637 : Forces 14 118 11 [1,3,0,0,5,0,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step51154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51155⟩, step51156⟩, True.intro⟩, step51157⟩, True.intro⟩, True.intro⟩, step51158⟩, True.intro⟩, step51159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51160 : Forces 14 118 12 [1,3,0,0,5,0,9,0,10,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step89918 : Forces 14 118 13 [1,3,11,0,5,0,9,0,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step89919 : Forces 14 118 13 [1,3,11,12,5,0,9,0,10,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step89920 : Forces 14 118 13 [1,3,11,0,5,12,9,0,10,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step134420 : Forces 14 118 14 [1,3,11,0,5,0,9,12,10,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134421 : Forces 14 118 14 [1,3,11,13,5,0,9,12,10,7,0,6,2] [] Required := by
  refine collision 2 5 7 10 29 ?_
  decide +kernel

theorem step134422 : Forces 14 118 14 [1,3,11,0,5,13,9,12,10,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step134423 : Forces 14 118 14 [1,3,11,0,5,0,9,12,10,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step89921 : Forces 14 118 13 [1,3,11,0,5,0,9,12,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step134420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134421⟩, True.intro⟩, step134422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89922 : Forces 14 118 13 [1,3,11,0,5,0,9,0,10,7,12,6,2] [] Required := by
  refine priced 10 [(1,p 0x2a520e44831468a41852082902),(1,p 0x4a103c63142108)] ?_
  decide +kernel

theorem step51161 : Forces 14 118 12 [1,3,11,0,5,0,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step89918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89919⟩, True.intro⟩, step89920⟩, True.intro⟩, step89921⟩, True.intro⟩, True.intro⟩, step89922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51162 : Forces 14 118 12 [1,3,0,11,5,0,9,0,10,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step89923 : Forces 14 118 13 [1,3,0,0,5,11,9,0,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step89924 : Forces 14 118 13 [1,3,12,0,5,11,9,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step89925 : Forces 14 118 13 [1,3,0,12,5,11,9,0,10,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step134424 : Forces 14 118 14 [1,3,0,0,5,11,9,12,10,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step134425 : Forces 14 118 14 [1,3,13,0,5,11,9,12,10,7,0,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step134426 : Forces 14 118 14 [1,3,0,13,5,11,9,12,10,7,0,6,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step134427 : Forces 14 118 14 [1,3,0,0,5,11,9,12,10,7,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step89926 : Forces 14 118 13 [1,3,0,0,5,11,9,12,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step134424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134425⟩, step134426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89927 : Forces 14 118 13 [1,3,0,0,5,11,9,0,10,7,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step51163 : Forces 14 118 12 [1,3,0,0,5,11,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step89923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89924⟩, step89925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89926⟩, True.intro⟩, True.intro⟩, step89927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89928 : Forces 14 118 13 [1,3,0,0,5,0,9,11,10,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step134428 : Forces 14 118 14 [1,3,12,0,5,0,9,11,10,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134429 : Forces 14 118 14 [1,3,12,13,5,0,9,11,10,7,0,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step161383 : Forces 14 118 15 [1,3,12,0,5,13,9,11,10,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step161384 : Forces 14 118 15 [1,3,12,14,5,13,9,11,10,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step161385 : Forces 14 118 15 [1,3,12,0,5,13,9,11,10,7,14,6,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step134430 : Forces 14 118 14 [1,3,12,0,5,13,9,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step161383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134431 : Forces 14 118 14 [1,3,12,0,5,0,9,11,10,7,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step89929 : Forces 14 118 13 [1,3,12,0,5,0,9,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step134428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134429⟩, True.intro⟩, step134430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89930 : Forces 14 118 13 [1,3,0,12,5,0,9,11,10,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step89931 : Forces 14 118 13 [1,3,0,0,5,12,9,11,10,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step89932 : Forces 14 118 13 [1,3,0,0,5,0,9,11,10,7,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step51164 : Forces 14 118 12 [1,3,0,0,5,0,9,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step89928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89929⟩, step89930⟩, True.intro⟩, step89931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51165 : Forces 14 118 12 [1,3,0,0,5,0,9,0,10,7,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step27638 : Forces 14 118 11 [1,3,0,0,5,0,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step51160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51161⟩, step51162⟩, True.intro⟩, step51163⟩, True.intro⟩, step51164⟩, True.intro⟩, True.intro⟩, step51165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27639 : Forces 14 118 11 [1,3,0,0,5,0,9,0,0,7,10,6,2] [] Required := by
  refine priced 10000 [(833,p 0x1b54a41c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step14459 : Forces 14 118 10 [1,3,0,0,5,0,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step27633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27634⟩, step27635⟩, True.intro⟩, step27636⟩, True.intro⟩, step27637⟩, step27638⟩, True.intro⟩, step27639⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
