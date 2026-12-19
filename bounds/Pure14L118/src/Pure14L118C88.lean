import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24698 : Forces 14 118 11 [1,6,0,0,4,0,8,0,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step45776 : Forces 14 118 12 [1,6,10,0,4,0,8,0,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step45777 : Forces 14 118 12 [1,6,10,11,4,0,8,0,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step84317 : Forces 14 118 13 [1,6,10,0,4,11,8,0,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step84318 : Forces 14 118 13 [1,6,10,12,4,11,8,0,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step131703 : Forces 14 118 14 [1,6,10,0,4,11,8,12,0,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131704 : Forces 14 118 14 [1,6,10,13,4,11,8,12,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step160114 : Forces 14 118 15 [1,6,10,0,4,11,8,12,13,9,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step160115 : Forces 14 118 15 [1,6,10,14,4,11,8,12,13,9,0,2,3] [] Required := by
  refine collision 1 5 7 10 34 ?_
  decide +kernel

theorem step160116 : Forces 14 118 15 [1,6,10,0,4,11,8,12,13,9,14,2,3] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step131705 : Forces 14 118 14 [1,6,10,0,4,11,8,12,13,9,0,2,3] [] Required := by
  refine splitGap ?_ step160114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131706 : Forces 14 118 14 [1,6,10,0,4,11,8,12,0,9,13,2,3] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step84319 : Forces 14 118 13 [1,6,10,0,4,11,8,12,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step131703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131705⟩, True.intro⟩, step131706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131707 : Forces 14 118 14 [1,6,10,0,4,11,8,0,12,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step131708 : Forces 14 118 14 [1,6,10,13,4,11,8,0,12,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step131709 : Forces 14 118 14 [1,6,10,0,4,11,8,13,12,9,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step131710 : Forces 14 118 14 [1,6,10,0,4,11,8,0,12,9,13,2,3] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step84320 : Forces 14 118 13 [1,6,10,0,4,11,8,0,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step131707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131709⟩, True.intro⟩, True.intro⟩, step131710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84321 : Forces 14 118 13 [1,6,10,0,4,11,8,0,0,9,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step45778 : Forces 14 118 12 [1,6,10,0,4,11,8,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step84317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84319⟩, step84320⟩, True.intro⟩, step84321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84322 : Forces 14 118 13 [1,6,10,0,4,0,8,11,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84323 : Forces 14 118 13 [1,6,10,12,4,0,8,11,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step84324 : Forces 14 118 13 [1,6,10,0,4,12,8,11,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step131711 : Forces 14 118 14 [1,6,10,0,4,0,8,11,12,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131712 : Forces 14 118 14 [1,6,10,13,4,0,8,11,12,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step131713 : Forces 14 118 14 [1,6,10,0,4,13,8,11,12,9,0,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step131714 : Forces 14 118 14 [1,6,10,0,4,0,8,11,12,9,13,2,3] [] Required := by
  refine priced 11 [(1,p 0x44831468a41852082902),(1,p 0x3c73142908)] ?_
  decide +kernel

theorem step84325 : Forces 14 118 13 [1,6,10,0,4,0,8,11,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step131711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131712⟩, True.intro⟩, step131713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84326 : Forces 14 118 13 [1,6,10,0,4,0,8,11,0,9,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step45779 : Forces 14 118 12 [1,6,10,0,4,0,8,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step84322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84323⟩, True.intro⟩, step84324⟩, True.intro⟩, True.intro⟩, step84325⟩, True.intro⟩, step84326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84327 : Forces 14 118 13 [1,6,10,0,4,0,8,0,11,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step84328 : Forces 14 118 13 [1,6,10,12,4,0,8,0,11,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step84329 : Forces 14 118 13 [1,6,10,0,4,12,8,0,11,9,0,2,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step84330 : Forces 14 118 13 [1,6,10,0,4,0,8,12,11,9,0,2,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step84331 : Forces 14 118 13 [1,6,10,0,4,0,8,0,11,9,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step45780 : Forces 14 118 12 [1,6,10,0,4,0,8,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step84327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84328⟩, True.intro⟩, step84329⟩, True.intro⟩, step84330⟩, True.intro⟩, True.intro⟩, step84331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45781 : Forces 14 118 12 [1,6,10,0,4,0,8,0,0,9,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step24699 : Forces 14 118 11 [1,6,10,0,4,0,8,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step45776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45777⟩, True.intro⟩, step45778⟩, True.intro⟩, step45779⟩, step45780⟩, True.intro⟩, step45781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24700 : Forces 14 118 11 [1,6,0,10,4,0,8,0,0,9,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a8dae520e4c8314398834518828c2),(257,p 0x6cd5a8baa4a0e44831439882c518828c2),(128,p 0x6ad621081a318a)] ?_
  decide +kernel

theorem step45782 : Forces 14 118 12 [1,6,0,0,4,10,8,0,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step45783 : Forces 14 118 12 [1,6,11,0,4,10,8,0,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step45784 : Forces 14 118 12 [1,6,0,11,4,10,8,0,0,9,0,2,3] [] Required := by
  refine priced 10001 [(333,p 0x366ad46d72907128308414420834518828c2),(334,p 0x1b356a36b948389418420a34518828c2),(333,p 0x1b356a36a928388418420a34518828c2),(167,p 0xc5ac4210)] ?_
  decide +kernel

theorem step84332 : Forces 14 118 13 [1,6,0,0,4,10,8,11,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step84333 : Forces 14 118 13 [1,6,12,0,4,10,8,11,0,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step84334 : Forces 14 118 13 [1,6,0,12,4,10,8,11,0,9,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(417,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step84335 : Forces 14 118 13 [1,6,0,0,4,10,8,11,12,9,0,2,3] [] Required := by
  refine priced 9997 [(645,p 0x6cd5a86ad2356818b3913c618830c2),(161,p 0xd9ab50b1c318818c2)] ?_
  decide +kernel

theorem step84336 : Forces 14 118 13 [1,6,0,0,4,10,8,11,0,9,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step45785 : Forces 14 118 12 [1,6,0,0,4,10,8,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step84332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84333⟩, step84334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84335⟩, True.intro⟩, step84336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45786 : Forces 14 118 12 [1,6,0,0,4,10,8,0,11,9,0,2,3] [] Required := by
  refine priced 10001 [(811,p 0x366ad435692a520e250612828f34518828c2),(540,p 0x6cc5a8990838b1c318818c2),(271,p 0x842018c6)] ?_
  decide +kernel

theorem step45787 : Forces 14 118 12 [1,6,0,0,4,10,8,0,0,9,11,2,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step24701 : Forces 14 118 11 [1,6,0,0,4,10,8,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step45782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45783⟩, step45784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45785⟩, step45786⟩, True.intro⟩, step45787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45788 : Forces 14 118 12 [1,6,0,0,4,0,8,10,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step45789 : Forces 14 118 12 [1,6,11,0,4,0,8,10,0,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step45790 : Forces 14 118 12 [1,6,0,11,4,0,8,10,0,9,0,2,3] [] Required := by
  refine priced 10003 [(256,p 0x366ad46cb4a0524e4c8314418834518828c2),(257,p 0x366ad46cb4a0524e4c8314398834518828c2),(256,p 0x366ad46ca4a0524e4c8314398834518828c2),(257,p 0x366ad464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step84337 : Forces 14 118 13 [1,6,0,0,4,11,8,10,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step84338 : Forces 14 118 13 [1,6,12,0,4,11,8,10,0,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step84339 : Forces 14 118 13 [1,6,0,12,4,11,8,10,0,9,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(417,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step84340 : Forces 14 118 13 [1,6,0,0,4,11,8,10,12,9,0,2,3] [] Required := by
  refine priced 9997 [(645,p 0x6cd5a86ad2356818b3913c618830c2),(161,p 0xd9ab50b1c318818c2)] ?_
  decide +kernel

theorem step84341 : Forces 14 118 13 [1,6,0,0,4,11,8,10,0,9,12,2,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step45791 : Forces 14 118 12 [1,6,0,0,4,11,8,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step84337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84338⟩, step84339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84340⟩, True.intro⟩, step84341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45792 : Forces 14 118 12 [1,6,0,0,4,0,8,10,11,9,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step45793 : Forces 14 118 12 [1,6,0,0,4,0,8,10,0,9,11,2,3] [] Required := by
  refine priced 10001 [(556,p 0xd96940a49c890628f2c518828c2),(277,p 0xc94940949c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step24702 : Forces 14 118 11 [1,6,0,0,4,0,8,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step45788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45789⟩, step45790⟩, True.intro⟩, step45791⟩, True.intro⟩, True.intro⟩, step45792⟩, True.intro⟩, step45793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45794 : Forces 14 118 12 [1,6,0,0,4,0,8,0,10,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step84342 : Forces 14 118 13 [1,6,11,0,4,0,8,0,10,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step84343 : Forces 14 118 13 [1,6,11,12,4,0,8,0,10,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step131715 : Forces 14 118 14 [1,6,11,0,4,12,8,0,10,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step131716 : Forces 14 118 14 [1,6,11,13,4,12,8,0,10,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step160117 : Forces 14 118 15 [1,6,11,0,4,12,8,13,10,9,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step160118 : Forces 14 118 15 [1,6,11,14,4,12,8,13,10,9,0,2,3] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step160119 : Forces 14 118 15 [1,6,11,0,4,12,8,13,10,9,14,2,3] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step131717 : Forces 14 118 14 [1,6,11,0,4,12,8,13,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step160117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131718 : Forces 14 118 14 [1,6,11,0,4,12,8,0,10,9,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step84344 : Forces 14 118 13 [1,6,11,0,4,12,8,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step131715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131717⟩, True.intro⟩, True.intro⟩, step131718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131719 : Forces 14 118 14 [1,6,11,0,4,0,8,12,10,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131720 : Forces 14 118 14 [1,6,11,13,4,0,8,12,10,9,0,2,3] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step131721 : Forces 14 118 14 [1,6,11,0,4,13,8,12,10,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step131722 : Forces 14 118 14 [1,6,11,0,4,0,8,12,10,9,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step84345 : Forces 14 118 13 [1,6,11,0,4,0,8,12,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step131719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131720⟩, True.intro⟩, step131721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84346 : Forces 14 118 13 [1,6,11,0,4,0,8,0,10,9,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step45795 : Forces 14 118 12 [1,6,11,0,4,0,8,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step84342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84343⟩, True.intro⟩, step84344⟩, True.intro⟩, step84345⟩, True.intro⟩, True.intro⟩, step84346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45796 : Forces 14 118 12 [1,6,0,11,4,0,8,0,10,9,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step45797 : Forces 14 118 12 [1,6,0,0,4,11,8,0,10,9,0,2,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step45798 : Forces 14 118 12 [1,6,0,0,4,0,8,11,10,9,0,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step45799 : Forces 14 118 12 [1,6,0,0,4,0,8,0,10,9,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24703 : Forces 14 118 11 [1,6,0,0,4,0,8,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step45794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45795⟩, step45796⟩, True.intro⟩, step45797⟩, True.intro⟩, step45798⟩, True.intro⟩, True.intro⟩, step45799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24704 : Forces 14 118 11 [1,6,0,0,4,0,8,0,0,9,10,2,3] [] Required := by
  refine priced 9999 [(526,p 0x1b5ca41c990628f2c518828c2),(263,p 0x1954941c890628f2c518828c2),(132,p 0x154c841c78e628b2c418820c2),(658,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step13149 : Forces 14 118 10 [1,6,0,0,4,0,8,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step24698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24699⟩, step24700⟩, True.intro⟩, step24701⟩, True.intro⟩, step24702⟩, step24703⟩, True.intro⟩, step24704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24705 : Forces 14 118 11 [1,6,0,0,4,0,8,0,0,0,9,2,3] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24706 : Forces 14 118 11 [1,6,10,0,4,0,8,0,0,0,9,2,3] [] Required := by
  refine priced 10002 [(690,p 0x36caa4a0e44831468a41852082902),(689,p 0xdaa990838f1cc5162106),(345,p 0x2a9a6420e3c63142908),(345,p 0x2a9a6420e3463142908),(345,p 0x2a9a6420e3463142108)] ?_
  decide +kernel

theorem step24707 : Forces 14 118 11 [1,6,0,10,4,0,8,0,0,0,9,2,3] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step24708 : Forces 14 118 11 [1,6,0,0,4,10,8,0,0,0,9,2,3] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step84347 : Forces 14 118 13 [1,6,0,0,4,0,8,10,0,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step84348 : Forces 14 118 13 [1,6,12,0,4,0,8,10,0,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step84349 : Forces 14 118 13 [1,6,0,12,4,0,8,10,0,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step84350 : Forces 14 118 13 [1,6,0,0,4,12,8,10,0,0,9,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x36992940b1c318818c2),(833,p 0x2a992940b1c318818c2),(2500,p 0x1525291618c6)] ?_
  decide +kernel

theorem step131723 : Forces 14 118 14 [1,6,0,0,4,0,8,10,12,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step131724 : Forces 14 118 14 [1,6,13,0,4,0,8,10,12,0,9,2,3] [] Required := by
  refine priced 10000 [(435,p 0x6cd524529044831468a41852082902),(869,p 0xd94a48f1cc5162106),(1739,p 0x52943463142908)] ?_
  decide +kernel

theorem step131725 : Forces 14 118 14 [1,6,0,13,4,0,8,10,12,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step131726 : Forces 14 118 14 [1,6,0,0,4,13,8,10,12,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step131727 : Forces 14 118 14 [1,6,0,0,4,0,8,10,12,13,9,2,3] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step84351 : Forces 14 118 13 [1,6,0,0,4,0,8,10,12,0,9,2,3] [] Required := by
  refine splitGap ?_ step131723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131724⟩, step131725⟩, True.intro⟩, step131726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84352 : Forces 14 118 13 [1,6,0,0,4,0,8,10,0,12,9,2,3] [] Required := by
  refine priced 10002 [(370,p 0xd96940a49c890628f2c518828c2),(371,p 0xd94940949c890628d2c518828c2),(1111,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step45800 : Forces 14 118 12 [1,6,0,0,4,0,8,10,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step84347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84348⟩, step84349⟩, True.intro⟩, step84350⟩, True.intro⟩, True.intro⟩, step84351⟩, step84352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24709 : Forces 14 118 11 [1,6,0,0,4,0,8,10,0,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step45800
  decide +kernel

theorem step84353 : Forces 14 118 13 [1,6,0,0,4,0,8,0,10,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step84354 : Forces 14 118 13 [1,6,12,0,4,0,8,0,10,0,9,2,3] [] Required := by
  refine priced 10000 [(714,p 0x1b35492a4a0e44831468a41852082902),(715,p 0x64a524990838f1cc5162106),(714,p 0x294a26420e3c63142908)] ?_
  decide +kernel

theorem step84355 : Forces 14 118 13 [1,6,0,12,4,0,8,0,10,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step84356 : Forces 14 118 13 [1,6,0,0,4,12,8,0,10,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step131728 : Forces 14 118 14 [1,6,0,0,4,0,8,12,10,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step131729 : Forces 14 118 14 [1,6,13,0,4,0,8,12,10,0,9,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step131730 : Forces 14 118 14 [1,6,0,13,4,0,8,12,10,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step173423 : Forces 14 118 16 [1,6,0,0,4,13,8,12,10,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step173424 : Forces 14 118 16 [1,6,15,0,4,13,8,12,10,0,9,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step180544 : Forces 14 118 17 [1,6,0,15,4,13,8,12,10,0,9,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180545 : Forces 14 118 17 [1,6,16,15,4,13,8,12,10,0,9,2,3] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step180546 : Forces 14 118 17 [1,6,0,15,4,13,8,12,10,16,9,2,3] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step173425 : Forces 14 118 16 [1,6,0,15,4,13,8,12,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step180544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173426 : Forces 14 118 16 [1,6,0,0,4,13,8,12,10,15,9,2,3] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step160120 : Forces 14 118 15 [1,6,0,0,4,13,8,12,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step173423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173424⟩, step173425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131731 : Forces 14 118 14 [1,6,0,0,4,13,8,12,10,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160120
  decide +kernel

theorem step131732 : Forces 14 118 14 [1,6,0,0,4,0,8,12,10,13,9,2,3] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step84357 : Forces 14 118 13 [1,6,0,0,4,0,8,12,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step131728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131729⟩, step131730⟩, True.intro⟩, step131731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84358 : Forces 14 118 13 [1,6,0,0,4,0,8,0,10,12,9,2,3] [] Required := by
  refine priced 10001 [(248,p 0x64a41c992628f34618828c2),(249,p 0x5ca41c992628f2c518828c2),(404,p 0x54941c890628d2c518828c2),(31,p 0x54841c78e628b1c318818c2),(310,p 0x4c841c78e628b1c318818c2),(93,p 0x4c841c78c628b1c318818c2),(31,p 0x4c841c68c62891c318818c2),(32,p 0x4210)] ?_
  decide +kernel

theorem step45801 : Forces 14 118 12 [1,6,0,0,4,0,8,0,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step84353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84354⟩, step84355⟩, True.intro⟩, step84356⟩, True.intro⟩, step84357⟩, True.intro⟩, step84358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24710 : Forces 14 118 11 [1,6,0,0,4,0,8,0,10,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step45801
  decide +kernel

theorem step24711 : Forces 14 118 11 [1,6,0,0,4,0,8,0,0,10,9,2,3] [] Required := by
  refine priced 9999 [(526,p 0x1b5ca41c990628f2c518828c2),(263,p 0x1954941c890628f2c518828c2),(132,p 0x154c841c78e628b2c418820c2),(658,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step13150 : Forces 14 118 10 [1,6,0,0,4,0,8,0,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step24705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24706⟩, step24707⟩, True.intro⟩, step24708⟩, True.intro⟩, step24709⟩, step24710⟩, step24711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13151 : Forces 14 118 10 [1,6,0,0,4,0,0,8,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step24712 : Forces 14 118 11 [1,6,9,0,4,0,0,8,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step24713 : Forces 14 118 11 [1,6,9,10,4,0,0,8,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step45802 : Forces 14 118 12 [1,6,9,0,4,10,0,8,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step45803 : Forces 14 118 12 [1,6,9,11,4,10,0,8,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step84359 : Forces 14 118 13 [1,6,9,0,4,10,11,8,0,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814938949878c41852082902),(2,p 0xdb6a94940949c68841842082102),(2,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step84360 : Forces 14 118 13 [1,6,9,12,4,10,11,8,0,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step131733 : Forces 14 118 14 [1,6,9,0,4,10,11,8,12,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step131734 : Forces 14 118 14 [1,6,9,13,4,10,11,8,12,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step131735 : Forces 14 118 14 [1,6,9,0,4,10,11,8,12,13,0,2,3] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step131736 : Forces 14 118 14 [1,6,9,0,4,10,11,8,12,0,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84361 : Forces 14 118 13 [1,6,9,0,4,10,11,8,12,0,0,2,3] [] Required := by
  refine splitGap ?_ step131733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131735⟩, step131736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131737 : Forces 14 118 14 [1,6,9,0,4,10,11,8,0,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131738 : Forces 14 118 14 [1,6,9,13,4,10,11,8,0,12,0,2,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step131739 : Forces 14 118 14 [1,6,9,0,4,10,11,8,13,12,0,2,3] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step131740 : Forces 14 118 14 [1,6,9,0,4,10,11,8,0,12,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84362 : Forces 14 118 13 [1,6,9,0,4,10,11,8,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step131737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131739⟩, True.intro⟩, step131740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84363 : Forces 14 118 13 [1,6,9,0,4,10,11,8,0,0,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step45804 : Forces 14 118 12 [1,6,9,0,4,10,11,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step84359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84361⟩, step84362⟩, step84363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84364 : Forces 14 118 13 [1,6,9,0,4,10,0,8,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step84365 : Forces 14 118 13 [1,6,9,12,4,10,0,8,11,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step131741 : Forces 14 118 14 [1,6,9,0,4,10,12,8,11,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step131742 : Forces 14 118 14 [1,6,9,13,4,10,12,8,11,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step184832 : Forces 14 118 18 [1,6,9,0,4,10,12,8,11,13,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184833 : Forces 14 118 18 [1,6,9,17,4,10,12,8,11,13,0,2,3] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step184834 : Forces 14 118 18 [1,6,9,0,4,10,12,8,11,13,17,2,3] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step180547 : Forces 14 118 17 [1,6,9,0,4,10,12,8,11,13,0,2,3] [] Required := by
  refine splitGap ?_ step184832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173427 : Forces 14 118 16 [1,6,9,0,4,10,12,8,11,13,0,2,3] [] Required := by
  refine advance 0 3 ?_ step180547
  decide +kernel

theorem step160121 : Forces 14 118 15 [1,6,9,0,4,10,12,8,11,13,0,2,3] [] Required := by
  refine advance 1 3 ?_ step173427
  decide +kernel

theorem step131743 : Forces 14 118 14 [1,6,9,0,4,10,12,8,11,13,0,2,3] [] Required := by
  refine advance 4 6 ?_ step160121
  decide +kernel

theorem step131744 : Forces 14 118 14 [1,6,9,0,4,10,12,8,11,0,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84366 : Forces 14 118 13 [1,6,9,0,4,10,12,8,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step131741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131743⟩, step131744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131745 : Forces 14 118 14 [1,6,9,0,4,10,0,8,11,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step131746 : Forces 14 118 14 [1,6,9,13,4,10,0,8,11,12,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step131747 : Forces 14 118 14 [1,6,9,0,4,10,13,8,11,12,0,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step131748 : Forces 14 118 14 [1,6,9,0,4,10,0,8,11,12,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84367 : Forces 14 118 13 [1,6,9,0,4,10,0,8,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step131745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131746⟩, True.intro⟩, True.intro⟩, step131747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84368 : Forces 14 118 13 [1,6,9,0,4,10,0,8,11,0,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step45805 : Forces 14 118 12 [1,6,9,0,4,10,0,8,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step84364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84365⟩, True.intro⟩, True.intro⟩, step84366⟩, True.intro⟩, True.intro⟩, step84367⟩, step84368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84369 : Forces 14 118 13 [1,6,9,0,4,10,0,8,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step84370 : Forces 14 118 13 [1,6,9,12,4,10,0,8,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step131749 : Forces 14 118 14 [1,6,9,0,4,10,12,8,0,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131750 : Forces 14 118 14 [1,6,9,13,4,10,12,8,0,11,0,2,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step184835 : Forces 14 118 18 [1,6,9,0,4,10,12,8,13,11,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184836 : Forces 14 118 18 [1,6,9,17,4,10,12,8,13,11,0,2,3] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step184837 : Forces 14 118 18 [1,6,9,0,4,10,12,8,13,11,17,2,3] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step180548 : Forces 14 118 17 [1,6,9,0,4,10,12,8,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step184835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173428 : Forces 14 118 16 [1,6,9,0,4,10,12,8,13,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step180548
  decide +kernel

theorem step160122 : Forces 14 118 15 [1,6,9,0,4,10,12,8,13,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step173428
  decide +kernel

theorem step131751 : Forces 14 118 14 [1,6,9,0,4,10,12,8,13,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step160122
  decide +kernel

theorem step131752 : Forces 14 118 14 [1,6,9,0,4,10,12,8,0,11,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84371 : Forces 14 118 13 [1,6,9,0,4,10,12,8,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step131749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131751⟩, True.intro⟩, step131752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131753 : Forces 14 118 14 [1,6,9,0,4,10,0,8,12,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step131754 : Forces 14 118 14 [1,6,9,13,4,10,0,8,12,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step131755 : Forces 14 118 14 [1,6,9,0,4,10,13,8,12,11,0,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step131756 : Forces 14 118 14 [1,6,9,0,4,10,0,8,12,11,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84372 : Forces 14 118 13 [1,6,9,0,4,10,0,8,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step131753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131754⟩, True.intro⟩, True.intro⟩, step131755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84373 : Forces 14 118 13 [1,6,9,0,4,10,0,8,0,11,12,2,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step45806 : Forces 14 118 12 [1,6,9,0,4,10,0,8,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step84369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84370⟩, True.intro⟩, True.intro⟩, step84371⟩, True.intro⟩, step84372⟩, True.intro⟩, step84373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45807 : Forces 14 118 12 [1,6,9,0,4,10,0,8,0,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step24714 : Forces 14 118 11 [1,6,9,0,4,10,0,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45803⟩, True.intro⟩, True.intro⟩, step45804⟩, True.intro⟩, step45805⟩, step45806⟩, step45807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45808 : Forces 14 118 12 [1,6,9,0,4,0,10,8,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step45809 : Forces 14 118 12 [1,6,9,11,4,0,10,8,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step45810 : Forces 14 118 12 [1,6,9,0,4,11,10,8,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step84374 : Forces 14 118 13 [1,6,9,0,4,0,10,8,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84375 : Forces 14 118 13 [1,6,9,12,4,0,10,8,11,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step84376 : Forces 14 118 13 [1,6,9,0,4,12,10,8,11,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step131757 : Forces 14 118 14 [1,6,9,0,4,0,10,8,11,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131758 : Forces 14 118 14 [1,6,9,13,4,0,10,8,11,12,0,2,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step131759 : Forces 14 118 14 [1,6,9,0,4,13,10,8,11,12,0,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step131760 : Forces 14 118 14 [1,6,9,0,4,0,10,8,11,12,13,2,3] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step84377 : Forces 14 118 13 [1,6,9,0,4,0,10,8,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step131757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131758⟩, True.intro⟩, step131759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84378 : Forces 14 118 13 [1,6,9,0,4,0,10,8,11,0,12,2,3] [] Required := by
  refine priced 9999 [(769,p 0xd9aa48a520528e44831468a41852082902),(769,p 0x52943463142908),(1539,p 0x52943463142108)] ?_
  decide +kernel

theorem step45811 : Forces 14 118 12 [1,6,9,0,4,0,10,8,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step84374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84375⟩, True.intro⟩, step84376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84377⟩, step84378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84379 : Forces 14 118 13 [1,6,9,0,4,0,10,8,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84380 : Forces 14 118 13 [1,6,9,12,4,0,10,8,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step84381 : Forces 14 118 13 [1,6,9,0,4,12,10,8,0,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step131761 : Forces 14 118 14 [1,6,9,0,4,0,10,8,12,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131762 : Forces 14 118 14 [1,6,9,13,4,0,10,8,12,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a099062873103186),(2,p 0x366ad44473143188),(2,p 0x356b1e318a)] ?_
  decide +kernel

theorem step131763 : Forces 14 118 14 [1,6,9,0,4,13,10,8,12,11,0,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step131764 : Forces 14 118 14 [1,6,9,0,4,0,10,8,12,11,13,2,3] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step84382 : Forces 14 118 13 [1,6,9,0,4,0,10,8,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step131761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131762⟩, True.intro⟩, step131763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84383 : Forces 14 118 13 [1,6,9,0,4,0,10,8,0,11,12,2,3] [] Required := by
  refine priced 9999 [(526,p 0x6cb4a0524e44831468a41852082902),(1053,p 0x2a4a503c63142908),(1579,p 0x4a523463142908)] ?_
  decide +kernel

theorem step45812 : Forces 14 118 12 [1,6,9,0,4,0,10,8,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step84379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84380⟩, True.intro⟩, step84381⟩, True.intro⟩, True.intro⟩, step84382⟩, True.intro⟩, step84383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45813 : Forces 14 118 12 [1,6,9,0,4,0,10,8,0,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step24715 : Forces 14 118 11 [1,6,9,0,4,0,10,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45809⟩, True.intro⟩, step45810⟩, True.intro⟩, True.intro⟩, step45811⟩, step45812⟩, step45813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45814 : Forces 14 118 12 [1,6,9,0,4,0,0,8,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step45815 : Forces 14 118 12 [1,6,9,11,4,0,0,8,10,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step45816 : Forces 14 118 12 [1,6,9,0,4,11,0,8,10,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step84384 : Forces 14 118 13 [1,6,9,0,4,0,11,8,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step84385 : Forces 14 118 13 [1,6,9,12,4,0,11,8,10,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step84386 : Forces 14 118 13 [1,6,9,0,4,12,11,8,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step131765 : Forces 14 118 14 [1,6,9,0,4,0,11,8,10,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131766 : Forces 14 118 14 [1,6,9,13,4,0,11,8,10,12,0,2,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step160123 : Forces 14 118 15 [1,6,9,0,4,13,11,8,10,12,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step160124 : Forces 14 118 15 [1,6,9,14,4,13,11,8,10,12,0,2,3] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step160125 : Forces 14 118 15 [1,6,9,0,4,13,11,8,10,12,14,2,3] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step131767 : Forces 14 118 14 [1,6,9,0,4,13,11,8,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step160123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131768 : Forces 14 118 14 [1,6,9,0,4,0,11,8,10,12,13,2,3] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step84387 : Forces 14 118 13 [1,6,9,0,4,0,11,8,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step131765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131766⟩, True.intro⟩, step131767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84388 : Forces 14 118 13 [1,6,9,0,4,0,11,8,10,0,12,2,3] [] Required := by
  refine priced 9999 [(769,p 0xd9aa48a520528e44831468a41852082902),(769,p 0x52943463142908),(1539,p 0x52943463142108)] ?_
  decide +kernel

theorem step45817 : Forces 14 118 12 [1,6,9,0,4,0,11,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step84384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84385⟩, True.intro⟩, step84386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84387⟩, step84388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84389 : Forces 14 118 13 [1,6,9,0,4,0,0,8,10,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step84390 : Forces 14 118 13 [1,6,9,12,4,0,0,8,10,11,0,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step84391 : Forces 14 118 13 [1,6,9,0,4,12,0,8,10,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step131769 : Forces 14 118 14 [1,6,9,0,4,0,12,8,10,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131770 : Forces 14 118 14 [1,6,9,13,4,0,12,8,10,11,0,2,3] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step131771 : Forces 14 118 14 [1,6,9,0,4,13,12,8,10,11,0,2,3] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step131772 : Forces 14 118 14 [1,6,9,0,4,0,12,8,10,11,13,2,3] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step84392 : Forces 14 118 13 [1,6,9,0,4,0,12,8,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step131769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131770⟩, True.intro⟩, step131771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84393 : Forces 14 118 13 [1,6,9,0,4,0,0,8,10,11,12,2,3] [] Required := by
  refine priced 58 [(4,p 0x154c831478c41852082902),(2,p 0x1344731468841842082102),(2,p 0x113c63142108)] ?_
  decide +kernel

theorem step45818 : Forces 14 118 12 [1,6,9,0,4,0,0,8,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step84389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84390⟩, True.intro⟩, step84391⟩, step84392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45819 : Forces 14 118 12 [1,6,9,0,4,0,0,8,10,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step24716 : Forces 14 118 11 [1,6,9,0,4,0,0,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step45814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45815⟩, True.intro⟩, step45816⟩, step45817⟩, True.intro⟩, True.intro⟩, step45818⟩, step45819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45820 : Forces 14 118 12 [1,6,9,0,4,0,0,8,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step45821 : Forces 14 118 12 [1,6,9,11,4,0,0,8,0,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step45822 : Forces 14 118 12 [1,6,9,0,4,11,0,8,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step84394 : Forces 14 118 13 [1,6,9,0,4,0,11,8,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step84395 : Forces 14 118 13 [1,6,9,12,4,0,11,8,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step84396 : Forces 14 118 13 [1,6,9,0,4,12,11,8,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step131773 : Forces 14 118 14 [1,6,9,0,4,0,11,8,12,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131774 : Forces 14 118 14 [1,6,9,13,4,0,11,8,12,10,0,2,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step160126 : Forces 14 118 15 [1,6,9,0,4,13,11,8,12,10,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step160127 : Forces 14 118 15 [1,6,9,14,4,13,11,8,12,10,0,2,3] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step160128 : Forces 14 118 15 [1,6,9,0,4,13,11,8,12,10,14,2,3] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step131775 : Forces 14 118 14 [1,6,9,0,4,13,11,8,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step160126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131776 : Forces 14 118 14 [1,6,9,0,4,0,11,8,12,10,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84397 : Forces 14 118 13 [1,6,9,0,4,0,11,8,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step131773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131774⟩, True.intro⟩, step131775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84398 : Forces 14 118 13 [1,6,9,0,4,0,11,8,0,10,12,2,3] [] Required := by
  refine priced 9999 [(526,p 0x6cb4a0524e44831468a41852082902),(1053,p 0x2a4a503c63142908),(1579,p 0x4a523463142908)] ?_
  decide +kernel

theorem step45823 : Forces 14 118 12 [1,6,9,0,4,0,11,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step84394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84395⟩, True.intro⟩, step84396⟩, True.intro⟩, True.intro⟩, step84397⟩, True.intro⟩, step84398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84399 : Forces 14 118 13 [1,6,9,0,4,0,0,8,11,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step84400 : Forces 14 118 13 [1,6,9,12,4,0,0,8,11,10,0,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step84401 : Forces 14 118 13 [1,6,9,0,4,12,0,8,11,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step131777 : Forces 14 118 14 [1,6,9,0,4,0,12,8,11,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131778 : Forces 14 118 14 [1,6,9,13,4,0,12,8,11,10,0,2,3] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step131779 : Forces 14 118 14 [1,6,9,0,4,13,12,8,11,10,0,2,3] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step131780 : Forces 14 118 14 [1,6,9,0,4,0,12,8,11,10,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step84402 : Forces 14 118 13 [1,6,9,0,4,0,12,8,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step131777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131778⟩, True.intro⟩, step131779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84403 : Forces 14 118 13 [1,6,9,0,4,0,0,8,11,10,12,2,3] [] Required := by
  refine priced 58 [(4,p 0x154c831478c41852082902),(2,p 0x1344731468841842082102),(2,p 0x113c63142108)] ?_
  decide +kernel

theorem step45824 : Forces 14 118 12 [1,6,9,0,4,0,0,8,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step84399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84400⟩, True.intro⟩, step84401⟩, step84402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45825 : Forces 14 118 12 [1,6,9,0,4,0,0,8,0,10,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step24717 : Forces 14 118 11 [1,6,9,0,4,0,0,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step45820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45821⟩, True.intro⟩, step45822⟩, step45823⟩, True.intro⟩, step45824⟩, True.intro⟩, step45825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24718 : Forces 14 118 11 [1,6,9,0,4,0,0,8,0,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13152 : Forces 14 118 10 [1,6,9,0,4,0,0,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24713⟩, True.intro⟩, step24714⟩, step24715⟩, True.intro⟩, step24716⟩, step24717⟩, step24718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13153 : Forces 14 118 10 [1,6,0,9,4,0,0,8,0,0,0,2,3] [] Required := by
  refine priced 9997 [(381,p 0xdb6d9894154c8314418834518828c2),(85,p 0xdb6c9494134c8314418834518828c2),(593,p 0xdb6c94941344831439882c518828c2),(127,p 0x6ad625291e318c)] ?_
  decide +kernel

end Pure14L118
