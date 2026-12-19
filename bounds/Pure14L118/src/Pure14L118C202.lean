import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27514 : Forces 14 118 11 [1,3,0,0,5,0,7,0,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step50812 : Forces 14 118 12 [1,3,10,0,5,0,7,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step50813 : Forces 14 118 12 [1,3,10,11,5,0,7,0,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step89412 : Forces 14 118 13 [1,3,10,0,5,11,7,0,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step89413 : Forces 14 118 13 [1,3,10,12,5,11,7,0,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step89414 : Forces 14 118 13 [1,3,10,0,5,11,7,12,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step173905 : Forces 14 118 16 [1,3,10,0,5,11,7,0,12,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step173906 : Forces 14 118 16 [1,3,10,15,5,11,7,0,12,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step184966 : Forces 14 118 18 [1,3,10,0,5,11,7,15,12,9,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184967 : Forces 14 118 18 [1,3,10,17,5,11,7,15,12,9,0,6,2] [] Required := by
  refine collision 0 5 7 10 36 ?_
  decide +kernel

theorem step184968 : Forces 14 118 18 [1,3,10,0,5,11,7,15,12,9,17,6,2] [] Required := by
  refine collision 4 7 10 12 23 ?_
  decide +kernel

theorem step180917 : Forces 14 118 17 [1,3,10,0,5,11,7,15,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step184966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173907 : Forces 14 118 16 [1,3,10,0,5,11,7,15,12,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step180917
  decide +kernel

theorem step173908 : Forces 14 118 16 [1,3,10,0,5,11,7,0,12,9,15,6,2] [] Required := by
  refine collision 4 7 10 13 23 ?_
  decide +kernel

theorem step161315 : Forces 14 118 15 [1,3,10,0,5,11,7,0,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step173905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173907⟩, True.intro⟩, True.intro⟩, step173908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134178 : Forces 14 118 14 [1,3,10,0,5,11,7,0,12,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161315
  decide +kernel

theorem step89415 : Forces 14 118 13 [1,3,10,0,5,11,7,0,12,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134178
  decide +kernel

theorem step89416 : Forces 14 118 13 [1,3,10,0,5,11,7,0,0,9,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step50814 : Forces 14 118 12 [1,3,10,0,5,11,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step89412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89414⟩, step89415⟩, True.intro⟩, step89416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89417 : Forces 14 118 13 [1,3,10,0,5,0,7,11,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step89418 : Forces 14 118 13 [1,3,10,12,5,0,7,11,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step173909 : Forces 14 118 16 [1,3,10,0,5,12,7,11,0,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173910 : Forces 14 118 16 [1,3,10,15,5,12,7,11,0,9,0,6,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step173911 : Forces 14 118 16 [1,3,10,0,5,12,7,11,15,9,0,6,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step173912 : Forces 14 118 16 [1,3,10,0,5,12,7,11,0,9,15,6,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step161316 : Forces 14 118 15 [1,3,10,0,5,12,7,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step173909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173911⟩, True.intro⟩, step173912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134179 : Forces 14 118 14 [1,3,10,0,5,12,7,11,0,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161316
  decide +kernel

theorem step89419 : Forces 14 118 13 [1,3,10,0,5,12,7,11,0,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134179
  decide +kernel

theorem step173913 : Forces 14 118 16 [1,3,10,0,5,0,7,11,12,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173914 : Forces 14 118 16 [1,3,10,15,5,0,7,11,12,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step180918 : Forces 14 118 17 [1,3,10,0,5,15,7,11,12,9,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180919 : Forces 14 118 17 [1,3,10,16,5,15,7,11,12,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step180920 : Forces 14 118 17 [1,3,10,0,5,15,7,11,12,9,16,6,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step173915 : Forces 14 118 16 [1,3,10,0,5,15,7,11,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step180918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173916 : Forces 14 118 16 [1,3,10,0,5,0,7,11,12,9,15,6,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step161317 : Forces 14 118 15 [1,3,10,0,5,0,7,11,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step173913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173914⟩, True.intro⟩, step173915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134180 : Forces 14 118 14 [1,3,10,0,5,0,7,11,12,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161317
  decide +kernel

theorem step89420 : Forces 14 118 13 [1,3,10,0,5,0,7,11,12,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134180
  decide +kernel

theorem step89421 : Forces 14 118 13 [1,3,10,0,5,0,7,11,0,9,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step50815 : Forces 14 118 12 [1,3,10,0,5,0,7,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step89417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89418⟩, True.intro⟩, step89419⟩, True.intro⟩, True.intro⟩, step89420⟩, True.intro⟩, step89421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89422 : Forces 14 118 13 [1,3,10,0,5,0,7,0,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step89423 : Forces 14 118 13 [1,3,10,12,5,0,7,0,11,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step173917 : Forces 14 118 16 [1,3,10,0,5,12,7,0,11,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step173918 : Forces 14 118 16 [1,3,10,15,5,12,7,0,11,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step180921 : Forces 14 118 17 [1,3,10,0,5,12,7,15,11,9,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180922 : Forces 14 118 17 [1,3,10,16,5,12,7,15,11,9,0,6,2] [] Required := by
  refine collision 0 5 7 10 35 ?_
  decide +kernel

theorem step180923 : Forces 14 118 17 [1,3,10,0,5,12,7,15,11,9,16,6,2] [] Required := by
  refine collision 4 7 10 13 24 ?_
  decide +kernel

theorem step173919 : Forces 14 118 16 [1,3,10,0,5,12,7,15,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step180921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173920 : Forces 14 118 16 [1,3,10,0,5,12,7,0,11,9,15,6,2] [] Required := by
  refine collision 4 7 9 11 24 ?_
  decide +kernel

theorem step161318 : Forces 14 118 15 [1,3,10,0,5,12,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step173917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173919⟩, True.intro⟩, True.intro⟩, step173920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134181 : Forces 14 118 14 [1,3,10,0,5,12,7,0,11,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161318
  decide +kernel

theorem step89424 : Forces 14 118 13 [1,3,10,0,5,12,7,0,11,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134181
  decide +kernel

theorem step173921 : Forces 14 118 16 [1,3,10,0,5,0,7,12,11,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173922 : Forces 14 118 16 [1,3,10,15,5,0,7,12,11,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step173923 : Forces 14 118 16 [1,3,10,0,5,15,7,12,11,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step173924 : Forces 14 118 16 [1,3,10,0,5,0,7,12,11,9,15,6,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step161319 : Forces 14 118 15 [1,3,10,0,5,0,7,12,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step173921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173922⟩, True.intro⟩, step173923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134182 : Forces 14 118 14 [1,3,10,0,5,0,7,12,11,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161319
  decide +kernel

theorem step89425 : Forces 14 118 13 [1,3,10,0,5,0,7,12,11,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134182
  decide +kernel

theorem step89426 : Forces 14 118 13 [1,3,10,0,5,0,7,0,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step50816 : Forces 14 118 12 [1,3,10,0,5,0,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step89422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89423⟩, True.intro⟩, step89424⟩, True.intro⟩, step89425⟩, True.intro⟩, True.intro⟩, step89426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50817 : Forces 14 118 12 [1,3,10,0,5,0,7,0,0,9,11,6,2] [] Required := by
  refine priced 9999 [(312,p 0xcaa4a0e44831468a41852082902),(1,p 0xcaa4a0e44731458a41852082902),(312,p 0xbaa4a0e44731458a41852082902),(1562,p 0x2a990838f1cc5162106),(1250,p 0x264210)] ?_
  decide +kernel

theorem step27515 : Forces 14 118 11 [1,3,10,0,5,0,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step50812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50813⟩, True.intro⟩, step50814⟩, True.intro⟩, step50815⟩, step50816⟩, True.intro⟩, step50817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27516 : Forces 14 118 11 [1,3,0,10,5,0,7,0,0,9,0,6,2] [] Required := by
  refine priced 28 [(1,p 0x6cd5a8dae520e4c8314418834518828c2),(1,p 0x6cd5a8dae520e4c831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step50818 : Forces 14 118 12 [1,3,0,0,5,10,7,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step50819 : Forces 14 118 12 [1,3,11,0,5,10,7,0,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step50820 : Forces 14 118 12 [1,3,0,11,5,10,7,0,0,9,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0x366ad46d72907128308414420834518828c2),(271,p 0x366ad46d5290712830841442082c518828c2),(270,p 0x1b356a36a948389418420a2c518828c2),(270,p 0x1b356a2ea928388418420a2c518828c2)] ?_
  decide +kernel

theorem step89427 : Forces 14 118 13 [1,3,0,0,5,10,7,11,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step89428 : Forces 14 118 13 [1,3,12,0,5,10,7,11,0,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step89429 : Forces 14 118 13 [1,3,0,12,5,10,7,11,0,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step134183 : Forces 14 118 14 [1,3,0,0,5,10,7,11,12,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step134184 : Forces 14 118 14 [1,3,13,0,5,10,7,11,12,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step134185 : Forces 14 118 14 [1,3,0,13,5,10,7,11,12,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step134186 : Forces 14 118 14 [1,3,0,0,5,10,7,11,12,9,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step89430 : Forces 14 118 13 [1,3,0,0,5,10,7,11,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step134183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134184⟩, step134185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89431 : Forces 14 118 13 [1,3,0,0,5,10,7,11,0,9,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step50821 : Forces 14 118 12 [1,3,0,0,5,10,7,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step89427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89428⟩, step89429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89430⟩, True.intro⟩, step89431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89432 : Forces 14 118 13 [1,3,0,0,5,10,7,0,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step89433 : Forces 14 118 13 [1,3,12,0,5,10,7,0,11,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step89434 : Forces 14 118 13 [1,3,0,12,5,10,7,0,11,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step134187 : Forces 14 118 14 [1,3,0,0,5,10,7,12,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step134188 : Forces 14 118 14 [1,3,13,0,5,10,7,12,11,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step134189 : Forces 14 118 14 [1,3,0,13,5,10,7,12,11,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step134190 : Forces 14 118 14 [1,3,0,0,5,10,7,12,11,9,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step89435 : Forces 14 118 13 [1,3,0,0,5,10,7,12,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step134187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134188⟩, step134189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89436 : Forces 14 118 13 [1,3,0,0,5,10,7,0,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step50822 : Forces 14 118 12 [1,3,0,0,5,10,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step89432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89433⟩, step89434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89435⟩, True.intro⟩, True.intro⟩, step89436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50823 : Forces 14 118 12 [1,3,0,0,5,10,7,0,0,9,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step27517 : Forces 14 118 11 [1,3,0,0,5,10,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step50818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50819⟩, step50820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50821⟩, step50822⟩, True.intro⟩, step50823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50824 : Forces 14 118 12 [1,3,0,0,5,0,7,10,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step89437 : Forces 14 118 13 [1,3,11,0,5,0,7,10,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step89438 : Forces 14 118 13 [1,3,11,12,5,0,7,10,0,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step89439 : Forces 14 118 13 [1,3,11,0,5,12,7,10,0,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step134191 : Forces 14 118 14 [1,3,11,0,5,0,7,10,12,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134192 : Forces 14 118 14 [1,3,11,13,5,0,7,10,12,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step180924 : Forces 14 118 17 [1,3,11,0,5,13,7,10,12,9,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180925 : Forces 14 118 17 [1,3,11,16,5,13,7,10,12,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step180926 : Forces 14 118 17 [1,3,11,0,5,13,7,10,12,9,16,6,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step173925 : Forces 14 118 16 [1,3,11,0,5,13,7,10,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step180924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161320 : Forces 14 118 15 [1,3,11,0,5,13,7,10,12,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step173925
  decide +kernel

theorem step134193 : Forces 14 118 14 [1,3,11,0,5,13,7,10,12,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step161320
  decide +kernel

theorem step134194 : Forces 14 118 14 [1,3,11,0,5,0,7,10,12,9,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step89440 : Forces 14 118 13 [1,3,11,0,5,0,7,10,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step134191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134192⟩, True.intro⟩, step134193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134195 : Forces 14 118 14 [1,3,11,0,5,0,7,10,0,9,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step134196 : Forces 14 118 14 [1,3,11,13,5,0,7,10,0,9,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step134197 : Forces 14 118 14 [1,3,11,0,5,13,7,10,0,9,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step134198 : Forces 14 118 14 [1,3,11,0,5,0,7,10,13,9,12,6,2] [] Required := by
  refine priced 10 [(1,p 0x44831468a41852082902),(1,p 0x3c63142108)] ?_
  decide +kernel

theorem step89441 : Forces 14 118 13 [1,3,11,0,5,0,7,10,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step134195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134196⟩, True.intro⟩, step134197⟩, True.intro⟩, True.intro⟩, step134198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50825 : Forces 14 118 12 [1,3,11,0,5,0,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step89437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89438⟩, True.intro⟩, step89439⟩, True.intro⟩, True.intro⟩, step89440⟩, True.intro⟩, step89441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50826 : Forces 14 118 12 [1,3,0,11,5,0,7,10,0,9,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step89442 : Forces 14 118 13 [1,3,0,0,5,11,7,10,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step89443 : Forces 14 118 13 [1,3,12,0,5,11,7,10,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step89444 : Forces 14 118 13 [1,3,0,12,5,11,7,10,0,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step134199 : Forces 14 118 14 [1,3,0,0,5,11,7,10,12,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step134200 : Forces 14 118 14 [1,3,13,0,5,11,7,10,12,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step134201 : Forces 14 118 14 [1,3,0,13,5,11,7,10,12,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step134202 : Forces 14 118 14 [1,3,0,0,5,11,7,10,12,9,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step89445 : Forces 14 118 13 [1,3,0,0,5,11,7,10,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step134199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134200⟩, step134201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89446 : Forces 14 118 13 [1,3,0,0,5,11,7,10,0,9,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step50827 : Forces 14 118 12 [1,3,0,0,5,11,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step89442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89443⟩, step89444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89445⟩, True.intro⟩, step89446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89447 : Forces 14 118 13 [1,3,0,0,5,0,7,10,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step134203 : Forces 14 118 14 [1,3,12,0,5,0,7,10,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134204 : Forces 14 118 14 [1,3,12,13,5,0,7,10,11,9,0,6,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step134205 : Forces 14 118 14 [1,3,12,0,5,13,7,10,11,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step134206 : Forces 14 118 14 [1,3,12,0,5,0,7,10,11,9,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step89448 : Forces 14 118 13 [1,3,12,0,5,0,7,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step134203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134204⟩, True.intro⟩, step134205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89449 : Forces 14 118 13 [1,3,0,12,5,0,7,10,11,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step89450 : Forces 14 118 13 [1,3,0,0,5,12,7,10,11,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step89451 : Forces 14 118 13 [1,3,0,0,5,0,7,10,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step50828 : Forces 14 118 12 [1,3,0,0,5,0,7,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step89447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89448⟩, step89449⟩, True.intro⟩, step89450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50829 : Forces 14 118 12 [1,3,0,0,5,0,7,10,0,9,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step27518 : Forces 14 118 11 [1,3,0,0,5,0,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step50824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50825⟩, step50826⟩, True.intro⟩, step50827⟩, True.intro⟩, True.intro⟩, step50828⟩, True.intro⟩, step50829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50830 : Forces 14 118 12 [1,3,0,0,5,0,7,0,10,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step89452 : Forces 14 118 13 [1,3,11,0,5,0,7,0,10,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step89453 : Forces 14 118 13 [1,3,11,12,5,0,7,0,10,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step89454 : Forces 14 118 13 [1,3,11,0,5,12,7,0,10,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step89455 : Forces 14 118 13 [1,3,11,0,5,0,7,12,10,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step89456 : Forces 14 118 13 [1,3,11,0,5,0,7,0,10,9,12,6,2] [] Required := by
  refine priced 11 [(1,p 0x2a520e44831468a41852082902),(1,p 0x26420e3c73142908)] ?_
  decide +kernel

theorem step50831 : Forces 14 118 12 [1,3,11,0,5,0,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step89452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89453⟩, True.intro⟩, step89454⟩, True.intro⟩, step89455⟩, True.intro⟩, True.intro⟩, step89456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50832 : Forces 14 118 12 [1,3,0,11,5,0,7,0,10,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step89457 : Forces 14 118 13 [1,3,0,0,5,11,7,0,10,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step89458 : Forces 14 118 13 [1,3,12,0,5,11,7,0,10,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step89459 : Forces 14 118 13 [1,3,0,12,5,11,7,0,10,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step89460 : Forces 14 118 13 [1,3,0,0,5,11,7,12,10,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step89461 : Forces 14 118 13 [1,3,0,0,5,11,7,0,10,9,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step50833 : Forces 14 118 12 [1,3,0,0,5,11,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step89457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89458⟩, step89459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89460⟩, True.intro⟩, True.intro⟩, step89461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89462 : Forces 14 118 13 [1,3,0,0,5,0,7,11,10,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step134207 : Forces 14 118 14 [1,3,12,0,5,0,7,11,10,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134208 : Forces 14 118 14 [1,3,12,13,5,0,7,11,10,9,0,6,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step134209 : Forces 14 118 14 [1,3,12,0,5,13,7,11,10,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step134210 : Forces 14 118 14 [1,3,12,0,5,0,7,11,10,9,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step89463 : Forces 14 118 13 [1,3,12,0,5,0,7,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step134207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134208⟩, True.intro⟩, step134209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89464 : Forces 14 118 13 [1,3,0,12,5,0,7,11,10,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step89465 : Forces 14 118 13 [1,3,0,0,5,12,7,11,10,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step89466 : Forces 14 118 13 [1,3,0,0,5,0,7,11,10,9,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step50834 : Forces 14 118 12 [1,3,0,0,5,0,7,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step89462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89463⟩, step89464⟩, True.intro⟩, step89465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50835 : Forces 14 118 12 [1,3,0,0,5,0,7,0,10,9,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step27519 : Forces 14 118 11 [1,3,0,0,5,0,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step50830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50831⟩, step50832⟩, True.intro⟩, step50833⟩, True.intro⟩, step50834⟩, True.intro⟩, True.intro⟩, step50835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27520 : Forces 14 118 11 [1,3,0,0,5,0,7,0,0,9,10,6,2] [] Required := by
  refine priced 10000 [(833,p 0x1b54a41c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step14437 : Forces 14 118 10 [1,3,0,0,5,0,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step27514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27515⟩, step27516⟩, True.intro⟩, step27517⟩, True.intro⟩, step27518⟩, step27519⟩, True.intro⟩, step27520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27521 : Forces 14 118 11 [1,3,0,0,5,0,7,0,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step27522 : Forces 14 118 11 [1,3,10,0,5,0,7,0,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x2a99084063182108)] ?_
  decide +kernel

theorem step27523 : Forces 14 118 11 [1,3,0,10,5,0,7,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step27524 : Forces 14 118 11 [1,3,0,0,5,10,7,0,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step27525 : Forces 14 118 11 [1,3,0,0,5,0,7,10,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step50836 : Forces 14 118 12 [1,3,0,0,5,0,7,0,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step50837 : Forces 14 118 12 [1,3,11,0,5,0,7,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step89467 : Forces 14 118 13 [1,3,0,11,5,0,7,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step89468 : Forces 14 118 13 [1,3,12,11,5,0,7,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step89469 : Forces 14 118 13 [1,3,0,11,5,12,7,0,10,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step134211 : Forces 14 118 14 [1,3,0,11,5,0,7,12,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step134212 : Forces 14 118 14 [1,3,13,11,5,0,7,12,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step134213 : Forces 14 118 14 [1,3,0,11,5,13,7,12,10,0,9,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step134214 : Forces 14 118 14 [1,3,0,11,5,0,7,12,10,13,9,6,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step89470 : Forces 14 118 13 [1,3,0,11,5,0,7,12,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step134211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134212⟩, True.intro⟩, True.intro⟩, step134213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89471 : Forces 14 118 13 [1,3,0,11,5,0,7,0,10,12,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step50838 : Forces 14 118 12 [1,3,0,11,5,0,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step89467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89468⟩, True.intro⟩, True.intro⟩, step89469⟩, True.intro⟩, step89470⟩, True.intro⟩, step89471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89472 : Forces 14 118 13 [1,3,0,0,5,11,7,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step89473 : Forces 14 118 13 [1,3,12,0,5,11,7,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step89474 : Forces 14 118 13 [1,3,0,12,5,11,7,0,10,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step134215 : Forces 14 118 14 [1,3,0,0,5,11,7,12,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step134216 : Forces 14 118 14 [1,3,13,0,5,11,7,12,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step134217 : Forces 14 118 14 [1,3,0,13,5,11,7,12,10,0,9,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step134218 : Forces 14 118 14 [1,3,0,0,5,11,7,12,10,13,9,6,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step89475 : Forces 14 118 13 [1,3,0,0,5,11,7,12,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step134215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134216⟩, step134217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89476 : Forces 14 118 13 [1,3,0,0,5,11,7,0,10,12,9,6,2] [] Required := by
  refine priced 10001 [(556,p 0x2e520e250610828f2c518828c2),(277,p 0x2a4a0e210610828f2c518828c2),(834,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step50839 : Forces 14 118 12 [1,3,0,0,5,11,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step89472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89473⟩, step89474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89475⟩, True.intro⟩, step89476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89477 : Forces 14 118 13 [1,3,0,0,5,0,7,11,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step89478 : Forces 14 118 13 [1,3,12,0,5,0,7,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step89479 : Forces 14 118 13 [1,3,0,12,5,0,7,11,10,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step89480 : Forces 14 118 13 [1,3,0,0,5,12,7,11,10,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step89481 : Forces 14 118 13 [1,3,0,0,5,0,7,11,10,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step50840 : Forces 14 118 12 [1,3,0,0,5,0,7,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step89477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89478⟩, step89479⟩, True.intro⟩, step89480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50841 : Forces 14 118 12 [1,3,0,0,5,0,7,0,10,11,9,6,2] [] Required := by
  refine priced 10000 [(351,p 0x5ca41c990628f2c518828c2),(175,p 0x5ca41c890628f2c518828c2),(176,p 0x54a41c890628f2c518828c2),(175,p 0x54a41c890628d2c518828c2),(702,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step27526 : Forces 14 118 11 [1,3,0,0,5,0,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step50836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50837⟩, step50838⟩, True.intro⟩, step50839⟩, True.intro⟩, step50840⟩, True.intro⟩, step50841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27527 : Forces 14 118 11 [1,3,0,0,5,0,7,0,0,10,9,6,2] [] Required := by
  refine priced 10000 [(833,p 0x1b54a41c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step14438 : Forces 14 118 10 [1,3,0,0,5,0,7,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step27521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27522⟩, step27523⟩, True.intro⟩, step27524⟩, True.intro⟩, step27525⟩, step27526⟩, step27527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14439 : Forces 14 118 10 [1,3,0,0,5,0,0,7,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step27528 : Forces 14 118 11 [1,3,9,0,5,0,0,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step27529 : Forces 14 118 11 [1,3,9,10,5,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step27530 : Forces 14 118 11 [1,3,9,0,5,10,0,7,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6db54a4a0990730839468a41852082902),(1,p 0xbaa992940739c2108),(2,p 0x175494a439ce),(1,p 0xbaa4a52)] ?_
  decide +kernel

theorem step27531 : Forces 14 118 11 [1,3,9,0,5,0,10,7,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6db5ca4a04a4e44831468a41852082902),(1,p 0xbaa99294063182108),(2,p 0x175494a4318c)] ?_
  decide +kernel

theorem step50842 : Forces 14 118 12 [1,3,9,0,5,0,0,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step50843 : Forces 14 118 12 [1,3,9,11,5,0,0,7,10,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step50844 : Forces 14 118 12 [1,3,9,0,5,11,0,7,10,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x36d9aa48b520992730939478c41862083102),(2308,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step50845 : Forces 14 118 12 [1,3,9,0,5,0,11,7,10,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5063182108)] ?_
  decide +kernel

theorem step161321 : Forces 14 118 15 [1,3,9,0,5,0,0,7,10,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step161322 : Forces 14 118 15 [1,3,9,14,5,0,0,7,10,11,0,6,2] [] Required := by
  refine collision 2 5 7 10 28 ?_
  decide +kernel

theorem step173926 : Forces 14 118 16 [1,3,9,0,5,14,0,7,10,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step173927 : Forces 14 118 16 [1,3,9,15,5,14,0,7,10,11,0,6,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step180927 : Forces 14 118 17 [1,3,9,0,5,14,15,7,10,11,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180928 : Forces 14 118 17 [1,3,9,16,5,14,15,7,10,11,0,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step180929 : Forces 14 118 17 [1,3,9,0,5,14,15,7,10,11,16,6,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step173928 : Forces 14 118 16 [1,3,9,0,5,14,15,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step180927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173929 : Forces 14 118 16 [1,3,9,0,5,14,0,7,10,11,15,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step161323 : Forces 14 118 15 [1,3,9,0,5,14,0,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step173926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173927⟩, True.intro⟩, True.intro⟩, step173928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161324 : Forces 14 118 15 [1,3,9,0,5,0,14,7,10,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step161325 : Forces 14 118 15 [1,3,9,0,5,0,0,7,10,11,14,6,2] [] Required := by
  refine priced 9 [(1,p 0x1544831468a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step134219 : Forces 14 118 14 [1,3,9,0,5,0,0,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step161321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161322⟩, True.intro⟩, step161323⟩, step161324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89482 : Forces 14 118 13 [1,3,9,0,5,0,0,7,10,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step134219
  decide +kernel

theorem step50846 : Forces 14 118 12 [1,3,9,0,5,0,0,7,10,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step89482
  decide +kernel

theorem step50847 : Forces 14 118 12 [1,3,9,0,5,0,0,7,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step27532 : Forces 14 118 11 [1,3,9,0,5,0,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step50842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50843⟩, True.intro⟩, step50844⟩, step50845⟩, True.intro⟩, True.intro⟩, step50846⟩, step50847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50848 : Forces 14 118 12 [1,3,9,0,5,0,0,7,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step50849 : Forces 14 118 12 [1,3,9,11,5,0,0,7,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step50850 : Forces 14 118 12 [1,3,9,0,5,11,0,7,0,10,0,6,2] [] Required := by
  refine priced 10002 [(455,p 0x366ad46cb4a0a92730839478c41862083102),(454,p 0x366ad45ca4a0990730839468a41852082902),(2273,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step50851 : Forces 14 118 12 [1,3,9,0,5,0,11,7,0,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45ca4a0524e44831468a41852082902),(2,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step161326 : Forces 14 118 15 [1,3,9,0,5,0,0,7,11,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step161327 : Forces 14 118 15 [1,3,9,14,5,0,0,7,11,10,0,6,2] [] Required := by
  refine collision 2 5 7 10 28 ?_
  decide +kernel

theorem step173930 : Forces 14 118 16 [1,3,9,0,5,14,0,7,11,10,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step173931 : Forces 14 118 16 [1,3,9,15,5,14,0,7,11,10,0,6,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step180930 : Forces 14 118 17 [1,3,9,0,5,14,15,7,11,10,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180931 : Forces 14 118 17 [1,3,9,16,5,14,15,7,11,10,0,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step180932 : Forces 14 118 17 [1,3,9,0,5,14,15,7,11,10,16,6,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step173932 : Forces 14 118 16 [1,3,9,0,5,14,15,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step180930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173933 : Forces 14 118 16 [1,3,9,0,5,14,0,7,11,10,15,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step161328 : Forces 14 118 15 [1,3,9,0,5,14,0,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step173930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173931⟩, True.intro⟩, True.intro⟩, step173932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161329 : Forces 14 118 15 [1,3,9,0,5,0,14,7,11,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step161330 : Forces 14 118 15 [1,3,9,0,5,0,0,7,11,10,14,6,2] [] Required := by
  refine priced 9 [(1,p 0x1544831468a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step134220 : Forces 14 118 14 [1,3,9,0,5,0,0,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step161326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161327⟩, True.intro⟩, step161328⟩, step161329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89483 : Forces 14 118 13 [1,3,9,0,5,0,0,7,11,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step134220
  decide +kernel

theorem step50852 : Forces 14 118 12 [1,3,9,0,5,0,0,7,11,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step89483
  decide +kernel

theorem step50853 : Forces 14 118 12 [1,3,9,0,5,0,0,7,0,10,11,6,2] [] Required := by
  refine priced 10000 [(909,p 0xb94941344831468a41852082902),(1364,p 0xa9294113463142108),(454,p 0x1294913463142108)] ?_
  decide +kernel

theorem step27533 : Forces 14 118 11 [1,3,9,0,5,0,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step50848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50849⟩, True.intro⟩, step50850⟩, step50851⟩, True.intro⟩, step50852⟩, True.intro⟩, step50853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27534 : Forces 14 118 11 [1,3,9,0,5,0,0,7,0,0,10,6,2] [] Required := by
  refine priced 11 [(1,p 0x36b94941344831468a41852082902),(1,p 0x2e99294113463142908),(1,p 0x55325281e318c),(1,p 0x1525291e318c)] ?_
  decide +kernel

theorem step14440 : Forces 14 118 10 [1,3,9,0,5,0,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step27528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27529⟩, True.intro⟩, step27530⟩, step27531⟩, True.intro⟩, step27532⟩, step27533⟩, step27534⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
