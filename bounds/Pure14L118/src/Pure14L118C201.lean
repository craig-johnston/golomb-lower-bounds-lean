import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27507 : Forces 14 118 11 [1,3,0,0,5,0,7,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step50782 : Forces 14 118 12 [1,3,10,0,5,0,7,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step50783 : Forces 14 118 12 [1,3,10,11,5,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step89347 : Forces 14 118 13 [1,3,10,0,5,11,7,0,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step89348 : Forces 14 118 13 [1,3,10,12,5,11,7,0,9,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step89349 : Forces 14 118 13 [1,3,10,0,5,11,7,12,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step173884 : Forces 14 118 16 [1,3,10,0,5,11,7,0,9,12,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step173885 : Forces 14 118 16 [1,3,10,15,5,11,7,0,9,12,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step173886 : Forces 14 118 16 [1,3,10,0,5,11,7,15,9,12,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0xd9ab50d5a478c41862083102),(3077,p 0x5ad6)] ?_
  decide +kernel

theorem step173887 : Forces 14 118 16 [1,3,10,0,5,11,7,0,9,12,15,6,2] [] Required := by
  refine collision 4 7 10 13 23 ?_
  decide +kernel

theorem step161309 : Forces 14 118 15 [1,3,10,0,5,11,7,0,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step173884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173886⟩, True.intro⟩, True.intro⟩, step173887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134145 : Forces 14 118 14 [1,3,10,0,5,11,7,0,9,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161309
  decide +kernel

theorem step89350 : Forces 14 118 13 [1,3,10,0,5,11,7,0,9,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134145
  decide +kernel

theorem step89351 : Forces 14 118 13 [1,3,10,0,5,11,7,0,9,0,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step50784 : Forces 14 118 12 [1,3,10,0,5,11,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step89347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89349⟩, True.intro⟩, step89350⟩, step89351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89352 : Forces 14 118 13 [1,3,10,0,5,0,7,11,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step89353 : Forces 14 118 13 [1,3,10,12,5,0,7,11,9,0,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step89354 : Forces 14 118 13 [1,3,10,0,5,12,7,11,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step173888 : Forces 14 118 16 [1,3,10,0,5,0,7,11,9,12,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173889 : Forces 14 118 16 [1,3,10,15,5,0,7,11,9,12,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step173890 : Forces 14 118 16 [1,3,10,0,5,15,7,11,9,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step173891 : Forces 14 118 16 [1,3,10,0,5,0,7,11,9,12,15,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step161310 : Forces 14 118 15 [1,3,10,0,5,0,7,11,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step173888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173889⟩, True.intro⟩, step173890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134146 : Forces 14 118 14 [1,3,10,0,5,0,7,11,9,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161310
  decide +kernel

theorem step89355 : Forces 14 118 13 [1,3,10,0,5,0,7,11,9,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134146
  decide +kernel

theorem step89356 : Forces 14 118 13 [1,3,10,0,5,0,7,11,9,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step50785 : Forces 14 118 12 [1,3,10,0,5,0,7,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step89352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89353⟩, True.intro⟩, step89354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89355⟩, step89356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89357 : Forces 14 118 13 [1,3,10,0,5,0,7,0,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step89358 : Forces 14 118 13 [1,3,10,12,5,0,7,0,9,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step173892 : Forces 14 118 16 [1,3,10,0,5,12,7,0,9,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step173893 : Forces 14 118 16 [1,3,10,15,5,12,7,0,9,11,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step173894 : Forces 14 118 16 [1,3,10,0,5,12,7,15,9,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step180908 : Forces 14 118 17 [1,3,10,0,5,12,7,0,9,11,15,6,2] [16] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step180909 : Forces 14 118 17 [1,3,10,16,5,12,7,0,9,11,15,6,2] [] Required := by
  refine collision 3 5 10 12 21 ?_
  decide +kernel

theorem step180910 : Forces 14 118 17 [1,3,10,0,5,12,7,16,9,11,15,6,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step173895 : Forces 14 118 16 [1,3,10,0,5,12,7,0,9,11,15,6,2] [] Required := by
  refine splitGap ?_ step180908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161311 : Forces 14 118 15 [1,3,10,0,5,12,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step173892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173894⟩, True.intro⟩, True.intro⟩, step173895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134147 : Forces 14 118 14 [1,3,10,0,5,12,7,0,9,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161311
  decide +kernel

theorem step89359 : Forces 14 118 13 [1,3,10,0,5,12,7,0,9,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134147
  decide +kernel

theorem step173896 : Forces 14 118 16 [1,3,10,0,5,0,7,12,9,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173897 : Forces 14 118 16 [1,3,10,15,5,0,7,12,9,11,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step173898 : Forces 14 118 16 [1,3,10,0,5,15,7,12,9,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step173899 : Forces 14 118 16 [1,3,10,0,5,0,7,12,9,11,15,6,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step161312 : Forces 14 118 15 [1,3,10,0,5,0,7,12,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step173896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173897⟩, True.intro⟩, step173898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134148 : Forces 14 118 14 [1,3,10,0,5,0,7,12,9,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161312
  decide +kernel

theorem step89360 : Forces 14 118 13 [1,3,10,0,5,0,7,12,9,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134148
  decide +kernel

theorem step89361 : Forces 14 118 13 [1,3,10,0,5,0,7,0,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step50786 : Forces 14 118 12 [1,3,10,0,5,0,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step89357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89358⟩, True.intro⟩, step89359⟩, True.intro⟩, step89360⟩, True.intro⟩, True.intro⟩, step89361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89362 : Forces 14 118 13 [1,3,10,0,5,0,7,0,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step89363 : Forces 14 118 13 [1,3,10,12,5,0,7,0,9,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step89364 : Forces 14 118 13 [1,3,10,0,5,12,7,0,9,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step89365 : Forces 14 118 13 [1,3,10,0,5,0,7,12,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step173900 : Forces 14 118 16 [1,3,10,0,5,0,7,0,9,12,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step173901 : Forces 14 118 16 [1,3,10,15,5,0,7,0,9,12,11,6,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step180911 : Forces 14 118 17 [1,3,10,0,5,15,7,0,9,12,11,6,2] [16] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step180912 : Forces 14 118 17 [1,3,10,16,5,15,7,0,9,12,11,6,2] [] Required := by
  refine collision 2 5 9 13 31 ?_
  decide +kernel

theorem step180913 : Forces 14 118 17 [1,3,10,0,5,15,7,16,9,12,11,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step173902 : Forces 14 118 16 [1,3,10,0,5,15,7,0,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step180911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173903 : Forces 14 118 16 [1,3,10,0,5,0,7,15,9,12,11,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step161313 : Forces 14 118 15 [1,3,10,0,5,0,7,0,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step173900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173901⟩, True.intro⟩, step173902⟩, True.intro⟩, step173903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134149 : Forces 14 118 14 [1,3,10,0,5,0,7,0,9,12,11,6,2] [] Required := by
  refine advance 0 3 ?_ step161313
  decide +kernel

theorem step89366 : Forces 14 118 13 [1,3,10,0,5,0,7,0,9,12,11,6,2] [] Required := by
  refine advance 1 3 ?_ step134149
  decide +kernel

theorem step50787 : Forces 14 118 12 [1,3,10,0,5,0,7,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step89362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89363⟩, True.intro⟩, step89364⟩, True.intro⟩, step89365⟩, True.intro⟩, step89366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27508 : Forces 14 118 11 [1,3,10,0,5,0,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step50782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50783⟩, True.intro⟩, step50784⟩, True.intro⟩, step50785⟩, True.intro⟩, step50786⟩, step50787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27509 : Forces 14 118 11 [1,3,0,10,5,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0x6db35492a520e4c831439882c518828c2),(370,p 0x6db2d492a4a0e4c831439882c518828c2),(370,p 0xb5ac4210)] ?_
  decide +kernel

theorem step50788 : Forces 14 118 12 [1,3,0,0,5,10,7,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step50789 : Forces 14 118 12 [1,3,11,0,5,10,7,0,9,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step50790 : Forces 14 118 12 [1,3,0,11,5,10,7,0,9,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step50791 : Forces 14 118 12 [1,3,0,0,5,10,7,11,9,0,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xdb66a92294814a38f2c518828c2),(834,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step89367 : Forces 14 118 13 [1,3,0,0,5,10,7,0,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step89368 : Forces 14 118 13 [1,3,12,0,5,10,7,0,9,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step89369 : Forces 14 118 13 [1,3,0,12,5,10,7,0,9,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step89370 : Forces 14 118 13 [1,3,0,0,5,10,7,12,9,11,0,6,2] [] Required := by
  refine priced 5002 [(435,p 0x366ad4356916b40f34518828c2),(217,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step89371 : Forces 14 118 13 [1,3,0,0,5,10,7,0,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step50792 : Forces 14 118 12 [1,3,0,0,5,10,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step89367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89368⟩, step89369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89370⟩, True.intro⟩, True.intro⟩, step89371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50793 : Forces 14 118 12 [1,3,0,0,5,10,7,0,9,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step27510 : Forces 14 118 11 [1,3,0,0,5,10,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step50788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50789⟩, step50790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50791⟩, True.intro⟩, step50792⟩, step50793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50794 : Forces 14 118 12 [1,3,0,0,5,0,7,10,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step89372 : Forces 14 118 13 [1,3,11,0,5,0,7,10,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step89373 : Forces 14 118 13 [1,3,11,12,5,0,7,10,9,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step89374 : Forces 14 118 13 [1,3,11,0,5,12,7,10,9,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step134150 : Forces 14 118 14 [1,3,11,0,5,0,7,10,9,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134151 : Forces 14 118 14 [1,3,11,13,5,0,7,10,9,12,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a099062873103186),(2,p 0x366ad44473143188),(2,p 0x356b1e318a)] ?_
  decide +kernel

theorem step180914 : Forces 14 118 17 [1,3,11,0,5,13,7,10,9,12,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180915 : Forces 14 118 17 [1,3,11,16,5,13,7,10,9,12,0,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step180916 : Forces 14 118 17 [1,3,11,0,5,13,7,10,9,12,16,6,2] [] Required := by
  refine priced 1 [(1,p 0x2108)] ?_
  decide +kernel

theorem step173904 : Forces 14 118 16 [1,3,11,0,5,13,7,10,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step180914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161314 : Forces 14 118 15 [1,3,11,0,5,13,7,10,9,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step173904
  decide +kernel

theorem step134152 : Forces 14 118 14 [1,3,11,0,5,13,7,10,9,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step161314
  decide +kernel

theorem step134153 : Forces 14 118 14 [1,3,11,0,5,0,7,10,9,12,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step89375 : Forces 14 118 13 [1,3,11,0,5,0,7,10,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step134150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134151⟩, True.intro⟩, step134152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134154 : Forces 14 118 14 [1,3,11,0,5,0,7,10,9,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step134155 : Forces 14 118 14 [1,3,11,13,5,0,7,10,9,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step134156 : Forces 14 118 14 [1,3,11,0,5,13,7,10,9,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step134157 : Forces 14 118 14 [1,3,11,0,5,0,7,10,9,13,12,6,2] [] Required := by
  refine priced 11 [(1,p 0x4c831468a41852082902),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step89376 : Forces 14 118 13 [1,3,11,0,5,0,7,10,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step134154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134155⟩, True.intro⟩, step134156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50795 : Forces 14 118 12 [1,3,11,0,5,0,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step89372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89373⟩, True.intro⟩, step89374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89375⟩, step89376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89377 : Forces 14 118 13 [1,3,0,11,5,0,7,10,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step89378 : Forces 14 118 13 [1,3,12,11,5,0,7,10,9,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step89379 : Forces 14 118 13 [1,3,0,11,5,12,7,10,9,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step89380 : Forces 14 118 13 [1,3,0,11,5,0,7,10,9,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step134158 : Forces 14 118 14 [1,3,0,11,5,0,7,10,9,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step134159 : Forces 14 118 14 [1,3,13,11,5,0,7,10,9,0,12,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step134160 : Forces 14 118 14 [1,3,0,11,5,13,7,10,9,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step134161 : Forces 14 118 14 [1,3,0,11,5,0,7,10,9,13,12,6,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x4c831431882c518828c2)] ?_
  decide +kernel

theorem step89381 : Forces 14 118 13 [1,3,0,11,5,0,7,10,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step134158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134159⟩, True.intro⟩, True.intro⟩, step134160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50796 : Forces 14 118 12 [1,3,0,11,5,0,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step89377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89378⟩, True.intro⟩, True.intro⟩, step89379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89380⟩, step89381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50797 : Forces 14 118 12 [1,3,0,0,5,11,7,10,9,0,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xdb66a92294814a38f2c518828c2),(834,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step89382 : Forces 14 118 13 [1,3,0,0,5,0,7,10,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step134162 : Forces 14 118 14 [1,3,12,0,5,0,7,10,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134163 : Forces 14 118 14 [1,3,12,13,5,0,7,10,9,11,0,6,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step134164 : Forces 14 118 14 [1,3,12,0,5,13,7,10,9,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step134165 : Forces 14 118 14 [1,3,12,0,5,0,7,10,9,11,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step89383 : Forces 14 118 13 [1,3,12,0,5,0,7,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step134162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134163⟩, True.intro⟩, step134164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89384 : Forces 14 118 13 [1,3,0,12,5,0,7,10,9,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step89385 : Forces 14 118 13 [1,3,0,0,5,12,7,10,9,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step89386 : Forces 14 118 13 [1,3,0,0,5,0,7,10,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step50798 : Forces 14 118 12 [1,3,0,0,5,0,7,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step89382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89383⟩, step89384⟩, True.intro⟩, step89385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50799 : Forces 14 118 12 [1,3,0,0,5,0,7,10,9,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step27511 : Forces 14 118 11 [1,3,0,0,5,0,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step50794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50795⟩, step50796⟩, True.intro⟩, step50797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50798⟩, step50799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50800 : Forces 14 118 12 [1,3,0,0,5,0,7,0,9,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step89387 : Forces 14 118 13 [1,3,11,0,5,0,7,0,9,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step89388 : Forces 14 118 13 [1,3,11,12,5,0,7,0,9,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step89389 : Forces 14 118 13 [1,3,11,0,5,12,7,0,9,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step89390 : Forces 14 118 13 [1,3,11,0,5,0,7,12,9,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step134166 : Forces 14 118 14 [1,3,11,0,5,0,7,0,9,10,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step134167 : Forces 14 118 14 [1,3,11,13,5,0,7,0,9,10,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step134168 : Forces 14 118 14 [1,3,11,0,5,13,7,0,9,10,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step134169 : Forces 14 118 14 [1,3,11,0,5,0,7,13,9,10,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step89391 : Forces 14 118 13 [1,3,11,0,5,0,7,0,9,10,12,6,2] [] Required := by
  refine splitGap ?_ step134166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134167⟩, True.intro⟩, step134168⟩, True.intro⟩, step134169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50801 : Forces 14 118 12 [1,3,11,0,5,0,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step89387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89388⟩, True.intro⟩, step89389⟩, True.intro⟩, step89390⟩, True.intro⟩, True.intro⟩, step89391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50802 : Forces 14 118 12 [1,3,0,11,5,0,7,0,9,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step89392 : Forces 14 118 13 [1,3,0,0,5,11,7,0,9,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step89393 : Forces 14 118 13 [1,3,12,0,5,11,7,0,9,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step89394 : Forces 14 118 13 [1,3,0,12,5,11,7,0,9,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step89395 : Forces 14 118 13 [1,3,0,0,5,11,7,12,9,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step89396 : Forces 14 118 13 [1,3,0,0,5,11,7,0,9,10,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step50803 : Forces 14 118 12 [1,3,0,0,5,11,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step89392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89393⟩, step89394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89395⟩, True.intro⟩, True.intro⟩, step89396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89397 : Forces 14 118 13 [1,3,0,0,5,0,7,11,9,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step134170 : Forces 14 118 14 [1,3,12,0,5,0,7,11,9,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134171 : Forces 14 118 14 [1,3,12,13,5,0,7,11,9,10,0,6,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step134172 : Forces 14 118 14 [1,3,12,0,5,13,7,11,9,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step134173 : Forces 14 118 14 [1,3,12,0,5,0,7,11,9,10,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step89398 : Forces 14 118 13 [1,3,12,0,5,0,7,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step134170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134171⟩, True.intro⟩, step134172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89399 : Forces 14 118 13 [1,3,0,12,5,0,7,11,9,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step89400 : Forces 14 118 13 [1,3,0,0,5,12,7,11,9,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step89401 : Forces 14 118 13 [1,3,0,0,5,0,7,11,9,10,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step50804 : Forces 14 118 12 [1,3,0,0,5,0,7,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step89397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89398⟩, step89399⟩, True.intro⟩, step89400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50805 : Forces 14 118 12 [1,3,0,0,5,0,7,0,9,10,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step27512 : Forces 14 118 11 [1,3,0,0,5,0,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step50800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50801⟩, step50802⟩, True.intro⟩, step50803⟩, True.intro⟩, step50804⟩, True.intro⟩, True.intro⟩, step50805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50806 : Forces 14 118 12 [1,3,0,0,5,0,7,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step89402 : Forces 14 118 13 [1,3,11,0,5,0,7,0,9,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step89403 : Forces 14 118 13 [1,3,11,12,5,0,7,0,9,0,10,6,2] [] Required := by
  refine priced 11 [(1,p 0x1b35492a4a0e4c73143988),(1,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step89404 : Forces 14 118 13 [1,3,11,0,5,12,7,0,9,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step134174 : Forces 14 118 14 [1,3,11,0,5,0,7,12,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step134175 : Forces 14 118 14 [1,3,11,13,5,0,7,12,9,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step134176 : Forces 14 118 14 [1,3,11,0,5,13,7,12,9,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step134177 : Forces 14 118 14 [1,3,11,0,5,0,7,12,9,13,10,6,2] [] Required := by
  refine priced 11 [(1,p 0x4c831468a41852082902),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step89405 : Forces 14 118 13 [1,3,11,0,5,0,7,12,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step134174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134175⟩, True.intro⟩, step134176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89406 : Forces 14 118 13 [1,3,11,0,5,0,7,0,9,12,10,6,2] [] Required := by
  refine priced 10003 [(667,p 0x2a4a0e44731468a41852082902),(2000,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step50807 : Forces 14 118 12 [1,3,11,0,5,0,7,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step89402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89403⟩, True.intro⟩, step89404⟩, True.intro⟩, step89405⟩, True.intro⟩, step89406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50808 : Forces 14 118 12 [1,3,0,11,5,0,7,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step50809 : Forces 14 118 12 [1,3,0,0,5,11,7,0,9,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step50810 : Forces 14 118 12 [1,3,0,0,5,0,7,11,9,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step89407 : Forces 14 118 13 [1,3,0,0,5,0,7,0,9,11,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step89408 : Forces 14 118 13 [1,3,12,0,5,0,7,0,9,11,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step89409 : Forces 14 118 13 [1,3,0,12,5,0,7,0,9,11,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step89410 : Forces 14 118 13 [1,3,0,0,5,12,7,0,9,11,10,6,2] [] Required := by
  refine priced 10001 [(556,p 0x2e520e250610828f2c518828c2),(277,p 0x2a4a0e210610828f2c518828c2),(834,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step89411 : Forces 14 118 13 [1,3,0,0,5,0,7,12,9,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step50811 : Forces 14 118 12 [1,3,0,0,5,0,7,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step89407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89408⟩, step89409⟩, True.intro⟩, step89410⟩, True.intro⟩, step89411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27513 : Forces 14 118 11 [1,3,0,0,5,0,7,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step50806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50807⟩, step50808⟩, True.intro⟩, step50809⟩, True.intro⟩, step50810⟩, True.intro⟩, step50811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14436 : Forces 14 118 10 [1,3,0,0,5,0,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step27507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27508⟩, step27509⟩, True.intro⟩, step27510⟩, True.intro⟩, step27511⟩, True.intro⟩, step27512⟩, step27513⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
