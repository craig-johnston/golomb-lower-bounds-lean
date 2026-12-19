import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27500 : Forces 14 118 11 [1,3,0,0,5,0,7,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step50752 : Forces 14 118 12 [1,3,10,0,5,0,7,9,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step50753 : Forces 14 118 12 [1,3,10,11,5,0,7,9,0,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step50754 : Forces 14 118 12 [1,3,10,0,5,11,7,9,0,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step89302 : Forces 14 118 13 [1,3,10,0,5,0,7,9,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step89303 : Forces 14 118 13 [1,3,10,12,5,0,7,9,11,0,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step89304 : Forces 14 118 13 [1,3,10,0,5,12,7,9,11,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step173868 : Forces 14 118 16 [1,3,10,0,5,0,7,9,11,12,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173869 : Forces 14 118 16 [1,3,10,15,5,0,7,9,11,12,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step173870 : Forces 14 118 16 [1,3,10,0,5,15,7,9,11,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step173871 : Forces 14 118 16 [1,3,10,0,5,0,7,9,11,12,15,6,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step161302 : Forces 14 118 15 [1,3,10,0,5,0,7,9,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step173868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173869⟩, True.intro⟩, step173870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134114 : Forces 14 118 14 [1,3,10,0,5,0,7,9,11,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161302
  decide +kernel

theorem step89305 : Forces 14 118 13 [1,3,10,0,5,0,7,9,11,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134114
  decide +kernel

theorem step89306 : Forces 14 118 13 [1,3,10,0,5,0,7,9,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step50755 : Forces 14 118 12 [1,3,10,0,5,0,7,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step89302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89303⟩, True.intro⟩, step89304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89305⟩, step89306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89307 : Forces 14 118 13 [1,3,10,0,5,0,7,9,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step89308 : Forces 14 118 13 [1,3,10,12,5,0,7,9,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step89309 : Forces 14 118 13 [1,3,10,0,5,12,7,9,0,11,0,6,2] [] Required := by
  refine priced 5002 [(122,p 0x1b356a365a50292714930949488c41862083102),(366,p 0x6cd5a8a94940949c68a41852082902),(1585,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step173872 : Forces 14 118 16 [1,3,10,0,5,0,7,9,12,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173873 : Forces 14 118 16 [1,3,10,15,5,0,7,9,12,11,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step184953 : Forces 14 118 18 [1,3,10,0,5,15,7,9,12,11,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184954 : Forces 14 118 18 [1,3,10,17,5,15,7,9,12,11,0,6,2] [] Required := by
  refine collision 2 5 7 10 32 ?_
  decide +kernel

theorem step184955 : Forces 14 118 18 [1,3,10,0,5,15,7,9,12,11,17,6,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step180903 : Forces 14 118 17 [1,3,10,0,5,15,7,9,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step184953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173874 : Forces 14 118 16 [1,3,10,0,5,15,7,9,12,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step180903
  decide +kernel

theorem step173875 : Forces 14 118 16 [1,3,10,0,5,0,7,9,12,11,15,6,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step161303 : Forces 14 118 15 [1,3,10,0,5,0,7,9,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step173872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173873⟩, True.intro⟩, step173874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134115 : Forces 14 118 14 [1,3,10,0,5,0,7,9,12,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161303
  decide +kernel

theorem step89310 : Forces 14 118 13 [1,3,10,0,5,0,7,9,12,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step134115
  decide +kernel

theorem step173876 : Forces 14 118 16 [1,3,10,0,5,0,7,9,0,11,12,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step173877 : Forces 14 118 16 [1,3,10,15,5,0,7,9,0,11,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step173878 : Forces 14 118 16 [1,3,10,0,5,15,7,9,0,11,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step173879 : Forces 14 118 16 [1,3,10,0,5,0,7,9,15,11,12,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step161304 : Forces 14 118 15 [1,3,10,0,5,0,7,9,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step173876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173877⟩, True.intro⟩, step173878⟩, True.intro⟩, True.intro⟩, step173879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134116 : Forces 14 118 14 [1,3,10,0,5,0,7,9,0,11,12,6,2] [] Required := by
  refine advance 0 3 ?_ step161304
  decide +kernel

theorem step89311 : Forces 14 118 13 [1,3,10,0,5,0,7,9,0,11,12,6,2] [] Required := by
  refine advance 1 3 ?_ step134116
  decide +kernel

theorem step50756 : Forces 14 118 12 [1,3,10,0,5,0,7,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step89307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89308⟩, True.intro⟩, step89309⟩, True.intro⟩, True.intro⟩, step89310⟩, True.intro⟩, step89311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50757 : Forces 14 118 12 [1,3,10,0,5,0,7,9,0,0,11,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b5ca4a04a4e44831468a41852082902),(1,p 0x2a99294063182108),(2,p 0x5494a4318c)] ?_
  decide +kernel

theorem step27501 : Forces 14 118 11 [1,3,10,0,5,0,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step50752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50753⟩, True.intro⟩, step50754⟩, True.intro⟩, True.intro⟩, step50755⟩, step50756⟩, step50757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50758 : Forces 14 118 12 [1,3,0,10,5,0,7,9,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step50759 : Forces 14 118 12 [1,3,11,10,5,0,7,9,0,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step50760 : Forces 14 118 12 [1,3,0,10,5,11,7,9,0,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step50761 : Forces 14 118 12 [1,3,0,10,5,0,7,9,11,0,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x36d9aa48b520528e4c831439882c518828c2),(741,p 0x36d96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step50762 : Forces 14 118 12 [1,3,0,10,5,0,7,9,0,11,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step89312 : Forces 14 118 13 [1,3,0,10,5,0,7,9,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step89313 : Forces 14 118 13 [1,3,12,10,5,0,7,9,0,0,11,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step89314 : Forces 14 118 13 [1,3,0,10,5,12,7,9,0,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step134117 : Forces 14 118 14 [1,3,0,10,5,0,7,9,12,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step134118 : Forces 14 118 14 [1,3,13,10,5,0,7,9,12,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step134119 : Forces 14 118 14 [1,3,0,10,5,13,7,9,12,0,11,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step134120 : Forces 14 118 14 [1,3,0,10,5,0,7,9,12,13,11,6,2] [] Required := by
  refine priced 10001 [(769,p 0x4c831439882c518828c2),(385,p 0x44831439882c518820c2)] ?_
  decide +kernel

theorem step89315 : Forces 14 118 13 [1,3,0,10,5,0,7,9,12,0,11,6,2] [] Required := by
  refine splitGap ?_ step134117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134118⟩, True.intro⟩, True.intro⟩, step134119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89316 : Forces 14 118 13 [1,3,0,10,5,0,7,9,0,12,11,6,2] [] Required := by
  refine priced 10001 [(556,p 0x6cb4a0524e4c831441882c518828c2),(555,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step50763 : Forces 14 118 12 [1,3,0,10,5,0,7,9,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step89312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89313⟩, True.intro⟩, True.intro⟩, step89314⟩, True.intro⟩, True.intro⟩, step89315⟩, step89316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27502 : Forces 14 118 11 [1,3,0,10,5,0,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step50758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50759⟩, True.intro⟩, True.intro⟩, step50760⟩, True.intro⟩, True.intro⟩, step50761⟩, step50762⟩, step50763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50764 : Forces 14 118 12 [1,3,0,0,5,10,7,9,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step50765 : Forces 14 118 12 [1,3,11,0,5,10,7,9,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step50766 : Forces 14 118 12 [1,3,0,11,5,10,7,9,0,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step50767 : Forces 14 118 12 [1,3,0,0,5,10,7,9,11,0,0,6,2] [] Required := by
  refine priced 10006 [(278,p 0x36d9aa48d520528e294614a29134618830c2),(278,p 0x1b6cd5246290294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2),(277,p 0x5ad6)] ?_
  decide +kernel

theorem step89317 : Forces 14 118 13 [1,3,0,0,5,10,7,9,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step89318 : Forces 14 118 13 [1,3,12,0,5,10,7,9,0,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step89319 : Forces 14 118 13 [1,3,0,12,5,10,7,9,0,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step89320 : Forces 14 118 13 [1,3,0,0,5,10,7,9,12,11,0,6,2] [] Required := by
  refine priced 10000 [(476,p 0x6cd5a86ad2356816b3913c718838c2),(953,p 0xd96b50b1c318818c2)] ?_
  decide +kernel

theorem step89321 : Forces 14 118 13 [1,3,0,0,5,10,7,9,0,11,12,6,2] [] Required := by
  refine collision 4 8 9 13 31 ?_
  decide +kernel

theorem step50768 : Forces 14 118 12 [1,3,0,0,5,10,7,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step89317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89318⟩, step89319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89320⟩, True.intro⟩, step89321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50769 : Forces 14 118 12 [1,3,0,0,5,10,7,9,0,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step27503 : Forces 14 118 11 [1,3,0,0,5,10,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step50764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50765⟩, step50766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50767⟩, step50768⟩, step50769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50770 : Forces 14 118 12 [1,3,0,0,5,0,7,9,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step89322 : Forces 14 118 13 [1,3,11,0,5,0,7,9,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step89323 : Forces 14 118 13 [1,3,11,12,5,0,7,9,10,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step89324 : Forces 14 118 13 [1,3,11,0,5,12,7,9,10,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step134121 : Forces 14 118 14 [1,3,11,0,5,0,7,9,10,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134122 : Forces 14 118 14 [1,3,11,13,5,0,7,9,10,12,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a099062873103186),(2,p 0x366ad44473143188),(2,p 0x356b1e318a)] ?_
  decide +kernel

theorem step184956 : Forces 14 118 18 [1,3,11,0,5,13,7,9,10,12,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184957 : Forces 14 118 18 [1,3,11,17,5,13,7,9,10,12,0,6,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step184958 : Forces 14 118 18 [1,3,11,0,5,13,7,9,10,12,17,6,2] [] Required := by
  refine collision 4 7 10 13 25 ?_
  decide +kernel

theorem step180904 : Forces 14 118 17 [1,3,11,0,5,13,7,9,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step184956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173880 : Forces 14 118 16 [1,3,11,0,5,13,7,9,10,12,0,6,2] [] Required := by
  refine advance 6 8 ?_ step180904
  decide +kernel

theorem step161305 : Forces 14 118 15 [1,3,11,0,5,13,7,9,10,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step173880
  decide +kernel

theorem step134123 : Forces 14 118 14 [1,3,11,0,5,13,7,9,10,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step161305
  decide +kernel

theorem step134124 : Forces 14 118 14 [1,3,11,0,5,0,7,9,10,12,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step89325 : Forces 14 118 13 [1,3,11,0,5,0,7,9,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step134121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134122⟩, True.intro⟩, step134123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134125 : Forces 14 118 14 [1,3,11,0,5,0,7,9,10,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step134126 : Forces 14 118 14 [1,3,11,13,5,0,7,9,10,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step134127 : Forces 14 118 14 [1,3,11,0,5,13,7,9,10,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step184959 : Forces 14 118 18 [1,3,11,0,5,0,7,9,10,13,12,6,2] [17] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step184960 : Forces 14 118 18 [1,3,11,17,5,0,7,9,10,13,12,6,2] [] Required := by
  refine collision 2 5 9 13 33 ?_
  decide +kernel

theorem step184961 : Forces 14 118 18 [1,3,11,0,5,17,7,9,10,13,12,6,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step180905 : Forces 14 118 17 [1,3,11,0,5,0,7,9,10,13,12,6,2] [] Required := by
  refine splitGap ?_ step184959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184960⟩, True.intro⟩, step184961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173881 : Forces 14 118 16 [1,3,11,0,5,0,7,9,10,13,12,6,2] [] Required := by
  refine advance 6 8 ?_ step180905
  decide +kernel

theorem step161306 : Forces 14 118 15 [1,3,11,0,5,0,7,9,10,13,12,6,2] [] Required := by
  refine advance 0 3 ?_ step173881
  decide +kernel

theorem step134128 : Forces 14 118 14 [1,3,11,0,5,0,7,9,10,13,12,6,2] [] Required := by
  refine advance 1 3 ?_ step161306
  decide +kernel

theorem step89326 : Forces 14 118 13 [1,3,11,0,5,0,7,9,10,0,12,6,2] [] Required := by
  refine splitGap ?_ step134125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134126⟩, True.intro⟩, step134127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50771 : Forces 14 118 12 [1,3,11,0,5,0,7,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step89322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89323⟩, True.intro⟩, step89324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89325⟩, step89326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50772 : Forces 14 118 12 [1,3,0,11,5,0,7,9,10,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step50773 : Forces 14 118 12 [1,3,0,0,5,11,7,9,10,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step89327 : Forces 14 118 13 [1,3,0,0,5,0,7,9,10,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step89328 : Forces 14 118 13 [1,3,12,0,5,0,7,9,10,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step89329 : Forces 14 118 13 [1,3,0,12,5,0,7,9,10,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step89330 : Forces 14 118 13 [1,3,0,0,5,12,7,9,10,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step89331 : Forces 14 118 13 [1,3,0,0,5,0,7,9,10,11,12,6,2] [] Required := by
  refine priced 9999 [(476,p 0x992628f2c518828c2),(476,p 0x990628d2c518828c2),(477,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step50774 : Forces 14 118 12 [1,3,0,0,5,0,7,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step89327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89328⟩, step89329⟩, True.intro⟩, step89330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50775 : Forces 14 118 12 [1,3,0,0,5,0,7,9,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step27504 : Forces 14 118 11 [1,3,0,0,5,0,7,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step50770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50771⟩, step50772⟩, True.intro⟩, step50773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50774⟩, step50775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50776 : Forces 14 118 12 [1,3,0,0,5,0,7,9,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step89332 : Forces 14 118 13 [1,3,11,0,5,0,7,9,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step89333 : Forces 14 118 13 [1,3,11,12,5,0,7,9,0,10,0,6,2] [] Required := by
  refine priced 10000 [(377,p 0x366ad46cc4a0524e4c83144188),(755,p 0x366ad454a4a0524e4483143188),(189,p 0x1b356a2a5250252722398a)] ?_
  decide +kernel

theorem step134129 : Forces 14 118 14 [1,3,11,0,5,12,7,9,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step134130 : Forces 14 118 14 [1,3,11,13,5,12,7,9,0,10,0,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step186433 : Forces 14 118 19 [1,3,11,0,5,12,7,9,13,10,0,6,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186434 : Forces 14 118 19 [1,3,11,18,5,12,7,9,13,10,0,6,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step186435 : Forces 14 118 19 [1,3,11,0,5,12,7,9,13,10,18,6,2] [] Required := by
  refine collision 4 7 10 12 24 ?_
  decide +kernel

theorem step184962 : Forces 14 118 18 [1,3,11,0,5,12,7,9,13,10,0,6,2] [] Required := by
  refine splitGap ?_ step186433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180906 : Forces 14 118 17 [1,3,11,0,5,12,7,9,13,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step184962
  decide +kernel

theorem step173882 : Forces 14 118 16 [1,3,11,0,5,12,7,9,13,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step180906
  decide +kernel

theorem step161307 : Forces 14 118 15 [1,3,11,0,5,12,7,9,13,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step173882
  decide +kernel

theorem step134131 : Forces 14 118 14 [1,3,11,0,5,12,7,9,13,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step161307
  decide +kernel

theorem step134132 : Forces 14 118 14 [1,3,11,0,5,12,7,9,0,10,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step89334 : Forces 14 118 13 [1,3,11,0,5,12,7,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step134129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134131⟩, True.intro⟩, step134132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134133 : Forces 14 118 14 [1,3,11,0,5,0,7,9,12,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step134134 : Forces 14 118 14 [1,3,11,13,5,0,7,9,12,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step184963 : Forces 14 118 18 [1,3,11,0,5,13,7,9,12,10,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184964 : Forces 14 118 18 [1,3,11,17,5,13,7,9,12,10,0,6,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step184965 : Forces 14 118 18 [1,3,11,0,5,13,7,9,12,10,17,6,2] [] Required := by
  refine collision 4 7 10 13 25 ?_
  decide +kernel

theorem step180907 : Forces 14 118 17 [1,3,11,0,5,13,7,9,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step184963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173883 : Forces 14 118 16 [1,3,11,0,5,13,7,9,12,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step180907
  decide +kernel

theorem step161308 : Forces 14 118 15 [1,3,11,0,5,13,7,9,12,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step173883
  decide +kernel

theorem step134135 : Forces 14 118 14 [1,3,11,0,5,13,7,9,12,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step161308
  decide +kernel

theorem step134136 : Forces 14 118 14 [1,3,11,0,5,0,7,9,12,10,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step89335 : Forces 14 118 13 [1,3,11,0,5,0,7,9,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step134133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134134⟩, True.intro⟩, step134135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134137 : Forces 14 118 14 [1,3,11,0,5,0,7,9,0,10,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step134138 : Forces 14 118 14 [1,3,11,13,5,0,7,9,0,10,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step134139 : Forces 14 118 14 [1,3,11,0,5,13,7,9,0,10,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step134140 : Forces 14 118 14 [1,3,11,0,5,0,7,9,13,10,12,6,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step89336 : Forces 14 118 13 [1,3,11,0,5,0,7,9,0,10,12,6,2] [] Required := by
  refine splitGap ?_ step134137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134138⟩, True.intro⟩, step134139⟩, True.intro⟩, True.intro⟩, step134140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50777 : Forces 14 118 12 [1,3,11,0,5,0,7,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step89332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89333⟩, True.intro⟩, step89334⟩, True.intro⟩, True.intro⟩, step89335⟩, True.intro⟩, step89336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50778 : Forces 14 118 12 [1,3,0,11,5,0,7,9,0,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step50779 : Forces 14 118 12 [1,3,0,0,5,11,7,9,0,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step89337 : Forces 14 118 13 [1,3,0,0,5,0,7,9,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step89338 : Forces 14 118 13 [1,3,12,0,5,0,7,9,11,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step89339 : Forces 14 118 13 [1,3,0,12,5,0,7,9,11,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step134141 : Forces 14 118 14 [1,3,0,0,5,12,7,9,11,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step134142 : Forces 14 118 14 [1,3,13,0,5,12,7,9,11,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step134143 : Forces 14 118 14 [1,3,0,13,5,12,7,9,11,10,0,6,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step134144 : Forces 14 118 14 [1,3,0,0,5,12,7,9,11,10,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step89340 : Forces 14 118 13 [1,3,0,0,5,12,7,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step134141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134142⟩, step134143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89341 : Forces 14 118 13 [1,3,0,0,5,0,7,9,11,10,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step50780 : Forces 14 118 12 [1,3,0,0,5,0,7,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step89337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89338⟩, step89339⟩, True.intro⟩, step89340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89342 : Forces 14 118 13 [1,3,0,0,5,0,7,9,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step89343 : Forces 14 118 13 [1,3,12,0,5,0,7,9,0,10,11,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step89344 : Forces 14 118 13 [1,3,0,12,5,0,7,9,0,10,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step89345 : Forces 14 118 13 [1,3,0,0,5,12,7,9,0,10,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step89346 : Forces 14 118 13 [1,3,0,0,5,0,7,9,12,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step50781 : Forces 14 118 12 [1,3,0,0,5,0,7,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step89342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89343⟩, step89344⟩, True.intro⟩, step89345⟩, True.intro⟩, True.intro⟩, step89346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27505 : Forces 14 118 11 [1,3,0,0,5,0,7,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step50776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50777⟩, step50778⟩, True.intro⟩, step50779⟩, True.intro⟩, True.intro⟩, step50780⟩, True.intro⟩, step50781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27506 : Forces 14 118 11 [1,3,0,0,5,0,7,9,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step14435 : Forces 14 118 10 [1,3,0,0,5,0,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step27500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27501⟩, step27502⟩, True.intro⟩, step27503⟩, True.intro⟩, True.intro⟩, step27504⟩, step27505⟩, step27506⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
