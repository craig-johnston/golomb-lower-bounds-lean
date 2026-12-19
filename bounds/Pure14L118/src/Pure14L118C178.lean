import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27027 : Forces 14 118 11 [1,3,0,5,0,9,0,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step27028 : Forces 14 118 11 [1,3,10,5,0,9,0,7,0,0,0,6,2] [] Required := by
  refine priced 10001 [(488,p 0x6db5ca4a0890730d18a40a51852882942),(1219,p 0xdaaa9294111ce61a2948),(244,p 0x36aa64a50447398314a),(1220,p 0x2eaa64a50447398314a),(975,p 0xbaa4a52)] ?_
  decide +kernel

theorem step27029 : Forces 14 118 11 [1,3,0,5,10,9,0,7,0,0,0,6,2] [] Required := by
  refine priced 87 [(1,p 0x6db6cc4a0a92730939441c834618830c2),(2,p 0x6db6cc4a0a92730839441c834618830c2),(1,p 0x6db6cb4a0a92730839441c834618830c2),(3,p 0x6db6cb4a0a92730839441c834518828c2),(1,p 0x6db5ca4a0990730839441c82c518828c2)] ?_
  decide +kernel

theorem step49882 : Forces 14 118 12 [1,3,0,5,0,9,10,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step49883 : Forces 14 118 12 [1,3,11,5,0,9,10,7,0,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step49884 : Forces 14 118 12 [1,3,0,5,11,9,10,7,0,0,0,6,2] [] Required := by
  refine priced 28 [(1,p 0x1b6db2d281493894984a4a34618830c2),(1,p 0xdb6d96940a49c4a4c34518828c2),(1,p 0x6db54a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step88160 : Forces 14 118 13 [1,3,0,5,0,9,10,7,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step88161 : Forces 14 118 13 [1,3,12,5,0,9,10,7,11,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step88162 : Forces 14 118 13 [1,3,0,5,12,9,10,7,11,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step133567 : Forces 14 118 14 [1,3,0,5,0,9,10,7,11,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133568 : Forces 14 118 14 [1,3,13,5,0,9,10,7,11,12,0,6,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step133569 : Forces 14 118 14 [1,3,0,5,13,9,10,7,11,12,0,6,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step133570 : Forces 14 118 14 [1,3,0,5,0,9,10,7,11,12,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step88163 : Forces 14 118 13 [1,3,0,5,0,9,10,7,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step133567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133568⟩, True.intro⟩, step133569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88164 : Forces 14 118 13 [1,3,0,5,0,9,10,7,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step49885 : Forces 14 118 12 [1,3,0,5,0,9,10,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step88160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88161⟩, True.intro⟩, step88162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88163⟩, step88164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88165 : Forces 14 118 13 [1,3,0,5,0,9,10,7,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88166 : Forces 14 118 13 [1,3,12,5,0,9,10,7,0,11,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step88167 : Forces 14 118 13 [1,3,0,5,12,9,10,7,0,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step88168 : Forces 14 118 13 [1,3,0,5,0,9,10,7,12,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step133571 : Forces 14 118 14 [1,3,0,5,0,9,10,7,0,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step133572 : Forces 14 118 14 [1,3,13,5,0,9,10,7,0,11,12,6,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step133573 : Forces 14 118 14 [1,3,0,5,13,9,10,7,0,11,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step133574 : Forces 14 118 14 [1,3,0,5,0,9,10,7,13,11,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step88169 : Forces 14 118 13 [1,3,0,5,0,9,10,7,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step133571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133572⟩, True.intro⟩, step133573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49886 : Forces 14 118 12 [1,3,0,5,0,9,10,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step88165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88166⟩, True.intro⟩, step88167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88168⟩, True.intro⟩, step88169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49887 : Forces 14 118 12 [1,3,0,5,0,9,10,7,0,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step27030 : Forces 14 118 11 [1,3,0,5,0,9,10,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step49882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49883⟩, True.intro⟩, step49884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49885⟩, step49886⟩, step49887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49888 : Forces 14 118 12 [1,3,0,5,0,9,0,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step49889 : Forces 14 118 12 [1,3,11,5,0,9,0,7,10,0,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x36d9aa48d520a9273131ca40c51862883142),(119,p 0x36d9aa48d520a92731118a40c51852882942),(1191,p 0x6d5294914a4131ce61a2948),(238,p 0xd94a50739c294a)] ?_
  decide +kernel

theorem step49890 : Forces 14 118 12 [1,3,0,5,11,9,0,7,10,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step88170 : Forces 14 118 13 [1,3,0,5,0,9,11,7,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step88171 : Forces 14 118 13 [1,3,12,5,0,9,11,7,10,0,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step88172 : Forces 14 118 13 [1,3,0,5,12,9,11,7,10,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step133575 : Forces 14 118 14 [1,3,0,5,0,9,11,7,10,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133576 : Forces 14 118 14 [1,3,13,5,0,9,11,7,10,12,0,6,2] [] Required := by
  refine collision 0 4 8 10 22 ?_
  decide +kernel

theorem step133577 : Forces 14 118 14 [1,3,0,5,13,9,11,7,10,12,0,6,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step133578 : Forces 14 118 14 [1,3,0,5,0,9,11,7,10,12,13,6,2] [] Required := by
  refine priced 9996 [(333,p 0x26414834618830c2),(1000,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step88173 : Forces 14 118 13 [1,3,0,5,0,9,11,7,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step133575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133576⟩, True.intro⟩, step133577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88174 : Forces 14 118 13 [1,3,0,5,0,9,11,7,10,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step49891 : Forces 14 118 12 [1,3,0,5,0,9,11,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step88170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88171⟩, True.intro⟩, step88172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88173⟩, step88174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88175 : Forces 14 118 13 [1,3,0,5,0,9,0,7,10,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step88176 : Forces 14 118 13 [1,3,12,5,0,9,0,7,10,11,0,6,2] [] Required := by
  refine collision 0 4 8 10 21 ?_
  decide +kernel

theorem step88177 : Forces 14 118 13 [1,3,0,5,12,9,0,7,10,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step88178 : Forces 14 118 13 [1,3,0,5,0,9,12,7,10,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step88179 : Forces 14 118 13 [1,3,0,5,0,9,0,7,10,11,12,6,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49892 : Forces 14 118 12 [1,3,0,5,0,9,0,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step88175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88176⟩, True.intro⟩, step88177⟩, True.intro⟩, step88178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49893 : Forces 14 118 12 [1,3,0,5,0,9,0,7,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step27031 : Forces 14 118 11 [1,3,0,5,0,9,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step49888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49889⟩, True.intro⟩, step49890⟩, True.intro⟩, step49891⟩, True.intro⟩, True.intro⟩, step49892⟩, step49893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49894 : Forces 14 118 12 [1,3,0,5,0,9,0,7,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step49895 : Forces 14 118 12 [1,3,11,5,0,9,0,7,0,10,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529282641cc3462902946),(1666,p 0x12948739c294a)] ?_
  decide +kernel

theorem step49896 : Forces 14 118 12 [1,3,0,5,11,9,0,7,0,10,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x366ad46cc4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step88180 : Forces 14 118 13 [1,3,0,5,0,9,11,7,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88181 : Forces 14 118 13 [1,3,12,5,0,9,11,7,0,10,0,6,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step133579 : Forces 14 118 14 [1,3,0,5,12,9,11,7,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step133580 : Forces 14 118 14 [1,3,13,5,12,9,11,7,0,10,0,6,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step133581 : Forces 14 118 14 [1,3,0,5,12,9,11,7,13,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step133582 : Forces 14 118 14 [1,3,0,5,12,9,11,7,0,10,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step88182 : Forces 14 118 13 [1,3,0,5,12,9,11,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step133579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133581⟩, True.intro⟩, step133582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133583 : Forces 14 118 14 [1,3,0,5,0,9,11,7,12,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133584 : Forces 14 118 14 [1,3,13,5,0,9,11,7,12,10,0,6,2] [] Required := by
  refine collision 0 4 8 10 22 ?_
  decide +kernel

theorem step133585 : Forces 14 118 14 [1,3,0,5,13,9,11,7,12,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step133586 : Forces 14 118 14 [1,3,0,5,0,9,11,7,12,10,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step88183 : Forces 14 118 13 [1,3,0,5,0,9,11,7,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step133583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133584⟩, True.intro⟩, step133585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88184 : Forces 14 118 13 [1,3,0,5,0,9,11,7,0,10,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step49897 : Forces 14 118 12 [1,3,0,5,0,9,11,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step88180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88181⟩, True.intro⟩, step88182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88183⟩, True.intro⟩, step88184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88185 : Forces 14 118 13 [1,3,0,5,0,9,0,7,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step88186 : Forces 14 118 13 [1,3,12,5,0,9,0,7,11,10,0,6,2] [] Required := by
  refine collision 0 4 8 10 21 ?_
  decide +kernel

theorem step88187 : Forces 14 118 13 [1,3,0,5,12,9,0,7,11,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step88188 : Forces 14 118 13 [1,3,0,5,0,9,12,7,11,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step88189 : Forces 14 118 13 [1,3,0,5,0,9,0,7,11,10,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step49898 : Forces 14 118 12 [1,3,0,5,0,9,0,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step88185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88186⟩, True.intro⟩, step88187⟩, True.intro⟩, step88188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88190 : Forces 14 118 13 [1,3,0,5,0,9,0,7,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step88191 : Forces 14 118 13 [1,3,12,5,0,9,0,7,0,10,11,6,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step88192 : Forces 14 118 13 [1,3,0,5,12,9,0,7,0,10,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step88193 : Forces 14 118 13 [1,3,0,5,0,9,12,7,0,10,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step88194 : Forces 14 118 13 [1,3,0,5,0,9,0,7,12,10,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step49899 : Forces 14 118 12 [1,3,0,5,0,9,0,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step88190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88191⟩, True.intro⟩, step88192⟩, True.intro⟩, step88193⟩, True.intro⟩, step88194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27032 : Forces 14 118 11 [1,3,0,5,0,9,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step49894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49895⟩, True.intro⟩, step49896⟩, True.intro⟩, step49897⟩, True.intro⟩, step49898⟩, True.intro⟩, step49899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49900 : Forces 14 118 12 [1,3,0,5,0,9,0,7,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step49901 : Forces 14 118 12 [1,3,11,5,0,9,0,7,0,0,10,6,2] [] Required := by
  refine collision 2 4 10 12 16 ?_
  decide +kernel

theorem step49902 : Forces 14 118 12 [1,3,0,5,11,9,0,7,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step49903 : Forces 14 118 12 [1,3,0,5,0,9,11,7,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step49904 : Forces 14 118 12 [1,3,0,5,0,9,0,7,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step88195 : Forces 14 118 13 [1,3,0,5,0,9,0,7,0,11,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step88196 : Forces 14 118 13 [1,3,12,5,0,9,0,7,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step88197 : Forces 14 118 13 [1,3,0,5,12,9,0,7,0,11,10,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step88198 : Forces 14 118 13 [1,3,0,5,0,9,12,7,0,11,10,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step88199 : Forces 14 118 13 [1,3,0,5,0,9,0,7,12,11,10,6,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49905 : Forces 14 118 12 [1,3,0,5,0,9,0,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step88195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88196⟩, True.intro⟩, step88197⟩, True.intro⟩, step88198⟩, True.intro⟩, step88199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27033 : Forces 14 118 11 [1,3,0,5,0,9,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step49900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49901⟩, True.intro⟩, step49902⟩, True.intro⟩, step49903⟩, True.intro⟩, step49904⟩, step49905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14093 : Forces 14 118 10 [1,3,0,5,0,9,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step27027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27028⟩, True.intro⟩, step27029⟩, True.intro⟩, step27030⟩, True.intro⟩, step27031⟩, step27032⟩, step27033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27034 : Forces 14 118 11 [1,3,0,5,0,0,9,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step27035 : Forces 14 118 11 [1,3,10,5,0,0,9,7,0,0,0,6,2] [] Required := by
  refine priced 10000 [(488,p 0x6db54a4a0524e4cf18a40a51852882942),(162,p 0x6db54a4a04a4e44f18a40a51852882942),(570,p 0xdb6a94940949c89e3148),(162,p 0xdb6a94940949c89a2948),(325,p 0xdaaa94940949c89a2948),(244,p 0x6d54c94a06962948)] ?_
  decide +kernel

theorem step49906 : Forces 14 118 12 [1,3,0,5,10,0,9,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step49907 : Forces 14 118 12 [1,3,11,5,10,0,9,7,0,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step49908 : Forces 14 118 12 [1,3,0,5,10,11,9,7,0,0,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0xdb6d96940a49c4a4c34518828c2),(172,p 0xdb6b94940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step88200 : Forces 14 118 13 [1,3,0,5,10,0,9,7,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step88201 : Forces 14 118 13 [1,3,12,5,10,0,9,7,11,0,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step88202 : Forces 14 118 13 [1,3,0,5,10,12,9,7,11,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step88203 : Forces 14 118 13 [1,3,0,5,10,0,9,7,11,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step88204 : Forces 14 118 13 [1,3,0,5,10,0,9,7,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step49909 : Forces 14 118 12 [1,3,0,5,10,0,9,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step88200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88201⟩, True.intro⟩, True.intro⟩, step88202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88203⟩, step88204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49910 : Forces 14 118 12 [1,3,0,5,10,0,9,7,0,11,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step88205 : Forces 14 118 13 [1,3,0,5,10,0,9,7,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step88206 : Forces 14 118 13 [1,3,12,5,10,0,9,7,0,0,11,6,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step88207 : Forces 14 118 13 [1,3,0,5,10,12,9,7,0,0,11,6,2] [] Required := by
  refine priced 4999 [(345,p 0x36d96940a49c4a4c34518828c2),(172,p 0x36b94940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step88208 : Forces 14 118 13 [1,3,0,5,10,0,9,7,12,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step88209 : Forces 14 118 13 [1,3,0,5,10,0,9,7,0,12,11,6,2] [] Required := by
  refine priced 10001 [(556,p 0x6cb4a0524e4c831441882c518828c2),(555,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step49911 : Forces 14 118 12 [1,3,0,5,10,0,9,7,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step88205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88206⟩, True.intro⟩, True.intro⟩, step88207⟩, True.intro⟩, True.intro⟩, step88208⟩, step88209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27036 : Forces 14 118 11 [1,3,0,5,10,0,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step49906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49907⟩, True.intro⟩, True.intro⟩, step49908⟩, True.intro⟩, True.intro⟩, step49909⟩, step49910⟩, step49911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49912 : Forces 14 118 12 [1,3,0,5,0,10,9,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step49913 : Forces 14 118 12 [1,3,11,5,0,10,9,7,0,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step49914 : Forces 14 118 12 [1,3,0,5,11,10,9,7,0,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step88210 : Forces 14 118 13 [1,3,0,5,0,10,9,7,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step88211 : Forces 14 118 13 [1,3,12,5,0,10,9,7,11,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step88212 : Forces 14 118 13 [1,3,0,5,12,10,9,7,11,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step133587 : Forces 14 118 14 [1,3,0,5,0,10,9,7,11,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133588 : Forces 14 118 14 [1,3,13,5,0,10,9,7,11,12,0,6,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step133589 : Forces 14 118 14 [1,3,0,5,13,10,9,7,11,12,0,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step133590 : Forces 14 118 14 [1,3,0,5,0,10,9,7,11,12,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step88213 : Forces 14 118 13 [1,3,0,5,0,10,9,7,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step133587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133588⟩, True.intro⟩, step133589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88214 : Forces 14 118 13 [1,3,0,5,0,10,9,7,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step49915 : Forces 14 118 12 [1,3,0,5,0,10,9,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step88210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88211⟩, True.intro⟩, step88212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88213⟩, step88214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88215 : Forces 14 118 13 [1,3,0,5,0,10,9,7,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88216 : Forces 14 118 13 [1,3,12,5,0,10,9,7,0,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step88217 : Forces 14 118 13 [1,3,0,5,12,10,9,7,0,11,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d96940a49c4a4c34518828c2),(527,p 0x6cd5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step88218 : Forces 14 118 13 [1,3,0,5,0,10,9,7,12,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step133591 : Forces 14 118 14 [1,3,0,5,0,10,9,7,0,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step133592 : Forces 14 118 14 [1,3,13,5,0,10,9,7,0,11,12,6,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step133593 : Forces 14 118 14 [1,3,0,5,13,10,9,7,0,11,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step133594 : Forces 14 118 14 [1,3,0,5,0,10,9,7,13,11,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step88219 : Forces 14 118 13 [1,3,0,5,0,10,9,7,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step133591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133592⟩, True.intro⟩, step133593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49916 : Forces 14 118 12 [1,3,0,5,0,10,9,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step88215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88216⟩, True.intro⟩, step88217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88218⟩, True.intro⟩, step88219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49917 : Forces 14 118 12 [1,3,0,5,0,10,9,7,0,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step27037 : Forces 14 118 11 [1,3,0,5,0,10,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step49912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49913⟩, True.intro⟩, step49914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49915⟩, step49916⟩, step49917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49918 : Forces 14 118 12 [1,3,0,5,0,0,9,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step49919 : Forces 14 118 12 [1,3,11,5,0,0,9,7,10,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step49920 : Forces 14 118 12 [1,3,0,5,11,0,9,7,10,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step88220 : Forces 14 118 13 [1,3,0,5,0,11,9,7,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step88221 : Forces 14 118 13 [1,3,12,5,0,11,9,7,10,0,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step88222 : Forces 14 118 13 [1,3,0,5,12,11,9,7,10,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step133595 : Forces 14 118 14 [1,3,0,5,0,11,9,7,10,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133596 : Forces 14 118 14 [1,3,13,5,0,11,9,7,10,12,0,6,2] [] Required := by
  refine collision 0 4 8 10 22 ?_
  decide +kernel

theorem step133597 : Forces 14 118 14 [1,3,0,5,13,11,9,7,10,12,0,6,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step133598 : Forces 14 118 14 [1,3,0,5,0,11,9,7,10,12,13,6,2] [] Required := by
  refine priced 10002 [(227,p 0x26414834618830c2),(228,p 0x2239482c518820c2),(909,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step88223 : Forces 14 118 13 [1,3,0,5,0,11,9,7,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step133595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133596⟩, True.intro⟩, step133597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88224 : Forces 14 118 13 [1,3,0,5,0,11,9,7,10,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step49921 : Forces 14 118 12 [1,3,0,5,0,11,9,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step88220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88221⟩, True.intro⟩, step88222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88223⟩, step88224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88225 : Forces 14 118 13 [1,3,0,5,0,0,9,7,10,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step88226 : Forces 14 118 13 [1,3,12,5,0,0,9,7,10,11,0,6,2] [] Required := by
  refine collision 0 4 8 10 21 ?_
  decide +kernel

theorem step88227 : Forces 14 118 13 [1,3,0,5,12,0,9,7,10,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step88228 : Forces 14 118 13 [1,3,0,5,0,12,9,7,10,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step88229 : Forces 14 118 13 [1,3,0,5,0,0,9,7,10,11,12,6,2] [] Required := by
  refine priced 8 [(1,p 0x9a231482c518820c2)] ?_
  decide +kernel

theorem step49922 : Forces 14 118 12 [1,3,0,5,0,0,9,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step88225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88226⟩, True.intro⟩, step88227⟩, step88228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49923 : Forces 14 118 12 [1,3,0,5,0,0,9,7,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step27038 : Forces 14 118 11 [1,3,0,5,0,0,9,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step49918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49919⟩, True.intro⟩, step49920⟩, step49921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49922⟩, step49923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49924 : Forces 14 118 12 [1,3,0,5,0,0,9,7,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step49925 : Forces 14 118 12 [1,3,11,5,0,0,9,7,0,10,0,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step49926 : Forces 14 118 12 [1,3,0,5,11,0,9,7,0,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step88230 : Forces 14 118 13 [1,3,0,5,0,11,9,7,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88231 : Forces 14 118 13 [1,3,12,5,0,11,9,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step133599 : Forces 14 118 14 [1,3,0,5,12,11,9,7,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step133600 : Forces 14 118 14 [1,3,13,5,12,11,9,7,0,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step133601 : Forces 14 118 14 [1,3,0,5,12,11,9,7,13,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step133602 : Forces 14 118 14 [1,3,0,5,12,11,9,7,0,10,13,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step88232 : Forces 14 118 13 [1,3,0,5,12,11,9,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step133599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133601⟩, True.intro⟩, step133602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133603 : Forces 14 118 14 [1,3,0,5,0,11,9,7,12,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133604 : Forces 14 118 14 [1,3,13,5,0,11,9,7,12,10,0,6,2] [] Required := by
  refine collision 0 4 8 10 22 ?_
  decide +kernel

theorem step133605 : Forces 14 118 14 [1,3,0,5,13,11,9,7,12,10,0,6,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step133606 : Forces 14 118 14 [1,3,0,5,0,11,9,7,12,10,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step88233 : Forces 14 118 13 [1,3,0,5,0,11,9,7,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step133603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133604⟩, True.intro⟩, step133605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88234 : Forces 14 118 13 [1,3,0,5,0,11,9,7,0,10,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step49927 : Forces 14 118 12 [1,3,0,5,0,11,9,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step88230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88231⟩, True.intro⟩, step88232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88233⟩, True.intro⟩, step88234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88235 : Forces 14 118 13 [1,3,0,5,0,0,9,7,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step88236 : Forces 14 118 13 [1,3,12,5,0,0,9,7,11,10,0,6,2] [] Required := by
  refine collision 0 4 8 10 21 ?_
  decide +kernel

theorem step88237 : Forces 14 118 13 [1,3,0,5,12,0,9,7,11,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step88238 : Forces 14 118 13 [1,3,0,5,0,12,9,7,11,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step88239 : Forces 14 118 13 [1,3,0,5,0,0,9,7,11,10,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step49928 : Forces 14 118 12 [1,3,0,5,0,0,9,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step88235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88236⟩, True.intro⟩, step88237⟩, step88238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88240 : Forces 14 118 13 [1,3,0,5,0,0,9,7,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step88241 : Forces 14 118 13 [1,3,12,5,0,0,9,7,0,10,11,6,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step88242 : Forces 14 118 13 [1,3,0,5,12,0,9,7,0,10,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step88243 : Forces 14 118 13 [1,3,0,5,0,12,9,7,0,10,11,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step88244 : Forces 14 118 13 [1,3,0,5,0,0,9,7,12,10,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step49929 : Forces 14 118 12 [1,3,0,5,0,0,9,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step88240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88241⟩, True.intro⟩, step88242⟩, step88243⟩, True.intro⟩, True.intro⟩, step88244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27039 : Forces 14 118 11 [1,3,0,5,0,0,9,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step49924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49925⟩, True.intro⟩, step49926⟩, step49927⟩, True.intro⟩, True.intro⟩, step49928⟩, True.intro⟩, step49929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27040 : Forces 14 118 11 [1,3,0,5,0,0,9,7,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step14094 : Forces 14 118 10 [1,3,0,5,0,0,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step27034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27035⟩, True.intro⟩, step27036⟩, step27037⟩, True.intro⟩, True.intro⟩, step27038⟩, step27039⟩, step27040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27041 : Forces 14 118 11 [1,3,0,5,0,0,0,7,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step27042 : Forces 14 118 11 [1,3,10,5,0,0,0,7,9,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xdaa529229482689a2948),(2,p 0xdaa529229482269a2948)] ?_
  decide +kernel

theorem step49930 : Forces 14 118 12 [1,3,0,5,10,0,0,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step49931 : Forces 14 118 12 [1,3,11,5,10,0,0,7,9,0,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step49932 : Forces 14 118 12 [1,3,0,5,10,11,0,7,9,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step88245 : Forces 14 118 13 [1,3,0,5,10,0,11,7,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step88246 : Forces 14 118 13 [1,3,12,5,10,0,11,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step88247 : Forces 14 118 13 [1,3,0,5,10,12,11,7,9,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step88248 : Forces 14 118 13 [1,3,0,5,10,0,11,7,9,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step88249 : Forces 14 118 13 [1,3,0,5,10,0,11,7,9,0,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step49933 : Forces 14 118 12 [1,3,0,5,10,0,11,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step88245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88246⟩, True.intro⟩, True.intro⟩, step88247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88248⟩, step88249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49934 : Forces 14 118 12 [1,3,0,5,10,0,0,7,9,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step88250 : Forces 14 118 13 [1,3,0,5,10,0,0,7,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step88251 : Forces 14 118 13 [1,3,12,5,10,0,0,7,9,0,11,6,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step88252 : Forces 14 118 13 [1,3,0,5,10,12,0,7,9,0,11,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step88253 : Forces 14 118 13 [1,3,0,5,10,0,12,7,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step88254 : Forces 14 118 13 [1,3,0,5,10,0,0,7,9,12,11,6,2] [] Required := by
  refine priced 10001 [(417,p 0x154c8314418834518828c2),(416,p 0x134c731439882c418820c2),(417,p 0x1344631431882c418820c2)] ?_
  decide +kernel

theorem step49935 : Forces 14 118 12 [1,3,0,5,10,0,0,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step88250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88251⟩, True.intro⟩, True.intro⟩, step88252⟩, step88253⟩, True.intro⟩, True.intro⟩, step88254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27043 : Forces 14 118 11 [1,3,0,5,10,0,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step49930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49931⟩, True.intro⟩, True.intro⟩, step49932⟩, step49933⟩, True.intro⟩, True.intro⟩, step49934⟩, step49935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49936 : Forces 14 118 12 [1,3,0,5,0,10,0,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step49937 : Forces 14 118 12 [1,3,11,5,0,10,0,7,9,0,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step49938 : Forces 14 118 12 [1,3,0,5,11,10,0,7,9,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step88255 : Forces 14 118 13 [1,3,0,5,0,10,11,7,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step88256 : Forces 14 118 13 [1,3,12,5,0,10,11,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step88257 : Forces 14 118 13 [1,3,0,5,12,10,11,7,9,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step88258 : Forces 14 118 13 [1,3,0,5,0,10,11,7,9,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step88259 : Forces 14 118 13 [1,3,0,5,0,10,11,7,9,0,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step49939 : Forces 14 118 12 [1,3,0,5,0,10,11,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step88255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88256⟩, True.intro⟩, step88257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88258⟩, step88259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88260 : Forces 14 118 13 [1,3,0,5,0,10,0,7,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step88261 : Forces 14 118 13 [1,3,12,5,0,10,0,7,9,11,0,6,2] [] Required := by
  refine collision 1 4 8 10 20 ?_
  decide +kernel

theorem step88262 : Forces 14 118 13 [1,3,0,5,12,10,0,7,9,11,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step133607 : Forces 14 118 14 [1,3,0,5,0,10,12,7,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133608 : Forces 14 118 14 [1,3,13,5,0,10,12,7,9,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step133609 : Forces 14 118 14 [1,3,0,5,13,10,12,7,9,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step133610 : Forces 14 118 14 [1,3,0,5,0,10,12,7,9,11,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step88263 : Forces 14 118 13 [1,3,0,5,0,10,12,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step133607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133608⟩, True.intro⟩, step133609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88264 : Forces 14 118 13 [1,3,0,5,0,10,0,7,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step49940 : Forces 14 118 12 [1,3,0,5,0,10,0,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step88260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88261⟩, True.intro⟩, step88262⟩, True.intro⟩, step88263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88265 : Forces 14 118 13 [1,3,0,5,0,10,0,7,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step88266 : Forces 14 118 13 [1,3,12,5,0,10,0,7,9,0,11,6,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step88267 : Forces 14 118 13 [1,3,0,5,12,10,0,7,9,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step88268 : Forces 14 118 13 [1,3,0,5,0,10,12,7,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step88269 : Forces 14 118 13 [1,3,0,5,0,10,0,7,9,12,11,6,2] [] Required := by
  refine priced 10000 [(175,p 0x1524e622414834518828c2),(351,p 0x1524e622394834518828c2),(176,p 0x1324e61e39482c518828c2),(351,p 0x1320e61e314824418820c2),(175,p 0x1320e61a314824418820c2),(176,p 0x39ce)] ?_
  decide +kernel

theorem step49941 : Forces 14 118 12 [1,3,0,5,0,10,0,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step88265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88266⟩, True.intro⟩, step88267⟩, True.intro⟩, step88268⟩, True.intro⟩, True.intro⟩, step88269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27044 : Forces 14 118 11 [1,3,0,5,0,10,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step49936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49937⟩, True.intro⟩, step49938⟩, True.intro⟩, step49939⟩, True.intro⟩, True.intro⟩, step49940⟩, step49941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49942 : Forces 14 118 12 [1,3,0,5,0,0,10,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step49943 : Forces 14 118 12 [1,3,11,5,0,0,10,7,9,0,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step49944 : Forces 14 118 12 [1,3,0,5,11,0,10,7,9,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step88270 : Forces 14 118 13 [1,3,0,5,0,11,10,7,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step88271 : Forces 14 118 13 [1,3,12,5,0,11,10,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step88272 : Forces 14 118 13 [1,3,0,5,12,11,10,7,9,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step88273 : Forces 14 118 13 [1,3,0,5,0,11,10,7,9,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step133611 : Forces 14 118 14 [1,3,0,5,0,11,10,7,9,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133612 : Forces 14 118 14 [1,3,13,5,0,11,10,7,9,0,12,6,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step133613 : Forces 14 118 14 [1,3,0,5,13,11,10,7,9,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step133614 : Forces 14 118 14 [1,3,0,5,0,11,10,7,9,13,12,6,2] [] Required := by
  refine priced 10002 [(227,p 0x26414834618830c2),(228,p 0x2239482c518820c2),(909,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step88274 : Forces 14 118 13 [1,3,0,5,0,11,10,7,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step133611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133612⟩, True.intro⟩, step133613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49945 : Forces 14 118 12 [1,3,0,5,0,11,10,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step88270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88271⟩, True.intro⟩, step88272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88273⟩, step88274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88275 : Forces 14 118 13 [1,3,0,5,0,0,10,7,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step88276 : Forces 14 118 13 [1,3,12,5,0,0,10,7,9,11,0,6,2] [] Required := by
  refine collision 1 4 8 10 20 ?_
  decide +kernel

theorem step88277 : Forces 14 118 13 [1,3,0,5,12,0,10,7,9,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step133615 : Forces 14 118 14 [1,3,0,5,0,12,10,7,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133616 : Forces 14 118 14 [1,3,13,5,0,12,10,7,9,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step133617 : Forces 14 118 14 [1,3,0,5,13,12,10,7,9,11,0,6,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a46ad034518828c2),(2,p 0x6cd5a862d22c518828c2)] ?_
  decide +kernel

theorem step133618 : Forces 14 118 14 [1,3,0,5,0,12,10,7,9,11,13,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step88278 : Forces 14 118 13 [1,3,0,5,0,12,10,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step133615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133616⟩, True.intro⟩, step133617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88279 : Forces 14 118 13 [1,3,0,5,0,0,10,7,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step49946 : Forces 14 118 12 [1,3,0,5,0,0,10,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step88275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88276⟩, True.intro⟩, step88277⟩, step88278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49947 : Forces 14 118 12 [1,3,0,5,0,0,10,7,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step27045 : Forces 14 118 11 [1,3,0,5,0,0,10,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step49942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49943⟩, True.intro⟩, step49944⟩, step49945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49946⟩, step49947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49948 : Forces 14 118 12 [1,3,0,5,0,0,0,7,9,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step49949 : Forces 14 118 12 [1,3,11,5,0,0,0,7,9,10,0,6,2] [] Required := by
  refine collision 1 4 8 10 19 ?_
  decide +kernel

theorem step49950 : Forces 14 118 12 [1,3,0,5,11,0,0,7,9,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step88280 : Forces 14 118 13 [1,3,0,5,0,11,0,7,9,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step88281 : Forces 14 118 13 [1,3,12,5,0,11,0,7,9,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step88282 : Forces 14 118 13 [1,3,0,5,12,11,0,7,9,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step88283 : Forces 14 118 13 [1,3,0,5,0,11,12,7,9,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step88284 : Forces 14 118 13 [1,3,0,5,0,11,0,7,9,10,12,6,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49951 : Forces 14 118 12 [1,3,0,5,0,11,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step88280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88281⟩, True.intro⟩, step88282⟩, True.intro⟩, step88283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49952 : Forces 14 118 12 [1,3,0,5,0,0,11,7,9,10,0,6,2] [] Required := by
  refine priced 51 [(4,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518828c2),(1,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step49953 : Forces 14 118 12 [1,3,0,5,0,0,0,7,9,10,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step27046 : Forces 14 118 11 [1,3,0,5,0,0,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step49948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49949⟩, True.intro⟩, step49950⟩, step49951⟩, step49952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27047 : Forces 14 118 11 [1,3,0,5,0,0,0,7,9,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step14095 : Forces 14 118 10 [1,3,0,5,0,0,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step27041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27042⟩, True.intro⟩, step27043⟩, step27044⟩, step27045⟩, True.intro⟩, True.intro⟩, step27046⟩, step27047⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
