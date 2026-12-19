import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4929 : Forces 14 118 8 [1,0,0,0,0,0,6,0,4,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49729072689e6962882),(2,p 0x36d94a49525072279a4922082),(2,p 0xd94a51321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21751 : Forces 14 118 10 [1,7,0,0,0,0,6,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step40669 : Forces 14 118 11 [1,7,9,0,0,0,6,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step40670 : Forces 14 118 11 [1,7,9,10,0,0,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40c51852882942),(834,p 0xdaa52924c941c7962948)] ?_
  decide +kernel

theorem step78135 : Forces 14 118 12 [1,7,9,0,10,0,6,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step78136 : Forces 14 118 12 [1,7,9,11,10,0,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xdb66a9254a41c98e62873103186),(834,p 0x36a94a49325071e318a)] ?_
  decide +kernel

theorem step78137 : Forces 14 118 12 [1,7,9,0,10,11,6,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step78138 : Forces 14 118 12 [1,7,9,0,10,0,6,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step78139 : Forces 14 118 12 [1,7,9,0,10,0,6,0,4,11,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0x366ad435692e520e54931478c41852082902),(545,p 0x366ad435692a520e4c831478a41852082902),(364,p 0x366ad435692a520e4c731468a41842082102)] ?_
  decide +kernel

theorem step78140 : Forces 14 118 12 [1,7,9,0,10,0,6,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40671 : Forces 14 118 11 [1,7,9,0,10,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78136⟩, True.intro⟩, step78137⟩, True.intro⟩, step78138⟩, True.intro⟩, step78139⟩, step78140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40672 : Forces 14 118 11 [1,7,9,0,0,10,6,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step40673 : Forces 14 118 11 [1,7,9,0,0,0,6,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step40674 : Forces 14 118 11 [1,7,9,0,0,0,6,0,4,10,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0x6cd5a86ad25ca41caa678c41852082902),(545,p 0x6cd5a86ad254a41c9a278a41852082902),(364,p 0x6cd5a86ad254a41c99e68a41842082102),(182,p 0x1a294a)] ?_
  decide +kernel

theorem step78141 : Forces 14 118 12 [1,7,9,0,0,0,6,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a278c41852082902),(2,p 0x36529254941c89e68841842082102),(2,p 0x52944c841c79a2108)] ?_
  decide +kernel

theorem step78142 : Forces 14 118 12 [1,7,9,11,0,0,6,0,4,0,10,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b35492a4a0e4cf1ca40c51852882942),(334,p 0x1b35492a4a0e4cf18a40a51852882942),(1333,p 0x2e52924c941c79a2948)] ?_
  decide +kernel

theorem step126157 : Forces 14 118 13 [1,7,9,0,11,0,6,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step126158 : Forces 14 118 13 [1,7,9,12,11,0,6,0,4,0,10,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b35492a4a0e4c73143188),(1,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step126159 : Forces 14 118 13 [1,7,9,0,11,12,6,0,4,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step126160 : Forces 14 118 13 [1,7,9,0,11,0,6,12,4,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step126161 : Forces 14 118 13 [1,7,9,0,11,0,6,0,4,12,10,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step78143 : Forces 14 118 12 [1,7,9,0,11,0,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step126157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126158⟩, True.intro⟩, step126159⟩, True.intro⟩, step126160⟩, True.intro⟩, step126161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78144 : Forces 14 118 12 [1,7,9,0,0,11,6,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step78145 : Forces 14 118 12 [1,7,9,0,0,0,6,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step78146 : Forces 14 118 12 [1,7,9,0,0,0,6,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40675 : Forces 14 118 11 [1,7,9,0,0,0,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step78141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78142⟩, step78143⟩, step78144⟩, True.intro⟩, step78145⟩, True.intro⟩, step78146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21752 : Forces 14 118 10 [1,7,9,0,0,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40670⟩, step40671⟩, step40672⟩, True.intro⟩, step40673⟩, True.intro⟩, step40674⟩, step40675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40676 : Forces 14 118 11 [1,7,0,9,0,0,6,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step40677 : Forces 14 118 11 [1,7,10,9,0,0,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40c51852882942),(834,p 0xdaa52924c941c7962948)] ?_
  decide +kernel

theorem step78147 : Forces 14 118 12 [1,7,0,9,10,0,6,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step78148 : Forces 14 118 12 [1,7,11,9,10,0,6,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step78149 : Forces 14 118 12 [1,7,0,9,10,11,6,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step78150 : Forces 14 118 12 [1,7,0,9,10,0,6,11,4,0,0,3,2] [] Required := by
  refine priced 10001 [(286,p 0x36d9aa48b520528e4c931439882c518828c2),(285,p 0x36d9aa48a520528e4c931439882c518828c2),(286,p 0x36d9aa48a520528e4c831439882c518828c2),(572,p 0x6d529491e318a24318818c2)] ?_
  decide +kernel

theorem step78151 : Forces 14 118 12 [1,7,0,9,10,0,6,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step126162 : Forces 14 118 13 [1,7,0,9,10,0,6,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126163 : Forces 14 118 13 [1,7,12,9,10,0,6,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step126164 : Forces 14 118 13 [1,7,0,9,10,12,6,0,4,0,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step126165 : Forces 14 118 13 [1,7,0,9,10,0,6,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step126166 : Forces 14 118 13 [1,7,0,9,10,0,6,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step78152 : Forces 14 118 12 [1,7,0,9,10,0,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step126162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126163⟩, True.intro⟩, True.intro⟩, step126164⟩, True.intro⟩, step126165⟩, True.intro⟩, step126166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40678 : Forces 14 118 11 [1,7,0,9,10,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78148⟩, True.intro⟩, True.intro⟩, step78149⟩, True.intro⟩, step78150⟩, True.intro⟩, step78151⟩, step78152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78153 : Forces 14 118 12 [1,7,0,9,0,10,6,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step126167 : Forces 14 118 13 [1,7,11,9,0,10,6,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step126168 : Forces 14 118 13 [1,7,11,9,12,10,6,0,4,0,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step126169 : Forces 14 118 13 [1,7,11,9,0,10,6,12,4,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step126170 : Forces 14 118 13 [1,7,11,9,0,10,6,0,4,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step157384 : Forces 14 118 14 [1,7,11,9,0,10,6,0,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step157385 : Forces 14 118 14 [1,7,11,9,13,10,6,0,4,0,12,3,2] [] Required := by
  refine priced 10000 [(769,p 0x366a9254941c4a0c),(1539,p 0x15294926420e)] ?_
  decide +kernel

theorem step157386 : Forces 14 118 14 [1,7,11,9,0,10,6,13,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step157387 : Forces 14 118 14 [1,7,11,9,0,10,6,0,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step126171 : Forces 14 118 13 [1,7,11,9,0,10,6,0,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step157384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157385⟩, True.intro⟩, True.intro⟩, step157386⟩, True.intro⟩, step157387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78154 : Forces 14 118 12 [1,7,11,9,0,10,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126168⟩, True.intro⟩, True.intro⟩, step126169⟩, True.intro⟩, step126170⟩, step126171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78155 : Forces 14 118 12 [1,7,0,9,11,10,6,0,4,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step126172 : Forces 14 118 13 [1,7,0,9,0,10,6,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step126173 : Forces 14 118 13 [1,7,12,9,0,10,6,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step126174 : Forces 14 118 13 [1,7,0,9,12,10,6,11,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step126175 : Forces 14 118 13 [1,7,0,9,0,10,6,11,4,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step126176 : Forces 14 118 13 [1,7,0,9,0,10,6,11,4,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step78156 : Forces 14 118 12 [1,7,0,9,0,10,6,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126173⟩, True.intro⟩, step126174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126175⟩, step126176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78157 : Forces 14 118 12 [1,7,0,9,0,10,6,0,4,11,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step78158 : Forces 14 118 12 [1,7,0,9,0,10,6,0,4,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step40679 : Forces 14 118 11 [1,7,0,9,0,10,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78154⟩, True.intro⟩, step78155⟩, True.intro⟩, True.intro⟩, step78156⟩, True.intro⟩, step78157⟩, step78158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40680 : Forces 14 118 11 [1,7,0,9,0,0,6,10,4,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0x6db35491aa40d51caa649483c618830c2),(953,p 0x1b54a524796294824318818c2)] ?_
  decide +kernel

theorem step40681 : Forces 14 118 11 [1,7,0,9,0,0,6,0,4,10,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad254a41caa239482c518828c2),(2,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e31482c418820c2)] ?_
  decide +kernel

theorem step78159 : Forces 14 118 12 [1,7,0,9,0,0,6,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step78160 : Forces 14 118 12 [1,7,11,9,0,0,6,0,4,0,10,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b35492a4a0e4cf1ca40c51852882942),(334,p 0x1b35492a4a0e4cf18a40a51852882942),(1333,p 0x2e52924c941c79a2948)] ?_
  decide +kernel

theorem step126177 : Forces 14 118 13 [1,7,0,9,11,0,6,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126178 : Forces 14 118 13 [1,7,12,9,11,0,6,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step172223 : Forces 14 118 15 [1,7,0,9,11,12,6,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step172224 : Forces 14 118 15 [1,7,14,9,11,12,6,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step172225 : Forces 14 118 15 [1,7,0,9,11,12,6,14,4,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step172226 : Forces 14 118 15 [1,7,0,9,11,12,6,0,4,14,10,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step157388 : Forces 14 118 14 [1,7,0,9,11,12,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172225⟩, True.intro⟩, step172226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126179 : Forces 14 118 13 [1,7,0,9,11,12,6,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157388
  decide +kernel

theorem step172227 : Forces 14 118 15 [1,7,0,9,11,0,6,12,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step172228 : Forces 14 118 15 [1,7,14,9,11,0,6,12,4,0,10,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step172229 : Forces 14 118 15 [1,7,0,9,11,14,6,12,4,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step172230 : Forces 14 118 15 [1,7,0,9,11,0,6,12,4,14,10,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step157389 : Forces 14 118 14 [1,7,0,9,11,0,6,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172228⟩, True.intro⟩, True.intro⟩, step172229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126180 : Forces 14 118 13 [1,7,0,9,11,0,6,12,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157389
  decide +kernel

theorem step126181 : Forces 14 118 13 [1,7,0,9,11,0,6,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step78161 : Forces 14 118 12 [1,7,0,9,11,0,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step126177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126178⟩, True.intro⟩, True.intro⟩, step126179⟩, True.intro⟩, step126180⟩, True.intro⟩, step126181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126182 : Forces 14 118 13 [1,7,0,9,0,11,6,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step172231 : Forces 14 118 15 [1,7,12,9,0,11,6,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step184509 : Forces 14 118 17 [1,7,12,9,14,11,6,0,4,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step184510 : Forces 14 118 17 [1,7,12,9,14,11,6,16,4,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step184511 : Forces 14 118 17 [1,7,12,9,14,11,6,0,4,16,10,3,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step180123 : Forces 14 118 16 [1,7,12,9,14,11,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step184509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184510⟩, True.intro⟩, step184511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172232 : Forces 14 118 15 [1,7,12,9,14,11,6,0,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step180123
  decide +kernel

theorem step172233 : Forces 14 118 15 [1,7,12,9,0,11,6,14,4,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step172234 : Forces 14 118 15 [1,7,12,9,0,11,6,0,4,14,10,3,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step157390 : Forces 14 118 14 [1,7,12,9,0,11,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172232⟩, True.intro⟩, True.intro⟩, step172233⟩, True.intro⟩, step172234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126183 : Forces 14 118 13 [1,7,12,9,0,11,6,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157390
  decide +kernel

theorem step172235 : Forces 14 118 15 [1,7,0,9,12,11,6,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step172236 : Forces 14 118 15 [1,7,14,9,12,11,6,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step184512 : Forces 14 118 17 [1,7,0,9,12,11,6,14,4,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184513 : Forces 14 118 17 [1,7,16,9,12,11,6,14,4,0,10,3,2] [] Required := by
  refine collision 0 3 6 9 24 ?_
  decide +kernel

theorem step184514 : Forces 14 118 17 [1,7,0,9,12,11,6,14,4,16,10,3,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step180124 : Forces 14 118 16 [1,7,0,9,12,11,6,14,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step184512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172237 : Forces 14 118 15 [1,7,0,9,12,11,6,14,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step180124
  decide +kernel

theorem step172238 : Forces 14 118 15 [1,7,0,9,12,11,6,0,4,14,10,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step157391 : Forces 14 118 14 [1,7,0,9,12,11,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172237⟩, True.intro⟩, step172238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126184 : Forces 14 118 13 [1,7,0,9,12,11,6,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157391
  decide +kernel

theorem step126185 : Forces 14 118 13 [1,7,0,9,0,11,6,12,4,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x366a9229481e39482c418820c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step126186 : Forces 14 118 13 [1,7,0,9,0,11,6,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step78162 : Forces 14 118 12 [1,7,0,9,0,11,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step126182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126183⟩, True.intro⟩, step126184⟩, True.intro⟩, True.intro⟩, step126185⟩, True.intro⟩, step126186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78163 : Forces 14 118 12 [1,7,0,9,0,0,6,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step78164 : Forces 14 118 12 [1,7,0,9,0,0,6,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40682 : Forces 14 118 11 [1,7,0,9,0,0,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step78159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78160⟩, True.intro⟩, step78161⟩, step78162⟩, True.intro⟩, step78163⟩, True.intro⟩, step78164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21753 : Forces 14 118 10 [1,7,0,9,0,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40677⟩, True.intro⟩, step40678⟩, step40679⟩, True.intro⟩, step40680⟩, True.intro⟩, step40681⟩, step40682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40683 : Forces 14 118 11 [1,7,0,0,9,0,6,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step78165 : Forces 14 118 12 [1,7,10,0,9,0,6,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step78166 : Forces 14 118 12 [1,7,10,11,9,0,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xdb66a9254a41c98e62873103186),(834,p 0x36a94a49325071e318a)] ?_
  decide +kernel

theorem step78167 : Forces 14 118 12 [1,7,10,0,9,11,6,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step78168 : Forces 14 118 12 [1,7,10,0,9,0,6,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step78169 : Forces 14 118 12 [1,7,10,0,9,0,6,0,4,11,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0x366ad435692e520e54931478c41852082902),(545,p 0x366ad435692a520e4c831478a41852082902),(364,p 0x366ad435692a520e4c731468a41842082102)] ?_
  decide +kernel

theorem step126187 : Forces 14 118 13 [1,7,10,0,9,0,6,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step126188 : Forces 14 118 13 [1,7,10,12,9,0,6,0,4,0,11,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b35492a4a0e4c73143988),(1,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step126189 : Forces 14 118 13 [1,7,10,0,9,12,6,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step126190 : Forces 14 118 13 [1,7,10,0,9,0,6,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step126191 : Forces 14 118 13 [1,7,10,0,9,0,6,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step78170 : Forces 14 118 12 [1,7,10,0,9,0,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step126187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126188⟩, True.intro⟩, step126189⟩, True.intro⟩, step126190⟩, True.intro⟩, step126191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40684 : Forces 14 118 11 [1,7,10,0,9,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78166⟩, True.intro⟩, step78167⟩, True.intro⟩, step78168⟩, True.intro⟩, step78169⟩, step78170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78171 : Forces 14 118 12 [1,7,0,10,9,0,6,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step78172 : Forces 14 118 12 [1,7,11,10,9,0,6,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step78173 : Forces 14 118 12 [1,7,0,10,9,11,6,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step78174 : Forces 14 118 12 [1,7,0,10,9,0,6,11,4,0,0,3,2] [] Required := by
  refine priced 10001 [(286,p 0x36d9aa48b520528e4c931439882c518828c2),(285,p 0x36d9aa48a520528e4c931439882c518828c2),(286,p 0x36d9aa48a520528e4c831439882c518828c2),(572,p 0x6d529491e318a24318818c2)] ?_
  decide +kernel

theorem step78175 : Forces 14 118 12 [1,7,0,10,9,0,6,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step126192 : Forces 14 118 13 [1,7,0,10,9,0,6,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126193 : Forces 14 118 13 [1,7,12,10,9,0,6,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step126194 : Forces 14 118 13 [1,7,0,10,9,12,6,0,4,0,11,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd524a9483894184a0a34518828c2),(527,p 0x6cd524a9283894184a0a2c518828c2)] ?_
  decide +kernel

theorem step126195 : Forces 14 118 13 [1,7,0,10,9,0,6,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step126196 : Forces 14 118 13 [1,7,0,10,9,0,6,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step78176 : Forces 14 118 12 [1,7,0,10,9,0,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step126192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126193⟩, True.intro⟩, True.intro⟩, step126194⟩, True.intro⟩, step126195⟩, True.intro⟩, step126196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40685 : Forces 14 118 11 [1,7,0,10,9,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78172⟩, True.intro⟩, True.intro⟩, step78173⟩, True.intro⟩, step78174⟩, True.intro⟩, step78175⟩, step78176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78177 : Forces 14 118 12 [1,7,0,0,9,10,6,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step78178 : Forces 14 118 12 [1,7,11,0,9,10,6,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step78179 : Forces 14 118 12 [1,7,0,11,9,10,6,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step78180 : Forces 14 118 12 [1,7,0,0,9,10,6,11,4,0,0,3,2] [] Required := by
  refine priced 9998 [(86,p 0x1b6cd5246a902d4714a3133c618830c2),(345,p 0x1b6cd5246a902d4714a30f34518828c2),(86,p 0x1b6cd5246a90294714a30f34518828c2),(86,p 0x6d5294914a40b24418818c2),(1035,p 0x36a94a48b24318818c2)] ?_
  decide +kernel

theorem step78181 : Forces 14 118 12 [1,7,0,0,9,10,6,0,4,11,0,3,2] [] Required := by
  refine priced 9997 [(241,p 0x366ad435692e520e290612828f34518828c2),(361,p 0x366ad435692a520e250610828f34518828c2),(482,p 0x1b356a1ab495290712830d2c418820c2)] ?_
  decide +kernel

theorem step78182 : Forces 14 118 12 [1,7,0,0,9,10,6,0,4,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step40686 : Forces 14 118 11 [1,7,0,0,9,10,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78178⟩, step78179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78180⟩, True.intro⟩, step78181⟩, step78182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40687 : Forces 14 118 11 [1,7,0,0,9,0,6,10,4,0,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x6db35491aa40a51c992628f34518828c2),(357,p 0x6db354916a40a51c992628f34518828c2),(715,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step40688 : Forces 14 118 11 [1,7,0,0,9,0,6,0,4,10,0,3,2] [] Required := by
  refine priced 9997 [(120,p 0x6cd5a86ad264a41ca92628f34518828c2),(482,p 0x6cd5a86ad254a41c990628f2c518828c2),(241,p 0x6cd5a86ad254a41c990628d2c518828c2),(241,p 0x6cd5a86ad254a41c98e628d2c418820c2),(603,p 0x631818c6)] ?_
  decide +kernel

theorem step78183 : Forces 14 118 12 [1,7,0,0,9,0,6,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step126197 : Forces 14 118 13 [1,7,11,0,9,0,6,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step126198 : Forces 14 118 13 [1,7,11,12,9,0,6,0,4,0,10,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b35492a4a0e4c73143988),(1,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step126199 : Forces 14 118 13 [1,7,11,0,9,12,6,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step126200 : Forces 14 118 13 [1,7,11,0,9,0,6,12,4,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step126201 : Forces 14 118 13 [1,7,11,0,9,0,6,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step78184 : Forces 14 118 12 [1,7,11,0,9,0,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step126197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126198⟩, True.intro⟩, step126199⟩, True.intro⟩, step126200⟩, True.intro⟩, step126201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126202 : Forces 14 118 13 [1,7,0,11,9,0,6,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126203 : Forces 14 118 13 [1,7,12,11,9,0,6,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step172239 : Forces 14 118 15 [1,7,0,11,9,12,6,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step172240 : Forces 14 118 15 [1,7,14,11,9,12,6,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step172241 : Forces 14 118 15 [1,7,0,11,9,12,6,14,4,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step172242 : Forces 14 118 15 [1,7,0,11,9,12,6,0,4,14,10,3,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step157392 : Forces 14 118 14 [1,7,0,11,9,12,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172241⟩, True.intro⟩, step172242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126204 : Forces 14 118 13 [1,7,0,11,9,12,6,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157392
  decide +kernel

theorem step126205 : Forces 14 118 13 [1,7,0,11,9,0,6,12,4,0,10,3,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48b520528e4c931439882c518828c2),(1,p 0x1529491e318a24318818c2)] ?_
  decide +kernel

theorem step126206 : Forces 14 118 13 [1,7,0,11,9,0,6,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step78185 : Forces 14 118 12 [1,7,0,11,9,0,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step126202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126203⟩, True.intro⟩, True.intro⟩, step126204⟩, True.intro⟩, step126205⟩, True.intro⟩, step126206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126207 : Forces 14 118 13 [1,7,0,0,9,11,6,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step126208 : Forces 14 118 13 [1,7,12,0,9,11,6,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step172243 : Forces 14 118 15 [1,7,0,12,9,11,6,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step172244 : Forces 14 118 15 [1,7,14,12,9,11,6,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step172245 : Forces 14 118 15 [1,7,0,12,9,11,6,14,4,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step172246 : Forces 14 118 15 [1,7,0,12,9,11,6,0,4,14,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xb948389418420a34518828c2),(2,p 0x54941c420c24418820c2),(2,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step157393 : Forces 14 118 14 [1,7,0,12,9,11,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172245⟩, True.intro⟩, step172246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126209 : Forces 14 118 13 [1,7,0,12,9,11,6,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157393
  decide +kernel

theorem step126210 : Forces 14 118 13 [1,7,0,0,9,11,6,12,4,0,10,3,2] [] Required := by
  refine priced 2 [(2,p 0x294a1218c6)] ?_
  decide +kernel

theorem step126211 : Forces 14 118 13 [1,7,0,0,9,11,6,0,4,12,10,3,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step78186 : Forces 14 118 12 [1,7,0,0,9,11,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step126207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126208⟩, step126209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126210⟩, True.intro⟩, step126211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78187 : Forces 14 118 12 [1,7,0,0,9,0,6,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step78188 : Forces 14 118 12 [1,7,0,0,9,0,6,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40689 : Forces 14 118 11 [1,7,0,0,9,0,6,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step78183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78184⟩, step78185⟩, True.intro⟩, step78186⟩, True.intro⟩, step78187⟩, True.intro⟩, step78188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21754 : Forces 14 118 10 [1,7,0,0,9,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40684⟩, step40685⟩, True.intro⟩, step40686⟩, True.intro⟩, step40687⟩, True.intro⟩, step40688⟩, step40689⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
