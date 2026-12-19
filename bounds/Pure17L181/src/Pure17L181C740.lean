import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step84418 : Forces 17 181 15 [1,3,8,0,13,0,9,0,10,0,6,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e54931478c41862083102),(4,p 0x10c30a0c59b31492e5a0e54831478c41862083102),(12,p 0x10c309cc59b31492e520e4c831478c41852082902),(8,p 0x10c2d98c5992d492a4a0e44731458841842082102),(4,p 0x10b6c98c597294922420e3c63142108),(2,p 0x10b66318294a1084063182108)] ?_
  decide +kernel

theorem step84419 : Forces 17 181 15 [1,3,8,14,13,0,9,0,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x86185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x21861398b3662925ca41c99062873103186),(8,p 0x8616cc62cc96a495250722398a),(4,p 0x85b64c62cb94a49121071e318a),(2,p 0x85b318c14a508420318c)] ?_
  decide +kernel

theorem step104608 : Forces 17 181 16 [1,3,8,0,13,14,9,0,10,0,6,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d0714830941478c41862083102),(4,p 0x86185062cd98a4972d0714830841478c41862083102),(12,p 0x86184e62cd98a497290712830841478c41852082902),(8,p 0x430b6631664b524a92838841858841842082102),(4,p 0x216d9318b2e529244841c2108),(2,p 0x85b318c14a5084202108)] ?_
  decide +kernel

theorem step104609 : Forces 17 181 16 [1,3,8,15,13,14,9,0,10,0,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step132224 : Forces 17 181 17 [1,3,8,0,13,14,9,15,10,0,6,0,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x21861418b366292314816a38a51878c41862083102),(4,p 0x21861418b3662922d4816a38a51878c41862083102),(12,p 0x10c309cc59b314916a40a51c78c41852082902),(8,p 0x8616cc62cc96a48a52058841842082102),(4,p 0x42db263165ca5242108),(2,p 0x42d98c60a5282108)] ?_
  decide +kernel

theorem step132225 : Forces 17 181 17 [1,3,8,16,13,14,9,15,10,0,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step132226 : Forces 17 181 17 [1,3,8,0,13,14,9,15,10,16,6,0,0,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x86185062c7314358918c40c61c88e41872083902),(1177,p 0x3a6b5a)] ?_
  decide +kernel

theorem step132227 : Forces 17 181 17 [1,3,8,0,13,14,9,15,10,0,6,16,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x10c2835841ab366292314816a38a51878c41862083102)] ?_
  decide +kernel

theorem step132228 : Forces 17 181 17 [1,3,8,0,13,14,9,15,10,0,6,0,16,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0e6a1418b366a92314816a38b51878e41872083902),(1,p 0x1ce70c6305294)] ?_
  decide +kernel

theorem step132229 : Forces 17 181 17 [1,3,8,0,13,14,9,15,10,0,6,0,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step104610 : Forces 17 181 16 [1,3,8,0,13,14,9,15,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step132224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132226⟩, True.intro⟩, step132227⟩, step132228⟩, step132229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104611 : Forces 17 181 16 [1,3,8,0,13,14,9,0,10,15,6,0,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430c28316398a1ac4992d0716830941478e41872083902),(1,p 0x74d6b44210)] ?_
  decide +kernel

theorem step104612 : Forces 17 181 16 [1,3,8,0,13,14,9,0,10,0,6,15,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(2,p 0xe9ad68a5284210)] ?_
  decide +kernel

theorem step132230 : Forces 17 181 17 [1,3,8,0,13,14,9,0,10,0,6,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a4992d0714830941478c41862083102),(4,p 0x42839a85062cd98a4972d0714830841478c41862083102),(12,p 0x42839a84e62cd98a497290712830841478c41852082902),(8,p 0x2141cd36631664b524a92838841858841842082102),(4,p 0x20e719318b2e529244841c2108),(2,p 0x839c318c14a5084202108)] ?_
  decide +kernel

theorem step132231 : Forces 17 181 17 [1,3,8,16,13,14,9,0,10,0,6,0,15,0,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step132232 : Forces 17 181 17 [1,3,8,0,13,14,9,16,10,0,6,0,15,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0e6a1418b366a92314816a38b51878e41872083902),(1,p 0x1ce70c6305294)] ?_
  decide +kernel

theorem step132233 : Forces 17 181 17 [1,3,8,0,13,14,9,0,10,16,6,0,15,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141cd428316398a1ac4992d0716830941478e41872083902),(1,p 0xe7384210)] ?_
  decide +kernel

theorem step132234 : Forces 17 181 17 [1,3,8,0,13,14,9,0,10,0,6,16,15,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141cd20e61072cd9aa4992d0712830941478e41862083102),(715,p 0xe7385294)] ?_
  decide +kernel

theorem step132235 : Forces 17 181 17 [1,3,8,0,13,14,9,0,10,0,6,0,15,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step104613 : Forces 17 181 16 [1,3,8,0,13,14,9,0,10,0,6,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step132230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132232⟩, True.intro⟩, step132233⟩, True.intro⟩, step132234⟩, True.intro⟩, step132235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132236 : Forces 17 181 17 [1,3,8,0,13,14,9,0,10,0,6,0,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d0714830941478c41862083102),(4,p 0x2185062cd98a4972d0714830841478c41862083102),(12,p 0x2184e62cd98a497290712830841478c41852082902),(8,p 0x10b6631664b524a92838841858841842082102),(4,p 0x6d9318b2e529244841c2108),(2,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step132237 : Forces 17 181 17 [1,3,8,16,13,14,9,0,10,0,6,0,0,15,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step157755 : Forces 17 181 18 [1,3,8,0,13,14,9,16,10,0,6,0,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b366292314816a38a51878c41862083102),(4,p 0x861418b3662922d4816a38a51878c41862083102),(12,p 0x4309cc59b314916a40a51c78c41852082902),(8,p 0x216cc62cc96a48a52058841842082102),(4,p 0xdb263165ca5242108),(2,p 0xd98c60a5282108)] ?_
  decide +kernel

theorem step157756 : Forces 17 181 18 [1,3,8,17,13,14,9,16,10,0,6,0,0,15,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step157757 : Forces 17 181 18 [1,3,8,0,13,14,9,16,10,17,6,0,0,15,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step157758 : Forces 17 181 18 [1,3,8,0,13,14,9,16,10,0,6,17,0,15,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step157759 : Forces 17 181 18 [1,3,8,0,13,14,9,16,10,0,6,0,17,15,5,2] [] Required := by
  refine collision 5 8 12 16 39 ?_
  decide +kernel

theorem step132238 : Forces 17 181 17 [1,3,8,0,13,14,9,16,10,0,6,0,0,15,5,2] [] Required := by
  refine splitGap ?_ step157755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157757⟩, True.intro⟩, step157758⟩, step157759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132239 : Forces 17 181 17 [1,3,8,0,13,14,9,0,10,16,6,0,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step132240 : Forces 17 181 17 [1,3,8,0,13,14,9,0,10,0,6,16,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step132241 : Forces 17 181 17 [1,3,8,0,13,14,9,0,10,0,6,0,16,15,5,2] [] Required := by
  refine collision 4 7 12 15 36 ?_
  decide +kernel

theorem step104614 : Forces 17 181 16 [1,3,8,0,13,14,9,0,10,0,6,0,0,15,5,2] [] Required := by
  refine splitGap ?_ step132236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132238⟩, True.intro⟩, step132239⟩, True.intro⟩, step132240⟩, step132241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84420 : Forces 17 181 15 [1,3,8,0,13,14,9,0,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step104608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104610⟩, True.intro⟩, step104611⟩, True.intro⟩, step104612⟩, step104613⟩, step104614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104615 : Forces 17 181 16 [1,3,8,0,13,0,9,14,10,0,6,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062cd98a48c5205a8e54931478c41862083102),(4,p 0x86185062cd98a48b5205a8e54831478c41862083102),(12,p 0x86184e62cd98a48b520528e4c831478c41852082902),(8,p 0x430b6631664b524529044731458841842082102),(4,p 0x216d9318b2e52923c63142108),(2,p 0x85b318c14a5063182108)] ?_
  decide +kernel

theorem step104616 : Forces 17 181 16 [1,3,8,15,13,0,9,14,10,0,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step104617 : Forces 17 181 16 [1,3,8,0,13,15,9,14,10,0,6,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step104618 : Forces 17 181 16 [1,3,8,0,13,0,9,14,10,15,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(345,p 0x21861418b1ac50d624631054931478c41862083102),(115,p 0x10c2d9ac58c628631244731468a41852082902),(689,p 0x8616cd62c631444731458a41842082102),(345,p 0x42db263163c63142108)] ?_
  decide +kernel

theorem step104619 : Forces 17 181 16 [1,3,8,0,13,0,9,14,10,0,6,15,0,0,5,2] [] Required := by
  refine priced 9998 [(77,p 0x430a0d6106acd9aa48c5205a8e54931478c41862083102),(77,p 0x430a0d6106acd98a48c5205a8e54931478c41862083102),(538,p 0x430a0d6106acd98a48c5205a8e4c931478c41862083102),(77,p 0x4309cd60d6acc98a48b520528e4c731458a41852082902),(385,p 0x2135ad16a5063182108)] ?_
  decide +kernel

theorem step132242 : Forces 17 181 17 [1,3,8,0,13,0,9,14,10,0,6,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a48c5205a8e54931478c41862083102),(4,p 0x42839a85062cd98a48b5205a8e54831478c41862083102),(12,p 0x42839a84e62cd98a48b520528e4c831478c41852082902),(8,p 0x2141cd36631664b524529044731458841842082102),(4,p 0x20e719318b2e52923c63142108),(2,p 0x839c318c14a5063182108)] ?_
  decide +kernel

theorem step132243 : Forces 17 181 17 [1,3,8,16,13,0,9,14,10,0,6,0,15,0,5,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step157760 : Forces 17 181 18 [1,3,8,0,13,16,9,14,10,0,6,0,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b366292314816a38a51878c41862083102),(4,p 0x10a0e6a1418b3662922d4816a38a51878c41862083102),(12,p 0x85073509cc59b314916a40a51c78c41852082902),(8,p 0x42839a6cc62cc96a48a52058841842082102),(4,p 0x41ce3263165ca5242108),(2,p 0x41ce18c60a5282108)] ?_
  decide +kernel

theorem step157761 : Forces 17 181 18 [1,3,8,17,13,16,9,14,10,0,6,0,15,0,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step157762 : Forces 17 181 18 [1,3,8,0,13,16,9,14,10,17,6,0,15,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step157763 : Forces 17 181 18 [1,3,8,0,13,16,9,14,10,0,6,17,15,0,5,2] [] Required := by
  refine collision 4 7 10 13 38 ?_
  decide +kernel

theorem step157764 : Forces 17 181 18 [1,3,8,0,13,16,9,14,10,0,6,0,15,17,5,2] [] Required := by
  refine collision 7 9 13 16 24 ?_
  decide +kernel

theorem step132244 : Forces 17 181 17 [1,3,8,0,13,16,9,14,10,0,6,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step157760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157762⟩, True.intro⟩, step157763⟩, True.intro⟩, step157764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132245 : Forces 17 181 17 [1,3,8,0,13,0,9,14,10,16,6,0,15,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0e6a1418b1ac50c624631054931478c41862083102),(2,p 0x42839a6cd62c631444731458a41842082102),(1,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step132246 : Forces 17 181 17 [1,3,8,0,13,0,9,14,10,0,6,16,15,0,5,2] [] Required := by
  refine priced 9998 [(571,p 0x2141cd20e61072cd98a48c5205a8e4c931478c41862083102),(286,p 0x2141cd20e60f72cd98a48b5205a8e4c831468a41852082902)] ?_
  decide +kernel

theorem step132247 : Forces 17 181 17 [1,3,8,0,13,0,9,14,10,0,6,0,15,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step104620 : Forces 17 181 16 [1,3,8,0,13,0,9,14,10,0,6,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step132242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132243⟩, True.intro⟩, step132244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132245⟩, True.intro⟩, step132246⟩, True.intro⟩, step132247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132248 : Forces 17 181 17 [1,3,8,0,13,0,9,14,10,0,6,0,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e54931478c41862083102),(4,p 0x2185062cd98a48b5205a8e54831478c41862083102),(12,p 0x2184e62cd98a48b520528e4c831478c41852082902),(8,p 0x10b6631664b524529044731458841842082102),(4,p 0x6d9318b2e52923c63142108),(2,p 0x1b318c14a5063182108)] ?_
  decide +kernel

theorem step132249 : Forces 17 181 17 [1,3,8,16,13,0,9,14,10,0,6,0,0,15,5,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step157765 : Forces 17 181 18 [1,3,8,0,13,16,9,14,10,0,6,0,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b366292314816a38a51878c41862083102),(4,p 0x861418b3662922d4816a38a51878c41862083102),(12,p 0x4309cc59b314916a40a51c78c41852082902),(8,p 0x216cc62cc96a48a52058841842082102),(4,p 0xdb263165ca5242108),(2,p 0xd98c60a5282108)] ?_
  decide +kernel

theorem step157766 : Forces 17 181 18 [1,3,8,17,13,16,9,14,10,0,6,0,0,15,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step157767 : Forces 17 181 18 [1,3,8,0,13,16,9,14,10,17,6,0,0,15,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step157768 : Forces 17 181 18 [1,3,8,0,13,16,9,14,10,0,6,17,0,15,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step157769 : Forces 17 181 18 [1,3,8,0,13,16,9,14,10,0,6,0,17,15,5,2] [] Required := by
  refine collision 5 8 12 16 39 ?_
  decide +kernel

theorem step132250 : Forces 17 181 17 [1,3,8,0,13,16,9,14,10,0,6,0,0,15,5,2] [] Required := by
  refine splitGap ?_ step157765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157767⟩, True.intro⟩, step157768⟩, step157769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132251 : Forces 17 181 17 [1,3,8,0,13,0,9,14,10,16,6,0,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step132252 : Forces 17 181 17 [1,3,8,0,13,0,9,14,10,0,6,16,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step132253 : Forces 17 181 17 [1,3,8,0,13,0,9,14,10,0,6,0,16,15,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x366b1664b524529044731458a41842082102),(1666,p 0xc630318c)] ?_
  decide +kernel

theorem step104621 : Forces 17 181 16 [1,3,8,0,13,0,9,14,10,0,6,0,0,15,5,2] [] Required := by
  refine splitGap ?_ step132248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132249⟩, True.intro⟩, step132250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132251⟩, True.intro⟩, step132252⟩, step132253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84421 : Forces 17 181 15 [1,3,8,0,13,0,9,14,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step104615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104616⟩, True.intro⟩, step104617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104618⟩, True.intro⟩, step104619⟩, step104620⟩, step104621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104622 : Forces 17 181 16 [1,3,8,0,13,0,9,0,10,14,6,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step104623 : Forces 17 181 16 [1,3,8,15,13,0,9,0,10,14,6,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430c28316358a18c4992d072a498a1cc40c61863083182),(4,p 0x430c28316358a18c4972d072a418a1cc40c61863083182),(12,p 0x10c309cc58d62863125ca41c99062873103186),(8,p 0x2185b318b18c515250722398a),(4,p 0x10b6c98c59121071e318a),(2,p 0x42d98c608420318c)] ?_
  decide +kernel

theorem step104624 : Forces 17 181 16 [1,3,8,0,13,15,9,0,10,14,6,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step104625 : Forces 17 181 16 [1,3,8,0,13,0,9,15,10,14,6,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step104626 : Forces 17 181 16 [1,3,8,0,13,0,9,0,10,14,6,15,0,0,5,2] [] Required := by
  refine priced 9999 [(238,p 0x430a0d6106ac735435a932620e5c931478e41872083902),(357,p 0x430a0d6106ac6b5435a9325a0e4c831478c41862083102),(119,p 0x10c2735835ab2e4a0e44731458a41852082902),(238,p 0x84d6b499083873182108),(358,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step104627 : Forces 17 181 16 [1,3,8,0,13,0,9,0,10,14,6,0,15,0,5,2] [] Required := by
  refine priced 10006 [(313,p 0x42839a85062c73143589325a0e54931478e41862083102),(937,p 0x2141cd366b16318a2a4a0e44731458a41842082102),(313,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step104628 : Forces 17 181 16 [1,3,8,0,13,0,9,0,10,14,6,0,0,15,5,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step84422 : Forces 17 181 15 [1,3,8,0,13,0,9,0,10,14,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step104622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104623⟩, True.intro⟩, step104624⟩, True.intro⟩, step104625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104626⟩, step104627⟩, step104628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104629 : Forces 17 181 16 [1,3,8,0,13,0,9,0,10,0,6,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e54931478c41862083102),(4,p 0x86141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x86141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x4309ad6192d492a4a0e44731458841842082102),(4,p 0x109ad697294922420e3c63142108),(2,p 0x426b5a294a1084063182108)] ?_
  decide +kernel

theorem step104630 : Forces 17 181 16 [1,3,8,15,13,0,9,0,10,0,6,14,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a4992d072a498a1cc40c61863083182),(4,p 0x430a0d6106acd98a4972d072a418a1cc40c61863083182),(12,p 0x10c2835839ab3662925ca41c99062873103186),(8,p 0x2184d6b0c96a495250722398a),(4,p 0x84d6b4b94a49121071e318a),(2,p 0x2135ad14a508420318c)] ?_
  decide +kernel

theorem step104631 : Forces 17 181 16 [1,3,8,0,13,15,9,0,10,0,6,14,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(2,p 0xf9ad68a5284210)] ?_
  decide +kernel

theorem step104632 : Forces 17 181 16 [1,3,8,0,13,0,9,15,10,0,6,14,0,0,5,2] [] Required := by
  refine priced 9998 [(77,p 0x430a0d6106acd9aa48c5205a8e54931478c41862083102),(77,p 0x430a0d6106acd98a48c5205a8e54931478c41862083102),(538,p 0x430a0d6106acd98a48c5205a8e4c931478c41862083102),(77,p 0x4309cd60d6acc98a48b520528e4c731458a41852082902),(385,p 0x2135ad16a5063182108)] ?_
  decide +kernel

theorem step104633 : Forces 17 181 16 [1,3,8,0,13,0,9,0,10,15,6,14,0,0,5,2] [] Required := by
  refine priced 9999 [(238,p 0x430a0d6106ac735435a932620e5c931478e41872083902),(357,p 0x430a0d6106ac6b5435a9325a0e4c831478c41862083102),(119,p 0x10c2735835ab2e4a0e44731458a41852082902),(238,p 0x84d6b499083873182108),(358,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step104634 : Forces 17 181 16 [1,3,8,0,13,0,9,0,10,0,6,14,15,0,5,2] [] Required := by
  refine priced 9997 [(208,p 0x42839a41cc20e59b3549325a0e54931478c41862083102),(209,p 0x42839a41cc20e59b35492e5a0e4c931478c41862083102),(416,p 0x42839a41cc20e59b31492e5a0e4c831478c41852082902)] ?_
  decide +kernel

theorem step104635 : Forces 17 181 16 [1,3,8,0,13,0,9,0,10,0,6,14,0,15,5,2] [] Required := by
  refine collision 10 12 13 15 20 ?_
  decide +kernel

theorem step84423 : Forces 17 181 15 [1,3,8,0,13,0,9,0,10,0,6,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step104629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104630⟩, True.intro⟩, step104631⟩, True.intro⟩, step104632⟩, True.intro⟩, step104633⟩, True.intro⟩, True.intro⟩, step104634⟩, step104635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104636 : Forces 17 181 16 [1,3,8,0,13,0,9,0,10,0,6,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b3149325a0e54931478c41862083102),(4,p 0x8507350a0c59b31492e5a0e54831478c41862083102),(12,p 0x85073509cc59b31492e520e4c831478c41852082902),(8,p 0x850734d98c5992d492a4a0e44731458841842082102),(4,p 0x10738c98c597294922420e3c63142108),(2,p 0x107386318294a1084063182108)] ?_
  decide +kernel

theorem step104637 : Forces 17 181 16 [1,3,8,15,13,0,9,0,10,0,6,0,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a4992d072a498a1cc40c61863083182),(4,p 0x42839a85062cd98a4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b3662925ca41c99062873103186),(8,p 0x42839a6cc62cc96a495250722398a),(4,p 0x839c64c62cb94a49121071e318a),(2,p 0x839c318c14a508420318c)] ?_
  decide +kernel

theorem step132254 : Forces 17 181 17 [1,3,8,0,13,15,9,0,10,0,6,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a4992d0714830941478c41862083102),(4,p 0x42839a85062cd98a4972d0714830841478c41862083102),(12,p 0x42839a84e62cd98a497290712830841478c41852082902),(8,p 0x2141cd36631664b524a92838841858841842082102),(4,p 0x20e719318b2e529244841c2108),(2,p 0x839c318c14a5084202108)] ?_
  decide +kernel

theorem step132255 : Forces 17 181 17 [1,3,8,16,13,15,9,0,10,0,6,0,14,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step157770 : Forces 17 181 18 [1,3,8,0,13,15,9,16,10,0,6,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b366292314816a38a51878c41862083102),(4,p 0x10a0e6a1418b3662922d4816a38a51878c41862083102),(12,p 0x85073509cc59b314916a40a51c78c41852082902),(8,p 0x42839a6cc62cc96a48a52058841842082102),(4,p 0x41ce3263165ca5242108),(2,p 0x41ce18c60a5282108)] ?_
  decide +kernel

theorem step157771 : Forces 17 181 18 [1,3,8,17,13,15,9,16,10,0,6,0,14,0,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step157772 : Forces 17 181 18 [1,3,8,0,13,15,9,16,10,17,6,0,14,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x2141cd428316358a1ac48c62078e41862083102),(1,p 0x850734d9ac58c62858a41842082102)] ?_
  decide +kernel

theorem step157773 : Forces 17 181 18 [1,3,8,0,13,15,9,16,10,0,6,17,14,0,5,2] [] Required := by
  refine collision 4 7 10 13 37 ?_
  decide +kernel

theorem step157774 : Forces 17 181 18 [1,3,8,0,13,15,9,16,10,0,6,0,14,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step132256 : Forces 17 181 17 [1,3,8,0,13,15,9,16,10,0,6,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step157770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157772⟩, True.intro⟩, step157773⟩, True.intro⟩, step157774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157775 : Forces 17 181 18 [1,3,8,0,13,15,9,0,10,16,6,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d0714830941478c41862083102),(4,p 0x2141cd428316358a18c4972d0714830841478c41862083102),(12,p 0x2141cd427316358a18c497290712830841478c41852082902),(8,p 0x850734d98c58c628a92838841858841842082102),(4,p 0x41ce32631644841c2108),(2,p 0x41ce18c6084202108)] ?_
  decide +kernel

theorem step157776 : Forces 17 181 18 [1,3,8,17,13,15,9,0,10,16,6,0,14,0,5,2] [] Required := by
  refine collision 1 4 4 6 28 ?_
  decide +kernel

theorem step157777 : Forces 17 181 18 [1,3,8,0,13,15,9,17,10,16,6,0,14,0,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step157778 : Forces 17 181 18 [1,3,8,0,13,15,9,0,10,16,6,17,14,0,5,2] [] Required := by
  refine collision 4 7 10 13 37 ?_
  decide +kernel

theorem step157779 : Forces 17 181 18 [1,3,8,0,13,15,9,0,10,16,6,0,14,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step132257 : Forces 17 181 17 [1,3,8,0,13,15,9,0,10,16,6,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step157775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157778⟩, True.intro⟩, step157779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132258 : Forces 17 181 17 [1,3,8,0,13,15,9,0,10,0,6,16,14,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141cd20e61072cd9aa4992d0712830941478e41862083102),(715,p 0xe7385294)] ?_
  decide +kernel

theorem step132259 : Forces 17 181 17 [1,3,8,0,13,15,9,0,10,0,6,0,14,16,5,2] [] Required := by
  refine collision 4 7 12 16 37 ?_
  decide +kernel

theorem step104638 : Forces 17 181 16 [1,3,8,0,13,15,9,0,10,0,6,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step132254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132256⟩, True.intro⟩, step132257⟩, True.intro⟩, step132258⟩, True.intro⟩, step132259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132260 : Forces 17 181 17 [1,3,8,0,13,0,9,15,10,0,6,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a48c5205a8e54931478c41862083102),(4,p 0x42839a85062cd98a48b5205a8e54831478c41862083102),(12,p 0x42839a84e62cd98a48b520528e4c831478c41852082902),(8,p 0x2141cd36631664b524529044731458841842082102),(4,p 0x20e719318b2e52923c63142108),(2,p 0x839c318c14a5063182108)] ?_
  decide +kernel

theorem step132261 : Forces 17 181 17 [1,3,8,16,13,0,9,15,10,0,6,0,14,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step132262 : Forces 17 181 17 [1,3,8,0,13,16,9,15,10,0,6,0,14,0,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step132263 : Forces 17 181 17 [1,3,8,0,13,0,9,15,10,16,6,0,14,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0e6a1418b1ac50c624631054931478c41862083102),(2,p 0x42839a6cd62c631444731458a41842082102),(1,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step132264 : Forces 17 181 17 [1,3,8,0,13,0,9,15,10,0,6,16,14,0,5,2] [] Required := by
  refine priced 9998 [(571,p 0x2141cd20e61072cd98a48c5205a8e4c931478c41862083102),(286,p 0x2141cd20e60f72cd98a48b5205a8e4c831468a41852082902)] ?_
  decide +kernel

theorem step132265 : Forces 17 181 17 [1,3,8,0,13,0,9,15,10,0,6,0,14,16,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x366b1664b524529044731458a41842082102),(1666,p 0xc630318c)] ?_
  decide +kernel

theorem step104639 : Forces 17 181 16 [1,3,8,0,13,0,9,15,10,0,6,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step132260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132261⟩, True.intro⟩, step132262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132263⟩, True.intro⟩, step132264⟩, True.intro⟩, step132265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104640 : Forces 17 181 16 [1,3,8,0,13,0,9,0,10,15,6,0,14,0,5,2] [] Required := by
  refine priced 10006 [(313,p 0x42839a85062c73143589325a0e54931478e41862083102),(937,p 0x2141cd366b16318a2a4a0e44731458a41842082102),(313,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step104641 : Forces 17 181 16 [1,3,8,0,13,0,9,0,10,0,6,15,14,0,5,2] [] Required := by
  refine priced 9997 [(208,p 0x42839a41cc20e59b3549325a0e54931478c41862083102),(209,p 0x42839a41cc20e59b35492e5a0e4c931478c41862083102),(416,p 0x42839a41cc20e59b31492e5a0e4c831478c41852082902)] ?_
  decide +kernel

theorem step104642 : Forces 17 181 16 [1,3,8,0,13,0,9,0,10,0,6,0,14,15,5,2] [] Required := by
  refine priced 5 [(1,p 0xd9ac5992d49264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step84424 : Forces 17 181 15 [1,3,8,0,13,0,9,0,10,0,6,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step104636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104637⟩, True.intro⟩, step104638⟩, True.intro⟩, step104639⟩, True.intro⟩, step104640⟩, True.intro⟩, step104641⟩, True.intro⟩, step104642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104643 : Forces 17 181 16 [1,3,8,0,13,0,9,0,10,0,6,0,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e54931478c41862083102),(4,p 0x430a0c59b31492e5a0e54831478c41862083102),(12,p 0x4309cc59b31492e520e4c831478c41852082902),(8,p 0x42d98c5992d492a4a0e44731458841842082102),(4,p 0x36c98c597294922420e3c63142108),(2,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step104644 : Forces 17 181 16 [1,3,8,15,13,0,9,0,10,0,6,0,0,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x2185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x861398b3662925ca41c99062873103186),(8,p 0x216cc62cc96a495250722398a),(4,p 0x1b64c62cb94a49121071e318a),(2,p 0x1b318c14a508420318c)] ?_
  decide +kernel

theorem step132266 : Forces 17 181 17 [1,3,8,0,13,15,9,0,10,0,6,0,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d0714830941478c41862083102),(4,p 0x2185062cd98a4972d0714830841478c41862083102),(12,p 0x2184e62cd98a497290712830841478c41852082902),(8,p 0x10b6631664b524a92838841858841842082102),(4,p 0x6d9318b2e529244841c2108),(2,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step132267 : Forces 17 181 17 [1,3,8,16,13,15,9,0,10,0,6,0,0,14,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step157780 : Forces 17 181 18 [1,3,8,0,13,15,9,16,10,0,6,0,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b366292314816a38a51878c41862083102),(4,p 0x861418b3662922d4816a38a51878c41862083102),(12,p 0x4309cc59b314916a40a51c78c41852082902),(8,p 0x216cc62cc96a48a52058841842082102),(4,p 0xdb263165ca5242108),(2,p 0xd98c60a5282108)] ?_
  decide +kernel

theorem step157781 : Forces 17 181 18 [1,3,8,17,13,15,9,16,10,0,6,0,0,14,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step157782 : Forces 17 181 18 [1,3,8,0,13,15,9,16,10,17,6,0,0,14,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x42d98c58c62858841842082102),(1666,p 0x1b64c62c2108)] ?_
  decide +kernel

theorem step172580 : Forces 17 181 19 [1,3,8,0,13,15,9,16,10,0,6,17,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab366292314816a38a51878c41862083102),(4,p 0x42835841ab3662922d4816a38a51878c41862083102),(12,p 0x2141ac1cd59b314916a40a51c78c41852082902),(8,p 0x84d6b0c96a48a52058841842082102),(4,p 0x6b5a5ca5242108),(2,p 0x1ad68a5282108)] ?_
  decide +kernel

theorem step172581 : Forces 17 181 19 [1,3,8,18,13,15,9,16,10,0,6,17,0,14,5,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step172582 : Forces 17 181 19 [1,3,8,0,13,15,9,16,10,18,6,17,0,14,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step172583 : Forces 17 181 19 [1,3,8,0,13,15,9,16,10,0,6,17,18,14,5,2] [] Required := by
  refine collision 4 7 12 15 37 ?_
  decide +kernel

theorem step157783 : Forces 17 181 18 [1,3,8,0,13,15,9,16,10,0,6,17,0,14,5,2] [] Required := by
  refine splitGap ?_ step172580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172582⟩, True.intro⟩, True.intro⟩, step172583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157784 : Forces 17 181 18 [1,3,8,0,13,15,9,16,10,0,6,0,17,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x366b165cb52458841842082102),(1,p 0xc6305294)] ?_
  decide +kernel

theorem step132268 : Forces 17 181 17 [1,3,8,0,13,15,9,16,10,0,6,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step157780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157782⟩, True.intro⟩, step157783⟩, step157784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157785 : Forces 17 181 18 [1,3,8,0,13,15,9,0,10,16,6,0,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c4992d0714830941478c41862083102),(4,p 0x10c28316358a18c4972d0714830841478c41862083102),(12,p 0x10c27316358a18c497290712830841478c41852082902),(8,p 0x42d98c58c628a92838841858841842082102),(4,p 0xdb2631644841c2108),(2,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step157786 : Forces 17 181 18 [1,3,8,17,13,15,9,0,10,16,6,0,0,14,5,2] [] Required := by
  refine collision 1 4 4 6 28 ?_
  decide +kernel

theorem step157787 : Forces 17 181 18 [1,3,8,0,13,15,9,17,10,16,6,0,0,14,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step157788 : Forces 17 181 18 [1,3,8,0,13,15,9,0,10,16,6,17,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step172584 : Forces 17 181 19 [1,3,8,0,13,15,9,0,10,16,6,0,17,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x428316358a18c4992d0714830941478c41862083102),(4,p 0x428316358a18c4972d0714830841478c41862083102),(12,p 0x427316358a18c497290712830841478c41852082902),(8,p 0xd98c58c628a92838841858841842082102),(4,p 0x32631644841c2108),(2,p 0x18c6084202108)] ?_
  decide +kernel

theorem step172585 : Forces 17 181 19 [1,3,8,18,13,15,9,0,10,16,6,0,17,14,5,2] [] Required := by
  refine collision 3 5 12 14 31 ?_
  decide +kernel

theorem step172586 : Forces 17 181 19 [1,3,8,0,13,15,9,18,10,16,6,0,17,14,5,2] [] Required := by
  refine collision 4 6 7 9 28 ?_
  decide +kernel

theorem step172587 : Forces 17 181 19 [1,3,8,0,13,15,9,0,10,16,6,18,17,14,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step157789 : Forces 17 181 18 [1,3,8,0,13,15,9,0,10,16,6,0,17,14,5,2] [] Required := by
  refine splitGap ?_ step172584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132269 : Forces 17 181 17 [1,3,8,0,13,15,9,0,10,16,6,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step157785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157788⟩, step157789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157790 : Forces 17 181 18 [1,3,8,0,13,15,9,0,10,0,6,16,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a4992d0714830941478c41862083102),(4,p 0x10a0d6106acd98a4972d0714830841478c41862083102),(12,p 0x10a0d60e6acd98a497290712830841478c41852082902),(8,p 0x426b5864b524a92838841858841842082102),(4,p 0x35ad2e529244841c2108),(2,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step157791 : Forces 17 181 18 [1,3,8,17,13,15,9,0,10,0,6,16,0,14,5,2] [] Required := by
  refine collision 1 4 4 6 28 ?_
  decide +kernel

theorem step172588 : Forces 17 181 19 [1,3,8,0,13,15,9,17,10,0,6,16,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab366292314816a38a51878c41862083102),(4,p 0x42835841ab3662922d4816a38a51878c41862083102),(12,p 0x2141ac1cd59b314916a40a51c78c41852082902),(8,p 0x84d6b0c96a48a52058841842082102),(4,p 0x6b5a5ca5242108),(2,p 0x1ad68a5282108)] ?_
  decide +kernel

theorem step172589 : Forces 17 181 19 [1,3,8,18,13,15,9,17,10,0,6,16,0,14,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step172590 : Forces 17 181 19 [1,3,8,0,13,15,9,17,10,18,6,16,0,14,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step172591 : Forces 17 181 19 [1,3,8,0,13,15,9,17,10,0,6,16,18,14,5,2] [] Required := by
  refine collision 4 7 12 15 37 ?_
  decide +kernel

theorem step157792 : Forces 17 181 18 [1,3,8,0,13,15,9,17,10,0,6,16,0,14,5,2] [] Required := by
  refine splitGap ?_ step172588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172590⟩, True.intro⟩, True.intro⟩, step172591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157793 : Forces 17 181 18 [1,3,8,0,13,15,9,0,10,17,6,16,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step157794 : Forces 17 181 18 [1,3,8,0,13,15,9,0,10,0,6,16,17,14,5,2] [] Required := by
  refine priced 9998 [(769,p 0xd98a4972d0712830841478c41862083102),(1539,p 0xa5284210)] ?_
  decide +kernel

theorem step132270 : Forces 17 181 17 [1,3,8,0,13,15,9,0,10,0,6,16,0,14,5,2] [] Required := by
  refine splitGap ?_ step157790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157792⟩, True.intro⟩, step157793⟩, True.intro⟩, True.intro⟩, step157794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132271 : Forces 17 181 17 [1,3,8,0,13,15,9,0,10,0,6,0,16,14,5,2] [] Required := by
  refine collision 4 7 12 16 37 ?_
  decide +kernel

theorem step104645 : Forces 17 181 16 [1,3,8,0,13,15,9,0,10,0,6,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step132266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132268⟩, True.intro⟩, step132269⟩, True.intro⟩, step132270⟩, step132271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132272 : Forces 17 181 17 [1,3,8,0,13,0,9,15,10,0,6,0,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e54931478c41862083102),(4,p 0x2185062cd98a48b5205a8e54831478c41862083102),(12,p 0x2184e62cd98a48b520528e4c831478c41852082902),(8,p 0x10b6631664b524529044731458841842082102),(4,p 0x6d9318b2e52923c63142108),(2,p 0x1b318c14a5063182108)] ?_
  decide +kernel

theorem step132273 : Forces 17 181 17 [1,3,8,16,13,0,9,15,10,0,6,0,0,14,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step132274 : Forces 17 181 17 [1,3,8,0,13,16,9,15,10,0,6,0,0,14,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step132275 : Forces 17 181 17 [1,3,8,0,13,0,9,15,10,16,6,0,0,14,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x216cd62c631444731458a41852082902),(556,p 0xdb263163c63142108),(555,p 0x36c98c5863182108),(2222,p 0x6cc630318c)] ?_
  decide +kernel

theorem step157795 : Forces 17 181 18 [1,3,8,0,13,0,9,15,10,0,6,16,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e54931478c41862083102),(4,p 0x10a0d6106acd98a48b5205a8e54831478c41862083102),(12,p 0x10a0d60e6acd98a48b520528e4c831478c41852082902),(8,p 0x426b5864b524529044731458841842082102),(4,p 0x35ad2e52923c63142108),(2,p 0x35ad14a5063182108)] ?_
  decide +kernel

theorem step157796 : Forces 17 181 18 [1,3,8,17,13,0,9,15,10,0,6,16,0,14,5,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step157797 : Forces 17 181 18 [1,3,8,0,13,17,9,15,10,0,6,16,0,14,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d59b314916a40b51c78c41862083102),(1333,p 0x1ad68b5282108)] ?_
  decide +kernel

theorem step157798 : Forces 17 181 18 [1,3,8,0,13,0,9,15,10,17,6,16,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step172592 : Forces 17 181 19 [1,3,8,0,13,0,9,15,10,0,6,16,17,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0xd98a48c5205a8e54931478c41862083102),(4,p 0xd98a48b5205a8e54831478c41862083102),(12,p 0xd98a48b520528e4c831478c41852082902),(8,p 0x64b524529044731458841842082102),(4,p 0x2e52923c63142108),(2,p 0x14a5063182108)] ?_
  decide +kernel

theorem step172593 : Forces 17 181 19 [1,3,8,18,13,0,9,15,10,0,6,16,17,14,5,2] [] Required := by
  refine collision 3 5 12 14 31 ?_
  decide +kernel

theorem step172594 : Forces 17 181 19 [1,3,8,0,13,18,9,15,10,0,6,16,17,14,5,2] [] Required := by
  refine collision 4 6 12 14 31 ?_
  decide +kernel

theorem step172595 : Forces 17 181 19 [1,3,8,0,13,0,9,15,10,18,6,16,17,14,5,2] [] Required := by
  refine collision 6 10 11 15 52 ?_
  decide +kernel

theorem step157799 : Forces 17 181 18 [1,3,8,0,13,0,9,15,10,0,6,16,17,14,5,2] [] Required := by
  refine splitGap ?_ step172592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172593⟩, True.intro⟩, step172594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132276 : Forces 17 181 17 [1,3,8,0,13,0,9,15,10,0,6,16,0,14,5,2] [] Required := by
  refine splitGap ?_ step157795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157796⟩, True.intro⟩, step157797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157798⟩, True.intro⟩, True.intro⟩, step157799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132277 : Forces 17 181 17 [1,3,8,0,13,0,9,15,10,0,6,0,16,14,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x366b1664b524529044731458a41842082102),(1666,p 0xc630318c)] ?_
  decide +kernel

theorem step104646 : Forces 17 181 16 [1,3,8,0,13,0,9,15,10,0,6,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step132272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132273⟩, True.intro⟩, step132274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132275⟩, True.intro⟩, step132276⟩, step132277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104647 : Forces 17 181 16 [1,3,8,0,13,0,9,0,10,15,6,0,0,14,5,2] [] Required := by
  refine collision 9 11 13 16 21 ?_
  decide +kernel

theorem step104648 : Forces 17 181 16 [1,3,8,0,13,0,9,0,10,0,6,15,0,14,5,2] [] Required := by
  refine collision 10 12 13 16 21 ?_
  decide +kernel

theorem step104649 : Forces 17 181 16 [1,3,8,0,13,0,9,0,10,0,6,0,15,14,5,2] [] Required := by
  refine priced 5 [(1,p 0xd9ac5992d49264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step84425 : Forces 17 181 15 [1,3,8,0,13,0,9,0,10,0,6,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step104643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104644⟩, True.intro⟩, step104645⟩, True.intro⟩, step104646⟩, True.intro⟩, step104647⟩, True.intro⟩, step104648⟩, step104649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67996 : Forces 17 181 14 [1,3,8,0,13,0,9,0,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step84418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84419⟩, True.intro⟩, step84420⟩, True.intro⟩, step84421⟩, True.intro⟩, step84422⟩, True.intro⟩, step84423⟩, step84424⟩, step84425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84426 : Forces 17 181 15 [1,3,8,0,0,13,9,0,10,0,6,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e29062678c41862083102),(4,p 0x10c30a0c59b31492e5a0e29062278c41862083102),(12,p 0x10c309cc59b31492e520e25062278c41852082902),(8,p 0x10c2d98c5992d492a4a0e21061e58841842082102),(4,p 0x85b64c62cb94a49121071a2108),(2,p 0x216cc63052942108162108)] ?_
  decide +kernel

theorem step84427 : Forces 17 181 15 [1,3,8,14,0,13,9,0,10,0,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step104650 : Forces 17 181 16 [1,3,8,0,14,13,9,0,10,0,6,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d0714830941478c41862083102),(4,p 0x86185062cd98a4972d0714830841478c41862083102),(12,p 0x86184e62cd98a497290712830841478c41852082902),(8,p 0x430b6631664b524a92838841858841842082102),(4,p 0x216d9318b2e529244841c2108),(2,p 0x85b318c14a5084202108)] ?_
  decide +kernel

theorem step104651 : Forces 17 181 16 [1,3,8,15,14,13,9,0,10,0,6,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 6 27 ?_
  decide +kernel

theorem step104652 : Forces 17 181 16 [1,3,8,0,14,13,9,15,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x21861418b366a92314816a38b51878e41872083902),(588,p 0x10b6c98c58b5282108),(1177,p 0x3a6b5a)] ?_
  decide +kernel

theorem step104653 : Forces 17 181 16 [1,3,8,0,14,13,9,0,10,15,6,0,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430c28316398a1ac4992d0716830941478e41872083902),(1,p 0x74d6b44210)] ?_
  decide +kernel

theorem step104654 : Forces 17 181 16 [1,3,8,0,14,13,9,0,10,0,6,15,0,0,5,2] [] Required := by
  refine priced 14 [(1,p 0x430a0d6106acd9aa4992d0714830941478e41862083102)] ?_
  decide +kernel

theorem step104655 : Forces 17 181 16 [1,3,8,0,14,13,9,0,10,0,6,0,15,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0x42839a85062ce9aa4992d0716830941478e41872083902),(967,p 0x2141cd366b1664b524992838841858841842082102)] ?_
  decide +kernel

theorem step104656 : Forces 17 181 16 [1,3,8,0,14,13,9,0,10,0,6,0,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step84428 : Forces 17 181 15 [1,3,8,0,14,13,9,0,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step104650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104652⟩, True.intro⟩, step104653⟩, True.intro⟩, step104654⟩, step104655⟩, step104656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84429 : Forces 17 181 15 [1,3,8,0,0,13,9,14,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 9996 [(270,p 0x86185062cd9aa48c5205a8e2d462678e41872083902),(180,p 0x86185062cd9aa48c5205a8e29462678e41862083102),(181,p 0x2185b358b325a9229481e58841842082102),(360,p 0x10c2d9ac5972d491e58841842082102),(450,p 0x42db263162d4a162108)] ?_
  decide +kernel

theorem step84430 : Forces 17 181 15 [1,3,8,0,0,13,9,0,10,14,6,0,0,0,5,2] [] Required := by
  refine priced 10005 [(423,p 0x86185062c73143589325a0e2d062678e41872083902),(422,p 0x430b66b16318a2a4a0e21061e58841842082102),(282,p 0x85d64c62c990838d24420c2104),(281,p 0x42db2631621081a2108)] ?_
  decide +kernel

theorem step84431 : Forces 17 181 15 [1,3,8,0,0,13,9,0,10,0,6,14,0,0,5,2] [] Required := by
  refine priced 9999 [(238,p 0x86141ac20d59b3549325a0e29062678e41872083902),(238,p 0x86141ac20d59b3549325a0e29062678e41862083102),(476,p 0x86135ac1ad5992d49264a0e21061e58841842082102),(238,p 0x2135ad16a5132107162108),(239,p 0x84d6b45a942108162108)] ?_
  decide +kernel

theorem step84432 : Forces 17 181 15 [1,3,8,0,0,13,9,0,10,0,6,0,14,0,5,2] [] Required := by
  refine priced 10002 [(105,p 0x8507350a0c59f3549325a0e2d062688e41872083902),(106,p 0x8507350a0c59b3549325a0e2d062688e41872083902),(105,p 0x8507350a0c59b3549325a0e2d062678e41872083902),(947,p 0x850734d9ac5992d49264a0e21061e58841842082102),(316,p 0x739c318c14a508420294a)] ?_
  decide +kernel

theorem step84433 : Forces 17 181 15 [1,3,8,0,0,13,9,0,10,0,6,0,0,14,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x42d98c5972d49264a0e21061e58841842082102),(1428,p 0x1b64c62c5a942108162108),(1429,p 0x1b64c62c52942108162108)] ?_
  decide +kernel

theorem step67997 : Forces 17 181 14 [1,3,8,0,0,13,9,0,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step84426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84427⟩, step84428⟩, True.intro⟩, True.intro⟩, step84429⟩, True.intro⟩, step84430⟩, True.intro⟩, step84431⟩, step84432⟩, step84433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84434 : Forces 17 181 15 [1,3,8,0,0,0,9,13,10,0,6,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b314918a40b51caa678c41862083102),(4,p 0x10c30a0c59b314916a40b51caa278c41862083102),(12,p 0x10c309cc59b314916a40a51c9a278c41852082902),(8,p 0x8616cc62cc96a48a52089e58841842082102),(4,p 0x42db263165ca52479a2108),(2,p 0x42d98c60a5286962108)] ?_
  decide +kernel

theorem step84435 : Forces 17 181 15 [1,3,8,14,0,0,9,13,10,0,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step104657 : Forces 17 181 16 [1,3,8,0,14,0,9,13,10,0,6,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062cd98a48c5205a8e54931478c41862083102),(4,p 0x86185062cd98a48b5205a8e54831478c41862083102),(12,p 0x86184e62cd98a48b520528e4c831478c41852082902),(8,p 0x430b6631664b524529044731458841842082102),(4,p 0x216d9318b2e52923c63142108),(2,p 0x85b318c14a5063182108)] ?_
  decide +kernel

theorem step104658 : Forces 17 181 16 [1,3,8,15,14,0,9,13,10,0,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step132278 : Forces 17 181 17 [1,3,8,0,14,15,9,13,10,0,6,0,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x21861418b366292314816a38a51878c41862083102),(4,p 0x21861418b3662922d4816a38a51878c41862083102),(12,p 0x10c309cc59b314916a40a51c78c41852082902),(8,p 0x8616cc62cc96a48a52058841842082102),(4,p 0x42db263165ca5242108),(2,p 0x42d98c60a5282108)] ?_
  decide +kernel

theorem step132279 : Forces 17 181 17 [1,3,8,16,14,15,9,13,10,0,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step132280 : Forces 17 181 17 [1,3,8,0,14,15,9,13,10,16,6,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step132281 : Forces 17 181 17 [1,3,8,0,14,15,9,13,10,0,6,16,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step157800 : Forces 17 181 18 [1,3,8,0,14,15,9,13,10,0,6,0,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b366292314816a38a51878c41862083102),(4,p 0x10a0e6a1418b3662922d4816a38a51878c41862083102),(12,p 0x85073509cc59b314916a40a51c78c41852082902),(8,p 0x42839a6cc62cc96a48a52058841842082102),(4,p 0x41ce3263165ca5242108),(2,p 0x41ce18c60a5282108)] ?_
  decide +kernel

theorem step157801 : Forces 17 181 18 [1,3,8,17,14,15,9,13,10,0,6,0,16,0,5,2] [] Required := by
  refine collision 0 4 4 6 29 ?_
  decide +kernel

theorem step157802 : Forces 17 181 18 [1,3,8,0,14,15,9,13,10,17,6,0,16,0,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step157803 : Forces 17 181 18 [1,3,8,0,14,15,9,13,10,0,6,17,16,0,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step157804 : Forces 17 181 18 [1,3,8,0,14,15,9,13,10,0,6,0,16,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step132282 : Forces 17 181 17 [1,3,8,0,14,15,9,13,10,0,6,0,16,0,5,2] [] Required := by
  refine splitGap ?_ step157800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157802⟩, True.intro⟩, step157803⟩, True.intro⟩, step157804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132283 : Forces 17 181 17 [1,3,8,0,14,15,9,13,10,0,6,0,0,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step104659 : Forces 17 181 16 [1,3,8,0,14,15,9,13,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step132278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132280⟩, True.intro⟩, step132281⟩, step132282⟩, step132283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104660 : Forces 17 181 16 [1,3,8,0,14,0,9,13,10,15,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(345,p 0x21861418b1ac50d624631054931478c41862083102),(115,p 0x10c2d9ac58c628631244731468a41852082902),(689,p 0x8616cd62c631444731458a41842082102),(345,p 0x42db263163c63142108)] ?_
  decide +kernel

theorem step104661 : Forces 17 181 16 [1,3,8,0,14,0,9,13,10,0,6,15,0,0,5,2] [] Required := by
  refine priced 9998 [(77,p 0x430a0d6106acd9aa48c5205a8e54931478c41862083102),(77,p 0x430a0d6106acd98a48c5205a8e54931478c41862083102),(538,p 0x430a0d6106acd98a48c5205a8e4c931478c41862083102),(77,p 0x4309cd60d6acc98a48b520528e4c731458a41852082902),(385,p 0x2135ad16a5063182108)] ?_
  decide +kernel

theorem step104662 : Forces 17 181 16 [1,3,8,0,14,0,9,13,10,0,6,0,15,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x42839a85062cd98a48c5205a8e4c931478c41862083102),(416,p 0x2141cd366b1664b524529044731458a41842082102),(417,p 0x2141cd366b1664b524529044731458841842082102)] ?_
  decide +kernel

theorem step104663 : Forces 17 181 16 [1,3,8,0,14,0,9,13,10,0,6,0,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step84436 : Forces 17 181 15 [1,3,8,0,14,0,9,13,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step104657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104658⟩, True.intro⟩, step104659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104660⟩, True.intro⟩, step104661⟩, step104662⟩, step104663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84437 : Forces 17 181 15 [1,3,8,0,0,14,9,13,10,0,6,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step84438 : Forces 17 181 15 [1,3,8,0,0,0,9,13,10,14,6,0,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x2185b358b18c50c62489e58a41842082102)] ?_
  decide +kernel

theorem step84439 : Forces 17 181 15 [1,3,8,0,0,0,9,13,10,0,6,14,0,0,5,2] [] Required := by
  refine priced 10002 [(129,p 0x86141ac20d59b354918a40b51caa678c41862083102),(454,p 0x86141ac20d59b314918a40b51c9a678c41862083102),(64,p 0x86141ac1cd59b314916a40b51c9a268a41852082902),(33,p 0x86139ac1ad599314916a40a51c99e58a41852082902),(161,p 0x4309ad60d6acc96a48a52089e58841842082102),(389,p 0x426b5a2d4a1e5922106)] ?_
  decide +kernel

theorem step84440 : Forces 17 181 15 [1,3,8,0,0,0,9,13,10,0,6,0,14,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x8507350a0c59b314918a40b51caa678c41862083102),(2,p 0x42839a6cd62cc96a48a52089e58a41842082102),(1,p 0x739c318c1a294a)] ?_
  decide +kernel

theorem step84441 : Forces 17 181 15 [1,3,8,0,0,0,9,13,10,0,6,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c60a5286962108)] ?_
  decide +kernel

theorem step67998 : Forces 17 181 14 [1,3,8,0,0,0,9,13,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step84434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84435⟩, step84436⟩, step84437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84438⟩, True.intro⟩, step84439⟩, step84440⟩, step84441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67999 : Forces 17 181 14 [1,3,8,0,0,0,9,0,10,13,6,0,0,0,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10c30a0c58d6286b1264b41caa678e41862083102),(741,p 0x8616cd62c631454941c89e58a41842082102),(370,p 0x10b6c98c5884207962108)] ?_
  decide +kernel

end Pure17L181
