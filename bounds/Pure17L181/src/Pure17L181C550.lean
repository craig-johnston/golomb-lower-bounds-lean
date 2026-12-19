import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step81121 : Forces 17 181 15 [1,3,8,0,13,0,10,0,6,0,9,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e54931478c41862083102),(4,p 0x10c30a0c59b31492e5a0e54831478c41862083102),(12,p 0x10c309cc59b31492e520e4c831478c41852082902),(8,p 0x10c2d98c5992d492a4a0e44731458841842082102),(4,p 0x10b6c98c597294922420e3c63142108),(2,p 0x10b66318294a1084063182108)] ?_
  decide +kernel

theorem step81122 : Forces 17 181 15 [1,3,8,14,13,0,10,0,6,0,9,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x86185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x21861398b3662925ca41c99062873103186),(8,p 0x8616cc62cc96a495250722398a),(4,p 0x85b64c62cb94a49121071e318a),(2,p 0x85b318c14a508420318c)] ?_
  decide +kernel

theorem step101583 : Forces 17 181 16 [1,3,8,0,13,14,10,0,6,0,9,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d0714830941478c41862083102),(4,p 0x86185062cd98a4972d0714830841478c41862083102),(12,p 0x86184e62cd98a497290712830841478c41852082902),(8,p 0x430b6631664b524a92838841858841842082102),(4,p 0x216d9318b2e529244841c2108),(2,p 0x85b318c14a5084202108)] ?_
  decide +kernel

theorem step101584 : Forces 17 181 16 [1,3,8,15,13,14,10,0,6,0,9,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 6 27 ?_
  decide +kernel

theorem step101585 : Forces 17 181 16 [1,3,8,0,13,14,10,15,6,0,9,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10c2e9ac599314916a40a51c68a41852082902),(2,p 0xeb66318)] ?_
  decide +kernel

theorem step101586 : Forces 17 181 16 [1,3,8,0,13,14,10,0,6,15,9,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step101587 : Forces 17 181 16 [1,3,8,0,13,14,10,0,6,0,9,15,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step128383 : Forces 17 181 17 [1,3,8,0,13,14,10,0,6,0,9,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a4992d0714830941478c41862083102),(4,p 0x42839a85062cd98a4972d0714830841478c41862083102),(12,p 0x42839a84e62cd98a497290712830841478c41852082902),(8,p 0x2141cd36631664b524a92838841858841842082102),(4,p 0x20e719318b2e529244841c2108),(2,p 0x839c318c14a5084202108)] ?_
  decide +kernel

theorem step128384 : Forces 17 181 17 [1,3,8,16,13,14,10,0,6,0,9,0,15,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step128385 : Forces 17 181 17 [1,3,8,0,13,14,10,16,6,0,9,0,15,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x10a0e6a1418b366a92314816a38a51878e41862083102),(1,p 0x42839a6cc62cb96a48a52058841842082102)] ?_
  decide +kernel

theorem step128386 : Forces 17 181 17 [1,3,8,0,13,14,10,0,6,16,9,0,15,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141cd428316358a1ac4992d0714830941478e41862083102),(1,p 0x2141cd36631654941c58841842082102)] ?_
  decide +kernel

theorem step128387 : Forces 17 181 17 [1,3,8,0,13,14,10,0,6,0,9,16,15,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0x2141cd20e61072cd9aa4992d0714830941478e41862083102),(371,p 0x2141cd20e61072cd9aa4972d0714830941478c41862083102)] ?_
  decide +kernel

theorem step155308 : Forces 17 181 18 [1,3,8,0,13,14,10,0,6,0,9,0,15,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062cd98a4992d0714830941478c41862083102),(4,p 0x85062cd98a4972d0714830841478c41862083102),(12,p 0x84e62cd98a497290712830841478c41852082902),(8,p 0x36631664b524a92838841858841842082102),(4,p 0x19318b2e529244841c2108),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step155309 : Forces 17 181 18 [1,3,8,17,13,14,10,0,6,0,9,0,15,16,5,2] [] Required := by
  refine collision 2 5 12 16 38 ?_
  decide +kernel

theorem step155310 : Forces 17 181 18 [1,3,8,0,13,14,10,17,6,0,9,0,15,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step155311 : Forces 17 181 18 [1,3,8,0,13,14,10,0,6,17,9,0,15,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step155312 : Forces 17 181 18 [1,3,8,0,13,14,10,0,6,0,9,17,15,16,5,2] [] Required := by
  refine priced 14 [(1,p 0xd9aa4992d0714830941478e41862083102)] ?_
  decide +kernel

theorem step128388 : Forces 17 181 17 [1,3,8,0,13,14,10,0,6,0,9,0,15,16,5,2] [] Required := by
  refine splitGap ?_ step155308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155310⟩, True.intro⟩, step155311⟩, True.intro⟩, step155312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101588 : Forces 17 181 16 [1,3,8,0,13,14,10,0,6,0,9,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step128383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128385⟩, True.intro⟩, step128386⟩, True.intro⟩, step128387⟩, True.intro⟩, step128388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128389 : Forces 17 181 17 [1,3,8,0,13,14,10,0,6,0,9,0,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d0714830941478c41862083102),(4,p 0x2185062cd98a4972d0714830841478c41862083102),(12,p 0x2184e62cd98a497290712830841478c41852082902),(8,p 0x10b6631664b524a92838841858841842082102),(4,p 0x6d9318b2e529244841c2108),(2,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step128390 : Forces 17 181 17 [1,3,8,16,13,14,10,0,6,0,9,0,0,15,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step128391 : Forces 17 181 17 [1,3,8,0,13,14,10,16,6,0,9,0,0,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step128392 : Forces 17 181 17 [1,3,8,0,13,14,10,0,6,16,9,0,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step128393 : Forces 17 181 17 [1,3,8,0,13,14,10,0,6,0,9,16,0,15,5,2] [] Required := by
  refine priced 14 [(1,p 0x10a0d6106acd9aa4992d0714830941478e41862083102)] ?_
  decide +kernel

theorem step155313 : Forces 17 181 18 [1,3,8,0,13,14,10,0,6,0,9,0,16,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062cd98a4992d0714830941478c41862083102),(4,p 0x85062cd98a4972d0714830841478c41862083102),(12,p 0x84e62cd98a497290712830841478c41852082902),(8,p 0x36631664b524a92838841858841842082102),(4,p 0x19318b2e529244841c2108),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step155314 : Forces 17 181 18 [1,3,8,17,13,14,10,0,6,0,9,0,16,15,5,2] [] Required := by
  refine collision 2 5 12 16 38 ?_
  decide +kernel

theorem step155315 : Forces 17 181 18 [1,3,8,0,13,14,10,17,6,0,9,0,16,15,5,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step171965 : Forces 17 181 19 [1,3,8,0,13,14,10,0,6,17,9,0,16,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x428316358a18c4992d0714830941478c41862083102),(4,p 0x428316358a18c4972d0714830841478c41862083102),(12,p 0x427316358a18c497290712830841478c41852082902),(8,p 0xd98c58c628a92838841858841842082102),(4,p 0x32631644841c2108),(2,p 0x18c6084202108)] ?_
  decide +kernel

theorem step171966 : Forces 17 181 19 [1,3,8,18,13,14,10,0,6,17,9,0,16,15,5,2] [] Required := by
  refine collision 3 5 12 14 31 ?_
  decide +kernel

theorem step171967 : Forces 17 181 19 [1,3,8,0,13,14,10,18,6,17,9,0,16,15,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step171968 : Forces 17 181 19 [1,3,8,0,13,14,10,0,6,17,9,18,16,15,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step155316 : Forces 17 181 18 [1,3,8,0,13,14,10,0,6,17,9,0,16,15,5,2] [] Required := by
  refine splitGap ?_ step171965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171969 : Forces 17 181 19 [1,3,8,0,13,14,10,0,6,0,9,17,16,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0xd98a4992d0714830941478c41862083102),(4,p 0xd98a4972d0714830841478c41862083102),(12,p 0xd98a497290712830841478c41852082902),(8,p 0x64b524a92838841858841842082102),(4,p 0x2e529244841c2108),(2,p 0x14a5084202108)] ?_
  decide +kernel

theorem step171970 : Forces 17 181 19 [1,3,8,18,13,14,10,0,6,0,9,17,16,15,5,2] [] Required := by
  refine collision 3 5 12 14 31 ?_
  decide +kernel

theorem step171971 : Forces 17 181 19 [1,3,8,0,13,14,10,18,6,0,9,17,16,15,5,2] [] Required := by
  refine collision 4 8 11 16 55 ?_
  decide +kernel

theorem step171972 : Forces 17 181 19 [1,3,8,0,13,14,10,0,6,18,9,17,16,15,5,2] [] Required := by
  refine collision 8 11 11 13 33 ?_
  decide +kernel

theorem step155317 : Forces 17 181 18 [1,3,8,0,13,14,10,0,6,0,9,17,16,15,5,2] [] Required := by
  refine splitGap ?_ step171969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171971⟩, True.intro⟩, step171972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128394 : Forces 17 181 17 [1,3,8,0,13,14,10,0,6,0,9,0,16,15,5,2] [] Required := by
  refine splitGap ?_ step155313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155315⟩, True.intro⟩, step155316⟩, True.intro⟩, step155317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101589 : Forces 17 181 16 [1,3,8,0,13,14,10,0,6,0,9,0,0,15,5,2] [] Required := by
  refine splitGap ?_ step128389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128391⟩, True.intro⟩, step128392⟩, True.intro⟩, step128393⟩, step128394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81123 : Forces 17 181 15 [1,3,8,0,13,14,10,0,6,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step101583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101585⟩, True.intro⟩, step101586⟩, True.intro⟩, step101587⟩, step101588⟩, step101589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81124 : Forces 17 181 15 [1,3,8,0,13,0,10,14,6,0,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x86184d62cc98a48b520528e4c831468a41852082902),(555,p 0x86174d62cc98a48b520528e4c831468a41852082902),(1111,p 0x1d6cc630318c)] ?_
  decide +kernel

theorem step81125 : Forces 17 181 15 [1,3,8,0,13,0,10,0,6,14,9,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x86174d62c631431892e520e4c731468a41852082902),(2,p 0x1d6cc630318c)] ?_
  decide +kernel

theorem step101590 : Forces 17 181 16 [1,3,8,0,13,0,10,0,6,0,9,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e54931478c41862083102),(4,p 0x86141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x86141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x4309ad6192d492a4a0e44731458841842082102),(4,p 0x109ad697294922420e3c63142108),(2,p 0x426b5a294a1084063182108)] ?_
  decide +kernel

theorem step101591 : Forces 17 181 16 [1,3,8,15,13,0,10,0,6,0,9,14,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 23 ?_
  decide +kernel

theorem step101592 : Forces 17 181 16 [1,3,8,0,13,15,10,0,6,0,9,14,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(2,p 0x430a0d6106acd9aa4992d0714830941478c41862083102)] ?_
  decide +kernel

theorem step101593 : Forces 17 181 16 [1,3,8,0,13,0,10,15,6,0,9,14,0,0,5,2] [] Required := by
  refine priced 9998 [(506,p 0x430a0d6106acd98a48c5205a8e54931478c41862083102),(253,p 0x430a0d60e6acc98a48b520528e4c831468a41852082902),(127,p 0x4309cd60d6acc98a48b520528e4c731468a41852082902)] ?_
  decide +kernel

theorem step101594 : Forces 17 181 16 [1,3,8,0,13,0,10,0,6,15,9,14,0,0,5,2] [] Required := by
  refine priced 10005 [(541,p 0x430a0d6106ac6b5435a9325a0e54931478e41862083102),(270,p 0x10c2835835ab2e520e4c731468a41852082902)] ?_
  decide +kernel

theorem step101595 : Forces 17 181 16 [1,3,8,0,13,0,10,0,6,0,9,14,15,0,5,2] [] Required := by
  refine priced 10002 [(529,p 0x42839a41cc20e59b3549325a0e54931478e41862083102),(118,p 0x42839a41cc1ce59b31492e520e4c831468a41852082902),(118,p 0x42839a41cc1ce59931492e520e4c731468a41852082902),(59,p 0x2141cd1ce6192d492a4a0e44731458a41852082902)] ?_
  decide +kernel

theorem step128395 : Forces 17 181 17 [1,3,8,0,13,0,10,0,6,0,9,14,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step128396 : Forces 17 181 17 [1,3,8,16,13,0,10,0,6,0,9,14,0,15,5,2] [] Required := by
  refine priced 9997 [(769,p 0x42835839ab3662925ca41c99062873103186),(769,p 0x6cd6b0b94a49321071e318a)] ?_
  decide +kernel

theorem step128397 : Forces 17 181 17 [1,3,8,0,13,16,10,0,6,0,9,14,0,15,5,2] [] Required := by
  refine priced 14 [(1,p 0x10a0d6106acd9aa4992d0714830941478e41862083102)] ?_
  decide +kernel

theorem step128398 : Forces 17 181 17 [1,3,8,0,13,0,10,16,6,0,9,14,0,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step128399 : Forces 17 181 17 [1,3,8,0,13,0,10,0,6,16,9,14,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step128400 : Forces 17 181 17 [1,3,8,0,13,0,10,0,6,0,9,14,16,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492e520e4c731468a41852082902)] ?_
  decide +kernel

theorem step101596 : Forces 17 181 16 [1,3,8,0,13,0,10,0,6,0,9,14,0,15,5,2] [] Required := by
  refine splitGap ?_ step128395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128396⟩, True.intro⟩, step128397⟩, True.intro⟩, step128398⟩, True.intro⟩, step128399⟩, True.intro⟩, True.intro⟩, step128400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81126 : Forces 17 181 15 [1,3,8,0,13,0,10,0,6,0,9,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step101590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101591⟩, True.intro⟩, step101592⟩, True.intro⟩, step101593⟩, True.intro⟩, step101594⟩, True.intro⟩, True.intro⟩, step101595⟩, step101596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101597 : Forces 17 181 16 [1,3,8,0,13,0,10,0,6,0,9,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b3149325a0e54931478c41862083102),(4,p 0x8507350a0c59b31492e5a0e54831478c41862083102),(12,p 0x85073509cc59b31492e520e4c831478c41852082902),(8,p 0x850734d98c5992d492a4a0e44731458841842082102),(4,p 0x10738c98c597294922420e3c63142108),(2,p 0x107386318294a1084063182108)] ?_
  decide +kernel

theorem step101598 : Forces 17 181 16 [1,3,8,15,13,0,10,0,6,0,9,0,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a4992d072a498a1cc40c61863083182),(4,p 0x42839a85062cd98a4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b3662925ca41c99062873103186),(8,p 0x42839a6cc62cc96a495250722398a),(4,p 0x839c64c62cb94a49121071e318a),(2,p 0x839c318c14a508420318c)] ?_
  decide +kernel

theorem step128401 : Forces 17 181 17 [1,3,8,0,13,15,10,0,6,0,9,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a4992d0714830941478c41862083102),(4,p 0x42839a85062cd98a4972d0714830841478c41862083102),(12,p 0x42839a84e62cd98a497290712830841478c41852082902),(8,p 0x2141cd36631664b524a92838841858841842082102),(4,p 0x20e719318b2e529244841c2108),(2,p 0x839c318c14a5084202108)] ?_
  decide +kernel

theorem step128402 : Forces 17 181 17 [1,3,8,16,13,15,10,0,6,0,9,0,14,0,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step128403 : Forces 17 181 17 [1,3,8,0,13,15,10,16,6,0,9,0,14,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x10a0e6a1418b366a92314816a38a51878e41862083102),(1,p 0x42839a6cc62cb96a48a52058841842082102)] ?_
  decide +kernel

theorem step128404 : Forces 17 181 17 [1,3,8,0,13,15,10,0,6,16,9,0,14,0,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step128405 : Forces 17 181 17 [1,3,8,0,13,15,10,0,6,0,9,16,14,0,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step155318 : Forces 17 181 18 [1,3,8,0,13,15,10,0,6,0,9,0,14,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062cd98a4992d0714830941478c41862083102),(4,p 0x85062cd98a4972d0714830841478c41862083102),(12,p 0x84e62cd98a497290712830841478c41852082902),(8,p 0x36631664b524a92838841858841842082102),(4,p 0x19318b2e529244841c2108),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step155319 : Forces 17 181 18 [1,3,8,17,13,15,10,0,6,0,9,0,14,16,5,2] [] Required := by
  refine collision 3 5 12 14 30 ?_
  decide +kernel

theorem step155320 : Forces 17 181 18 [1,3,8,0,13,15,10,17,6,0,9,0,14,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step155321 : Forces 17 181 18 [1,3,8,0,13,15,10,0,6,17,9,0,14,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step155322 : Forces 17 181 18 [1,3,8,0,13,15,10,0,6,0,9,17,14,16,5,2] [] Required := by
  refine priced 14 [(1,p 0xd9aa4992d0714830941478e41862083102)] ?_
  decide +kernel

theorem step128406 : Forces 17 181 17 [1,3,8,0,13,15,10,0,6,0,9,0,14,16,5,2] [] Required := by
  refine splitGap ?_ step155318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155320⟩, True.intro⟩, step155321⟩, True.intro⟩, step155322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101599 : Forces 17 181 16 [1,3,8,0,13,15,10,0,6,0,9,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step128401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128403⟩, True.intro⟩, step128404⟩, True.intro⟩, step128405⟩, True.intro⟩, step128406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101600 : Forces 17 181 16 [1,3,8,0,13,0,10,15,6,0,9,0,14,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x42839a85062cd9aa48c5205a8e54931478c41862083102),(416,p 0x2141cd366b165cb524529044731458a41842082102),(417,p 0x2141cd366b165cb524529044731458841842082102)] ?_
  decide +kernel

theorem step101601 : Forces 17 181 16 [1,3,8,0,13,0,10,0,6,15,9,0,14,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x42839a85062c6b143589325a0e54931478e41862083102),(1,p 0x2141cd366b16318a2a4a0e44731458a41842082102),(1,p 0x2141cd366b16318a2a4a0e3c731458841842082102),(1,p 0xe738318c)] ?_
  decide +kernel

theorem step101602 : Forces 17 181 16 [1,3,8,0,13,0,10,0,6,0,9,15,14,0,5,2] [] Required := by
  refine priced 10002 [(529,p 0x42839a41cc20e59b3549325a0e54931478e41862083102),(118,p 0x42839a41cc1ce59b31492e520e4c831468a41852082902),(118,p 0x42839a41cc1ce59931492e520e4c731468a41852082902),(59,p 0x2141cd1ce6192d492a4a0e44731458a41852082902)] ?_
  decide +kernel

theorem step101603 : Forces 17 181 16 [1,3,8,0,13,0,10,0,6,0,9,0,14,15,5,2] [] Required := by
  refine priced 5 [(1,p 0xd9ac5972d49264a0e3c731458841842082102),(1,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step81127 : Forces 17 181 15 [1,3,8,0,13,0,10,0,6,0,9,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step101597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101598⟩, True.intro⟩, step101599⟩, True.intro⟩, step101600⟩, True.intro⟩, step101601⟩, True.intro⟩, step101602⟩, True.intro⟩, step101603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101604 : Forces 17 181 16 [1,3,8,0,13,0,10,0,6,0,9,0,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e54931478c41862083102),(4,p 0x430a0c59b31492e5a0e54831478c41862083102),(12,p 0x4309cc59b31492e520e4c831478c41852082902),(8,p 0x42d98c5992d492a4a0e44731458841842082102),(4,p 0x36c98c597294922420e3c63142108),(2,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step101605 : Forces 17 181 16 [1,3,8,15,13,0,10,0,6,0,9,0,0,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x2185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x861398b3662925ca41c99062873103186),(8,p 0x216cc62cc96a495250722398a),(4,p 0x1b64c62cb94a49121071e318a),(2,p 0x1b318c14a508420318c)] ?_
  decide +kernel

theorem step128407 : Forces 17 181 17 [1,3,8,0,13,15,10,0,6,0,9,0,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d0714830941478c41862083102),(4,p 0x2185062cd98a4972d0714830841478c41862083102),(12,p 0x2184e62cd98a497290712830841478c41852082902),(8,p 0x10b6631664b524a92838841858841842082102),(4,p 0x6d9318b2e529244841c2108),(2,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step128408 : Forces 17 181 17 [1,3,8,16,13,15,10,0,6,0,9,0,0,14,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step155323 : Forces 17 181 18 [1,3,8,0,13,15,10,16,6,0,9,0,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b366292314816a38a51878c41862083102),(4,p 0x861418b3662922d4816a38a51878c41862083102),(12,p 0x4309cc59b314916a40a51c78c41852082902),(8,p 0x216cc62cc96a48a52058841842082102),(4,p 0xdb263165ca5242108),(2,p 0xd98c60a5282108)] ?_
  decide +kernel

theorem step155324 : Forces 17 181 18 [1,3,8,17,13,15,10,16,6,0,9,0,0,14,5,2] [] Required := by
  refine collision 1 5 5 8 41 ?_
  decide +kernel

theorem step155325 : Forces 17 181 18 [1,3,8,0,13,15,10,16,6,17,9,0,0,14,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step155326 : Forces 17 181 18 [1,3,8,0,13,15,10,16,6,0,9,17,0,14,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step155327 : Forces 17 181 18 [1,3,8,0,13,15,10,16,6,0,9,0,17,14,5,2] [] Required := by
  refine collision 4 7 12 16 38 ?_
  decide +kernel

theorem step128409 : Forces 17 181 17 [1,3,8,0,13,15,10,16,6,0,9,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step155323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155325⟩, True.intro⟩, step155326⟩, step155327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128410 : Forces 17 181 17 [1,3,8,0,13,15,10,0,6,16,9,0,0,14,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step128411 : Forces 17 181 17 [1,3,8,0,13,15,10,0,6,0,9,16,0,14,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step128412 : Forces 17 181 17 [1,3,8,0,13,15,10,0,6,0,9,0,16,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x1b318b2e5a924c941c58841842082102),(1,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step101606 : Forces 17 181 16 [1,3,8,0,13,15,10,0,6,0,9,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step128407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128409⟩, True.intro⟩, step128410⟩, True.intro⟩, step128411⟩, step128412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101607 : Forces 17 181 16 [1,3,8,0,13,0,10,15,6,0,9,0,0,14,5,2] [] Required := by
  refine collision 7 9 13 16 21 ?_
  decide +kernel

theorem step101608 : Forces 17 181 16 [1,3,8,0,13,0,10,0,6,15,9,0,0,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step128413 : Forces 17 181 17 [1,3,8,0,13,0,10,0,6,0,9,15,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step128414 : Forces 17 181 17 [1,3,8,16,13,0,10,0,6,0,9,15,0,14,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step155328 : Forces 17 181 18 [1,3,8,0,13,16,10,0,6,0,9,15,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a4992d0714830941478c41862083102),(4,p 0x10a0d6106acd98a4972d0714830841478c41862083102),(12,p 0x10a0d60e6acd98a497290712830841478c41852082902),(8,p 0x426b5864b524a92838841858841842082102),(4,p 0x35ad2e529244841c2108),(2,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step155329 : Forces 17 181 18 [1,3,8,17,13,16,10,0,6,0,9,15,0,14,5,2] [] Required := by
  refine collision 0 4 4 6 29 ?_
  decide +kernel

theorem step171973 : Forces 17 181 19 [1,3,8,0,13,16,10,17,6,0,9,15,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab366292314816a38a51878c41862083102),(4,p 0x42835841ab3662922d4816a38a51878c41862083102),(12,p 0x2141ac1cd59b314916a40a51c78c41852082902),(8,p 0x84d6b0c96a48a52058841842082102),(4,p 0x6b5a5ca5242108),(2,p 0x1ad68a5282108)] ?_
  decide +kernel

theorem step171974 : Forces 17 181 19 [1,3,8,18,13,16,10,17,6,0,9,15,0,14,5,2] [] Required := by
  refine collision 0 5 5 8 43 ?_
  decide +kernel

theorem step171975 : Forces 17 181 19 [1,3,8,0,13,16,10,17,6,18,9,15,0,14,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step171976 : Forces 17 181 19 [1,3,8,0,13,16,10,17,6,0,9,15,18,14,5,2] [] Required := by
  refine collision 4 7 12 16 39 ?_
  decide +kernel

theorem step155330 : Forces 17 181 18 [1,3,8,0,13,16,10,17,6,0,9,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step171973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171975⟩, True.intro⟩, True.intro⟩, step171976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155331 : Forces 17 181 18 [1,3,8,0,13,16,10,0,6,17,9,15,0,14,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step171977 : Forces 17 181 19 [1,3,8,0,13,16,10,0,6,0,9,15,17,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0xd98a4992d0714830941478c41862083102),(4,p 0xd98a4972d0714830841478c41862083102),(12,p 0xd98a497290712830841478c41852082902),(8,p 0x64b524a92838841858841842082102),(4,p 0x2e529244841c2108),(2,p 0x14a5084202108)] ?_
  decide +kernel

theorem step171978 : Forces 17 181 19 [1,3,8,18,13,16,10,0,6,0,9,15,17,14,5,2] [] Required := by
  refine collision 3 5 12 14 31 ?_
  decide +kernel

theorem step171979 : Forces 17 181 19 [1,3,8,0,13,16,10,18,6,0,9,15,17,14,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step171980 : Forces 17 181 19 [1,3,8,0,13,16,10,0,6,18,9,15,17,14,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step155332 : Forces 17 181 18 [1,3,8,0,13,16,10,0,6,0,9,15,17,14,5,2] [] Required := by
  refine splitGap ?_ step171977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171979⟩, True.intro⟩, step171980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128415 : Forces 17 181 17 [1,3,8,0,13,16,10,0,6,0,9,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step155328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155330⟩, True.intro⟩, step155331⟩, True.intro⟩, True.intro⟩, step155332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155333 : Forces 17 181 18 [1,3,8,0,13,0,10,16,6,0,9,15,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e54931478c41862083102),(4,p 0x10a0d6106acd98a48b5205a8e54831478c41862083102),(12,p 0x10a0d60e6acd98a48b520528e4c831478c41852082902),(8,p 0x426b5864b524529044731458841842082102),(4,p 0x35ad2e52923c63142108),(2,p 0x35ad14a5063182108)] ?_
  decide +kernel

theorem step155334 : Forces 17 181 18 [1,3,8,17,13,0,10,16,6,0,9,15,0,14,5,2] [] Required := by
  refine priced 9997 [(769,p 0x2141ac1cd59b314916a40a51c99062873103186),(769,p 0xd9ad61729491e318a)] ?_
  decide +kernel

theorem step171981 : Forces 17 181 19 [1,3,8,0,13,17,10,16,6,0,9,15,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab366292314816a38a51878c41862083102),(4,p 0x42835841ab3662922d4816a38a51878c41862083102),(12,p 0x2141ac1cd59b314916a40a51c78c41852082902),(8,p 0x84d6b0c96a48a52058841842082102),(4,p 0x6b5a5ca5242108),(2,p 0x1ad68a5282108)] ?_
  decide +kernel

theorem step171982 : Forces 17 181 19 [1,3,8,18,13,17,10,16,6,0,9,15,0,14,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step171983 : Forces 17 181 19 [1,3,8,0,13,17,10,16,6,18,9,15,0,14,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step171984 : Forces 17 181 19 [1,3,8,0,13,17,10,16,6,0,9,15,18,14,5,2] [] Required := by
  refine collision 6 9 12 14 32 ?_
  decide +kernel

theorem step155335 : Forces 17 181 18 [1,3,8,0,13,17,10,16,6,0,9,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step171981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171983⟩, True.intro⟩, True.intro⟩, step171984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155336 : Forces 17 181 18 [1,3,8,0,13,0,10,16,6,17,9,15,0,14,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step155337 : Forces 17 181 18 [1,3,8,0,13,0,10,16,6,0,9,15,17,14,5,2] [] Required := by
  refine collision 6 9 11 13 32 ?_
  decide +kernel

theorem step128416 : Forces 17 181 17 [1,3,8,0,13,0,10,16,6,0,9,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step155333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155334⟩, True.intro⟩, step155335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155336⟩, True.intro⟩, True.intro⟩, step155337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155338 : Forces 17 181 18 [1,3,8,0,13,0,10,0,6,16,9,15,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step155339 : Forces 17 181 18 [1,3,8,17,13,0,10,0,6,16,9,15,0,14,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step155340 : Forces 17 181 18 [1,3,8,0,13,17,10,0,6,16,9,15,0,14,5,2] [] Required := by
  refine collision 4 7 9 12 40 ?_
  decide +kernel

theorem step155341 : Forces 17 181 18 [1,3,8,0,13,0,10,17,6,16,9,15,0,14,5,2] [] Required := by
  refine priced 10002 [(645,p 0x8506b073564c831468a41852082902),(323,p 0x84d6b06b5644731458a41852082902),(1613,p 0x1ad6873182108)] ?_
  decide +kernel

theorem step155342 : Forces 17 181 18 [1,3,8,0,13,0,10,0,6,16,9,15,17,14,5,2] [] Required := by
  refine collision 8 11 12 14 31 ?_
  decide +kernel

theorem step128417 : Forces 17 181 17 [1,3,8,0,13,0,10,0,6,16,9,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step155338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155339⟩, True.intro⟩, step155340⟩, True.intro⟩, step155341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128418 : Forces 17 181 17 [1,3,8,0,13,0,10,0,6,0,9,15,16,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492e520e4c731468a41852082902)] ?_
  decide +kernel

theorem step101609 : Forces 17 181 16 [1,3,8,0,13,0,10,0,6,0,9,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step128413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128414⟩, True.intro⟩, step128415⟩, True.intro⟩, step128416⟩, True.intro⟩, step128417⟩, True.intro⟩, True.intro⟩, step128418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101610 : Forces 17 181 16 [1,3,8,0,13,0,10,0,6,0,9,0,15,14,5,2] [] Required := by
  refine priced 5 [(1,p 0xd9ac5972d49264a0e3c731458841842082102),(1,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step81128 : Forces 17 181 15 [1,3,8,0,13,0,10,0,6,0,9,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step101604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101605⟩, True.intro⟩, step101606⟩, True.intro⟩, step101607⟩, True.intro⟩, step101608⟩, True.intro⟩, step101609⟩, step101610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64562 : Forces 17 181 14 [1,3,8,0,13,0,10,0,6,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step81121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81122⟩, True.intro⟩, step81123⟩, True.intro⟩, step81124⟩, True.intro⟩, step81125⟩, True.intro⟩, step81126⟩, step81127⟩, step81128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81129 : Forces 17 181 15 [1,3,8,0,0,13,10,0,6,0,9,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e29062678c41862083102),(4,p 0x10c30a0c59b31492e5a0e29062278c41862083102),(12,p 0x10c309cc59b31492e520e25062278c41852082902),(8,p 0x10c2d98c5992d492a4a0e21061e58841842082102),(4,p 0x85b64c62cb94a49121071a2108),(2,p 0x216cc63052942108162108)] ?_
  decide +kernel

theorem step81130 : Forces 17 181 15 [1,3,8,14,0,13,10,0,6,0,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(159,p 0x86185062cd9aa4992d071683131ca40e51872883942),(793,p 0x10c2d9ac5972d49264a0e3c52902946),(1111,p 0x85b6cc62cb96a49325071a2948)] ?_
  decide +kernel

theorem step101611 : Forces 17 181 16 [1,3,8,0,14,13,10,0,6,0,9,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d0714830941478c41862083102),(4,p 0x86185062cd98a4972d0714830841478c41862083102),(12,p 0x86184e62cd98a497290712830841478c41852082902),(8,p 0x430b6631664b524a92838841858841842082102),(4,p 0x216d9318b2e529244841c2108),(2,p 0x85b318c14a5084202108)] ?_
  decide +kernel

theorem step101612 : Forces 17 181 16 [1,3,8,15,14,13,10,0,6,0,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step101613 : Forces 17 181 16 [1,3,8,0,14,13,10,15,6,0,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(645,p 0x21861418b366292314816a38a51878c41862083102),(323,p 0x8616cc62cb96a48a52058841842082102)] ?_
  decide +kernel

theorem step101614 : Forces 17 181 16 [1,3,8,0,14,13,10,0,6,15,9,0,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x430c28316358a1ac4992d0716830941478e41872083902),(1,p 0x42db263164c841c2108),(1,p 0xeb66318),(3,p 0x3a6b5a)] ?_
  decide +kernel

theorem step101615 : Forces 17 181 16 [1,3,8,0,14,13,10,0,6,0,9,15,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(2,p 0x430a0d6106acd9aa4992d0714830941478c41862083102)] ?_
  decide +kernel

theorem step101616 : Forces 17 181 16 [1,3,8,0,14,13,10,0,6,0,9,0,15,0,5,2] [] Required := by
  refine priced 10003 [(577,p 0x42839a85062cd9aa4992d0714830941478e41862083102),(192,p 0x2141cd366b165cb524a92838841858841842082102),(193,p 0x10a0e69b318b2e5a924c941c58841842082102),(192,p 0xe7385294)] ?_
  decide +kernel

theorem step128419 : Forces 17 181 17 [1,3,8,0,14,13,10,0,6,0,9,0,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d0714830941478c41862083102),(4,p 0x2185062cd98a4972d0714830841478c41862083102),(12,p 0x2184e62cd98a497290712830841478c41852082902),(8,p 0x10b6631664b524a92838841858841842082102),(4,p 0x6d9318b2e529244841c2108),(2,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step128420 : Forces 17 181 17 [1,3,8,16,14,13,10,0,6,0,9,0,0,15,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step128421 : Forces 17 181 17 [1,3,8,0,14,13,10,16,6,0,9,0,0,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step128422 : Forces 17 181 17 [1,3,8,0,14,13,10,0,6,16,9,0,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step128423 : Forces 17 181 17 [1,3,8,0,14,13,10,0,6,0,9,16,0,15,5,2] [] Required := by
  refine priced 14 [(1,p 0x10a0d6106acd9aa4992d0714830941478e41862083102)] ?_
  decide +kernel

theorem step155343 : Forces 17 181 18 [1,3,8,0,14,13,10,0,6,0,9,0,16,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062cd98a4992d0714830941478c41862083102),(4,p 0x85062cd98a4972d0714830841478c41862083102),(12,p 0x84e62cd98a497290712830841478c41852082902),(8,p 0x36631664b524a92838841858841842082102),(4,p 0x19318b2e529244841c2108),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step155344 : Forces 17 181 18 [1,3,8,17,14,13,10,0,6,0,9,0,16,15,5,2] [] Required := by
  refine collision 3 5 12 14 31 ?_
  decide +kernel

theorem step155345 : Forces 17 181 18 [1,3,8,0,14,13,10,17,6,0,9,0,16,15,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step155346 : Forces 17 181 18 [1,3,8,0,14,13,10,0,6,17,9,0,16,15,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step171985 : Forces 17 181 19 [1,3,8,0,14,13,10,0,6,0,9,17,16,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0xd98a4992d0714830941478c41862083102),(4,p 0xd98a4972d0714830841478c41862083102),(12,p 0xd98a497290712830841478c41852082902),(8,p 0x64b524a92838841858841842082102),(4,p 0x2e529244841c2108),(2,p 0x14a5084202108)] ?_
  decide +kernel

theorem step171986 : Forces 17 181 19 [1,3,8,18,14,13,10,0,6,0,9,17,16,15,5,2] [] Required := by
  refine collision 3 7 11 16 55 ?_
  decide +kernel

theorem step171987 : Forces 17 181 19 [1,3,8,0,14,13,10,18,6,0,9,17,16,15,5,2] [] Required := by
  refine collision 4 8 11 16 55 ?_
  decide +kernel

theorem step171988 : Forces 17 181 19 [1,3,8,0,14,13,10,0,6,18,9,17,16,15,5,2] [] Required := by
  refine collision 8 11 11 13 33 ?_
  decide +kernel

theorem step155347 : Forces 17 181 18 [1,3,8,0,14,13,10,0,6,0,9,17,16,15,5,2] [] Required := by
  refine splitGap ?_ step171985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171987⟩, True.intro⟩, step171988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128424 : Forces 17 181 17 [1,3,8,0,14,13,10,0,6,0,9,0,16,15,5,2] [] Required := by
  refine splitGap ?_ step155343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155345⟩, True.intro⟩, step155346⟩, True.intro⟩, step155347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101617 : Forces 17 181 16 [1,3,8,0,14,13,10,0,6,0,9,0,0,15,5,2] [] Required := by
  refine splitGap ?_ step128419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128421⟩, True.intro⟩, step128422⟩, True.intro⟩, step128423⟩, step128424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81131 : Forces 17 181 15 [1,3,8,0,14,13,10,0,6,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step101611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101613⟩, True.intro⟩, step101614⟩, True.intro⟩, step101615⟩, step101616⟩, step101617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81132 : Forces 17 181 15 [1,3,8,0,0,13,10,14,6,0,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(533,p 0x86185062cd98a48c5205a8e29462678c41862083102),(267,p 0x2185b358b325a9229481e58a41842082102),(267,p 0x2185b318b2e5a9229481e58841842082102),(133,p 0x10b66318294a162108)] ?_
  decide +kernel

theorem step81133 : Forces 17 181 15 [1,3,8,0,0,13,10,0,6,14,9,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step81134 : Forces 17 181 15 [1,3,8,0,0,13,10,0,6,0,9,14,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step81135 : Forces 17 181 15 [1,3,8,0,0,13,10,0,6,0,9,0,14,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x8507350a0c59b35492e5a0e29062678c41862083102),(277,p 0x850734d9ac5992d492a4a0e21061e58841842082102),(278,p 0x42839a6cc62cb96a49325071e58841842082102)] ?_
  decide +kernel

theorem step101618 : Forces 17 181 16 [1,3,8,0,0,13,10,0,6,0,9,0,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e29062678c41862083102),(4,p 0x430a0c59b31492e5a0e29062278c41862083102),(12,p 0x4309cc59b31492e520e25062278c41852082902),(8,p 0x42d98c5992d492a4a0e21061e58841842082102),(4,p 0x1b64c62cb94a49121071a2108),(2,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step101619 : Forces 17 181 16 [1,3,8,15,0,13,10,0,6,0,9,0,0,14,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step128425 : Forces 17 181 17 [1,3,8,0,15,13,10,0,6,0,9,0,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d0714830941478c41862083102),(4,p 0x2185062cd98a4972d0714830841478c41862083102),(12,p 0x2184e62cd98a497290712830841478c41852082902),(8,p 0x10b6631664b524a92838841858841842082102),(4,p 0x6d9318b2e529244841c2108),(2,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step128426 : Forces 17 181 17 [1,3,8,16,15,13,10,0,6,0,9,0,0,14,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step128427 : Forces 17 181 17 [1,3,8,0,15,13,10,16,6,0,9,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c60a5282108)] ?_
  decide +kernel

theorem step128428 : Forces 17 181 17 [1,3,8,0,15,13,10,0,6,16,9,0,0,14,5,2] [] Required := by
  refine priced 11 [(2,p 0x10b663164c941c58841842082102),(1,p 0xdb263164c841c2108)] ?_
  decide +kernel

theorem step155348 : Forces 17 181 18 [1,3,8,0,15,13,10,0,6,0,9,16,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a4992d0714830941478c41862083102),(4,p 0x10a0d6106acd98a4972d0714830841478c41862083102),(12,p 0x10a0d60e6acd98a497290712830841478c41852082902),(8,p 0x426b5864b524a92838841858841842082102),(4,p 0x35ad2e529244841c2108),(2,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step155349 : Forces 17 181 18 [1,3,8,17,15,13,10,0,6,0,9,16,0,14,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step155350 : Forces 17 181 18 [1,3,8,0,15,13,10,17,6,0,9,16,0,14,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step155351 : Forces 17 181 18 [1,3,8,0,15,13,10,0,6,17,9,16,0,14,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step155352 : Forces 17 181 18 [1,3,8,0,15,13,10,0,6,0,9,16,17,14,5,2] [] Required := by
  refine collision 4 7 12 16 38 ?_
  decide +kernel

theorem step128429 : Forces 17 181 17 [1,3,8,0,15,13,10,0,6,0,9,16,0,14,5,2] [] Required := by
  refine splitGap ?_ step155348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155350⟩, True.intro⟩, step155351⟩, True.intro⟩, True.intro⟩, step155352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128430 : Forces 17 181 17 [1,3,8,0,15,13,10,0,6,0,9,0,16,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x1b318b2e5a924c941c58841842082102),(1,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step101620 : Forces 17 181 16 [1,3,8,0,15,13,10,0,6,0,9,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step128425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128427⟩, True.intro⟩, step128428⟩, True.intro⟩, step128429⟩, step128430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101621 : Forces 17 181 16 [1,3,8,0,0,13,10,15,6,0,9,0,0,14,5,2] [] Required := by
  refine collision 7 9 13 16 21 ?_
  decide +kernel

theorem step101622 : Forces 17 181 16 [1,3,8,0,0,13,10,0,6,15,9,0,0,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step128431 : Forces 17 181 17 [1,3,8,0,0,13,10,0,6,0,9,15,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e29062678c41862083102),(4,p 0x2141ac20d59b31492e5a0e29062278c41862083102),(12,p 0x2141ac1cd59b31492e520e25062278c41852082902),(8,p 0x109ad6192d492a4a0e21061e58841842082102),(4,p 0xd6b4b94a49121071a2108),(2,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step128432 : Forces 17 181 17 [1,3,8,16,0,13,10,0,6,0,9,15,0,14,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step155353 : Forces 17 181 18 [1,3,8,0,16,13,10,0,6,0,9,15,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a4992d0714830941478c41862083102),(4,p 0x10a0d6106acd98a4972d0714830841478c41862083102),(12,p 0x10a0d60e6acd98a497290712830841478c41852082902),(8,p 0x426b5864b524a92838841858841842082102),(4,p 0x35ad2e529244841c2108),(2,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step155354 : Forces 17 181 18 [1,3,8,17,16,13,10,0,6,0,9,15,0,14,5,2] [] Required := by
  refine collision 0 4 4 6 29 ?_
  decide +kernel

theorem step155355 : Forces 17 181 18 [1,3,8,0,16,13,10,17,6,0,9,15,0,14,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step155356 : Forces 17 181 18 [1,3,8,0,16,13,10,0,6,17,9,15,0,14,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step171989 : Forces 17 181 19 [1,3,8,0,16,13,10,0,6,0,9,15,17,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0xd98a4992d0714830941478c41862083102),(4,p 0xd98a4972d0714830841478c41862083102),(12,p 0xd98a497290712830841478c41852082902),(8,p 0x64b524a92838841858841842082102),(4,p 0x2e529244841c2108),(2,p 0x14a5084202108)] ?_
  decide +kernel

theorem step171990 : Forces 17 181 19 [1,3,8,18,16,13,10,0,6,0,9,15,17,14,5,2] [] Required := by
  refine collision 0 5 11 14 46 ?_
  decide +kernel

theorem step171991 : Forces 17 181 19 [1,3,8,0,16,13,10,18,6,0,9,15,17,14,5,2] [] Required := by
  refine collision 5 8 10 13 41 ?_
  decide +kernel

theorem step171992 : Forces 17 181 19 [1,3,8,0,16,13,10,0,6,18,9,15,17,14,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step155357 : Forces 17 181 18 [1,3,8,0,16,13,10,0,6,0,9,15,17,14,5,2] [] Required := by
  refine splitGap ?_ step171989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171991⟩, True.intro⟩, step171992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128433 : Forces 17 181 17 [1,3,8,0,16,13,10,0,6,0,9,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step155353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155355⟩, True.intro⟩, step155356⟩, True.intro⟩, True.intro⟩, step155357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128434 : Forces 17 181 17 [1,3,8,0,0,13,10,16,6,0,9,15,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a294a162108)] ?_
  decide +kernel

theorem step128435 : Forces 17 181 17 [1,3,8,0,0,13,10,0,6,16,9,15,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step128436 : Forces 17 181 17 [1,3,8,0,0,13,10,0,6,0,9,15,16,14,5,2] [] Required := by
  refine priced 4 [(1,p 0xb96a49325071a48841842082102)] ?_
  decide +kernel

theorem step101623 : Forces 17 181 16 [1,3,8,0,0,13,10,0,6,0,9,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step128431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128432⟩, step128433⟩, True.intro⟩, True.intro⟩, step128434⟩, True.intro⟩, step128435⟩, True.intro⟩, True.intro⟩, step128436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101624 : Forces 17 181 16 [1,3,8,0,0,13,10,0,6,0,9,0,15,14,5,2] [] Required := by
  refine priced 4 [(1,p 0x6cc62cb96a49325071e48841842082102)] ?_
  decide +kernel

theorem step81136 : Forces 17 181 15 [1,3,8,0,0,13,10,0,6,0,9,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step101618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101619⟩, step101620⟩, True.intro⟩, True.intro⟩, step101621⟩, True.intro⟩, step101622⟩, True.intro⟩, step101623⟩, step101624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64563 : Forces 17 181 14 [1,3,8,0,0,13,10,0,6,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step81129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81130⟩, step81131⟩, True.intro⟩, True.intro⟩, step81132⟩, True.intro⟩, step81133⟩, True.intro⟩, step81134⟩, step81135⟩, step81136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64564 : Forces 17 181 14 [1,3,8,0,0,0,10,13,6,0,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(443,p 0x10c30a0c59b314918a40b51caa678c41862083102),(147,p 0x10c309ac599314916a40a51c99e68a41852082902),(148,p 0x10c2e9ac5992d4916a40a51c99e58a41852082902),(37,p 0x8616cd62cb96a48a52099e58a41842082102),(184,p 0x8616cd62cb96a48a52089e58a41842082102),(37,p 0x8616cd62cb96a48a52089e58841842082102),(222,p 0x42db2631654a5247962108),(110,p 0x75b318c1a294a)] ?_
  decide +kernel

theorem step64565 : Forces 17 181 14 [1,3,8,0,0,0,10,0,6,13,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(345,p 0x10c30a0c58d6286b1264b41caa678e41862083102),(345,p 0x10c2e9ac58c62863125ca41c99e68a41852082902),(344,p 0x8616cd62c631454941c79e58841842082102),(345,p 0x42d98c6084207962108),(345,p 0x75b318c1a294a)] ?_
  decide +kernel

end Pure17L181
