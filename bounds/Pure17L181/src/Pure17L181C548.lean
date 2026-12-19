import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step81081 : Forces 17 181 15 [1,3,8,0,13,0,9,0,6,0,10,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e54931478c41862083102),(4,p 0x10c30a0c59b31492e5a0e54831478c41862083102),(12,p 0x10c309cc59b31492e520e4c831478c41852082902),(8,p 0x10c2d98c5992d492a4a0e44731458841842082102),(4,p 0x10b6c98c597294922420e3c63142108),(2,p 0x10b66318294a1084063182108)] ?_
  decide +kernel

theorem step81082 : Forces 17 181 15 [1,3,8,14,13,0,9,0,6,0,10,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x86185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x21861398b3662925ca41c99062873103186),(8,p 0x8616cc62cc96a495250722398a),(4,p 0x85b64c62cb94a49121071e318a),(2,p 0x85b318c14a508420318c)] ?_
  decide +kernel

theorem step101499 : Forces 17 181 16 [1,3,8,0,13,14,9,0,6,0,10,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d0714830941478c41862083102),(4,p 0x86185062cd98a4972d0714830841478c41862083102),(12,p 0x86184e62cd98a497290712830841478c41852082902),(8,p 0x430b6631664b524a92838841858841842082102),(4,p 0x216d9318b2e529244841c2108),(2,p 0x85b318c14a5084202108)] ?_
  decide +kernel

theorem step101500 : Forces 17 181 16 [1,3,8,15,13,14,9,0,6,0,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step101501 : Forces 17 181 16 [1,3,8,0,13,14,9,15,6,0,10,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10c2e9ac599314916a40a51c68a41852082902),(2,p 0xeb66318)] ?_
  decide +kernel

theorem step128275 : Forces 17 181 17 [1,3,8,0,13,14,9,0,6,15,10,0,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430c28316358a18c4992d0714830941478c41862083102),(4,p 0x430c28316358a18c4972d0714830841478c41862083102),(12,p 0x430c27316358a18c497290712830841478c41852082902),(8,p 0x10c2d98c58c628a92838841858841842082102),(4,p 0x42db2631644841c2108),(2,p 0x42d98c6084202108)] ?_
  decide +kernel

theorem step128276 : Forces 17 181 17 [1,3,8,16,13,14,9,0,6,15,10,0,0,0,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step128277 : Forces 17 181 17 [1,3,8,0,13,14,9,16,6,15,10,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step128278 : Forces 17 181 17 [1,3,8,0,13,14,9,0,6,15,10,16,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x218506b0835635aa1ad4992d0714830941478e41872083902),(2,p 0x74d6b44210)] ?_
  decide +kernel

theorem step128279 : Forces 17 181 17 [1,3,8,0,13,14,9,0,6,15,10,0,16,0,5,2] [] Required := by
  refine priced 10004 [(488,p 0x2141cd428316358a1ac4992d0714830941478e41872083902),(244,p 0x10a0e69d358b18c50c624b94838941868a41852082902),(975,p 0x1ce70c6304210)] ?_
  decide +kernel

theorem step128280 : Forces 17 181 17 [1,3,8,0,13,14,9,0,6,15,10,0,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step101502 : Forces 17 181 16 [1,3,8,0,13,14,9,0,6,15,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step128275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128278⟩, step128279⟩, step128280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101503 : Forces 17 181 16 [1,3,8,0,13,14,9,0,6,0,10,15,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(2,p 0x430a0d6106acd9aa4992d0714830941478c41862083102)] ?_
  decide +kernel

theorem step128281 : Forces 17 181 17 [1,3,8,0,13,14,9,0,6,0,10,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a4992d0714830941478c41862083102),(4,p 0x42839a85062cd98a4972d0714830841478c41862083102),(12,p 0x42839a84e62cd98a497290712830841478c41852082902),(8,p 0x2141cd36631664b524a92838841858841842082102),(4,p 0x20e719318b2e529244841c2108),(2,p 0x839c318c14a5084202108)] ?_
  decide +kernel

theorem step128282 : Forces 17 181 17 [1,3,8,16,13,14,9,0,6,0,10,0,15,0,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step128283 : Forces 17 181 17 [1,3,8,0,13,14,9,16,6,0,10,0,15,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x10a0e6a1418b366a92314816a38a51878e41862083102),(1,p 0x42839a6cc62cb96a48a52058841842082102)] ?_
  decide +kernel

theorem step128284 : Forces 17 181 17 [1,3,8,0,13,14,9,0,6,16,10,0,15,0,5,2] [] Required := by
  refine priced 10004 [(488,p 0x2141cd428316358a1ac4992d0714830941478e41872083902),(244,p 0x10a0e69d358b18c50c624b94838941868a41852082902),(975,p 0x1ce70c6304210)] ?_
  decide +kernel

theorem step128285 : Forces 17 181 17 [1,3,8,0,13,14,9,0,6,0,10,16,15,0,5,2] [] Required := by
  refine priced 14 [(1,p 0x2141cd20e61072cd9aa4992d0714830941478e41862083102)] ?_
  decide +kernel

theorem step128286 : Forces 17 181 17 [1,3,8,0,13,14,9,0,6,0,10,0,15,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step101504 : Forces 17 181 16 [1,3,8,0,13,14,9,0,6,0,10,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step128281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128283⟩, True.intro⟩, step128284⟩, True.intro⟩, step128285⟩, True.intro⟩, step128286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128287 : Forces 17 181 17 [1,3,8,0,13,14,9,0,6,0,10,0,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d0714830941478c41862083102),(4,p 0x2185062cd98a4972d0714830841478c41862083102),(12,p 0x2184e62cd98a497290712830841478c41852082902),(8,p 0x10b6631664b524a92838841858841842082102),(4,p 0x6d9318b2e529244841c2108),(2,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step128288 : Forces 17 181 17 [1,3,8,16,13,14,9,0,6,0,10,0,0,15,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step128289 : Forces 17 181 17 [1,3,8,0,13,14,9,16,6,0,10,0,0,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step128290 : Forces 17 181 17 [1,3,8,0,13,14,9,0,6,16,10,0,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step155243 : Forces 17 181 18 [1,3,8,0,13,14,9,0,6,0,10,16,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a4992d0714830941478c41862083102),(4,p 0x10a0d6106acd98a4972d0714830841478c41862083102),(12,p 0x10a0d60e6acd98a497290712830841478c41852082902),(8,p 0x426b5864b524a92838841858841842082102),(4,p 0x35ad2e529244841c2108),(2,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step155244 : Forces 17 181 18 [1,3,8,17,13,14,9,0,6,0,10,16,0,15,5,2] [] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a),(4,p 0x8506b083566cc524b96838a418420a),(12,p 0x8506b073566cc524b948389418420a),(8,p 0x2135ac325a9254941c420c),(4,p 0x1ad697294922420e),(2,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step155245 : Forces 17 181 18 [1,3,8,0,13,14,9,17,6,0,10,16,0,15,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step155246 : Forces 17 181 18 [1,3,8,0,13,14,9,0,6,17,10,16,0,15,5,2] [] Required := by
  refine collision 4 6 9 11 27 ?_
  decide +kernel

theorem step171941 : Forces 17 181 19 [1,3,8,0,13,14,9,0,6,0,10,16,17,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0xd98a4992d0714830941478c41862083102),(4,p 0xd98a4972d0714830841478c41862083102),(12,p 0xd98a497290712830841478c41852082902),(8,p 0x64b524a92838841858841842082102),(4,p 0x2e529244841c2108),(2,p 0x14a5084202108)] ?_
  decide +kernel

theorem step171942 : Forces 17 181 19 [1,3,8,18,13,14,9,0,6,0,10,16,17,15,5,2] [] Required := by
  refine collision 2 5 12 16 39 ?_
  decide +kernel

theorem step171943 : Forces 17 181 19 [1,3,8,0,13,14,9,18,6,0,10,16,17,15,5,2] [] Required := by
  refine collision 6 9 11 13 33 ?_
  decide +kernel

theorem step176936 : Forces 17 181 20 [1,3,8,0,13,14,9,0,6,18,10,16,17,15,5,2] [19] Required := by
  refine priced 282 [(4,p 0x192d0714830941478c41862083102),(4,p 0x172d0714830841478c41862083102),(12,p 0x17290712830841478c41852082902),(8,p 0xa92838841858841842082102),(4,p 0x44841c2108),(2,p 0x84202108)] ?_
  decide +kernel

theorem step176937 : Forces 17 181 20 [1,3,8,19,13,14,9,0,6,18,10,16,17,15,5,2] [] Required := by
  refine collision 3 5 12 14 32 ?_
  decide +kernel

theorem step176938 : Forces 17 181 20 [1,3,8,0,13,14,9,19,6,18,10,16,17,15,5,2] [] Required := by
  refine collision 4 8 11 16 55 ?_
  decide +kernel

theorem step171944 : Forces 17 181 19 [1,3,8,0,13,14,9,0,6,18,10,16,17,15,5,2] [] Required := by
  refine splitGap ?_ step176936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155247 : Forces 17 181 18 [1,3,8,0,13,14,9,0,6,0,10,16,17,15,5,2] [] Required := by
  refine splitGap ?_ step171941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171943⟩, True.intro⟩, step171944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128291 : Forces 17 181 17 [1,3,8,0,13,14,9,0,6,0,10,16,0,15,5,2] [] Required := by
  refine splitGap ?_ step155243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155245⟩, True.intro⟩, step155246⟩, True.intro⟩, True.intro⟩, step155247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128292 : Forces 17 181 17 [1,3,8,0,13,14,9,0,6,0,10,0,16,15,5,2] [] Required := by
  refine collision 4 7 12 15 36 ?_
  decide +kernel

theorem step101505 : Forces 17 181 16 [1,3,8,0,13,14,9,0,6,0,10,0,0,15,5,2] [] Required := by
  refine splitGap ?_ step128287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128289⟩, True.intro⟩, step128290⟩, True.intro⟩, step128291⟩, step128292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81083 : Forces 17 181 15 [1,3,8,0,13,14,9,0,6,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step101499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101501⟩, True.intro⟩, step101502⟩, True.intro⟩, step101503⟩, step101504⟩, step101505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81084 : Forces 17 181 15 [1,3,8,0,13,0,9,14,6,0,10,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x86184d62cc98a48b520528e4c831468a41852082902)] ?_
  decide +kernel

theorem step81085 : Forces 17 181 15 [1,3,8,0,13,0,9,0,6,14,10,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x86174d62c631431892e520e4c731468a41852082902),(2,p 0x1d6cc630318c)] ?_
  decide +kernel

theorem step101506 : Forces 17 181 16 [1,3,8,0,13,0,9,0,6,0,10,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e54931478c41862083102),(4,p 0x86141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x86141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x4309ad6192d492a4a0e44731458841842082102),(4,p 0x109ad697294922420e3c63142108),(2,p 0x426b5a294a1084063182108)] ?_
  decide +kernel

theorem step101507 : Forces 17 181 16 [1,3,8,15,13,0,9,0,6,0,10,14,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a4992d072a498a1cc40c61863083182),(4,p 0x430a0d6106acd98a4972d072a418a1cc40c61863083182),(12,p 0x10c2835839ab3662925ca41c99062873103186),(8,p 0x2184d6b0c96a495250722398a),(4,p 0x84d6b4b94a49121071e318a),(2,p 0x2135ad14a508420318c)] ?_
  decide +kernel

theorem step101508 : Forces 17 181 16 [1,3,8,0,13,15,9,0,6,0,10,14,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step101509 : Forces 17 181 16 [1,3,8,0,13,0,9,15,6,0,10,14,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step101510 : Forces 17 181 16 [1,3,8,0,13,0,9,0,6,15,10,14,0,0,5,2] [] Required := by
  refine priced 10005 [(541,p 0x430a0d6106ac6b5435a9325a0e54931478e41862083102),(270,p 0x10c2835835ab2e520e4c731468a41852082902)] ?_
  decide +kernel

theorem step101511 : Forces 17 181 16 [1,3,8,0,13,0,9,0,6,0,10,14,15,0,5,2] [] Required := by
  refine priced 10002 [(529,p 0x42839a41cc20e59b3549325a0e54931478e41862083102),(118,p 0x42839a41cc1ce59b31492e520e4c831468a41852082902),(118,p 0x42839a41cc1ce59931492e520e4c731468a41852082902),(59,p 0x2141cd1ce6192d492a4a0e44731458a41852082902)] ?_
  decide +kernel

theorem step128293 : Forces 17 181 17 [1,3,8,0,13,0,9,0,6,0,10,14,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step128294 : Forces 17 181 17 [1,3,8,16,13,0,9,0,6,0,10,14,0,15,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step155248 : Forces 17 181 18 [1,3,8,0,13,16,9,0,6,0,10,14,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a4992d0714830941478c41862083102),(4,p 0x10a0d6106acd98a4972d0714830841478c41862083102),(12,p 0x10a0d60e6acd98a497290712830841478c41852082902),(8,p 0x426b5864b524a92838841858841842082102),(4,p 0x35ad2e529244841c2108),(2,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step155249 : Forces 17 181 18 [1,3,8,17,13,16,9,0,6,0,10,14,0,15,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step171945 : Forces 17 181 19 [1,3,8,0,13,16,9,17,6,0,10,14,0,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab366292314816a38a51878c41862083102),(4,p 0x42835841ab3662922d4816a38a51878c41862083102),(12,p 0x2141ac1cd59b314916a40a51c78c41852082902),(8,p 0x84d6b0c96a48a52058841842082102),(4,p 0x6b5a5ca5242108),(2,p 0x1ad68a5282108)] ?_
  decide +kernel

theorem step171946 : Forces 17 181 19 [1,3,8,18,13,16,9,17,6,0,10,14,0,15,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step171947 : Forces 17 181 19 [1,3,8,0,13,16,9,17,6,18,10,14,0,15,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step171948 : Forces 17 181 19 [1,3,8,0,13,16,9,17,6,0,10,14,18,15,5,2] [] Required := by
  refine collision 4 7 12 15 38 ?_
  decide +kernel

theorem step155250 : Forces 17 181 18 [1,3,8,0,13,16,9,17,6,0,10,14,0,15,5,2] [] Required := by
  refine splitGap ?_ step171945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171947⟩, True.intro⟩, True.intro⟩, step171948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171949 : Forces 17 181 19 [1,3,8,0,13,16,9,0,6,17,10,14,0,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d0714830941478c41862083102),(4,p 0x42835841ab1ad5172d0714830841478c41862083102),(12,p 0x42835839ab1ad517290712830841478c41852082902),(8,p 0x84d6b0a92838841858841842082102),(4,p 0x6b5a44841c2108),(2,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step171950 : Forces 17 181 19 [1,3,8,18,13,16,9,0,6,17,10,14,0,15,5,2] [] Required := by
  refine collision 3 6 8 12 47 ?_
  decide +kernel

theorem step171951 : Forces 17 181 19 [1,3,8,0,13,16,9,18,6,17,10,14,0,15,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step171952 : Forces 17 181 19 [1,3,8,0,13,16,9,0,6,17,10,14,18,15,5,2] [] Required := by
  refine collision 4 7 12 15 38 ?_
  decide +kernel

theorem step155251 : Forces 17 181 18 [1,3,8,0,13,16,9,0,6,17,10,14,0,15,5,2] [] Required := by
  refine splitGap ?_ step171949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171953 : Forces 17 181 19 [1,3,8,0,13,16,9,0,6,0,10,14,17,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0xd98a4992d0714830941478c41862083102),(4,p 0xd98a4972d0714830841478c41862083102),(12,p 0xd98a497290712830841478c41852082902),(8,p 0x64b524a92838841858841842082102),(4,p 0x2e529244841c2108),(2,p 0x14a5084202108)] ?_
  decide +kernel

theorem step171954 : Forces 17 181 19 [1,3,8,18,13,16,9,0,6,0,10,14,17,15,5,2] [] Required := by
  refine collision 2 5 12 16 39 ?_
  decide +kernel

theorem step171955 : Forces 17 181 19 [1,3,8,0,13,16,9,18,6,0,10,14,17,15,5,2] [] Required := by
  refine collision 4 8 10 14 56 ?_
  decide +kernel

theorem step171956 : Forces 17 181 19 [1,3,8,0,13,16,9,0,6,18,10,14,17,15,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step155252 : Forces 17 181 18 [1,3,8,0,13,16,9,0,6,0,10,14,17,15,5,2] [] Required := by
  refine splitGap ?_ step171953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171955⟩, True.intro⟩, step171956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128295 : Forces 17 181 17 [1,3,8,0,13,16,9,0,6,0,10,14,0,15,5,2] [] Required := by
  refine splitGap ?_ step155248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155250⟩, True.intro⟩, step155251⟩, True.intro⟩, True.intro⟩, step155252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128296 : Forces 17 181 17 [1,3,8,0,13,0,9,16,6,0,10,14,0,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step128297 : Forces 17 181 17 [1,3,8,0,13,0,9,0,6,16,10,14,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step128298 : Forces 17 181 17 [1,3,8,0,13,0,9,0,6,0,10,14,16,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492e520e4c731468a41852082902)] ?_
  decide +kernel

theorem step101512 : Forces 17 181 16 [1,3,8,0,13,0,9,0,6,0,10,14,0,15,5,2] [] Required := by
  refine splitGap ?_ step128293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128294⟩, True.intro⟩, step128295⟩, True.intro⟩, step128296⟩, True.intro⟩, step128297⟩, True.intro⟩, True.intro⟩, step128298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81086 : Forces 17 181 15 [1,3,8,0,13,0,9,0,6,0,10,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step101506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101507⟩, True.intro⟩, step101508⟩, True.intro⟩, step101509⟩, True.intro⟩, step101510⟩, True.intro⟩, True.intro⟩, step101511⟩, step101512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101513 : Forces 17 181 16 [1,3,8,0,13,0,9,0,6,0,10,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b3149325a0e54931478c41862083102),(4,p 0x8507350a0c59b31492e5a0e54831478c41862083102),(12,p 0x85073509cc59b31492e520e4c831478c41852082902),(8,p 0x850734d98c5992d492a4a0e44731458841842082102),(4,p 0x10738c98c597294922420e3c63142108),(2,p 0x107386318294a1084063182108)] ?_
  decide +kernel

theorem step101514 : Forces 17 181 16 [1,3,8,15,13,0,9,0,6,0,10,0,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a4992d072a498a1cc40c61863083182),(4,p 0x42839a85062cd98a4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b3662925ca41c99062873103186),(8,p 0x42839a6cc62cc96a495250722398a),(4,p 0x839c64c62cb94a49121071e318a),(2,p 0x839c318c14a508420318c)] ?_
  decide +kernel

theorem step128299 : Forces 17 181 17 [1,3,8,0,13,15,9,0,6,0,10,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a4992d0714830941478c41862083102),(4,p 0x42839a85062cd98a4972d0714830841478c41862083102),(12,p 0x42839a84e62cd98a497290712830841478c41852082902),(8,p 0x2141cd36631664b524a92838841858841842082102),(4,p 0x20e719318b2e529244841c2108),(2,p 0x839c318c14a5084202108)] ?_
  decide +kernel

theorem step128300 : Forces 17 181 17 [1,3,8,16,13,15,9,0,6,0,10,0,14,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step128301 : Forces 17 181 17 [1,3,8,0,13,15,9,16,6,0,10,0,14,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x10a0e6a1418b366a92314816a38a51878e41862083102),(1,p 0x42839a6cc62cb96a48a52058841842082102)] ?_
  decide +kernel

theorem step128302 : Forces 17 181 17 [1,3,8,0,13,15,9,0,6,16,10,0,14,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141cd428316358a1ac4992d0714830941478e41862083102),(1,p 0x2141cd36631654941c58841842082102)] ?_
  decide +kernel

theorem step128303 : Forces 17 181 17 [1,3,8,0,13,15,9,0,6,0,10,16,14,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0x2141cd20e61072cd9aa4992d0714830941478e41862083102),(371,p 0x2141cd20e61072cd9aa4972d0714830941478c41862083102)] ?_
  decide +kernel

theorem step128304 : Forces 17 181 17 [1,3,8,0,13,15,9,0,6,0,10,0,14,16,5,2] [] Required := by
  refine collision 4 7 12 16 37 ?_
  decide +kernel

theorem step101515 : Forces 17 181 16 [1,3,8,0,13,15,9,0,6,0,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step128299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128301⟩, True.intro⟩, step128302⟩, True.intro⟩, step128303⟩, True.intro⟩, step128304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101516 : Forces 17 181 16 [1,3,8,0,13,0,9,15,6,0,10,0,14,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x42839a85062cd9aa48c5205a8e54931478c41862083102),(416,p 0x2141cd366b165cb524529044731458a41842082102),(417,p 0x2141cd366b165cb524529044731458841842082102)] ?_
  decide +kernel

theorem step128305 : Forces 17 181 17 [1,3,8,0,13,0,9,0,6,15,10,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step128306 : Forces 17 181 17 [1,3,8,16,13,0,9,0,6,15,10,0,14,0,5,2] [] Required := by
  refine priced 10003 [(30,p 0x2141cd428316358a1ac4992d072a498a1cc40e61873083982),(223,p 0x2141cd428316358a1ac4992d072a498a1cc40e61863083182),(30,p 0x2141cd428316358a18c4992d072a498a1cc40e61863083182),(67,p 0x2141cd428316358a18c4992d072a498a1cc40c61863083182),(31,p 0x2141cd427316358a18c49729072a498a1cc40c61863083182),(39,p 0x85073509cc58d62863125ca41c99062873103186),(265,p 0x85073509cc58c62863125ca41c98e62863103186),(40,p 0x10a0e69d318b18c515250726398a),(231,p 0x10a0e69b318b18c515250722398a),(39,p 0x850734d98c593250722398a),(19,p 0x84e734d98c593250722398a),(131,p 0x20e70c630318c),(82,p 0x739c)] ?_
  decide +kernel

theorem step128307 : Forces 17 181 17 [1,3,8,0,13,16,9,0,6,15,10,0,14,0,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step128308 : Forces 17 181 17 [1,3,8,0,13,0,9,16,6,15,10,0,14,0,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step128309 : Forces 17 181 17 [1,3,8,0,13,0,9,0,6,15,10,16,14,0,5,2] [] Required := by
  refine priced 10001 [(303,p 0x850734839841cb325a0e54931478c41862083102),(152,p 0x850734839841cb2e5a0e4c831478c41862083102),(454,p 0x850734839839cb2e520e4c731468a41852082902)] ?_
  decide +kernel

theorem step128310 : Forces 17 181 17 [1,3,8,0,13,0,9,0,6,15,10,0,14,16,5,2] [] Required := by
  refine collision 8 10 13 15 21 ?_
  decide +kernel

theorem step101517 : Forces 17 181 16 [1,3,8,0,13,0,9,0,6,15,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step128305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128306⟩, True.intro⟩, step128307⟩, True.intro⟩, step128308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128309⟩, True.intro⟩, step128310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101518 : Forces 17 181 16 [1,3,8,0,13,0,9,0,6,0,10,15,14,0,5,2] [] Required := by
  refine priced 10002 [(529,p 0x42839a41cc20e59b3549325a0e54931478e41862083102),(118,p 0x42839a41cc1ce59b31492e520e4c831468a41852082902),(118,p 0x42839a41cc1ce59931492e520e4c731468a41852082902),(59,p 0x2141cd1ce6192d492a4a0e44731458a41852082902)] ?_
  decide +kernel

theorem step101519 : Forces 17 181 16 [1,3,8,0,13,0,9,0,6,0,10,0,14,15,5,2] [] Required := by
  refine priced 5 [(1,p 0xd98c5972d49264a0e3c731458841842082102),(1,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step81087 : Forces 17 181 15 [1,3,8,0,13,0,9,0,6,0,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step101513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101514⟩, True.intro⟩, step101515⟩, True.intro⟩, step101516⟩, True.intro⟩, step101517⟩, True.intro⟩, step101518⟩, True.intro⟩, step101519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101520 : Forces 17 181 16 [1,3,8,0,13,0,9,0,6,0,10,0,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e54931478c41862083102),(4,p 0x430a0c59b31492e5a0e54831478c41862083102),(12,p 0x4309cc59b31492e520e4c831478c41852082902),(8,p 0x42d98c5992d492a4a0e44731458841842082102),(4,p 0x36c98c597294922420e3c63142108),(2,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step101521 : Forces 17 181 16 [1,3,8,15,13,0,9,0,6,0,10,0,0,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x2185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x861398b3662925ca41c99062873103186),(8,p 0x216cc62cc96a495250722398a),(4,p 0x1b64c62cb94a49121071e318a),(2,p 0x1b318c14a508420318c)] ?_
  decide +kernel

theorem step128311 : Forces 17 181 17 [1,3,8,0,13,15,9,0,6,0,10,0,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d0714830941478c41862083102),(4,p 0x2185062cd98a4972d0714830841478c41862083102),(12,p 0x2184e62cd98a497290712830841478c41852082902),(8,p 0x10b6631664b524a92838841858841842082102),(4,p 0x6d9318b2e529244841c2108),(2,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step128312 : Forces 17 181 17 [1,3,8,16,13,15,9,0,6,0,10,0,0,14,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step128313 : Forces 17 181 17 [1,3,8,0,13,15,9,16,6,0,10,0,0,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x216cc62cb96a48a52058841842082102)] ?_
  decide +kernel

theorem step128314 : Forces 17 181 17 [1,3,8,0,13,15,9,0,6,16,10,0,0,14,5,2] [] Required := by
  refine priced 11 [(2,p 0x10b663164c941c58841842082102),(1,p 0xdb263164c841c2108)] ?_
  decide +kernel

theorem step155253 : Forces 17 181 18 [1,3,8,0,13,15,9,0,6,0,10,16,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a4992d0714830941478c41862083102),(4,p 0x10a0d6106acd98a4972d0714830841478c41862083102),(12,p 0x10a0d60e6acd98a497290712830841478c41852082902),(8,p 0x426b5864b524a92838841858841842082102),(4,p 0x35ad2e529244841c2108),(2,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step155254 : Forces 17 181 18 [1,3,8,17,13,15,9,0,6,0,10,16,0,14,5,2] [] Required := by
  refine collision 1 4 4 6 28 ?_
  decide +kernel

theorem step155255 : Forces 17 181 18 [1,3,8,0,13,15,9,17,6,0,10,16,0,14,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step171957 : Forces 17 181 19 [1,3,8,0,13,15,9,0,6,17,10,16,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d0714830941478c41862083102),(4,p 0x42835841ab1ad5172d0714830841478c41862083102),(12,p 0x42835839ab1ad517290712830841478c41852082902),(8,p 0x84d6b0a92838841858841842082102),(4,p 0x6b5a44841c2108),(2,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step171958 : Forces 17 181 19 [1,3,8,18,13,15,9,0,6,17,10,16,0,14,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step171959 : Forces 17 181 19 [1,3,8,0,13,15,9,18,6,17,10,16,0,14,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step171960 : Forces 17 181 19 [1,3,8,0,13,15,9,0,6,17,10,16,18,14,5,2] [] Required := by
  refine collision 4 7 12 15 37 ?_
  decide +kernel

theorem step155256 : Forces 17 181 18 [1,3,8,0,13,15,9,0,6,17,10,16,0,14,5,2] [] Required := by
  refine splitGap ?_ step171957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155257 : Forces 17 181 18 [1,3,8,0,13,15,9,0,6,0,10,16,17,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x2e5a924c941c58841842082102),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step128315 : Forces 17 181 17 [1,3,8,0,13,15,9,0,6,0,10,16,0,14,5,2] [] Required := by
  refine splitGap ?_ step155253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155255⟩, True.intro⟩, step155256⟩, True.intro⟩, True.intro⟩, step155257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128316 : Forces 17 181 17 [1,3,8,0,13,15,9,0,6,0,10,0,16,14,5,2] [] Required := by
  refine collision 4 7 12 16 37 ?_
  decide +kernel

theorem step101522 : Forces 17 181 16 [1,3,8,0,13,15,9,0,6,0,10,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step128311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128313⟩, True.intro⟩, step128314⟩, True.intro⟩, step128315⟩, step128316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101523 : Forces 17 181 16 [1,3,8,0,13,0,9,15,6,0,10,0,0,14,5,2] [] Required := by
  refine collision 7 9 13 16 21 ?_
  decide +kernel

theorem step101524 : Forces 17 181 16 [1,3,8,0,13,0,9,0,6,15,10,0,0,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step128317 : Forces 17 181 17 [1,3,8,0,13,0,9,0,6,0,10,15,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step128318 : Forces 17 181 17 [1,3,8,16,13,0,9,0,6,0,10,15,0,14,5,2] [] Required := by
  refine priced 9997 [(769,p 0x42835839ab3662925ca41c99062873103186),(769,p 0x6cd6b0b94a49321071e318a)] ?_
  decide +kernel

theorem step128319 : Forces 17 181 17 [1,3,8,0,13,16,9,0,6,0,10,15,0,14,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step128320 : Forces 17 181 17 [1,3,8,0,13,0,9,16,6,0,10,15,0,14,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step155258 : Forces 17 181 18 [1,3,8,0,13,0,9,0,6,16,10,15,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step155259 : Forces 17 181 18 [1,3,8,17,13,0,9,0,6,16,10,15,0,14,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step155260 : Forces 17 181 18 [1,3,8,0,13,17,9,0,6,16,10,15,0,14,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step155261 : Forces 17 181 18 [1,3,8,0,13,0,9,17,6,16,10,15,0,14,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step155262 : Forces 17 181 18 [1,3,8,0,13,0,9,0,6,16,10,15,17,14,5,2] [] Required := by
  refine collision 8 11 11 13 32 ?_
  decide +kernel

theorem step128321 : Forces 17 181 17 [1,3,8,0,13,0,9,0,6,16,10,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step155258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155259⟩, True.intro⟩, step155260⟩, True.intro⟩, step155261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128322 : Forces 17 181 17 [1,3,8,0,13,0,9,0,6,0,10,15,16,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492e520e4c731468a41852082902)] ?_
  decide +kernel

theorem step101525 : Forces 17 181 16 [1,3,8,0,13,0,9,0,6,0,10,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step128317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128318⟩, True.intro⟩, step128319⟩, True.intro⟩, step128320⟩, True.intro⟩, step128321⟩, True.intro⟩, True.intro⟩, step128322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101526 : Forces 17 181 16 [1,3,8,0,13,0,9,0,6,0,10,0,15,14,5,2] [] Required := by
  refine priced 5 [(1,p 0xd98c5972d49264a0e3c731458841842082102),(1,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step81088 : Forces 17 181 15 [1,3,8,0,13,0,9,0,6,0,10,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step101520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101521⟩, True.intro⟩, step101522⟩, True.intro⟩, step101523⟩, True.intro⟩, step101524⟩, True.intro⟩, step101525⟩, step101526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64535 : Forces 17 181 14 [1,3,8,0,13,0,9,0,6,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step81081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81082⟩, True.intro⟩, step81083⟩, True.intro⟩, step81084⟩, True.intro⟩, step81085⟩, True.intro⟩, step81086⟩, step81087⟩, step81088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81089 : Forces 17 181 15 [1,3,8,0,0,13,9,0,6,0,10,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e29062678c41862083102),(4,p 0x10c30a0c59b31492e5a0e29062278c41862083102),(12,p 0x10c309cc59b31492e520e25062278c41852082902),(8,p 0x10c2d98c5992d492a4a0e21061e58841842082102),(4,p 0x85b64c62cb94a49121071a2108),(2,p 0x216cc63052942108162108)] ?_
  decide +kernel

theorem step81090 : Forces 17 181 15 [1,3,8,14,0,13,9,0,6,0,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step101527 : Forces 17 181 16 [1,3,8,0,14,13,9,0,6,0,10,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d0714830941478c41862083102),(4,p 0x86185062cd98a4972d0714830841478c41862083102),(12,p 0x86184e62cd98a497290712830841478c41852082902),(8,p 0x430b6631664b524a92838841858841842082102),(4,p 0x216d9318b2e529244841c2108),(2,p 0x85b318c14a5084202108)] ?_
  decide +kernel

theorem step101528 : Forces 17 181 16 [1,3,8,15,14,13,9,0,6,0,10,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 6 27 ?_
  decide +kernel

theorem step101529 : Forces 17 181 16 [1,3,8,0,14,13,9,15,6,0,10,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10c2e9ac599314916a40a51c68a41852082902),(2,p 0xeb66318)] ?_
  decide +kernel

theorem step101530 : Forces 17 181 16 [1,3,8,0,14,13,9,0,6,15,10,0,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x430c28316358a1ac4992d0716830941478e41872083902),(1,p 0x42db263164c841c2108),(1,p 0xeb66318),(3,p 0x3a6b5a)] ?_
  decide +kernel

theorem step101531 : Forces 17 181 16 [1,3,8,0,14,13,9,0,6,0,10,15,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(2,p 0x430a0d6106acd9aa4992d0714830941478c41862083102)] ?_
  decide +kernel

theorem step128323 : Forces 17 181 17 [1,3,8,0,14,13,9,0,6,0,10,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a4992d0714830941478c41862083102),(4,p 0x42839a85062cd98a4972d0714830841478c41862083102),(12,p 0x42839a84e62cd98a497290712830841478c41852082902),(8,p 0x2141cd36631664b524a92838841858841842082102),(4,p 0x20e719318b2e529244841c2108),(2,p 0x839c318c14a5084202108)] ?_
  decide +kernel

theorem step128324 : Forces 17 181 17 [1,3,8,16,14,13,9,0,6,0,10,0,15,0,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step128325 : Forces 17 181 17 [1,3,8,0,14,13,9,16,6,0,10,0,15,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step128326 : Forces 17 181 17 [1,3,8,0,14,13,9,0,6,16,10,0,15,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step128327 : Forces 17 181 17 [1,3,8,0,14,13,9,0,6,0,10,16,15,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0x2141cd20e61072cd9aa4992d0714830941478e41862083102),(371,p 0x2141cd20e61072cd9aa4972d0714830941478c41862083102)] ?_
  decide +kernel

theorem step128328 : Forces 17 181 17 [1,3,8,0,14,13,9,0,6,0,10,0,15,16,5,2] [] Required := by
  refine collision 4 7 12 15 36 ?_
  decide +kernel

theorem step101532 : Forces 17 181 16 [1,3,8,0,14,13,9,0,6,0,10,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step128323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128325⟩, True.intro⟩, step128326⟩, True.intro⟩, step128327⟩, True.intro⟩, step128328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101533 : Forces 17 181 16 [1,3,8,0,14,13,9,0,6,0,10,0,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step81091 : Forces 17 181 15 [1,3,8,0,14,13,9,0,6,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step101527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101528⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101529⟩, True.intro⟩, step101530⟩, True.intro⟩, step101531⟩, step101532⟩, step101533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81092 : Forces 17 181 15 [1,3,8,0,0,13,9,14,6,0,10,0,0,0,5,2] [] Required := by
  refine priced 9999 [(571,p 0x86185062cd98a48c5205a8e29462678c41862083102),(96,p 0x2185d358b325a9229481e68a41842082102),(190,p 0x2185b318b325a9229481e58841842082102),(95,p 0x2185b318b2e5a9229481e58841842082102),(96,p 0x10bed98c59729491a48841842082102),(95,p 0x10b66318294a162108)] ?_
  decide +kernel

theorem step101534 : Forces 17 181 16 [1,3,8,0,0,13,9,0,6,14,10,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e29062678c41862083102),(4,p 0x86185062c6b1431892e5a0e29062278c41862083102),(12,p 0x86184e62c6b1431892e520e25062278c41852082902),(8,p 0x430b66316318a2a4a0e21061e58841842082102),(4,p 0x10b6c98c59121071a2108),(2,p 0x10b663182108162108)] ?_
  decide +kernel

theorem step101535 : Forces 17 181 16 [1,3,8,15,0,13,9,0,6,14,10,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x10b6c98c59321071a2948)] ?_
  decide +kernel

theorem step101536 : Forces 17 181 16 [1,3,8,0,15,13,9,0,6,14,10,0,0,0,5,2] [] Required := by
  refine priced 10001 [(435,p 0x430c28316358a1ac4992d0714830941478e41872083902),(579,p 0x10c2d98c58c628a92838841858841842082102),(145,p 0x42db263164c841c2108),(870,p 0xeb66318)] ?_
  decide +kernel

theorem step101537 : Forces 17 181 16 [1,3,8,0,0,13,9,15,6,14,10,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step101538 : Forces 17 181 16 [1,3,8,0,0,13,9,0,6,14,10,15,0,0,5,2] [] Required := by
  refine priced 9999 [(317,p 0x430a0d6106ac6b5435a9325a0e29062678e41872083902),(159,p 0x430a0d6106ac6b5435a9325a0e29062678c41862083102),(476,p 0x10c26b5835ab2a4a0e21061e58841842082102),(477,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step101539 : Forces 17 181 16 [1,3,8,0,0,13,9,0,6,14,10,0,15,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x42839a85062c6b143589325a0e29062678e41872083102),(334,p 0x2141cd366b16318a2a4a0e21061e58841842082102),(666,p 0x10a0e69b358b18c51525071e58841842082102)] ?_
  decide +kernel

theorem step101540 : Forces 17 181 16 [1,3,8,0,0,13,9,0,6,14,10,0,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step81093 : Forces 17 181 15 [1,3,8,0,0,13,9,0,6,14,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step101534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101535⟩, step101536⟩, True.intro⟩, True.intro⟩, step101537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101538⟩, step101539⟩, step101540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101541 : Forces 17 181 16 [1,3,8,0,0,13,9,0,6,0,10,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e29062678c41862083102),(4,p 0x86141ac20d59b31492e5a0e29062278c41862083102),(12,p 0x86141ac1cd59b31492e520e25062278c41852082902),(8,p 0x4309ad6192d492a4a0e21061e58841842082102),(4,p 0x84d6b4b94a49121071a2108),(2,p 0x84d6b452942108162108)] ?_
  decide +kernel

theorem step101542 : Forces 17 181 16 [1,3,8,15,0,13,9,0,6,0,10,14,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x4309cd60d6acc98a495250712830f18a40a51852882942),(1,p 0x2174d6b0b96a49325071a2948)] ?_
  decide +kernel

theorem step101543 : Forces 17 181 16 [1,3,8,0,15,13,9,0,6,0,10,14,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(2,p 0x430a0d6106acd9aa4992d0714830941478c41862083102)] ?_
  decide +kernel

theorem step101544 : Forces 17 181 16 [1,3,8,0,0,13,9,15,6,0,10,14,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step101545 : Forces 17 181 16 [1,3,8,0,0,13,9,0,6,15,10,14,0,0,5,2] [] Required := by
  refine priced 10004 [(561,p 0x430a0d6106ac6b5435a9325a0e29062678e41862083102),(187,p 0x10c26b5835ab2a4a0e21061e58841842082102),(187,p 0x42e9ad61321071a48841842082102),(467,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step101546 : Forces 17 181 16 [1,3,8,0,0,13,9,0,6,0,10,14,15,0,5,2] [] Required := by
  refine priced 9999 [(526,p 0x42839a41cc20e59b3549325a0e29062678e41862083102),(176,p 0x10a0e6992d492a4a0e21061e58841842082102),(175,p 0x10a0e6992d49264a0e21061e58841842082102),(176,p 0x850734b96a49325071e58841842082102)] ?_
  decide +kernel

theorem step101547 : Forces 17 181 16 [1,3,8,0,0,13,9,0,6,0,10,14,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step81094 : Forces 17 181 15 [1,3,8,0,0,13,9,0,6,0,10,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step101541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101542⟩, step101543⟩, True.intro⟩, True.intro⟩, step101544⟩, True.intro⟩, step101545⟩, True.intro⟩, True.intro⟩, step101546⟩, step101547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81095 : Forces 17 181 15 [1,3,8,0,0,13,9,0,6,0,10,0,14,0,5,2] [] Required := by
  refine priced 10000 [(465,p 0x8507350a0c59b3549325a0e29062678e41862083102),(233,p 0x850734d9ac5992d492a4a0e21061e58841842082102),(232,p 0x850734d9ac5972d49264a0e21061e58841842082102),(233,p 0x42839a6cc62cb96a49325071e58841842082102),(232,p 0x39ce18c60a528294a)] ?_
  decide +kernel

theorem step101548 : Forces 17 181 16 [1,3,8,0,0,13,9,0,6,0,10,0,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e29062678c41862083102),(4,p 0x430a0c59b31492e5a0e29062278c41862083102),(12,p 0x4309cc59b31492e520e25062278c41852082902),(8,p 0x42d98c5992d492a4a0e21061e58841842082102),(4,p 0x1b64c62cb94a49121071a2108),(2,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step101549 : Forces 17 181 16 [1,3,8,15,0,13,9,0,6,0,10,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step128329 : Forces 17 181 17 [1,3,8,0,15,13,9,0,6,0,10,0,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d0714830941478c41862083102),(4,p 0x2185062cd98a4972d0714830841478c41862083102),(12,p 0x2184e62cd98a497290712830841478c41852082902),(8,p 0x10b6631664b524a92838841858841842082102),(4,p 0x6d9318b2e529244841c2108),(2,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step128330 : Forces 17 181 17 [1,3,8,16,15,13,9,0,6,0,10,0,0,14,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step128331 : Forces 17 181 17 [1,3,8,0,15,13,9,16,6,0,10,0,0,14,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step128332 : Forces 17 181 17 [1,3,8,0,15,13,9,0,6,16,10,0,0,14,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step155263 : Forces 17 181 18 [1,3,8,0,15,13,9,0,6,0,10,16,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a4992d0714830941478c41862083102),(4,p 0x10a0d6106acd98a4972d0714830841478c41862083102),(12,p 0x10a0d60e6acd98a497290712830841478c41852082902),(8,p 0x426b5864b524a92838841858841842082102),(4,p 0x35ad2e529244841c2108),(2,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step155264 : Forces 17 181 18 [1,3,8,17,15,13,9,0,6,0,10,16,0,14,5,2] [] Required := by
  refine collision 1 4 4 6 28 ?_
  decide +kernel

theorem step155265 : Forces 17 181 18 [1,3,8,0,15,13,9,17,6,0,10,16,0,14,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step155266 : Forces 17 181 18 [1,3,8,0,15,13,9,0,6,17,10,16,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step155267 : Forces 17 181 18 [1,3,8,0,15,13,9,0,6,0,10,16,17,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x2e5a924c941c58841842082102),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step128333 : Forces 17 181 17 [1,3,8,0,15,13,9,0,6,0,10,16,0,14,5,2] [] Required := by
  refine splitGap ?_ step155263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155265⟩, True.intro⟩, step155266⟩, True.intro⟩, True.intro⟩, step155267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128334 : Forces 17 181 17 [1,3,8,0,15,13,9,0,6,0,10,0,16,14,5,2] [] Required := by
  refine collision 4 7 12 16 37 ?_
  decide +kernel

theorem step101550 : Forces 17 181 16 [1,3,8,0,15,13,9,0,6,0,10,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step128329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128331⟩, True.intro⟩, step128332⟩, True.intro⟩, step128333⟩, step128334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101551 : Forces 17 181 16 [1,3,8,0,0,13,9,15,6,0,10,0,0,14,5,2] [] Required := by
  refine collision 7 9 13 16 21 ?_
  decide +kernel

theorem step101552 : Forces 17 181 16 [1,3,8,0,0,13,9,0,6,15,10,0,0,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step128335 : Forces 17 181 17 [1,3,8,0,0,13,9,0,6,0,10,15,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e29062678c41862083102),(4,p 0x2141ac20d59b31492e5a0e29062278c41862083102),(12,p 0x2141ac1cd59b31492e520e25062278c41852082902),(8,p 0x109ad6192d492a4a0e21061e58841842082102),(4,p 0xd6b4b94a49121071a2108),(2,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step128336 : Forces 17 181 17 [1,3,8,16,0,13,9,0,6,0,10,15,0,14,5,2] [] Required := by
  refine priced 10 [(1,p 0x109cd60d6acc98a495250712830f18a40a51852882942),(1,p 0x35ad2e52924c841c314a)] ?_
  decide +kernel

theorem step155268 : Forces 17 181 18 [1,3,8,0,16,13,9,0,6,0,10,15,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a4992d0714830941478c41862083102),(4,p 0x10a0d6106acd98a4972d0714830841478c41862083102),(12,p 0x10a0d60e6acd98a497290712830841478c41852082902),(8,p 0x426b5864b524a92838841858841842082102),(4,p 0x35ad2e529244841c2108),(2,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step155269 : Forces 17 181 18 [1,3,8,17,16,13,9,0,6,0,10,15,0,14,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step155270 : Forces 17 181 18 [1,3,8,0,16,13,9,17,6,0,10,15,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68a5282108)] ?_
  decide +kernel

theorem step155271 : Forces 17 181 18 [1,3,8,0,16,13,9,0,6,17,10,15,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step155272 : Forces 17 181 18 [1,3,8,0,16,13,9,0,6,0,10,15,17,14,5,2] [] Required := by
  refine collision 4 7 12 16 38 ?_
  decide +kernel

theorem step128337 : Forces 17 181 17 [1,3,8,0,16,13,9,0,6,0,10,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step155268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155270⟩, True.intro⟩, step155271⟩, True.intro⟩, True.intro⟩, step155272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128338 : Forces 17 181 17 [1,3,8,0,0,13,9,16,6,0,10,15,0,14,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step128339 : Forces 17 181 17 [1,3,8,0,0,13,9,0,6,16,10,15,0,14,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step128340 : Forces 17 181 17 [1,3,8,0,0,13,9,0,6,0,10,15,16,14,5,2] [] Required := by
  refine priced 4 [(1,p 0xb96a49325071a48841842082102)] ?_
  decide +kernel

theorem step101553 : Forces 17 181 16 [1,3,8,0,0,13,9,0,6,0,10,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step128335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128336⟩, step128337⟩, True.intro⟩, True.intro⟩, step128338⟩, True.intro⟩, step128339⟩, True.intro⟩, True.intro⟩, step128340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101554 : Forces 17 181 16 [1,3,8,0,0,13,9,0,6,0,10,0,15,14,5,2] [] Required := by
  refine priced 4 [(1,p 0x6cc62cb96a49325071e48841842082102)] ?_
  decide +kernel

theorem step81096 : Forces 17 181 15 [1,3,8,0,0,13,9,0,6,0,10,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step101548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101549⟩, step101550⟩, True.intro⟩, True.intro⟩, step101551⟩, True.intro⟩, step101552⟩, True.intro⟩, step101553⟩, step101554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64536 : Forces 17 181 14 [1,3,8,0,0,13,9,0,6,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step81089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81090⟩, step81091⟩, True.intro⟩, True.intro⟩, step81092⟩, True.intro⟩, step81093⟩, True.intro⟩, step81094⟩, step81095⟩, step81096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64537 : Forces 17 181 14 [1,3,8,0,0,0,9,13,6,0,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(443,p 0x10c30a0c59b314918a40b51caa678c41862083102),(147,p 0x10c309ac599314916a40a51c99e68a41852082902),(148,p 0x10c2e9ac5992d4916a40a51c99e58a41852082902),(37,p 0x8616cd62cb96a48a52099e58a41842082102),(184,p 0x8616cd62cb96a48a52089e58a41842082102),(37,p 0x8616cd62cb96a48a52089e58841842082102),(222,p 0x42db2631654a5247962108),(110,p 0x75b318c1a294a)] ?_
  decide +kernel

theorem step64538 : Forces 17 181 14 [1,3,8,0,0,0,9,0,6,13,10,0,0,0,5,2] [] Required := by
  refine priced 10001 [(345,p 0x10c30a0c58d6286b1264b41caa678e41862083102),(345,p 0x10c2e9ac58c62863125ca41c99e68a41852082902),(344,p 0x8616cd62c631454941c79e58841842082102),(345,p 0x42d98c6084207962108),(345,p 0x75b318c1a294a)] ?_
  decide +kernel

end Pure17L181
