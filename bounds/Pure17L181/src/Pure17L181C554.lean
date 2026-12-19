import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23002 : Forces 17 181 12 [1,3,0,0,8,0,9,0,6,0,10,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b36629264b41ca92628f34618830c2),(4,p 0x21861418b3662925cb41ca90628f34618830c2),(12,p 0x21861398b3662925ca41c990628f34518828c2),(8,p 0x2185b318b325a9254941c88e628b24418820c2),(4,p 0x216d9318b2e529244841c78c62891c318818c2),(2,p 0x216cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step43482 : Forces 17 181 13 [1,3,11,0,8,0,9,0,6,0,10,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e54931478c41862083102),(4,p 0x10c30a0c59b31492e5a0e54831478c41862083102),(12,p 0x10c309cc59b31492e520e4c831478c41852082902),(8,p 0x10c2d98c5992d492a4a0e44731458841842082102),(4,p 0x10b6c98c597294922420e3c63142108),(2,p 0x10b66318294a1084063182108)] ?_
  decide +kernel

theorem step43483 : Forces 17 181 13 [1,3,11,12,8,0,9,0,6,0,10,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x86185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x21861398b3662925ca41c99062873103186),(8,p 0x8616cc62cc96a495250722398a),(4,p 0x85b64c62cb94a49121071e318a),(2,p 0x85b318c14a508420318c)] ?_
  decide +kernel

theorem step43484 : Forces 17 181 13 [1,3,11,0,8,12,9,0,6,0,10,0,0,0,5,2] [] Required := by
  refine priced 10002 [(227,p 0x86185062cd9aa4992d0714830a41478e41872083902),(228,p 0x86185062cd98a4992d0714830941478c41862083102),(227,p 0x86185062cd98a4972d0714830941478c41862083102),(454,p 0x85b318c14a5084202108),(455,p 0x74d6b45294)] ?_
  decide +kernel

theorem step43485 : Forces 17 181 13 [1,3,11,0,8,0,9,12,6,0,10,0,0,0,5,2] [] Required := by
  refine priced 9998 [(545,p 0x86185062cd98a48c5205a8e54931478c41862083102),(182,p 0x86184d62cc98a48b5205a8e4c831468a41852082902),(182,p 0x430b663165cb52452903c731458a41842082102),(182,p 0x85b318c14a5063182108),(182,p 0x3a6b5a)] ?_
  decide +kernel

theorem step64573 : Forces 17 181 14 [1,3,11,0,8,0,9,0,6,12,10,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step64574 : Forces 17 181 14 [1,3,11,13,8,0,9,0,6,12,10,0,0,0,5,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step64575 : Forces 17 181 14 [1,3,11,0,8,13,9,0,6,12,10,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step64576 : Forces 17 181 14 [1,3,11,0,8,0,9,13,6,12,10,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step64577 : Forces 17 181 14 [1,3,11,0,8,0,9,0,6,12,10,13,0,0,5,2] [] Required := by
  refine priced 10001 [(444,p 0x430a0d6106ac6b5435a9325a0e54931478e41862083102),(45,p 0x430a0d6106ac6b5435a9325a0e4c931468c41862083102),(44,p 0x10c2735835ab2e520e44731468a41852082902),(223,p 0x10c2735835ab2e4a0e44731468a41852082902),(44,p 0x10c2735835ab2e4a0e44731458a41852082902),(489,p 0x2135ad1284063182108),(489,p 0x74d6b4318c)] ?_
  decide +kernel

theorem step64578 : Forces 17 181 14 [1,3,11,0,8,0,9,0,6,12,10,0,13,0,5,2] [] Required := by
  refine priced 9997 [(253,p 0x42839a85062c6b143589325a0e54931478e41862083102),(253,p 0x42839a85062c6b1435892e5a0e54931478c41862083102),(380,p 0x2141cd366b16318a2a4a0e3c731458841842082102),(253,p 0x10a0e69b318b2a4a0e3c731458841842082102),(127,p 0xe738318c)] ?_
  decide +kernel

theorem step64579 : Forces 17 181 14 [1,3,11,0,8,0,9,0,6,12,10,0,0,13,5,2] [] Required := by
  refine collision 8 10 13 15 18 ?_
  decide +kernel

theorem step43486 : Forces 17 181 13 [1,3,11,0,8,0,9,0,6,12,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step64573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64574⟩, True.intro⟩, step64575⟩, True.intro⟩, step64576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64577⟩, step64578⟩, step64579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43487 : Forces 17 181 13 [1,3,11,0,8,0,9,0,6,0,10,12,0,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x86141ac20d59b3549325a0e54931478e41862083102),(318,p 0x86141ac20d59b3149325a0e4c931478c41862083102),(159,p 0x86141ac1ad59931492e520e4c731468a41852082902),(317,p 0xe7385294),(635,p 0x739c)] ?_
  decide +kernel

theorem step43488 : Forces 17 181 13 [1,3,11,0,8,0,9,0,6,0,10,0,12,0,5,2] [] Required := by
  refine priced 9998 [(571,p 0x8507350a0c59b35492e5a0e54931478c41862083102),(96,p 0x85073509ac59931492e520e4c831468a41852082902),(95,p 0x850734e9ac5992d492a520e44731458a41852082902),(190,p 0x850734d98c5972d492a4a0e3c731458841842082102),(96,p 0xe7385294),(381,p 0x739c)] ?_
  decide +kernel

theorem step64580 : Forces 17 181 14 [1,3,11,0,8,0,9,0,6,0,10,0,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e54931478c41862083102),(4,p 0x430a0c59b31492e5a0e54831478c41862083102),(12,p 0x4309cc59b31492e520e4c831478c41852082902),(8,p 0x42d98c5992d492a4a0e44731458841842082102),(4,p 0x36c98c597294922420e3c63142108),(2,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step64581 : Forces 17 181 14 [1,3,11,13,8,0,9,0,6,0,10,0,0,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x2185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x861398b3662925ca41c99062873103186),(8,p 0x216cc62cc96a495250722398a),(4,p 0x1b64c62cb94a49121071e318a),(2,p 0x1b318c14a508420318c)] ?_
  decide +kernel

theorem step64582 : Forces 17 181 14 [1,3,11,0,8,13,9,0,6,0,10,0,0,12,5,2] [] Required := by
  refine priced 10004 [(72,p 0x2185062cd9aa4992d0714830941478e41862083102),(145,p 0x2185062cd9aa4972d0714830941478c41862083102),(254,p 0x2185062cd98a4972d0714830941478c41862083102),(145,p 0x2185062cd98a497290712830941478c41862083102),(109,p 0x2184e62cd98a497290712830941478c41862083102),(507,p 0x6cc630b94a4894202108)] ?_
  decide +kernel

theorem step64583 : Forces 17 181 14 [1,3,11,0,8,0,9,13,6,0,10,0,0,12,5,2] [] Required := by
  refine collision 7 9 13 16 19 ?_
  decide +kernel

theorem step64584 : Forces 17 181 14 [1,3,11,0,8,0,9,0,6,13,10,0,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step128491 : Forces 17 181 17 [1,3,11,0,8,0,9,0,6,0,10,13,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step128492 : Forces 17 181 17 [1,3,11,16,8,0,9,0,6,0,10,13,0,12,5,2] [] Required := by
  refine priced 10002 [(12,p 0x10a0d6106acf9ca49931072e518a24c40e61873083982),(6,p 0x10a0d6106ace9ca49931072a498a1cc40e61873083982),(119,p 0x10a0d6106acd9aa4992d072a498a1cc40e61863083182),(174,p 0x10a0d6106acd98a4992d072a498a1cc40c61863083182),(120,p 0x10a0d6106acd98a4972d072a498a1cc40c61863083182),(139,p 0x2141ac1cd59931492e520e4c73143988),(15,p 0x2141ac1ad59931492a520e4c73143988),(139,p 0x2141ac1ad59931492a520e4c73143188),(158,p 0x84d6b0c96a495250722398a),(86,p 0x84d6b0b96a49325071e398a),(55,p 0x39ad2e5a9225081e318a),(13,p 0x35ad2e5a9225081e318a),(55,p 0x35ad2e529225081e318a),(39,p 0x6b5a54a524318c)] ?_
  decide +kernel

theorem step128493 : Forces 17 181 17 [1,3,11,0,8,16,9,0,6,0,10,13,0,12,5,2] [] Required := by
  refine priced 14 [(1,p 0x10a0d6106acd9aa4992d0714830941478e41862083102)] ?_
  decide +kernel

theorem step128494 : Forces 17 181 17 [1,3,11,0,8,0,9,16,6,0,10,13,0,12,5,2] [] Required := by
  refine priced 9998 [(714,p 0x10a0d6106acd98a48c5205a8e4c931478c41862083102),(715,p 0xd6b4a94a4863182108)] ?_
  decide +kernel

theorem step171999 : Forces 17 181 19 [1,3,11,0,8,0,9,0,6,16,10,13,0,12,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step172000 : Forces 17 181 19 [1,3,11,18,8,0,9,0,6,16,10,13,0,12,5,2] [] Required := by
  refine collision 3 5 9 11 26 ?_
  decide +kernel

theorem step172001 : Forces 17 181 19 [1,3,11,0,8,18,9,0,6,16,10,13,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step172002 : Forces 17 181 19 [1,3,11,0,8,0,9,18,6,16,10,13,0,12,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b06b564c831468a41852082902),(1,p 0x1ad6873182108)] ?_
  decide +kernel

theorem step172003 : Forces 17 181 19 [1,3,11,0,8,0,9,0,6,16,10,13,18,12,5,2] [] Required := by
  refine priced 10006 [(313,p 0x2e5a0e4c931478c41852082902),(312,p 0x2e520e4c831478c41852082902),(313,p 0x2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step155389 : Forces 17 181 18 [1,3,11,0,8,0,9,0,6,16,10,13,0,12,5,2] [] Required := by
  refine splitGap ?_ step171999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172000⟩, True.intro⟩, step172001⟩, True.intro⟩, step172002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128495 : Forces 17 181 17 [1,3,11,0,8,0,9,0,6,16,10,13,0,12,5,2] [] Required := by
  refine advance 13 15 ?_ step155389
  decide +kernel

theorem step128496 : Forces 17 181 17 [1,3,11,0,8,0,9,0,6,0,10,13,16,12,5,2] [] Required := by
  refine priced 10002 [(455,p 0x1b35492e5a0e4c931478c41862083102),(454,p 0x1931492e520e4c831468a41852082902),(455,p 0xa528318c)] ?_
  decide +kernel

theorem step101688 : Forces 17 181 16 [1,3,11,0,8,0,9,0,6,0,10,13,0,12,5,2] [] Required := by
  refine splitGap ?_ step128491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128492⟩, True.intro⟩, step128493⟩, True.intro⟩, step128494⟩, True.intro⟩, step128495⟩, True.intro⟩, True.intro⟩, step128496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81163 : Forces 17 181 15 [1,3,11,0,8,0,9,0,6,0,10,13,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step101688
  decide +kernel

theorem step64585 : Forces 17 181 14 [1,3,11,0,8,0,9,0,6,0,10,13,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step81163
  decide +kernel

theorem step64586 : Forces 17 181 14 [1,3,11,0,8,0,9,0,6,0,10,0,13,12,5,2] [] Required := by
  refine priced 9999 [(169,p 0x10a0c59b35492e5a0e54931478c41862083102),(170,p 0x109cc59b31492e520e4c831478a41852082902),(339,p 0x109ac5992d492a4a0e44731468a41852082902),(1017,p 0x3663165cb524992838f1cc5162106)] ?_
  decide +kernel

theorem step43489 : Forces 17 181 13 [1,3,11,0,8,0,9,0,6,0,10,0,0,12,5,2] [] Required := by
  refine splitGap ?_ step64580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64581⟩, True.intro⟩, step64582⟩, True.intro⟩, step64583⟩, True.intro⟩, step64584⟩, True.intro⟩, step64585⟩, step64586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23003 : Forces 17 181 12 [1,3,11,0,8,0,9,0,6,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step43482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step43483⟩, True.intro⟩, step43484⟩, True.intro⟩, step43485⟩, True.intro⟩, step43486⟩, True.intro⟩, step43487⟩, step43488⟩, step43489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23004 : Forces 17 181 12 [1,3,0,11,8,0,9,0,6,0,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(60,p 0x10c30a0c59b354932620e5ca31449883c718838c2),(765,p 0x10c309cc59b31492e520e4c8314398834518828c2),(141,p 0x10c2d98c5992d492e520e44731439882c518828c2),(20,p 0x10bac98c5972d49264a0e3c731431882c518828c2),(121,p 0xe7385294)] ?_
  decide +kernel

theorem step23005 : Forces 17 181 12 [1,3,0,0,8,11,9,0,6,0,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(333,p 0x10c30a0c59d3549325a0e2d0614828f3c718838c2),(334,p 0x10c30a0c59b31492e5a0e290612828f34618830c2),(333,p 0x10b66318294a1084091c318818c2)] ?_
  decide +kernel

theorem step23006 : Forces 17 181 12 [1,3,0,0,8,0,9,11,6,0,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(635,p 0x10c30a0c59b314918a40b51ca92628f34618830c2),(317,p 0x8616cc62cb96a48a52078c628b24418820c2),(159,p 0x10b66318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step43490 : Forces 17 181 13 [1,3,0,0,8,0,9,0,6,11,10,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628631264b41ca92628f34618830c2),(4,p 0x10c30a0c58d62863125cb41ca90628f34618830c2),(12,p 0x10c309cc58d62863125ca41c990628f34518828c2),(8,p 0x8616cc62c631454941c88e628b24418820c2),(4,p 0x42db2631644841c78c62891c318818c2),(2,p 0x10b6631821080c63091c318818c2)] ?_
  decide +kernel

theorem step64587 : Forces 17 181 14 [1,3,12,0,8,0,9,0,6,11,10,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step64588 : Forces 17 181 14 [1,3,12,13,8,0,9,0,6,11,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step64589 : Forces 17 181 14 [1,3,12,0,8,13,9,0,6,11,10,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step64590 : Forces 17 181 14 [1,3,12,0,8,0,9,13,6,11,10,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x21861418b1ac50c624631054931478c41862083102),(4,p 0x10c30a0c58d628631254831478c41862083102),(12,p 0x10c309cc58d62863124c831478c41852082902),(8,p 0x8616cc62c631444731458841842082102),(4,p 0x42db263163c63142108),(2,p 0x42d98c6063182108)] ?_
  decide +kernel

theorem step64591 : Forces 17 181 14 [1,3,12,0,8,0,9,0,6,11,10,13,0,0,5,2] [] Required := by
  refine priced 9997 [(526,p 0x430a0d6106ac735435a9325a0e54931478e41862083102),(263,p 0x10c26b5835ab2e520e3c731458a41852082902),(264,p 0x2135ad22420e3c63142108),(263,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step64592 : Forces 17 181 14 [1,3,12,0,8,0,9,0,6,11,10,0,13,0,5,2] [] Required := by
  refine priced 9997 [(253,p 0x42839a85062c6b143589325a0e54931478e41862083102),(253,p 0x42839a85062c6b1435892e5a0e54931478c41862083102),(380,p 0x2141cd366b16318a2a4a0e3c731458841842082102),(253,p 0x10a0e69b318b2a4a0e3c731458841842082102),(127,p 0xe738318c)] ?_
  decide +kernel

theorem step64593 : Forces 17 181 14 [1,3,12,0,8,0,9,0,6,11,10,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step43491 : Forces 17 181 13 [1,3,12,0,8,0,9,0,6,11,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step64587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64588⟩, True.intro⟩, step64589⟩, True.intro⟩, step64590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64591⟩, step64592⟩, step64593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43492 : Forces 17 181 13 [1,3,0,12,8,0,9,0,6,11,10,0,0,0,5,2] [] Required := by
  refine priced 9997 [(88,p 0x86185062c73143589325a0e5ca31449883c718838c2),(103,p 0x86184e62c6b1431892e5a0e4c8314398834518828c2),(619,p 0x86184e62c6b1431892e520e4c8314398834518828c2),(44,p 0x8616cc62c631431892e520e44731439882c518828c2),(59,p 0x8616cc62c631431892e520e44731431882c518828c2),(44,p 0x21859318b2a4a0e3c731431882c518828c2),(44,p 0x42d98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step43493 : Forces 17 181 13 [1,3,0,0,8,12,9,0,6,11,10,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step43494 : Forces 17 181 13 [1,3,0,0,8,0,9,12,6,11,10,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step43495 : Forces 17 181 13 [1,3,0,0,8,0,9,0,6,11,10,12,0,0,5,2] [] Required := by
  refine priced 10001 [(241,p 0x86141ac20d5906a8735264c41cb9462913c718838c2),(241,p 0x86141ac20d58e6a86b5264c41ca92628f3c618830c2),(241,p 0x2184e6b06b565ca41c78e628d2c518828c2),(361,p 0x426b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step43496 : Forces 17 181 13 [1,3,0,0,8,0,9,0,6,11,10,0,12,0,5,2] [] Required := by
  refine priced 10003 [(215,p 0x8507350a0c58e6286b1264b41ca92628f34618830c2),(370,p 0x8507350a0c58d6286b125cb41ca92628f34618830c2),(369,p 0x2141cd36631654941c78e628b2c418820c2),(31,p 0x2141cd36631654941c78e628b1c318818c2),(30,p 0x2141cd3663164c841c78e628b1c318818c2),(31,p 0x2141cd3663164c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step43497 : Forces 17 181 13 [1,3,0,0,8,0,9,0,6,11,10,0,0,12,5,2] [] Required := by
  refine collision 8 10 13 15 17 ?_
  decide +kernel

theorem step23007 : Forces 17 181 12 [1,3,0,0,8,0,9,0,6,11,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step43490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43491⟩, step43492⟩, True.intro⟩, step43493⟩, True.intro⟩, step43494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step43495⟩, step43496⟩, step43497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23008 : Forces 17 181 12 [1,3,0,0,8,0,9,0,6,0,10,11,0,0,5,2] [] Required := by
  refine priced 10001 [(85,p 0x10c2835841ab3a6a9264c41ca92628f3c718838c2),(86,p 0x10c2835841ab366a9264c41ca92628f3c618830c2),(171,p 0x10c2835841ab366a9264c41ca92628f34618830c2),(85,p 0x10c2835841ab366a9264b41c992628f34618830c2),(257,p 0x10c2835841ab36629264b41c992628f34618830c2),(85,p 0x10c2735835ab32629254941c78e628d2c518828c2),(684,p 0xe73818c6)] ?_
  decide +kernel

theorem step23009 : Forces 17 181 12 [1,3,0,0,8,0,9,0,6,0,10,0,11,0,5,2] [] Required := by
  refine priced 10002 [(526,p 0x10a0e6a1418b366a925cb41ca92628f34618830c2),(132,p 0x10a0e6a1398b3662925ca41c990628d2c518828c2),(263,p 0x10a0e69b318b2e5a9254941c78e628b24418820c2),(132,p 0x10a0e69b318b2e5a924c941c78e628b24418820c2)] ?_
  decide +kernel

theorem step43498 : Forces 17 181 13 [1,3,0,0,8,0,9,0,6,0,10,0,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step43499 : Forces 17 181 13 [1,3,12,0,8,0,9,0,6,0,10,0,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step43500 : Forces 17 181 13 [1,3,0,12,8,0,9,0,6,0,10,0,0,11,5,2] [] Required := by
  refine priced 10002 [(170,p 0x4309cc59b31492e5a0e4c9314398834618830c2),(511,p 0x4309cc59b31492e520e4c8314398834518828c2),(170,p 0x4309cc59931492e520e4c8314398834518828c2),(85,p 0x42e9ac59931492e520e4c831439882c518828c2),(43,p 0x42d98c59931492e520e3c731431882c518828c2)] ?_
  decide +kernel

theorem step43501 : Forces 17 181 13 [1,3,0,0,8,12,9,0,6,0,10,0,0,11,5,2] [] Required := by
  refine priced 9999 [(132,p 0x430a0c59b3549325a0e2d061482913c718838c2),(133,p 0x430a0c59b3549325a0e290612828f3c618830c2),(132,p 0x430a0c59b35492e5a0e290612828f3c618830c2),(265,p 0x430a0c59b31492e5a0e290612828f34618830c2),(133,p 0x10b663165cb524990838b1c318818c2),(132,p 0xd98c61729491084091c318818c2),(199,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step43502 : Forces 17 181 13 [1,3,0,0,8,0,9,12,6,0,10,0,0,11,5,2] [] Required := by
  refine collision 7 9 13 16 18 ?_
  decide +kernel

theorem step43503 : Forces 17 181 13 [1,3,0,0,8,0,9,0,6,12,10,0,0,11,5,2] [] Required := by
  refine collision 8 10 13 16 18 ?_
  decide +kernel

theorem step43504 : Forces 17 181 13 [1,3,0,0,8,0,9,0,6,0,10,12,0,11,5,2] [] Required := by
  refine priced 10003 [(370,p 0x42835841ab366a9264b41c992628f34618830c2),(371,p 0x42835841ab36629264b41c992628f34618830c2),(370,p 0x2a529221080c63091c318818c2)] ?_
  decide +kernel

theorem step43505 : Forces 17 181 13 [1,3,0,0,8,0,9,0,6,0,10,0,12,11,5,2] [] Required := by
  refine priced 10000 [(714,p 0x21398b3662925ca41c990628f34518828c2),(715,p 0x1b318b2e5a924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step23010 : Forces 17 181 12 [1,3,0,0,8,0,9,0,6,0,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step43498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43499⟩, step43500⟩, True.intro⟩, step43501⟩, True.intro⟩, step43502⟩, True.intro⟩, step43503⟩, True.intro⟩, step43504⟩, step43505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9469 : Forces 17 181 11 [1,3,0,0,8,0,9,0,6,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step23002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23003⟩, step23004⟩, True.intro⟩, step23005⟩, True.intro⟩, step23006⟩, True.intro⟩, step23007⟩, True.intro⟩, step23008⟩, step23009⟩, step23010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9470 : Forces 17 181 11 [1,3,0,0,8,0,9,0,6,0,0,10,0,0,5,2] [] Required := by
  refine priced 10006 [(455,p 0x218506b10b66a9264b41ca92628f3c618830c2),(202,p 0x218506b0db262925ca41c990628d2c518828c2),(202,p 0x218506b0db2629254a41c98e628d2c518828c2),(50,p 0x20e71754a524318c1c318818c2),(101,p 0x839c5ca528318c1c318818c2)] ?_
  decide +kernel

theorem step9471 : Forces 17 181 11 [1,3,0,0,8,0,9,0,6,0,0,0,10,0,5,2] [] Required := by
  refine priced 9999 [(388,p 0x2141cd430b66a925cb41ca92628f34618830c2),(243,p 0x2141cd42eb662925ca41c990628f34518828c2),(97,p 0x2141cd42db262925ca41c990628d2c518828c2),(194,p 0x2141cd36cae5a9254941c78e628b24418820c2),(146,p 0x2141cd36cae5a924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step23011 : Forces 17 181 12 [1,3,0,0,8,0,9,0,6,0,0,0,0,10,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c30b6629264b41ca92628f34618830c2),(4,p 0x10c30b662925cb41ca90628f34618830c2),(12,p 0x10c2eb662925ca41c990628f34518828c2),(8,p 0x10b6cb25a9254941c88e628b24418820c2),(4,p 0xdb2cae529244841c78c62891c318818c2),(2,p 0x36cae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step23012 : Forces 17 181 12 [1,3,11,0,8,0,9,0,6,0,0,0,0,10,5,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step23013 : Forces 17 181 12 [1,3,0,11,8,0,9,0,6,0,0,0,0,10,5,2] [] Required := by
  refine priced 9998 [(21,p 0x86185d3549325a0e5cb31451883c718838c2),(46,p 0x86175b31492e5a0e54931449883c718838c2),(739,p 0x86175b31492e520e4c8314398834518828c2),(45,p 0x8616d931492e520e4c8314398834518828c2),(11,p 0x85b65931492e520e4c831439882c518828c2),(107,p 0x85b65931492e520e44731431882c518828c2),(10,p 0x85b6572d492e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step23014 : Forces 17 181 12 [1,3,0,0,8,11,9,0,6,0,0,0,0,10,5,2] [] Required := by
  refine priced 10003 [(108,p 0x86185d3549325a0e29061482913c718838c2),(108,p 0x86185b3549325a0e290612828f3c618830c2),(108,p 0x86185b3149325a0e290612828f34618830c2),(217,p 0x86185b31492e5a0e290612828f34618830c2),(162,p 0x86175931492e520e290612828f34618830c2),(162,p 0x216d95cb524990838b1c318818c2),(216,p 0xdb2baa52921c318818c2)] ?_
  decide +kernel

theorem step23015 : Forces 17 181 12 [1,3,0,0,8,0,9,11,6,0,0,0,0,10,5,2] [] Required := by
  refine collision 7 9 13 16 17 ?_
  decide +kernel

theorem step23016 : Forces 17 181 12 [1,3,0,0,8,0,9,0,6,11,0,0,0,10,5,2] [] Required := by
  refine collision 8 10 13 16 17 ?_
  decide +kernel

theorem step43506 : Forces 17 181 13 [1,3,0,0,8,0,9,0,6,0,11,0,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step43507 : Forces 17 181 13 [1,3,12,0,8,0,9,0,6,0,11,0,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step43508 : Forces 17 181 13 [1,3,0,12,8,0,9,0,6,0,11,0,0,10,5,2] [] Required := by
  refine priced 10002 [(170,p 0x4309cc59b31492e5a0e4c9314398834618830c2),(511,p 0x4309cc59b31492e520e4c8314398834518828c2),(170,p 0x4309cc59931492e520e4c8314398834518828c2),(85,p 0x42e9ac59931492e520e4c831439882c518828c2),(43,p 0x42d98c59931492e520e3c731431882c518828c2)] ?_
  decide +kernel

theorem step43509 : Forces 17 181 13 [1,3,0,0,8,12,9,0,6,0,11,0,0,10,5,2] [] Required := by
  refine priced 9999 [(132,p 0x430a0c59b3549325a0e2d061482913c718838c2),(133,p 0x430a0c59b3549325a0e290612828f3c618830c2),(132,p 0x430a0c59b35492e5a0e290612828f3c618830c2),(265,p 0x430a0c59b31492e5a0e290612828f34618830c2),(133,p 0x10b663165cb524990838b1c318818c2),(132,p 0xd98c61729491084091c318818c2),(199,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step43510 : Forces 17 181 13 [1,3,0,0,8,0,9,12,6,0,11,0,0,10,5,2] [] Required := by
  refine priced 10003 [(129,p 0x430a0c59b314918a40b51ca92629134618830c2),(65,p 0x430a0c59b314918a40b51ca92628f34618830c2),(129,p 0x430a0c599314916a40b51c992628f34618830c2),(64,p 0x4309cc599314916a40b51c992628f2c518828c2),(387,p 0x4309cc599314916a40b51c990628d2c518828c2),(65,p 0x4309ac5972d4916a40a51c990628d2c518828c2),(129,p 0x216cc62cb96a48a52088e628b2c418820c2),(193,p 0xdb263165ca52478c62891c318818c2)] ?_
  decide +kernel

theorem step64594 : Forces 17 181 14 [1,3,0,0,8,0,9,0,6,12,11,0,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step64595 : Forces 17 181 14 [1,3,13,0,8,0,9,0,6,12,11,0,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step64596 : Forces 17 181 14 [1,3,0,13,8,0,9,0,6,12,11,0,0,10,5,2] [] Required := by
  refine priced 10003 [(110,p 0x2185062c83143989325a0e5ca31449883c718838c2),(147,p 0x2185062c83143589325a0e54931441883c718838c2),(175,p 0x2184e62c6b1431892e5a0e4c831439882c518828c2),(422,p 0x2174d62c631431892e520e44731439882c518828c2),(129,p 0x42d98c59325071e398a24418820c2)] ?_
  decide +kernel

theorem step64597 : Forces 17 181 14 [1,3,0,0,8,13,9,0,6,12,11,0,0,10,5,2] [] Required := by
  refine priced 10005 [(446,p 0x2185062c83143989325a0e2d061482933c718838c2),(32,p 0x2185062c6b1435892e5a0e2d061482933c718838c2),(63,p 0x2164c62ca92838d2c418820c2),(160,p 0x2164c62c990838b1c318818c2),(637,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step64598 : Forces 17 181 14 [1,3,0,0,8,0,9,13,6,12,11,0,0,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step64599 : Forces 17 181 14 [1,3,0,0,8,0,9,0,6,12,11,13,0,10,5,2] [] Required := by
  refine priced 9999 [(185,p 0x2141ac20d5906a8835264c41cb9462913c718838c2),(185,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(371,p 0x84e6b06b565ca41c88e628d2c518828c2),(370,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step64600 : Forces 17 181 14 [1,3,0,0,8,0,9,0,6,12,11,0,13,10,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step43511 : Forces 17 181 13 [1,3,0,0,8,0,9,0,6,12,11,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step64594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64595⟩, step64596⟩, True.intro⟩, step64597⟩, True.intro⟩, step64598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64599⟩, step64600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64601 : Forces 17 181 14 [1,3,0,0,8,0,9,0,6,0,11,12,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step64602 : Forces 17 181 14 [1,3,13,0,8,0,9,0,6,0,11,12,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step64603 : Forces 17 181 14 [1,3,0,13,8,0,9,0,6,0,11,12,0,10,5,2] [] Required := by
  refine priced 9998 [(190,p 0x2141ac20d59d354932620e54931441883c718838c2),(316,p 0x2141ac1cd59b31492e520e4c8314398834518828c2),(190,p 0x2141ac1cd59931492e520e4c831439882c518828c2),(190,p 0x2139ac1ad59931492e520e44731439882c518828c2),(63,p 0x2139ac1ad5992d492a4a0e44731431882c518828c2)] ?_
  decide +kernel

theorem step64604 : Forces 17 181 14 [1,3,0,0,8,13,9,0,6,0,11,12,0,10,5,2] [] Required := by
  refine priced 9997 [(48,p 0x2141ac20d59d3549325a0e29061282913c718838c2),(95,p 0x2141ac20d59d3549325a0e290612828f3c618830c2),(47,p 0x2141ac20d59b3549325a0e290612828f3c618830c2),(381,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(143,p 0x2141ac20d59b31492e5a0e250612828f34618830c2),(143,p 0x1ad69729491084091c318818c2),(95,p 0x6b5a294a1084091c318818c2),(143,p 0x35ad14a5091c318818c2)] ?_
  decide +kernel

theorem step64605 : Forces 17 181 14 [1,3,0,0,8,0,9,13,6,0,11,12,0,10,5,2] [] Required := by
  refine priced 10000 [(33,p 0x2141ac20d59d354918a40c51ca92628f34618830c2),(455,p 0x2141ac20d59b314918a40b51ca92628f34618830c2),(32,p 0x2141ac20d59b314918a40b51c992628f34518828c2),(163,p 0x2141ac1cd59b314916a40a51c990628f34518828c2),(32,p 0x2141ac1cd59b314916a40a51c990628d2c518828c2),(98,p 0x2139ac1ad599314916a40a51c88e628d2c518828c2),(341,p 0x6b5a294a0c63091c318818c2)] ?_
  decide +kernel

theorem step81164 : Forces 17 181 15 [1,3,0,0,8,0,9,0,6,13,11,12,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step81165 : Forces 17 181 15 [1,3,14,0,8,0,9,0,6,13,11,12,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step81166 : Forces 17 181 15 [1,3,0,14,8,0,9,0,6,13,11,12,0,10,5,2] [] Required := by
  refine priced 84 [(2,p 0x10a0d6106ac7b5435a932620e5c931441883c718838c2),(5,p 0x42835839ab2e520e4c731439882c518828c2),(2,p 0x6b5a44841c398c1c318818c2),(1,p 0x8420398c1c318818c2)] ?_
  decide +kernel

theorem step81167 : Forces 17 181 15 [1,3,0,0,8,14,9,0,6,13,11,12,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step81168 : Forces 17 181 15 [1,3,0,0,8,0,9,14,6,13,11,12,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step81169 : Forces 17 181 15 [1,3,0,0,8,0,9,0,6,13,11,12,14,10,5,2] [] Required := by
  refine collision 9 11 12 14 24 ?_
  decide +kernel

theorem step64606 : Forces 17 181 14 [1,3,0,0,8,0,9,0,6,13,11,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step81164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81165⟩, step81166⟩, True.intro⟩, step81167⟩, True.intro⟩, step81168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64607 : Forces 17 181 14 [1,3,0,0,8,0,9,0,6,0,11,12,13,10,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step43512 : Forces 17 181 13 [1,3,0,0,8,0,9,0,6,0,11,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step64601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64602⟩, step64603⟩, True.intro⟩, step64604⟩, True.intro⟩, step64605⟩, True.intro⟩, step64606⟩, True.intro⟩, True.intro⟩, step64607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43513 : Forces 17 181 13 [1,3,0,0,8,0,9,0,6,0,11,0,12,10,5,2] [] Required := by
  refine priced 10000 [(714,p 0x21398b3662925ca41c990628f34518828c2),(715,p 0x1b318b2e5a924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step23017 : Forces 17 181 12 [1,3,0,0,8,0,9,0,6,0,11,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step43506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43507⟩, step43508⟩, True.intro⟩, step43509⟩, True.intro⟩, step43510⟩, True.intro⟩, step43511⟩, True.intro⟩, step43512⟩, step43513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43514 : Forces 17 181 13 [1,3,0,0,8,0,9,0,6,0,0,11,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b10b6629264b41ca92628f34618830c2),(4,p 0x8506b10b662925cb41ca90628f34618830c2),(12,p 0x8506b0eb662925ca41c990628f34518828c2),(8,p 0x84d6b0cb25a9254941c88e628b24418820c2),(4,p 0xd6b4cae529244841c78c62891c318818c2),(2,p 0x35ad2e529421080c63091c318818c2)] ?_
  decide +kernel

theorem step43515 : Forces 17 181 13 [1,3,12,0,8,0,9,0,6,0,0,11,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step43516 : Forces 17 181 13 [1,3,0,12,8,0,9,0,6,0,0,11,0,10,5,2] [] Required := by
  refine priced 9998 [(138,p 0x42835875b3149325a0e4c9314398834618830c2),(642,p 0x42835875b31492e520e4c8314398834518828c2),(137,p 0x4283586d931492e520e4c8314398834518828c2),(46,p 0x3a6b586592d492a520e44731431882c518828c2),(46,p 0x35ad32b94a49121071e318a1c318818c2)] ?_
  decide +kernel

theorem step43517 : Forces 17 181 13 [1,3,0,0,8,12,9,0,6,0,0,11,0,10,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835885b3149325a0e290612828f34618830c2),(1,p 0x42835875b31492e520e250610828f34518828c2),(1,p 0x6b5a5d529491084091c318818c2)] ?_
  decide +kernel

theorem step43518 : Forces 17 181 13 [1,3,0,0,8,0,9,12,6,0,0,11,0,10,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835885b314918a40b51ca92628f34618830c2),(1,p 0x42835875b314916a40a51c990628f34518828c2),(1,p 0x6b5a5d529490c63091c318818c2)] ?_
  decide +kernel

theorem step64608 : Forces 17 181 14 [1,3,0,0,8,0,9,0,6,12,0,11,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step64609 : Forces 17 181 14 [1,3,13,0,8,0,9,0,6,12,0,11,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step64610 : Forces 17 181 14 [1,3,0,13,8,0,9,0,6,12,0,11,0,10,5,2] [] Required := by
  refine priced 10001 [(90,p 0x2141ac4282d4396932620e5ca31449883c718838c2),(90,p 0x2141ac3a6ad431692e5a0e4c8314398834518828c2),(451,p 0x2141ac3a6ad431692e520e4c8314398834518828c2),(90,p 0x2141ac3662d431692e520e4c831439882c518828c2),(270,p 0x2139ac3262d431692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step64611 : Forces 17 181 14 [1,3,0,0,8,13,9,0,6,12,0,11,0,10,5,2] [] Required := by
  refine priced 10003 [(234,p 0x2141ac4282d4396932620e29061482913c718838c2),(117,p 0x2141ac4272d4356932620e29061482913c718838c2),(175,p 0x2141ac3a6ad431692a520e290612828f2c518828c2),(176,p 0x2141ac3662d431692a520e250610828f2c518828c2),(526,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step64612 : Forces 17 181 14 [1,3,0,0,8,0,9,13,6,12,0,11,0,10,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac426ad4316918b40b59ca92628f34618830c2),(1,p 0x10a0d61d356a18b48b5a0990628f34518828c2),(1,p 0x6b5a2d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step64613 : Forces 17 181 14 [1,3,0,0,8,0,9,0,6,12,13,11,0,10,5,2] [] Required := by
  refine priced 9999 [(370,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(371,p 0x8506b06b565ca41c88e628d2c518828c2),(370,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step64614 : Forces 17 181 14 [1,3,0,0,8,0,9,0,6,12,0,11,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step43519 : Forces 17 181 13 [1,3,0,0,8,0,9,0,6,12,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step64608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64609⟩, step64610⟩, True.intro⟩, step64611⟩, True.intro⟩, step64612⟩, True.intro⟩, True.intro⟩, step64613⟩, True.intro⟩, step64614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64615 : Forces 17 181 14 [1,3,0,0,8,0,9,0,6,0,12,11,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step64616 : Forces 17 181 14 [1,3,13,0,8,0,9,0,6,0,12,11,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step64617 : Forces 17 181 14 [1,3,0,13,8,0,9,0,6,0,12,11,0,10,5,2] [] Required := by
  refine priced 9998 [(190,p 0x2141ac20d59d354932620e54931441883c718838c2),(316,p 0x2141ac1cd59b31492e520e4c8314398834518828c2),(190,p 0x2141ac1cd59931492e520e4c831439882c518828c2),(190,p 0x2139ac1ad59931492e520e44731439882c518828c2),(63,p 0x2139ac1ad5992d492a4a0e44731431882c518828c2)] ?_
  decide +kernel

theorem step64618 : Forces 17 181 14 [1,3,0,0,8,13,9,0,6,0,12,11,0,10,5,2] [] Required := by
  refine priced 9997 [(48,p 0x2141ac20d59d3549325a0e29061282913c718838c2),(95,p 0x2141ac20d59d3549325a0e290612828f3c618830c2),(47,p 0x2141ac20d59b3549325a0e290612828f3c618830c2),(381,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(143,p 0x2141ac20d59b31492e5a0e250612828f34618830c2),(143,p 0x1ad69729491084091c318818c2),(95,p 0x6b5a294a1084091c318818c2),(143,p 0x35ad14a5091c318818c2)] ?_
  decide +kernel

theorem step64619 : Forces 17 181 14 [1,3,0,0,8,0,9,13,6,0,12,11,0,10,5,2] [] Required := by
  refine priced 10000 [(33,p 0x2141ac20d59d354918a40c51ca92628f34618830c2),(455,p 0x2141ac20d59b314918a40b51ca92628f34618830c2),(32,p 0x2141ac20d59b314918a40b51c992628f34518828c2),(163,p 0x2141ac1cd59b314916a40a51c990628f34518828c2),(32,p 0x2141ac1cd59b314916a40a51c990628d2c518828c2),(98,p 0x2139ac1ad599314916a40a51c88e628d2c518828c2),(341,p 0x6b5a294a0c63091c318818c2)] ?_
  decide +kernel

theorem step64620 : Forces 17 181 14 [1,3,0,0,8,0,9,0,6,13,12,11,0,10,5,2] [] Required := by
  refine priced 10000 [(58,p 0x2141ac20d58e6a86b5264b41ca92628f3c618830c2),(465,p 0x2141ac20d58d6a86b5264b41ca92628f34618830c2),(175,p 0x8506b06b565ca41c990628f2c518828c2),(116,p 0x8506b06b565ca41c88e628d2c518828c2),(349,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step64621 : Forces 17 181 14 [1,3,0,0,8,0,9,0,6,0,12,11,13,10,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step43520 : Forces 17 181 13 [1,3,0,0,8,0,9,0,6,0,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step64615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64616⟩, step64617⟩, True.intro⟩, step64618⟩, True.intro⟩, step64619⟩, True.intro⟩, step64620⟩, True.intro⟩, True.intro⟩, step64621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43521 : Forces 17 181 13 [1,3,0,0,8,0,9,0,6,0,0,11,12,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629264b41ca92628f34618830c2),(4,p 0x10b662925cb41ca90628f34618830c2),(12,p 0xeb662925ca41c990628f34518828c2),(8,p 0xcb25a9254941c88e628b24418820c2),(4,p 0xcae529244841c78c62891c318818c2),(2,p 0x2e529421080c63091c318818c2)] ?_
  decide +kernel

theorem step23018 : Forces 17 181 12 [1,3,0,0,8,0,9,0,6,0,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step43514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43515⟩, step43516⟩, True.intro⟩, step43517⟩, True.intro⟩, step43518⟩, True.intro⟩, step43519⟩, step43520⟩, True.intro⟩, step43521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23019 : Forces 17 181 12 [1,3,0,0,8,0,9,0,6,0,0,0,11,10,5,2] [] Required := by
  refine priced 10000 [(714,p 0x42eb662925ca41c990628f34518828c2),(715,p 0x36cae5a924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step9472 : Forces 17 181 11 [1,3,0,0,8,0,9,0,6,0,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step23011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23012⟩, step23013⟩, True.intro⟩, step23014⟩, True.intro⟩, step23015⟩, True.intro⟩, step23016⟩, step23017⟩, step23018⟩, step23019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3502 : Forces 17 181 10 [1,3,0,0,8,0,0,9,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(408,p 0x430c30b6629231482ea92628f34618830c2),(132,p 0x430c2eb6629231482e992628d34518828c2),(160,p 0x430c2db25a922d482a992628d2c518828c2),(132,p 0x430c2db25a922d482a990628d2c518828c2),(72,p 0x430b6cb25a922d482678c628b2c518828c2),(8,p 0x217595d729491e68c62891c318818c2),(73,p 0x217595d529491e68c62891c318818c2),(7,p 0x42735a5d529491e68c62891c318818c2),(7,p 0x109ad69754a52478c63091c318818c2),(73,p 0x426b5a5ca52878c63091c318818c2)] ?_
  decide +kernel

end Pure17L181
