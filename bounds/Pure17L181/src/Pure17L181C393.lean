import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20401 : Forces 17 181 12 [1,3,10,0,8,0,6,0,0,9,0,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x2186184d5a8cb25a0e54931478c41862083102),(4,p 0x2186184d5a8cae5a0e54831478c41862083102),(12,p 0x2186174d5a8cae520e4c831478c41852082902),(8,p 0x2185b64c5a8baa4a0e44731458841842082102),(4,p 0x216d964b5a8aa2420e3c63142108),(2,p 0x85b64b5ac99084063182108)] ?_
  decide +kernel

theorem step20402 : Forces 17 181 12 [1,3,10,11,8,0,6,0,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c30c26ad46592d072a498a1cc40c61863083182),(4,p 0x10c30c26ad46572d072a418a1cc40c61863083182),(12,p 0x430c2e9ab5195ca41c99062873103186),(8,p 0x10c2db262d45d5250722398a),(4,p 0x10b6cb25ad455121071e318a),(2,p 0x42db25ad64c8420318c)] ?_
  decide +kernel

theorem step20403 : Forces 17 181 12 [1,3,10,0,8,11,6,0,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(143,p 0x10c30c26ad46572d0714830a41488e41872083902),(286,p 0x10c30c26ad46572d0714830841478c41862083102),(142,p 0x10c30ba6ad46572d0714830841478c41862083102),(143,p 0x10c30ba6ad4657290712830841478c41852082902),(143,p 0x42db2c96b51544841c2108),(286,p 0x42db25ad64c84202108),(714,p 0x1d6d92d6b264210),(143,p 0xd6b44a52)] ?_
  decide +kernel

theorem step20404 : Forces 17 181 12 [1,3,10,0,8,0,6,11,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 10009 [(149,p 0x10c30c282d46cc4a0624e5ca31489041872083902),(150,p 0x10c30c282d46cc4a0624e5ca31488e41872083902),(149,p 0x10c2fb662d45cb4a0524e44831458a41852082902),(298,p 0x10c2fb662d45ca4a0524e44831458a41852082902),(150,p 0x10c2eb662d45ca4a0524e44831458a41852082902),(298,p 0x10b6c96b5894a4318c)] ?_
  decide +kernel

theorem step39715 : Forces 17 181 13 [1,3,10,0,8,0,6,0,11,9,0,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30c26ad43169325a0e54931478c41862083102),(4,p 0x10c30c26ad431692e5a0e54831478c41862083102),(12,p 0x10c30ba6ad431692e520e4c831478c41852082902),(8,p 0x10c2db262d42d692a4a0e44731458841842082102),(4,p 0x85b6592d6a22420e3c63142108),(2,p 0x216d92d6b1084063182108)] ?_
  decide +kernel

theorem step39716 : Forces 17 181 13 [1,3,10,12,8,0,6,0,11,9,0,0,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step39717 : Forces 17 181 13 [1,3,10,0,8,12,6,0,11,9,0,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step39718 : Forces 17 181 13 [1,3,10,0,8,0,6,12,11,9,0,0,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x86185b356a18b48b5a05ace54931478a41852082902),(2,p 0x2185b64c5a85ad244731458a41842082102),(1,p 0x10b6c96b5863182108),(2,p 0x366318)] ?_
  decide +kernel

theorem step99250 : Forces 17 181 16 [1,3,10,0,8,0,6,0,11,9,12,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step99251 : Forces 17 181 16 [1,3,10,15,8,0,6,0,11,9,12,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430c28316358a18c4992d072a498a1cc40c61863083182),(4,p 0x430c28316358a18c4972d072a418a1cc40c61863083182),(12,p 0x10c309cc58d62863125ca41c99062873103186),(8,p 0x2185b318b18c515250722398a),(4,p 0x10b6c98c59121071e318a),(2,p 0x42d98c608420318c)] ?_
  decide +kernel

theorem step99252 : Forces 17 181 16 [1,3,10,0,8,15,6,0,11,9,12,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step99253 : Forces 17 181 16 [1,3,10,0,8,0,6,15,11,9,12,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step99254 : Forces 17 181 16 [1,3,10,0,8,0,6,0,11,9,12,15,0,0,5,2] [] Required := by
  refine priced 10001 [(385,p 0x430a0d6106ac735435a932620e54931478e41872083902),(384,p 0x218506b0735635aa2e5a0e4c831478a41852082902)] ?_
  decide +kernel

theorem step125016 : Forces 17 181 17 [1,3,10,0,8,0,6,0,11,9,12,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step125017 : Forces 17 181 17 [1,3,10,16,8,0,6,0,11,9,12,0,15,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d072a498a1cc40c61863083182),(4,p 0x2141cd428316358a18c4972d072a418a1cc40c61863083182),(12,p 0x85073509cc58d62863125ca41c99062873103186),(8,p 0x10a0e69b318b18c515250722398a),(4,p 0x10738c98c59121071e318a),(2,p 0x41ce18c608420318c)] ?_
  decide +kernel

theorem step125018 : Forces 17 181 17 [1,3,10,0,8,16,6,0,11,9,12,0,15,0,5,2] [] Required := by
  refine priced 10004 [(465,p 0x2141cd428316358a1ac4992d0714830a41478e41872083902),(233,p 0x2141cd427316358a18c4972d0714830941478c41852082902)] ?_
  decide +kernel

theorem step125019 : Forces 17 181 17 [1,3,10,0,8,0,6,16,11,9,12,0,15,0,5,2] [] Required := by
  refine priced 9996 [(345,p 0x85073509cc58d62863124c931478a41852082902),(345,p 0x85073509ac58c62863124c931478a41852082902),(344,p 0x85073509ac58c62863124c931468a41852082902)] ?_
  decide +kernel

theorem step125020 : Forces 17 181 17 [1,3,10,0,8,0,6,0,11,9,12,16,15,0,5,2] [] Required := by
  refine priced 10003 [(245,p 0x10a0e690730839641ca32620e5ca31488e41872083902),(123,p 0x10a0e69073083963dca325a0e54931478e41872083902),(430,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step125021 : Forces 17 181 17 [1,3,10,0,8,0,6,0,11,9,12,0,15,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step99255 : Forces 17 181 16 [1,3,10,0,8,0,6,0,11,9,12,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step125016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125017⟩, True.intro⟩, step125018⟩, True.intro⟩, step125019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125020⟩, True.intro⟩, step125021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99256 : Forces 17 181 16 [1,3,10,0,8,0,6,0,11,9,12,0,0,15,5,2] [] Required := by
  refine collision 8 10 13 15 20 ?_
  decide +kernel

theorem step79128 : Forces 17 181 15 [1,3,10,0,8,0,6,0,11,9,12,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step99250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99251⟩, True.intro⟩, step99252⟩, True.intro⟩, step99253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99254⟩, step99255⟩, step99256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62262 : Forces 17 181 14 [1,3,10,0,8,0,6,0,11,9,12,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step79128
  decide +kernel

theorem step39719 : Forces 17 181 13 [1,3,10,0,8,0,6,0,11,9,12,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step62262
  decide +kernel

theorem step39720 : Forces 17 181 13 [1,3,10,0,8,0,6,0,11,9,0,12,0,0,5,2] [] Required := by
  refine priced 10000 [(97,p 0x86141ac4282d4356932620e54a31488e41872083902),(97,p 0x86141ac4282d4356932620e54a31478e41872083902),(97,p 0x86141ac4272d4356932620e54a31478e41872083902),(583,p 0x86141ac3662d431692a520e4c831468a41852082902),(582,p 0xe7385ad6)] ?_
  decide +kernel

theorem step99257 : Forces 17 181 16 [1,3,10,0,8,0,6,0,11,9,0,0,12,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step99258 : Forces 17 181 16 [1,3,10,15,8,0,6,0,11,9,0,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d072a498a1cc40c61863083182),(4,p 0x42839a861356a18b4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a174d5a862d25ca41c99062873103186),(8,p 0x42839a6d9316a16b495250722398a),(4,p 0x41ce32c96b51121071e318a),(2,p 0x10738c96b588420318c)] ?_
  decide +kernel

theorem step99259 : Forces 17 181 16 [1,3,10,0,8,15,6,0,11,9,0,0,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x42839a861396a1ab4972d0714830a41478e41872083902),(1,p 0x20e7192d6b22420e)] ?_
  decide +kernel

theorem step99260 : Forces 17 181 16 [1,3,10,0,8,0,6,15,11,9,0,0,12,0,5,2] [] Required := by
  refine priced 10002 [(141,p 0x42839a861396a1ab48c5a05ace54a31488e41872083902),(422,p 0x2141cd42d9ab50b5a45ad04c831468a41852082902),(423,p 0x10a0e6a16cc5a85ad24c831468a41852082902),(563,p 0x739c64b5ac318c)] ?_
  decide +kernel

theorem step125022 : Forces 17 181 17 [1,3,10,0,8,0,6,0,11,9,15,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step125023 : Forces 17 181 17 [1,3,10,16,8,0,6,0,11,9,15,0,12,0,5,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step125024 : Forces 17 181 17 [1,3,10,0,8,16,6,0,11,9,15,0,12,0,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step125025 : Forces 17 181 17 [1,3,10,0,8,0,6,16,11,9,15,0,12,0,5,2] [] Required := by
  refine priced 9996 [(345,p 0x85073509cc58d62863124c931478a41852082902),(345,p 0x85073509ac58c62863124c931478a41852082902),(344,p 0x85073509ac58c62863124c931468a41852082902)] ?_
  decide +kernel

theorem step125026 : Forces 17 181 17 [1,3,10,0,8,0,6,0,11,9,15,16,12,0,5,2] [] Required := by
  refine priced 10003 [(245,p 0x10a0e690730839641ca32620e5ca31488e41872083902),(123,p 0x10a0e69073083963dca325a0e54931478e41872083902),(430,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step125027 : Forces 17 181 17 [1,3,10,0,8,0,6,0,11,9,15,0,12,16,5,2] [] Required := by
  refine collision 8 11 12 16 35 ?_
  decide +kernel

theorem step99261 : Forces 17 181 16 [1,3,10,0,8,0,6,0,11,9,15,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step125022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125023⟩, True.intro⟩, step125024⟩, True.intro⟩, step125025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125026⟩, True.intro⟩, step125027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99262 : Forces 17 181 16 [1,3,10,0,8,0,6,0,11,9,0,15,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x42839a41cc366ad431692e520e4c831478c41852082902),(1,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(2,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step99263 : Forces 17 181 16 [1,3,10,0,8,0,6,0,11,9,0,0,12,15,5,2] [] Required := by
  refine collision 8 10 13 15 20 ?_
  decide +kernel

theorem step79129 : Forces 17 181 15 [1,3,10,0,8,0,6,0,11,9,0,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step99257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99258⟩, True.intro⟩, step99259⟩, True.intro⟩, step99260⟩, True.intro⟩, True.intro⟩, step99261⟩, step99262⟩, True.intro⟩, step99263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62263 : Forces 17 181 14 [1,3,10,0,8,0,6,0,11,9,0,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step79129
  decide +kernel

theorem step39721 : Forces 17 181 13 [1,3,10,0,8,0,6,0,11,9,0,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step62263
  decide +kernel

theorem step39722 : Forces 17 181 13 [1,3,10,0,8,0,6,0,11,9,0,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b1084063182108)] ?_
  decide +kernel

theorem step20405 : Forces 17 181 12 [1,3,10,0,8,0,6,0,11,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step39715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39716⟩, True.intro⟩, step39717⟩, True.intro⟩, step39718⟩, True.intro⟩, True.intro⟩, step39719⟩, step39720⟩, step39721⟩, step39722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39723 : Forces 17 181 13 [1,3,10,0,8,0,6,0,0,9,11,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628cb25a0e54931478c41862083102),(4,p 0x10c30a0c58d628cae5a0e54831478c41862083102),(12,p 0x10c309cc58d628cae520e4c831478c41852082902),(8,p 0x10c2d98c58c628baa4a0e44731458841842082102),(4,p 0x85b64c62caa2420e3c63142108),(2,p 0x216cc63099084063182108)] ?_
  decide +kernel

theorem step39724 : Forces 17 181 13 [1,3,10,12,8,0,6,0,0,9,11,0,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step39725 : Forces 17 181 13 [1,3,10,0,8,12,6,0,0,9,11,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step39726 : Forces 17 181 13 [1,3,10,0,8,0,6,12,0,9,11,0,0,0,5,2] [] Required := by
  refine priced 125 [(4,p 0x86185062c83146cc4a0624e5ca31488e41872083902),(2,p 0x8617cd62c6b145cb4a0524e44831468a41852082902),(2,p 0x8617cd62c6b145cb4a0524e44831458a41852082902),(2,p 0x8616cd62c63145ca4a0524e44831458a41852082902),(7,p 0x85b318c1294863182108),(2,p 0x6b5a)] ?_
  decide +kernel

theorem step99264 : Forces 17 181 16 [1,3,10,0,8,0,6,0,12,9,11,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step99265 : Forces 17 181 16 [1,3,10,15,8,0,6,0,12,9,11,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430c28316358a18c4992d072a498a1cc40c61863083182),(4,p 0x430c28316358a18c4972d072a418a1cc40c61863083182),(12,p 0x10c309cc58d62863125ca41c99062873103186),(8,p 0x2185b318b18c515250722398a),(4,p 0x10b6c98c59121071e318a),(2,p 0x42d98c608420318c)] ?_
  decide +kernel

theorem step99266 : Forces 17 181 16 [1,3,10,0,8,15,6,0,12,9,11,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step99267 : Forces 17 181 16 [1,3,10,0,8,0,6,15,12,9,11,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step99268 : Forces 17 181 16 [1,3,10,0,8,0,6,0,12,9,11,15,0,0,5,2] [] Required := by
  refine priced 10001 [(385,p 0x430a0d6106ac735435a932620e54931478e41872083902),(384,p 0x218506b0735635aa2e5a0e4c831478a41852082902)] ?_
  decide +kernel

theorem step125028 : Forces 17 181 17 [1,3,10,0,8,0,6,0,12,9,11,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step125029 : Forces 17 181 17 [1,3,10,16,8,0,6,0,12,9,11,0,15,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d072a498a1cc40c61863083182),(4,p 0x2141cd428316358a18c4972d072a418a1cc40c61863083182),(12,p 0x85073509cc58d62863125ca41c99062873103186),(8,p 0x10a0e69b318b18c515250722398a),(4,p 0x10738c98c59121071e318a),(2,p 0x41ce18c608420318c)] ?_
  decide +kernel

theorem step125030 : Forces 17 181 17 [1,3,10,0,8,16,6,0,12,9,11,0,15,0,5,2] [] Required := by
  refine priced 10004 [(465,p 0x2141cd428316358a1ac4992d0714830a41478e41872083902),(233,p 0x2141cd427316358a18c4972d0714830941478c41852082902)] ?_
  decide +kernel

theorem step125031 : Forces 17 181 17 [1,3,10,0,8,0,6,16,12,9,11,0,15,0,5,2] [] Required := by
  refine priced 10000 [(355,p 0x2141cd428316418a1ac48c620630e5ca31488e41872083902),(178,p 0x85073509ac58d62863124c831468a41852082902),(295,p 0x42839a6cd62c631444731458a41852082902)] ?_
  decide +kernel

theorem step125032 : Forces 17 181 17 [1,3,10,0,8,0,6,0,12,9,11,16,15,0,5,2] [] Required := by
  refine priced 10003 [(245,p 0x10a0e690730839641ca32620e5ca31488e41872083902),(123,p 0x10a0e69073083963dca325a0e54931478e41872083902),(430,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step125033 : Forces 17 181 17 [1,3,10,0,8,0,6,0,12,9,11,0,15,16,5,2] [] Required := by
  refine collision 8 10 13 15 21 ?_
  decide +kernel

theorem step99269 : Forces 17 181 16 [1,3,10,0,8,0,6,0,12,9,11,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step125028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125029⟩, True.intro⟩, step125030⟩, True.intro⟩, step125031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125032⟩, True.intro⟩, step125033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99270 : Forces 17 181 16 [1,3,10,0,8,0,6,0,12,9,11,0,0,15,5,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step79130 : Forces 17 181 15 [1,3,10,0,8,0,6,0,12,9,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step99264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99265⟩, True.intro⟩, step99266⟩, True.intro⟩, step99267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99268⟩, step99269⟩, step99270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62264 : Forces 17 181 14 [1,3,10,0,8,0,6,0,12,9,11,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step79130
  decide +kernel

theorem step39727 : Forces 17 181 13 [1,3,10,0,8,0,6,0,12,9,11,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step62264
  decide +kernel

theorem step39728 : Forces 17 181 13 [1,3,10,0,8,0,6,0,0,9,11,12,0,0,5,2] [] Required := by
  refine priced 10001 [(485,p 0x86141ac20d5906a8db2620e54931488e41872083902),(98,p 0x86141ac1ad58d6a8cae520e44831468a41852082902),(97,p 0x4309cd60d6accaa520e44731458a41852082902),(97,p 0x2135ad2689083863182108),(485,p 0x39ce264210),(388,p 0x739c)] ?_
  decide +kernel

theorem step99271 : Forces 17 181 16 [1,3,10,0,8,0,6,0,0,9,11,0,12,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step99272 : Forces 17 181 16 [1,3,10,15,8,0,6,0,0,9,11,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d072a498a1cc40c61863083182),(4,p 0x42839a85062c6b146572d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b1ac5195ca41c99062873103186),(8,p 0x42839a6cc62c63145d5250722398a),(4,p 0x41ce32631655121071e318a),(2,p 0x1073863184c8420318c)] ?_
  decide +kernel

theorem step99273 : Forces 17 181 16 [1,3,10,0,8,15,6,0,0,9,11,0,12,0,5,2] [] Required := by
  refine priced 10007 [(541,p 0x42839a85062c7b146d92d0716830941488e41872083902),(540,p 0x41ce18c61544841c2108),(270,p 0x1073863184c84202108)] ?_
  decide +kernel

theorem step125034 : Forces 17 181 17 [1,3,10,0,8,0,6,15,0,9,11,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e54931478c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e54831478c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e4c831478c41852082902),(8,p 0x42839a6cc62c63145ca4a04a4e44731458841842082102),(4,p 0x839c64c62c52523c63142108),(2,p 0x839c318c1294863182108)] ?_
  decide +kernel

theorem step125035 : Forces 17 181 17 [1,3,10,16,8,0,6,15,0,9,11,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d272a498a1cc40c61863083182),(4,p 0x2141cd428316358a325a502d272a418a1cc40c61863083182),(12,p 0x85073509cc58d628c96940a49c99062873103186),(8,p 0x2141cd366316318a2e5250252722398a),(4,p 0x41ce32631629291e318a),(2,p 0x41ce18c6094a4318c)] ?_
  decide +kernel

theorem step125036 : Forces 17 181 17 [1,3,10,0,8,16,6,15,0,9,11,0,12,0,5,2] [] Required := by
  refine priced 10003 [(403,p 0x2141cd428316418a366250312716930a49488e41872083902),(134,p 0x2141cd427316358a325a502d2714930949488e41872083902),(872,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step125037 : Forces 17 181 17 [1,3,10,0,8,0,6,15,16,9,11,0,12,0,5,2] [] Required := by
  refine priced 10000 [(355,p 0x2141cd428316418a1ac48c620630e5ca31488e41872083902),(178,p 0x85073509ac58d62863124c831468a41852082902),(295,p 0x42839a6cd62c631444731458a41852082902)] ?_
  decide +kernel

theorem step125038 : Forces 17 181 17 [1,3,10,0,8,0,6,15,0,9,11,16,12,0,5,2] [] Required := by
  refine priced 61 [(2,p 0x2141cd20e61072c83946cc4a05a4e54931488e41872083902),(3,p 0x10a0e690730739664b4a0524e4c831468a41852082902),(1,p 0x1ce7094a4318c)] ?_
  decide +kernel

theorem step125039 : Forces 17 181 17 [1,3,10,0,8,0,6,15,0,9,11,0,12,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step99274 : Forces 17 181 16 [1,3,10,0,8,0,6,15,0,9,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step125034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125035⟩, True.intro⟩, step125036⟩, True.intro⟩, True.intro⟩, step125037⟩, True.intro⟩, True.intro⟩, step125038⟩, True.intro⟩, step125039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125040 : Forces 17 181 17 [1,3,10,0,8,0,6,0,15,9,11,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step125041 : Forces 17 181 17 [1,3,10,16,8,0,6,0,15,9,11,0,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step125042 : Forces 17 181 17 [1,3,10,0,8,16,6,0,15,9,11,0,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step125043 : Forces 17 181 17 [1,3,10,0,8,0,6,16,15,9,11,0,12,0,5,2] [] Required := by
  refine priced 10000 [(355,p 0x2141cd428316418a1ac48c620630e5ca31488e41872083902),(178,p 0x85073509ac58d62863124c831468a41852082902),(295,p 0x42839a6cd62c631444731458a41852082902)] ?_
  decide +kernel

theorem step125044 : Forces 17 181 17 [1,3,10,0,8,0,6,0,15,9,11,16,12,0,5,2] [] Required := by
  refine priced 10003 [(245,p 0x10a0e690730839641ca32620e5ca31488e41872083902),(123,p 0x10a0e69073083963dca325a0e54931478e41872083902),(430,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step125045 : Forces 17 181 17 [1,3,10,0,8,0,6,0,15,9,11,0,12,16,5,2] [] Required := by
  refine collision 8 11 12 16 35 ?_
  decide +kernel

theorem step99275 : Forces 17 181 16 [1,3,10,0,8,0,6,0,15,9,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step125040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125041⟩, True.intro⟩, step125042⟩, True.intro⟩, step125043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125044⟩, True.intro⟩, step125045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99276 : Forces 17 181 16 [1,3,10,0,8,0,6,0,0,9,11,15,12,0,5,2] [] Required := by
  refine priced 10005 [(229,p 0x42839a41cc20e590728db2620e54a31488e41872083902),(153,p 0x42839a41cc20e590728db25a0e54a31478e41872083902),(458,p 0x10a0e690730baa520e44831458a41852082902),(152,p 0x739c4c8420318c)] ?_
  decide +kernel

theorem step99277 : Forces 17 181 16 [1,3,10,0,8,0,6,0,0,9,11,0,12,15,5,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step79131 : Forces 17 181 15 [1,3,10,0,8,0,6,0,0,9,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step99271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99272⟩, True.intro⟩, step99273⟩, True.intro⟩, step99274⟩, step99275⟩, True.intro⟩, True.intro⟩, step99276⟩, True.intro⟩, step99277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62265 : Forces 17 181 14 [1,3,10,0,8,0,6,0,0,9,11,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step79131
  decide +kernel

theorem step39729 : Forces 17 181 13 [1,3,10,0,8,0,6,0,0,9,11,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step62265
  decide +kernel

theorem step39730 : Forces 17 181 13 [1,3,10,0,8,0,6,0,0,9,11,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63099084063182108)] ?_
  decide +kernel

theorem step20406 : Forces 17 181 12 [1,3,10,0,8,0,6,0,0,9,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step39723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39724⟩, True.intro⟩, step39725⟩, True.intro⟩, step39726⟩, step39727⟩, True.intro⟩, True.intro⟩, step39728⟩, step39729⟩, step39730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20407 : Forces 17 181 12 [1,3,10,0,8,0,6,0,0,9,0,11,0,0,5,2] [] Required := by
  refine priced 9996 [(175,p 0x10c283588505a8db2620e54a31488e41872083902),(351,p 0x10c283586cd5a8cae520e4c831478a41852082902),(351,p 0x10c283586cc5a8caa520e44831468a41852082902),(351,p 0x426b5a64b5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step39731 : Forces 17 181 13 [1,3,10,0,8,0,6,0,0,9,0,0,11,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8cb25a0e54931478c41862083102),(4,p 0x10a0e6a184d5a8cae5a0e54831478c41862083102),(12,p 0x10a0e6a174d5a8cae520e4c831478c41852082902),(8,p 0x10a0e69b64c5a8baa4a0e44731458841842082102),(4,p 0x20e71964b5a8aa2420e3c63142108),(2,p 0x839c64b5ac99084063182108)] ?_
  decide +kernel

theorem step39732 : Forces 17 181 13 [1,3,10,12,8,0,6,0,0,9,0,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x8507350c26ad46592d072a498a1cc40c61863083182),(4,p 0x8507350c26ad46572d072a418a1cc40c61863083182),(12,p 0x2141cd42e9ab5195ca41c99062873103186),(8,p 0x850734db262d45d5250722398a),(4,p 0x10738cb25ad455121071e318a),(2,p 0x41ce325ad64c8420318c)] ?_
  decide +kernel

theorem step39733 : Forces 17 181 13 [1,3,10,0,8,12,6,0,0,9,0,0,11,0,5,2] [] Required := by
  refine priced 9997 [(526,p 0x8507350c272d46d72d0716830a41488e41872083902),(527,p 0x41ce32b96b51544841c2108),(526,p 0x41ce325ad64c84202108)] ?_
  decide +kernel

theorem step39734 : Forces 17 181 13 [1,3,10,0,8,0,6,12,0,9,0,0,11,0,5,2] [] Required := by
  refine priced 9997 [(132,p 0x8507350c282d46cc4a05a4e5ca31489041872083902),(729,p 0x8507350b66ad45cb4a0524e4c831478a41852082902),(66,p 0x850734db262d45ca4a04a4e44831458841842082102),(265,p 0xe738c96b5894a4318c),(530,p 0x739c64b5ac4a52),(265,p 0xe7385ad6)] ?_
  decide +kernel

theorem step99278 : Forces 17 181 16 [1,3,10,0,8,0,6,0,12,9,0,0,11,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step99279 : Forces 17 181 16 [1,3,10,15,8,0,6,0,12,9,0,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d072a498a1cc40c61863083182),(4,p 0x42839a861356a18b4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a174d5a862d25ca41c99062873103186),(8,p 0x42839a6d9316a16b495250722398a),(4,p 0x41ce32c96b51121071e318a),(2,p 0x10738c96b588420318c)] ?_
  decide +kernel

theorem step99280 : Forces 17 181 16 [1,3,10,0,8,15,6,0,12,9,0,0,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step99281 : Forces 17 181 16 [1,3,10,0,8,0,6,15,12,9,0,0,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step125046 : Forces 17 181 17 [1,3,10,0,8,0,6,0,12,9,15,0,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step125047 : Forces 17 181 17 [1,3,10,16,8,0,6,0,12,9,15,0,11,0,5,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step125048 : Forces 17 181 17 [1,3,10,0,8,16,6,0,12,9,15,0,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step125049 : Forces 17 181 17 [1,3,10,0,8,0,6,16,12,9,15,0,11,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x85073509cc58d628631254931478a41852082902),(263,p 0x85073509ac58d62863124c831468a41852082902),(264,p 0x42839a74d62c63144c831468a41852082902)] ?_
  decide +kernel

theorem step125050 : Forces 17 181 17 [1,3,10,0,8,0,6,0,12,9,15,16,11,0,5,2] [] Required := by
  refine priced 10003 [(245,p 0x10a0e690730839641ca32620e5ca31488e41872083902),(123,p 0x10a0e69073083963dca325a0e54931478e41872083902),(430,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step125051 : Forces 17 181 17 [1,3,10,0,8,0,6,0,12,9,15,0,11,16,5,2] [] Required := by
  refine collision 8 10 13 15 21 ?_
  decide +kernel

theorem step99282 : Forces 17 181 16 [1,3,10,0,8,0,6,0,12,9,15,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step125046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125047⟩, True.intro⟩, step125048⟩, True.intro⟩, step125049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125050⟩, True.intro⟩, step125051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99283 : Forces 17 181 16 [1,3,10,0,8,0,6,0,12,9,0,15,11,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x42839a41cc366ad431692e520e4c831478c41852082902),(1,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(2,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step125052 : Forces 17 181 17 [1,3,10,0,8,0,6,0,12,9,0,0,11,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c26ad43169325a0e54931478c41862083102),(4,p 0x10c26ad431692e5a0e54831478c41862083102),(12,p 0x10ba6ad431692e520e4c831478c41852082902),(8,p 0xdb262d42d692a4a0e44731458841842082102),(4,p 0x6592d6a22420e3c63142108),(2,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step125053 : Forces 17 181 17 [1,3,10,16,8,0,6,0,12,9,0,0,11,15,5,2] [] Required := by
  refine collision 2 4 12 14 26 ?_
  decide +kernel

theorem step125054 : Forces 17 181 17 [1,3,10,0,8,16,6,0,12,9,0,0,11,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step125055 : Forces 17 181 17 [1,3,10,0,8,0,6,16,12,9,0,0,11,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step153171 : Forces 17 181 18 [1,3,10,0,8,0,6,0,12,9,16,0,11,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b143189325a0e54931478c41862083102),(4,p 0x85062c6b1431892e5a0e54831478c41862083102),(12,p 0x84e62c6b1431892e520e4c831478c41852082902),(8,p 0x366316318a2a4a0e44731458841842082102),(4,p 0x19318b22420e3c63142108),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step153172 : Forces 17 181 18 [1,3,10,17,8,0,6,0,12,9,16,0,11,15,5,2] [] Required := by
  refine collision 0 4 12 15 31 ?_
  decide +kernel

theorem step153173 : Forces 17 181 18 [1,3,10,0,8,17,6,0,12,9,16,0,11,15,5,2] [] Required := by
  refine collision 4 7 12 15 31 ?_
  decide +kernel

theorem step153174 : Forces 17 181 18 [1,3,10,0,8,0,6,17,12,9,16,0,11,15,5,2] [] Required := by
  refine priced 10000 [(588,p 0x109ac58d62863124c831468a41852082902),(588,p 0x6cc62c631444731458841842082102),(589,p 0xd98c58f1cc5162106)] ?_
  decide +kernel

theorem step153175 : Forces 17 181 18 [1,3,10,0,8,0,6,0,12,9,16,17,11,15,5,2] [] Required := by
  refine collision 10 12 12 16 33 ?_
  decide +kernel

theorem step125056 : Forces 17 181 17 [1,3,10,0,8,0,6,0,12,9,16,0,11,15,5,2] [] Required := by
  refine splitGap ?_ step153171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153172⟩, True.intro⟩, step153173⟩, True.intro⟩, step153174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125057 : Forces 17 181 17 [1,3,10,0,8,0,6,0,12,9,0,16,11,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad431692a520e4c831468a41852082902)] ?_
  decide +kernel

theorem step99284 : Forces 17 181 16 [1,3,10,0,8,0,6,0,12,9,0,0,11,15,5,2] [] Required := by
  refine splitGap ?_ step125052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125053⟩, True.intro⟩, step125054⟩, True.intro⟩, step125055⟩, True.intro⟩, True.intro⟩, step125056⟩, step125057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79132 : Forces 17 181 15 [1,3,10,0,8,0,6,0,12,9,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step99278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99279⟩, True.intro⟩, step99280⟩, True.intro⟩, step99281⟩, True.intro⟩, True.intro⟩, step99282⟩, step99283⟩, True.intro⟩, step99284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62266 : Forces 17 181 14 [1,3,10,0,8,0,6,0,12,9,0,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step79132
  decide +kernel

theorem step39735 : Forces 17 181 13 [1,3,10,0,8,0,6,0,12,9,0,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step62266
  decide +kernel

theorem step99285 : Forces 17 181 16 [1,3,10,0,8,0,6,0,0,9,12,0,11,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step99286 : Forces 17 181 16 [1,3,10,15,8,0,6,0,0,9,12,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d072a498a1cc40c61863083182),(4,p 0x42839a85062c6b146572d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b1ac5195ca41c99062873103186),(8,p 0x42839a6cc62c63145d5250722398a),(4,p 0x41ce32631655121071e318a),(2,p 0x1073863184c8420318c)] ?_
  decide +kernel

theorem step99287 : Forces 17 181 16 [1,3,10,0,8,15,6,0,0,9,12,0,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step99288 : Forces 17 181 16 [1,3,10,0,8,0,6,15,0,9,12,0,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step125058 : Forces 17 181 17 [1,3,10,0,8,0,6,0,15,9,12,0,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step125059 : Forces 17 181 17 [1,3,10,16,8,0,6,0,15,9,12,0,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step125060 : Forces 17 181 17 [1,3,10,0,8,16,6,0,15,9,12,0,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step153176 : Forces 17 181 18 [1,3,10,0,8,0,6,16,15,9,12,0,11,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac50c624631054931478c41862083102),(4,p 0x8507350a0c58d628631254831478c41862083102),(12,p 0x85073509cc58d62863124c831478c41852082902),(8,p 0x42839a6cc62c631444731458841842082102),(4,p 0x41ce3263163c63142108),(2,p 0x41ce18c6063182108)] ?_
  decide +kernel

theorem step153177 : Forces 17 181 18 [1,3,10,17,8,0,6,16,15,9,12,0,11,0,5,2] [] Required := by
  refine collision 0 4 7 9 31 ?_
  decide +kernel

theorem step153178 : Forces 17 181 18 [1,3,10,0,8,17,6,16,15,9,12,0,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 31 ?_
  decide +kernel

theorem step153179 : Forces 17 181 18 [1,3,10,0,8,0,6,16,15,9,12,17,11,0,5,2] [] Required := by
  refine collision 7 10 10 13 40 ?_
  decide +kernel

theorem step153180 : Forces 17 181 18 [1,3,10,0,8,0,6,16,15,9,12,0,11,17,5,2] [] Required := by
  refine collision 8 10 13 16 24 ?_
  decide +kernel

theorem step125061 : Forces 17 181 17 [1,3,10,0,8,0,6,16,15,9,12,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step153176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153177⟩, True.intro⟩, step153178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153179⟩, True.intro⟩, step153180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125062 : Forces 17 181 17 [1,3,10,0,8,0,6,0,15,9,12,16,11,0,5,2] [] Required := by
  refine priced 10003 [(245,p 0x10a0e690730839641ca32620e5ca31488e41872083902),(123,p 0x10a0e69073083963dca325a0e54931478e41872083902),(430,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step125063 : Forces 17 181 17 [1,3,10,0,8,0,6,0,15,9,12,0,11,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step99289 : Forces 17 181 16 [1,3,10,0,8,0,6,0,15,9,12,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step125058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125059⟩, True.intro⟩, step125060⟩, True.intro⟩, step125061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125062⟩, True.intro⟩, step125063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99290 : Forces 17 181 16 [1,3,10,0,8,0,6,0,0,9,12,15,11,0,5,2] [] Required := by
  refine priced 10005 [(229,p 0x42839a41cc20e590728db2620e54a31488e41872083902),(153,p 0x42839a41cc20e590728db25a0e54a31478e41872083902),(458,p 0x10a0e690730baa520e44831458a41852082902),(152,p 0x739c4c8420318c)] ?_
  decide +kernel

theorem step125064 : Forces 17 181 17 [1,3,10,0,8,0,6,0,0,9,12,0,11,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c58d628cb25a0e54931478c41862083102),(4,p 0x10a0c58d628cae5a0e54831478c41862083102),(12,p 0x109cc58d628cae520e4c831478c41852082902),(8,p 0xd98c58c628baa4a0e44731458841842082102),(4,p 0x64c62caa2420e3c63142108),(2,p 0xc63099084063182108)] ?_
  decide +kernel

theorem step125065 : Forces 17 181 17 [1,3,10,16,8,0,6,0,0,9,12,0,11,15,5,2] [] Required := by
  refine collision 2 4 12 14 26 ?_
  decide +kernel

theorem step125066 : Forces 17 181 17 [1,3,10,0,8,16,6,0,0,9,12,0,11,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step125067 : Forces 17 181 17 [1,3,10,0,8,0,6,16,0,9,12,0,11,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step153181 : Forces 17 181 18 [1,3,10,0,8,0,6,0,16,9,12,0,11,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b143189325a0e54931478c41862083102),(4,p 0x85062c6b1431892e5a0e54831478c41862083102),(12,p 0x84e62c6b1431892e520e4c831478c41852082902),(8,p 0x366316318a2a4a0e44731458841842082102),(4,p 0x19318b22420e3c63142108),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step153182 : Forces 17 181 18 [1,3,10,17,8,0,6,0,16,9,12,0,11,15,5,2] [] Required := by
  refine collision 0 4 12 15 31 ?_
  decide +kernel

theorem step153183 : Forces 17 181 18 [1,3,10,0,8,17,6,0,16,9,12,0,11,15,5,2] [] Required := by
  refine collision 4 7 12 15 31 ?_
  decide +kernel

theorem step153184 : Forces 17 181 18 [1,3,10,0,8,0,6,17,16,9,12,0,11,15,5,2] [] Required := by
  refine collision 7 9 12 16 33 ?_
  decide +kernel

theorem step153185 : Forces 17 181 18 [1,3,10,0,8,0,6,0,16,9,12,17,11,15,5,2] [] Required := by
  refine priced 10003 [(233,p 0x325a0e54931478e41872083902),(697,p 0x2a520e44831468a41852082902),(1163,p 0x8420318c)] ?_
  decide +kernel

theorem step125068 : Forces 17 181 17 [1,3,10,0,8,0,6,0,16,9,12,0,11,15,5,2] [] Required := by
  refine splitGap ?_ step153181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153182⟩, True.intro⟩, step153183⟩, True.intro⟩, step153184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125069 : Forces 17 181 17 [1,3,10,0,8,0,6,0,0,9,12,16,11,15,5,2] [] Required := by
  refine priced 25 [(1,p 0xdb25a0e54931478e41872083902),(1,p 0xcae520e44831468a41852082902),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step99291 : Forces 17 181 16 [1,3,10,0,8,0,6,0,0,9,12,0,11,15,5,2] [] Required := by
  refine splitGap ?_ step125064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125065⟩, True.intro⟩, step125066⟩, True.intro⟩, step125067⟩, step125068⟩, True.intro⟩, True.intro⟩, step125069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79133 : Forces 17 181 15 [1,3,10,0,8,0,6,0,0,9,12,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step99285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99286⟩, True.intro⟩, step99287⟩, True.intro⟩, step99288⟩, step99289⟩, True.intro⟩, True.intro⟩, step99290⟩, True.intro⟩, step99291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62267 : Forces 17 181 14 [1,3,10,0,8,0,6,0,0,9,12,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step79133
  decide +kernel

theorem step39736 : Forces 17 181 13 [1,3,10,0,8,0,6,0,0,9,12,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step62267
  decide +kernel

theorem step39737 : Forces 17 181 13 [1,3,10,0,8,0,6,0,0,9,0,12,11,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x850734839874d5a8cae520e4c831478c41852082902),(1,p 0xe7385ad64c8420318c)] ?_
  decide +kernel

theorem step39738 : Forces 17 181 13 [1,3,10,0,8,0,6,0,0,9,0,0,11,12,5,2] [] Required := by
  refine priced 10001 [(286,p 0x2174d5a8cae520e4c831478c41852082902),(571,p 0x216cc5a8baa520e44831458a41852082902),(286,p 0x1b64b5a8aa6420e3c731458841842082102),(571,p 0x1964b5a8aa2420e3c63142108),(286,p 0x195cb5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step20408 : Forces 17 181 12 [1,3,10,0,8,0,6,0,0,9,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step39731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39732⟩, True.intro⟩, step39733⟩, True.intro⟩, step39734⟩, step39735⟩, True.intro⟩, step39736⟩, step39737⟩, True.intro⟩, step39738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20409 : Forces 17 181 12 [1,3,10,0,8,0,6,0,0,9,0,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac99084063182108)] ?_
  decide +kernel

theorem step8494 : Forces 17 181 11 [1,3,10,0,8,0,6,0,0,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step20401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20402⟩, True.intro⟩, step20403⟩, True.intro⟩, step20404⟩, step20405⟩, True.intro⟩, step20406⟩, step20407⟩, step20408⟩, step20409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8495 : Forces 17 181 11 [1,3,0,10,8,0,6,0,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(34,p 0x2186174d5a8cae5a0e54931441883c718838c2),(778,p 0x2186174d5a8cae520e4c8314398834518828c2),(34,p 0x218616cd5a8cae520e4c8314398834518828c2),(135,p 0x2185b64c5a8cae520e4c831439882c518828c2),(51,p 0x42db25ad64c8420318c1c318818c2),(34,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step8496 : Forces 17 181 11 [1,3,0,0,8,10,6,0,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 10007 [(556,p 0x2186184e5a8dae5a0e2d061482913c718838c2),(138,p 0x10bacb25ad455321071083091c318818c2),(139,p 0x85d6572d6a2a89083891c318818c2),(139,p 0x216d95cb5a8a9084091c318818c2),(139,p 0x85b64b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step8497 : Forces 17 181 11 [1,3,0,0,8,0,6,10,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(106,p 0x218618505a8d98940c49cb94629144718838c2),(107,p 0x218618505a8d98940c49ca9462913c718838c2),(213,p 0x2186174d5a8c96940b49c990628f2c518828c2),(319,p 0x218616cc5a8b96940a49c990628f2c518828c2),(106,p 0x2185f6cc5a8b94940a49c890628b2c518828c2),(106,p 0x10b6cae5ad425290c63091c318818c2),(213,p 0x42db2b96b5094a4318c1c318818c2)] ?_
  decide +kernel

end Pure17L181
