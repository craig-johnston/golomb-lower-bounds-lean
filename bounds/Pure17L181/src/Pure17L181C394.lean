import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20410 : Forces 17 181 12 [1,3,0,0,8,0,6,0,10,9,0,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x2186184d5a862d264b41ca92628f34618830c2),(4,p 0x2186184d5a862d25cb41ca90628f34618830c2),(12,p 0x2186174d5a862d25ca41c990628f34518828c2),(8,p 0x2185b64c5a85ad254941c88e628b24418820c2),(4,p 0x10b6cb25ad444841c78c62891c318818c2),(2,p 0x42db25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step39739 : Forces 17 181 13 [1,3,11,0,8,0,6,0,10,9,0,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30c26ad43169325a0e54931478c41862083102),(4,p 0x10c30c26ad431692e5a0e54831478c41862083102),(12,p 0x10c30ba6ad431692e520e4c831478c41852082902),(8,p 0x10c2db262d42d692a4a0e44731458841842082102),(4,p 0x85b6592d6a22420e3c63142108),(2,p 0x216d92d6b1084063182108)] ?_
  decide +kernel

theorem step39740 : Forces 17 181 13 [1,3,11,12,8,0,6,0,10,9,0,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x861861356a18b4992d072a498a1cc40c61863083182),(4,p 0x861861356a18b4972d072a418a1cc40c61863083182),(12,p 0x2186174d5a862d25ca41c99062873103186),(8,p 0x8616d9316a16b495250722398a),(4,p 0x42db2c96b51121071e318a),(2,p 0x10b6c96b588420318c)] ?_
  decide +kernel

theorem step39741 : Forces 17 181 13 [1,3,11,0,8,12,6,0,10,9,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(513,p 0x861861356a1ab4972d0716830a41488e41872083902),(513,p 0x10b6cb25ad444841c2108),(769,p 0x10b6c96b5884202108)] ?_
  decide +kernel

theorem step39742 : Forces 17 181 13 [1,3,11,0,8,0,6,12,10,9,0,0,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x86185b356a18b48b5a05ace54931478a41852082902),(2,p 0x2185b64c5a85ad244731458a41842082102),(1,p 0x10b6c96b5863182108),(2,p 0x366318)] ?_
  decide +kernel

theorem step62268 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,9,12,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step62269 : Forces 17 181 14 [1,3,11,13,8,0,6,0,10,9,12,0,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step62270 : Forces 17 181 14 [1,3,11,0,8,13,6,0,10,9,12,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step62271 : Forces 17 181 14 [1,3,11,0,8,0,6,13,10,9,12,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step62272 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,9,12,13,0,0,5,2] [] Required := by
  refine priced 10000 [(155,p 0x430a0d6106ac83543da936620e5ca31488e41872083902),(52,p 0x430a0d6106ac83543da936620e5ca31478e41872083902),(156,p 0x430a0d6106ac735435a932620e54a31478e41872083902),(155,p 0x218506b0735635aa2e520e4c831478c41852082902),(259,p 0x10c2735835ab2e520e44731468a41852082902),(1088,p 0x739c)] ?_
  decide +kernel

theorem step125070 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,9,12,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step125071 : Forces 17 181 17 [1,3,11,16,8,0,6,0,10,9,12,0,13,0,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step125072 : Forces 17 181 17 [1,3,11,0,8,16,6,0,10,9,12,0,13,0,5,2] [] Required := by
  refine priced 10004 [(465,p 0x2141cd428316358a1ac4992d0714830a41478e41872083902),(233,p 0x2141cd427316358a18c4972d0714830941478c41852082902)] ?_
  decide +kernel

theorem step125073 : Forces 17 181 17 [1,3,11,0,8,0,6,16,10,9,12,0,13,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x85073509cc58d628631254931478a41852082902),(263,p 0x85073509ac58d62863124c831468a41852082902),(264,p 0x42839a74d62c63144c831468a41852082902)] ?_
  decide +kernel

theorem step125074 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,9,12,16,13,0,5,2] [] Required := by
  refine priced 10003 [(245,p 0x10a0e690730839641ca32620e5ca31488e41872083902),(123,p 0x10a0e69073083963dca325a0e54931478e41872083902),(430,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step125075 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,9,12,0,13,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step99292 : Forces 17 181 16 [1,3,11,0,8,0,6,0,10,9,12,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step125070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125071⟩, True.intro⟩, step125072⟩, True.intro⟩, step125073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125074⟩, True.intro⟩, step125075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79134 : Forces 17 181 15 [1,3,11,0,8,0,6,0,10,9,12,0,13,0,5,2] [] Required := by
  refine advance 0 3 ?_ step99292
  decide +kernel

theorem step62273 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,9,12,0,13,0,5,2] [] Required := by
  refine advance 1 3 ?_ step79134
  decide +kernel

theorem step62274 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,9,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step39743 : Forces 17 181 13 [1,3,11,0,8,0,6,0,10,9,12,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step62268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62269⟩, True.intro⟩, step62270⟩, True.intro⟩, step62271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62272⟩, step62273⟩, step62274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39744 : Forces 17 181 13 [1,3,11,0,8,0,6,0,10,9,0,12,0,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x86141ac427ad4356932620e54a31478e41872083902),(555,p 0x86141ac366ad431692e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step62275 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,9,0,0,12,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step62276 : Forces 17 181 14 [1,3,11,13,8,0,6,0,10,9,0,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d072a498a1cc40c61863083182),(4,p 0x42839a861356a18b4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a174d5a862d25ca41c99062873103186),(8,p 0x42839a6d9316a16b495250722398a),(4,p 0x41ce32c96b51121071e318a),(2,p 0x10738c96b588420318c)] ?_
  decide +kernel

theorem step62277 : Forces 17 181 14 [1,3,11,0,8,13,6,0,10,9,0,0,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step62278 : Forces 17 181 14 [1,3,11,0,8,0,6,13,10,9,0,0,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step125076 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,9,13,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step125077 : Forces 17 181 17 [1,3,11,16,8,0,6,0,10,9,13,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d072a498a1cc40c61863083182),(4,p 0x2141cd428316358a18c4972d072a418a1cc40c61863083182),(12,p 0x85073509cc58d62863125ca41c99062873103186),(8,p 0x10a0e69b318b18c515250722398a),(4,p 0x10738c98c59121071e318a),(2,p 0x41ce18c608420318c)] ?_
  decide +kernel

theorem step125078 : Forces 17 181 17 [1,3,11,0,8,16,6,0,10,9,13,0,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step125079 : Forces 17 181 17 [1,3,11,0,8,0,6,16,10,9,13,0,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step125080 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,9,13,16,12,0,5,2] [] Required := by
  refine priced 10003 [(245,p 0x10a0e690730839641ca32620e5ca31488e41872083902),(123,p 0x10a0e69073083963dca325a0e54931478e41872083902),(430,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step153186 : Forces 17 181 18 [1,3,11,0,8,0,6,0,10,9,13,0,12,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b143189325a0e54931478c41862083102),(4,p 0x85062c6b1431892e5a0e54831478c41862083102),(12,p 0x84e62c6b1431892e520e4c831478c41852082902),(8,p 0x366316318a2a4a0e44731458841842082102),(4,p 0x19318b22420e3c63142108),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step153187 : Forces 17 181 18 [1,3,11,17,8,0,6,0,10,9,13,0,12,16,5,2] [] Required := by
  refine collision 2 4 12 14 28 ?_
  decide +kernel

theorem step153188 : Forces 17 181 18 [1,3,11,0,8,17,6,0,10,9,13,0,12,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step153189 : Forces 17 181 18 [1,3,11,0,8,0,6,17,10,9,13,0,12,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step153190 : Forces 17 181 18 [1,3,11,0,8,0,6,0,10,9,13,17,12,16,5,2] [] Required := by
  refine priced 9995 [(169,p 0x325a0e54a31478e41872083902),(170,p 0x325a0e54931478c41862083102),(508,p 0x2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step125081 : Forces 17 181 17 [1,3,11,0,8,0,6,0,10,9,13,0,12,16,5,2] [] Required := by
  refine splitGap ?_ step153186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153187⟩, True.intro⟩, step153188⟩, True.intro⟩, step153189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99293 : Forces 17 181 16 [1,3,11,0,8,0,6,0,10,9,13,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step125076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125077⟩, True.intro⟩, step125078⟩, True.intro⟩, step125079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125080⟩, True.intro⟩, step125081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79135 : Forces 17 181 15 [1,3,11,0,8,0,6,0,10,9,13,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step99293
  decide +kernel

theorem step62279 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,9,13,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step79135
  decide +kernel

theorem step62280 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,9,0,13,12,0,5,2] [] Required := by
  refine priced 10002 [(83,p 0x42839a41cc4282d4356932620e54a31478e41872083902),(584,p 0x42839a41cc3a6ad431692e520e4c831478c41852082902),(250,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(333,p 0x3dce16b588420318c)] ?_
  decide +kernel

theorem step62281 : Forces 17 181 14 [1,3,11,0,8,0,6,0,10,9,0,0,12,13,5,2] [] Required := by
  refine priced 10000 [(294,p 0x10b662d431692a520e4c831478a41852082902),(294,p 0x10b662d431692a520e44731458a41852082902),(588,p 0xdb25ad42d69264a0e3c731458841842082102),(589,p 0x36c96b50b5a4990838f1cc5162106),(1176,p 0xc96b588420318c)] ?_
  decide +kernel

theorem step39745 : Forces 17 181 13 [1,3,11,0,8,0,6,0,10,9,0,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step62275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62276⟩, True.intro⟩, step62277⟩, True.intro⟩, step62278⟩, True.intro⟩, True.intro⟩, step62279⟩, step62280⟩, True.intro⟩, step62281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39746 : Forces 17 181 13 [1,3,11,0,8,0,6,0,10,9,0,0,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step20411 : Forces 17 181 12 [1,3,11,0,8,0,6,0,10,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step39739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39740⟩, True.intro⟩, step39741⟩, True.intro⟩, step39742⟩, True.intro⟩, True.intro⟩, step39743⟩, step39744⟩, step39745⟩, step39746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20412 : Forces 17 181 12 [1,3,0,11,8,0,6,0,10,9,0,0,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step20413 : Forces 17 181 12 [1,3,0,0,8,11,6,0,10,9,0,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step20414 : Forces 17 181 12 [1,3,0,0,8,0,6,11,10,9,0,0,0,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x10c30c26ad4316918b40b59ca92628f34618830c2),(1,p 0x86185d356a18b48b5a0990628f34518828c2),(2,p 0x430b6c98b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step39747 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,9,11,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628631264b41ca92628f34618830c2),(4,p 0x10c30a0c58d62863125cb41ca90628f34618830c2),(12,p 0x10c309cc58d62863125ca41c990628f34518828c2),(8,p 0x8616cc62c631454941c88e628b24418820c2),(4,p 0x42db2631644841c78c62891c318818c2),(2,p 0x10b6631821080c63091c318818c2)] ?_
  decide +kernel

theorem step62282 : Forces 17 181 14 [1,3,12,0,8,0,6,0,10,9,11,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step62283 : Forces 17 181 14 [1,3,12,13,8,0,6,0,10,9,11,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430c28316358a18c4992d072a498a1cc40c61863083182),(4,p 0x430c28316358a18c4972d072a418a1cc40c61863083182),(12,p 0x10c309cc58d62863125ca41c99062873103186),(8,p 0x2185b318b18c515250722398a),(4,p 0x10b6c98c59121071e318a),(2,p 0x42d98c608420318c)] ?_
  decide +kernel

theorem step62284 : Forces 17 181 14 [1,3,12,0,8,13,6,0,10,9,11,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step62285 : Forces 17 181 14 [1,3,12,0,8,0,6,13,10,9,11,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step62286 : Forces 17 181 14 [1,3,12,0,8,0,6,0,10,9,11,13,0,0,5,2] [] Required := by
  refine priced 10000 [(155,p 0x430a0d6106ac83543da936620e5ca31488e41872083902),(52,p 0x430a0d6106ac83543da936620e5ca31478e41872083902),(156,p 0x430a0d6106ac735435a932620e54a31478e41872083902),(155,p 0x218506b0735635aa2e520e4c831478c41852082902),(259,p 0x10c2735835ab2e520e44731468a41852082902),(1088,p 0x739c)] ?_
  decide +kernel

theorem step79136 : Forces 17 181 15 [1,3,12,0,8,0,6,0,10,9,11,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step79137 : Forces 17 181 15 [1,3,12,14,8,0,6,0,10,9,11,0,13,0,5,2] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step79138 : Forces 17 181 15 [1,3,12,0,8,14,6,0,10,9,11,0,13,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step79139 : Forces 17 181 15 [1,3,12,0,8,0,6,14,10,9,11,0,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step79140 : Forces 17 181 15 [1,3,12,0,8,0,6,0,10,9,11,14,13,0,5,2] [] Required := by
  refine priced 9997 [(490,p 0x10a0e690730839641ca32620e54931488e41872083902),(98,p 0x42839a41cc2e520e44831468a41852082902),(98,p 0x42839a39cc2a4a0e44731458a41852082902),(687,p 0xe7384210)] ?_
  decide +kernel

theorem step79141 : Forces 17 181 15 [1,3,12,0,8,0,6,0,10,9,11,0,13,14,5,2] [] Required := by
  refine collision 8 10 13 15 19 ?_
  decide +kernel

theorem step62287 : Forces 17 181 14 [1,3,12,0,8,0,6,0,10,9,11,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step79136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79137⟩, True.intro⟩, step79138⟩, True.intro⟩, step79139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79140⟩, True.intro⟩, step79141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62288 : Forces 17 181 14 [1,3,12,0,8,0,6,0,10,9,11,0,0,13,5,2] [] Required := by
  refine collision 9 11 13 16 20 ?_
  decide +kernel

theorem step39748 : Forces 17 181 13 [1,3,12,0,8,0,6,0,10,9,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step62282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62283⟩, True.intro⟩, step62284⟩, True.intro⟩, step62285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62286⟩, step62287⟩, step62288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39749 : Forces 17 181 13 [1,3,0,12,8,0,6,0,10,9,11,0,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step39750 : Forces 17 181 13 [1,3,0,0,8,12,6,0,10,9,11,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step39751 : Forces 17 181 13 [1,3,0,0,8,0,6,12,10,9,11,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430c28316358a18c48c620a92628f34618830c2),(4,p 0x21861418b1ac50c624a90628f34618830c2),(12,p 0x21861398b1ac50c624990628f34518828c2),(8,p 0x10c2d98c58c62888e628b24418820c2),(4,p 0x85b64c62c78c62891c318818c2),(2,p 0x85b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step39752 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,9,11,12,0,0,5,2] [] Required := by
  refine priced 5002 [(134,p 0x86141ac20d5906a8735264c41cb9462913c718838c2),(89,p 0x430a0d60e6ac6b545cb41c990628f34518828c2),(45,p 0x430a0d60e6ac6b545cb41c990628f2c518828c2),(89,p 0x430a0d60e6ac6b545ca41c990628f2c518828c2),(45,p 0x10ba6b5854941c78e628d2c518828c2),(446,p 0xe73818c6)] ?_
  decide +kernel

theorem step39753 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,9,11,0,12,0,5,2] [] Required := by
  refine priced 10001 [(253,p 0x8507350a0c590628731264b41cb9462913c718838c2),(253,p 0x85073509cc58d62863125cb41c990628f2c518828c2),(127,p 0x85073509ac58d62863125cb41c990628f2c518828c2),(380,p 0x2141cd3663164c941c78e628b24418820c2)] ?_
  decide +kernel

theorem step39754 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,9,11,0,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step20415 : Forces 17 181 12 [1,3,0,0,8,0,6,0,10,9,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step39747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39748⟩, step39749⟩, True.intro⟩, step39750⟩, True.intro⟩, step39751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39752⟩, step39753⟩, step39754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20416 : Forces 17 181 12 [1,3,0,0,8,0,6,0,10,9,0,11,0,0,5,2] [] Required := by
  refine priced 10005 [(230,p 0x10c283588505a872d264c41ca9462913c718838c2),(115,p 0x10c2835884e5a86ad264c41ca9462913c718838c2),(230,p 0x10c283586cc5a862d25ca41c990628d2c518828c2),(115,p 0x10c283586cc5a862d254a41c990628d2c518828c2),(115,p 0x10c283586cc5a862d254a41c88e628d2c518828c2),(689,p 0xe73818c6)] ?_
  decide +kernel

theorem step39755 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,9,0,0,11,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a862d264b41ca92628f34618830c2),(4,p 0x10a0e6a184d5a862d25cb41ca90628f34618830c2),(12,p 0x10a0e6a174d5a862d25ca41c990628f34518828c2),(8,p 0x10a0e69b64c5a85ad254941c88e628b24418820c2),(4,p 0x10738cb25ad444841c78c62891c318818c2),(2,p 0x41ce325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step62289 : Forces 17 181 14 [1,3,12,0,8,0,6,0,10,9,0,0,11,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step62290 : Forces 17 181 14 [1,3,12,13,8,0,6,0,10,9,0,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d072a498a1cc40c61863083182),(4,p 0x42839a861356a18b4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a174d5a862d25ca41c99062873103186),(8,p 0x42839a6d9316a16b495250722398a),(4,p 0x41ce32c96b51121071e318a),(2,p 0x10738c96b588420318c)] ?_
  decide +kernel

theorem step62291 : Forces 17 181 14 [1,3,12,0,8,13,6,0,10,9,0,0,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step62292 : Forces 17 181 14 [1,3,12,0,8,0,6,13,10,9,0,0,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step79142 : Forces 17 181 15 [1,3,12,0,8,0,6,0,10,9,13,0,11,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step79143 : Forces 17 181 15 [1,3,12,14,8,0,6,0,10,9,13,0,11,0,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step79144 : Forces 17 181 15 [1,3,12,0,8,14,6,0,10,9,13,0,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step79145 : Forces 17 181 15 [1,3,12,0,8,0,6,14,10,9,13,0,11,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x2141cd428316418a1ac48c620630e5ca31488e41872083902),(2,p 0x42839a74d62c631444831458a41852082902),(1,p 0x20e70c630318c),(1,p 0xe7386318)] ?_
  decide +kernel

theorem step79146 : Forces 17 181 15 [1,3,12,0,8,0,6,0,10,9,13,14,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x42839a41cc2a520e4c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step79147 : Forces 17 181 15 [1,3,12,0,8,0,6,0,10,9,13,0,11,14,5,2] [] Required := by
  refine collision 8 10 13 15 19 ?_
  decide +kernel

theorem step62293 : Forces 17 181 14 [1,3,12,0,8,0,6,0,10,9,13,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step79142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79143⟩, True.intro⟩, step79144⟩, True.intro⟩, step79145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79146⟩, True.intro⟩, step79147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62294 : Forces 17 181 14 [1,3,12,0,8,0,6,0,10,9,0,13,11,0,5,2] [] Required := by
  refine priced 10002 [(83,p 0x42839a41cc4282d4356932620e54a31478e41872083902),(584,p 0x42839a41cc3a6ad431692e520e4c831478c41852082902),(250,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(333,p 0x3dce16b588420318c)] ?_
  decide +kernel

theorem step62295 : Forces 17 181 14 [1,3,12,0,8,0,6,0,10,9,0,0,11,13,5,2] [] Required := by
  refine priced 13 [(1,p 0x10b66ad431692e520e4c831478a41852082902),(1,p 0x36c96b50b5a4990838f1cc5162106)] ?_
  decide +kernel

theorem step39756 : Forces 17 181 13 [1,3,12,0,8,0,6,0,10,9,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step62289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62290⟩, True.intro⟩, step62291⟩, True.intro⟩, step62292⟩, True.intro⟩, True.intro⟩, step62293⟩, step62294⟩, True.intro⟩, step62295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39757 : Forces 17 181 13 [1,3,0,12,8,0,6,0,10,9,0,0,11,0,5,2] [] Required := by
  refine priced 10001 [(75,p 0x8507350ba6ad431692e5a0e54931441883c718838c2),(752,p 0x8507350ba6ad431692e520e4c8314398834518828c2),(226,p 0x42839a6d9316a16b495250722398a24418820c2)] ?_
  decide +kernel

theorem step39758 : Forces 17 181 13 [1,3,0,0,8,12,6,0,10,9,0,0,11,0,5,2] [] Required := by
  refine priced 9998 [(533,p 0x8507350c272d435692e5a0e2d061482913c718838c2),(267,p 0x2141cd36b96b50b5a4990838b1c318818c2),(267,p 0x109ce6995cb5a889083891c318818c2),(133,p 0x20e7192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step39759 : Forces 17 181 13 [1,3,0,0,8,0,6,12,10,9,0,0,11,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x8507350c26ad4316918b40b59ca92628f34618830c2),(1,p 0x42839a85d356a18b48b5a0990628f34518828c2),(2,p 0x2141cd36c98b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step39760 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,9,12,0,11,0,5,2] [] Required := by
  refine priced 10001 [(253,p 0x8507350a0c590628731264b41cb9462913c718838c2),(253,p 0x85073509cc58d62863125cb41c990628f2c518828c2),(127,p 0x85073509ac58d62863125cb41c990628f2c518828c2),(380,p 0x2141cd3663164c941c78e628b24418820c2)] ?_
  decide +kernel

theorem step39761 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,9,0,12,11,0,5,2] [] Required := by
  refine priced 10007 [(101,p 0x85073483988505a86ad264c41cb9462913c718838c2),(50,p 0x850734839874d5a862d25ca41ca94628f34518828c2),(251,p 0x850734839874d5a862d25ca41c990628f34518828c2),(50,p 0x850734839874d5a862d25ca41c990628d2c518828c2),(453,p 0x850734839874d5a862d254a41c990628d2c518828c2),(50,p 0x85073483986cd5a862d254a41c990628d2c518828c2)] ?_
  decide +kernel

theorem step39762 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,9,0,0,11,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step20417 : Forces 17 181 12 [1,3,0,0,8,0,6,0,10,9,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step39755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39756⟩, step39757⟩, True.intro⟩, step39758⟩, True.intro⟩, step39759⟩, True.intro⟩, True.intro⟩, step39760⟩, step39761⟩, True.intro⟩, step39762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39763 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,9,0,0,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41ca92628f34618830c2),(4,p 0x86184d5a862d25cb41ca90628f34618830c2),(12,p 0x86174d5a862d25ca41c990628f34518828c2),(8,p 0x85b64c5a85ad254941c88e628b24418820c2),(4,p 0x36cb25ad444841c78c62891c318818c2),(2,p 0xdb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step39764 : Forces 17 181 13 [1,3,12,0,8,0,6,0,10,9,0,0,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step39765 : Forces 17 181 13 [1,3,0,12,8,0,6,0,10,9,0,0,0,11,5,2] [] Required := by
  refine priced 10004 [(73,p 0x430ba6ad431692e5a0e54a31449883c718838c2),(781,p 0x430ba6ad431692e520e4c8314398834518828c2),(122,p 0x42db262d431692e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step39766 : Forces 17 181 13 [1,3,0,0,8,12,6,0,10,9,0,0,0,11,5,2] [] Required := by
  refine collision 5 7 13 16 18 ?_
  decide +kernel

theorem step39767 : Forces 17 181 13 [1,3,0,0,8,0,6,12,10,9,0,0,0,11,5,2] [] Required := by
  refine collision 6 8 13 16 18 ?_
  decide +kernel

theorem step62296 : Forces 17 181 14 [1,3,0,0,8,0,6,0,10,9,12,0,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step62297 : Forces 17 181 14 [1,3,13,0,8,0,6,0,10,9,12,0,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step62298 : Forces 17 181 14 [1,3,0,13,8,0,6,0,10,9,12,0,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step62299 : Forces 17 181 14 [1,3,0,0,8,13,6,0,10,9,12,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step62300 : Forces 17 181 14 [1,3,0,0,8,0,6,13,10,9,12,0,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step62301 : Forces 17 181 14 [1,3,0,0,8,0,6,0,10,9,12,13,0,11,5,2] [] Required := by
  refine priced 10000 [(270,p 0x2141ac20d5906a8735264c41ca9462913c718838c2),(135,p 0x10a0d60e6ac6b545ca41c990628f2c518828c2),(406,p 0x8506b06b565ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step62302 : Forces 17 181 14 [1,3,0,0,8,0,6,0,10,9,12,0,13,11,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step39768 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,9,12,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step62296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62297⟩, step62298⟩, True.intro⟩, step62299⟩, True.intro⟩, step62300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62301⟩, step62302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39769 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,9,0,12,0,11,5,2] [] Required := by
  refine priced 10000 [(270,p 0x4283588505a872d264c41ca9462913c718838c2),(135,p 0x42835874d5a862d25ca41c990628f2c518828c2),(406,p 0x4283586cc5a862d25ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step39770 : Forces 17 181 13 [1,3,0,0,8,0,6,0,10,9,0,0,12,11,5,2] [] Required := by
  refine priced 9998 [(694,p 0x2174d5a862d25ca41c990628f34518828c2),(139,p 0x1f6cc5a85ad254a41c88e628d2c518828c2),(417,p 0x1b64b5a85ad24c941c78e628b1c318818c2),(139,p 0x195cb5a85ad24c841c78e628b1c318818c2),(139,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step20418 : Forces 17 181 12 [1,3,0,0,8,0,6,0,10,9,0,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step39763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39764⟩, step39765⟩, True.intro⟩, step39766⟩, True.intro⟩, step39767⟩, True.intro⟩, True.intro⟩, step39768⟩, step39769⟩, step39770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8498 : Forces 17 181 11 [1,3,0,0,8,0,6,0,10,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step20410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20411⟩, step20412⟩, True.intro⟩, step20413⟩, True.intro⟩, step20414⟩, True.intro⟩, True.intro⟩, step20415⟩, step20416⟩, step20417⟩, step20418⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
