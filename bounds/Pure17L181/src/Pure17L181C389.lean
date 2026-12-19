import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20356 : Forces 17 181 12 [1,3,10,0,8,0,6,0,9,0,0,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x2186185b3149325a0e54931478c41862083102),(4,p 0x2186185b31492e5a0e54831478c41862083102),(12,p 0x2186175b31492e520e4c831478c41852082902),(8,p 0x2185b6592d492a4a0e44731458841842082102),(4,p 0x216d9657294922420e3c63142108),(2,p 0x85b657294a1084063182108)] ?_
  decide +kernel

theorem step20357 : Forces 17 181 12 [1,3,10,11,8,0,6,0,9,0,0,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c30c2d98a4992d072a498a1cc40c61863083182),(4,p 0x10c30c2d98a4972d072a418a1cc40c61863083182),(12,p 0x430c2eb662925ca41c99062873103186),(8,p 0x10c2db2c96a495250722398a),(4,p 0x10b6cb2b94a49121071e318a),(2,p 0x42db2b94a508420318c)] ?_
  decide +kernel

theorem step20358 : Forces 17 181 12 [1,3,10,0,8,11,6,0,9,0,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(248,p 0x10c30c2d9aa4992d0714830a41488e41872083902),(125,p 0x10c30c2d98a4992d0714830941478c41862083102),(248,p 0x10c30bed98a4972d0714830941478c41862083102),(124,p 0x42db2bae529244841c2108),(808,p 0x42db2b94a5084202108),(497,p 0x35ad2e5294)] ?_
  decide +kernel

theorem step20359 : Forces 17 181 12 [1,3,10,0,8,0,6,11,9,0,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(357,p 0x10c30c2d98a48c5205a8e54931478c41862083102),(179,p 0x10c30bad98a48b5205a8e4c931478c41852082902),(178,p 0x10c30b6c98a48b520528e4c831468a41852082902),(179,p 0x10c2eb6c96a48b520528e4c831458a41852082902),(357,p 0x42db2b94a5063182108)] ?_
  decide +kernel

theorem step39595 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,11,0,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30c26ad43169325a0e54931478c41862083102),(4,p 0x10c30c26ad431692e5a0e54831478c41862083102),(12,p 0x10c30ba6ad431692e520e4c831478c41852082902),(8,p 0x10c2db262d42d692a4a0e44731458841842082102),(4,p 0x85b6592d6a22420e3c63142108),(2,p 0x216d92d6b1084063182108)] ?_
  decide +kernel

theorem step39596 : Forces 17 181 13 [1,3,10,12,8,0,6,0,9,11,0,0,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step39597 : Forces 17 181 13 [1,3,10,0,8,12,6,0,9,11,0,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step39598 : Forces 17 181 13 [1,3,10,0,8,0,6,12,9,11,0,0,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x86185b356a18b48b5a05ace54931478a41852082902),(2,p 0x2185b64c5a85ad244731458a41842082102),(1,p 0x10b6c96b5863182108),(2,p 0x366318)] ?_
  decide +kernel

theorem step99191 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,11,12,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step99192 : Forces 17 181 16 [1,3,10,15,8,0,6,0,9,11,12,0,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step99193 : Forces 17 181 16 [1,3,10,0,8,15,6,0,9,11,12,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step99194 : Forces 17 181 16 [1,3,10,0,8,0,6,15,9,11,12,0,0,0,5,2] [] Required := by
  refine priced 10000 [(255,p 0x430c28316418a1ac48c620630e5ca31488e41872083902),(63,p 0x10c309ac58d62863124c831468a41852082902),(637,p 0x86174d62c631444831458a41852082902),(574,p 0x1f6cc630318c)] ?_
  decide +kernel

theorem step99195 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,11,12,15,0,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x430a0d6106ac735435a932620e54a31478e41872083902),(555,p 0x218506b06b5635aa2e520e4c831478a41852082902),(278,p 0x3a6b5a)] ?_
  decide +kernel

theorem step124896 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,11,12,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step124897 : Forces 17 181 17 [1,3,10,16,8,0,6,0,9,11,12,0,15,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d072a498a1cc40c61863083182),(4,p 0x2141cd428316358a18c4972d072a418a1cc40c61863083182),(12,p 0x85073509cc58d62863125ca41c99062873103186),(8,p 0x10a0e69b318b18c515250722398a),(4,p 0x10738c98c59121071e318a),(2,p 0x41ce18c608420318c)] ?_
  decide +kernel

theorem step124898 : Forces 17 181 17 [1,3,10,0,8,16,6,0,9,11,12,0,15,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x2141cd428316398a1ac4992d0716830a41488e41872083902)] ?_
  decide +kernel

theorem step124899 : Forces 17 181 17 [1,3,10,0,8,0,6,16,9,11,12,0,15,0,5,2] [] Required := by
  refine priced 10000 [(355,p 0x2141cd428316418a1ac48c620630e5ca31488e41872083902),(178,p 0x85073509ac58d62863124c831468a41852082902),(295,p 0x42839a6cd62c631444731458a41852082902)] ?_
  decide +kernel

theorem step124900 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,11,12,16,15,0,5,2] [] Required := by
  refine priced 9996 [(120,p 0x10a0e69073083963dca32620e5ca31488e41872083902),(121,p 0x10a0e690730839639ca325a0e54a31478e41872083902),(602,p 0x42839a41cc2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step124901 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,11,12,0,15,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step99196 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,11,12,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step124896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124897⟩, True.intro⟩, step124898⟩, True.intro⟩, step124899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124900⟩, True.intro⟩, step124901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99197 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,11,12,0,0,15,5,2] [] Required := by
  refine collision 8 10 13 15 20 ?_
  decide +kernel

theorem step79069 : Forces 17 181 15 [1,3,10,0,8,0,6,0,9,11,12,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step99191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99192⟩, True.intro⟩, step99193⟩, True.intro⟩, step99194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99195⟩, step99196⟩, step99197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62108 : Forces 17 181 14 [1,3,10,0,8,0,6,0,9,11,12,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step79069
  decide +kernel

theorem step39599 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,11,12,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step62108
  decide +kernel

theorem step39600 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,11,0,12,0,0,5,2] [] Required := by
  refine priced 10000 [(97,p 0x86141ac4282d4356932620e54a31488e41872083902),(97,p 0x86141ac4282d4356932620e54a31478e41872083902),(97,p 0x86141ac4272d4356932620e54a31478e41872083902),(583,p 0x86141ac3662d431692a520e4c831468a41852082902),(582,p 0xe7385ad6)] ?_
  decide +kernel

theorem step99198 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,11,0,0,12,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step99199 : Forces 17 181 16 [1,3,10,15,8,0,6,0,9,11,0,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d072a498a1cc40c61863083182),(4,p 0x42839a861356a18b4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a174d5a862d25ca41c99062873103186),(8,p 0x42839a6d9316a16b495250722398a),(4,p 0x41ce32c96b51121071e318a),(2,p 0x10738c96b588420318c)] ?_
  decide +kernel

theorem step99200 : Forces 17 181 16 [1,3,10,0,8,15,6,0,9,11,0,0,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x42839a861396a1ab4972d0714830a41478e41872083902),(1,p 0x20e7192d6b22420e)] ?_
  decide +kernel

theorem step99201 : Forces 17 181 16 [1,3,10,0,8,0,6,15,9,11,0,0,12,0,5,2] [] Required := by
  refine priced 10002 [(141,p 0x42839a861396a1ab48c5a05ace54a31488e41872083902),(422,p 0x2141cd42d9ab50b5a45ad04c831468a41852082902),(423,p 0x10a0e6a16cc5a85ad24c831468a41852082902),(563,p 0x739c64b5ac318c)] ?_
  decide +kernel

theorem step124902 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,11,15,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step124903 : Forces 17 181 17 [1,3,10,16,8,0,6,0,9,11,15,0,12,0,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step124904 : Forces 17 181 17 [1,3,10,0,8,16,6,0,9,11,15,0,12,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x2141cd428316398a1ac4992d0716830a41488e41872083902)] ?_
  decide +kernel

theorem step124905 : Forces 17 181 17 [1,3,10,0,8,0,6,16,9,11,15,0,12,0,5,2] [] Required := by
  refine priced 10002 [(635,p 0x85073509ac58d62863124c831468a41852082902),(159,p 0x42839a74d62c631444731468a41852082902),(317,p 0x42839a74d62c631444731458a41842082102),(159,p 0x42839a6cd62c631444731458a41842082102)] ?_
  decide +kernel

theorem step124906 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,11,15,16,12,0,5,2] [] Required := by
  refine priced 9996 [(120,p 0x10a0e69073083963dca32620e5ca31488e41872083902),(121,p 0x10a0e690730839639ca325a0e54a31478e41872083902),(602,p 0x42839a41cc2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step124907 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,11,15,0,12,16,5,2] [] Required := by
  refine collision 8 11 12 16 35 ?_
  decide +kernel

theorem step99202 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,11,15,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step124902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124903⟩, True.intro⟩, step124904⟩, True.intro⟩, step124905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124906⟩, True.intro⟩, step124907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99203 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,11,0,15,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x42839a41cc366ad431692e520e4c831478c41852082902),(1,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(2,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step99204 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,11,0,0,12,15,5,2] [] Required := by
  refine collision 8 10 13 15 20 ?_
  decide +kernel

theorem step79070 : Forces 17 181 15 [1,3,10,0,8,0,6,0,9,11,0,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step99198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99199⟩, True.intro⟩, step99200⟩, True.intro⟩, step99201⟩, True.intro⟩, True.intro⟩, step99202⟩, step99203⟩, True.intro⟩, step99204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62109 : Forces 17 181 14 [1,3,10,0,8,0,6,0,9,11,0,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step79070
  decide +kernel

theorem step39601 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,11,0,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step62109
  decide +kernel

theorem step39602 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,11,0,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b1084063182108)] ?_
  decide +kernel

theorem step20360 : Forces 17 181 12 [1,3,10,0,8,0,6,0,9,11,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step39595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39596⟩, True.intro⟩, step39597⟩, True.intro⟩, step39598⟩, True.intro⟩, True.intro⟩, step39599⟩, step39600⟩, step39601⟩, step39602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39603 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,0,11,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e54931478c41862083102),(4,p 0x10c30a0c59b31492e5a0e54831478c41862083102),(12,p 0x10c309cc59b31492e520e4c831478c41852082902),(8,p 0x10c2d98c5992d492a4a0e44731458841842082102),(4,p 0x10b6c98c597294922420e3c63142108),(2,p 0x10b66318294a1084063182108)] ?_
  decide +kernel

theorem step39604 : Forces 17 181 13 [1,3,10,12,8,0,6,0,9,0,11,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x86185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x21861398b3662925ca41c99062873103186),(8,p 0x8616cc62cc96a495250722398a),(4,p 0x85b64c62cb94a49121071e318a),(2,p 0x85b318c14a508420318c)] ?_
  decide +kernel

theorem step39605 : Forces 17 181 13 [1,3,10,0,8,12,6,0,9,0,11,0,0,0,5,2] [] Required := by
  refine priced 10002 [(312,p 0x86185062cd9aa4992d0716830a41488e41872083902),(1,p 0x86185062cd9aa4972d0716830a41488e41872083902),(312,p 0x86185062cd98a4972d0714830941478c41862083102),(625,p 0x85b318c14a5084202108),(625,p 0x74d6b45294)] ?_
  decide +kernel

theorem step39606 : Forces 17 181 13 [1,3,10,0,8,0,6,12,9,0,11,0,0,0,5,2] [] Required := by
  refine priced 9997 [(86,p 0x86185062cd98a48c5205a8e54931488e41872083902),(257,p 0x86185062cd98a48c5205a8e54931478c41862083102),(86,p 0x86185062cd98a48b5205a8e54931478c41862083102),(429,p 0x86184d62cc98a48b5205a8e4c831468a41852082902),(215,p 0x85b318c14a5063182108),(343,p 0x3a6b5a)] ?_
  decide +kernel

theorem step99205 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,12,11,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step99206 : Forces 17 181 16 [1,3,10,15,8,0,6,0,9,12,11,0,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step99207 : Forces 17 181 16 [1,3,10,0,8,15,6,0,9,12,11,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step99208 : Forces 17 181 16 [1,3,10,0,8,0,6,15,9,12,11,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step99209 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,12,11,15,0,0,5,2] [] Required := by
  refine priced 10001 [(385,p 0x430a0d6106ac735435a932620e54931478e41872083902),(384,p 0x218506b0735635aa2e5a0e4c831478a41852082902)] ?_
  decide +kernel

theorem step124908 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,12,11,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step124909 : Forces 17 181 17 [1,3,10,16,8,0,6,0,9,12,11,0,15,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d072a498a1cc40c61863083182),(4,p 0x2141cd428316358a18c4972d072a418a1cc40c61863083182),(12,p 0x85073509cc58d62863125ca41c99062873103186),(8,p 0x10a0e69b318b18c515250722398a),(4,p 0x10738c98c59121071e318a),(2,p 0x41ce18c608420318c)] ?_
  decide +kernel

theorem step124910 : Forces 17 181 17 [1,3,10,0,8,16,6,0,9,12,11,0,15,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x2141cd428316398a1ac4992d0716830a41488e41872083902)] ?_
  decide +kernel

theorem step124911 : Forces 17 181 17 [1,3,10,0,8,0,6,16,9,12,11,0,15,0,5,2] [] Required := by
  refine priced 10000 [(355,p 0x2141cd428316418a1ac48c620630e5ca31488e41872083902),(178,p 0x85073509ac58d62863124c831468a41852082902),(295,p 0x42839a6cd62c631444731458a41852082902)] ?_
  decide +kernel

theorem step124912 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,12,11,16,15,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0e690730839639ca32620e54931478e41872083902),(1,p 0x850734839839cb2e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step124913 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,12,11,0,15,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step99210 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,12,11,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step124908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124909⟩, True.intro⟩, step124910⟩, True.intro⟩, step124911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124912⟩, True.intro⟩, step124913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124914 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,12,11,0,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e54931478c41862083102),(4,p 0x2185062c6b1431892e5a0e54831478c41862083102),(12,p 0x2184e62c6b1431892e520e4c831478c41852082902),(8,p 0x10b66316318a2a4a0e44731458841842082102),(4,p 0x6d9318b22420e3c63142108),(2,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step124915 : Forces 17 181 17 [1,3,10,16,8,0,6,0,9,12,11,0,0,15,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c4992d072a498a1cc40c61863083182),(4,p 0x10c28316358a18c4972d072a418a1cc40c61863083182),(12,p 0x4309cc58d62863125ca41c99062873103186),(8,p 0x85b318b18c515250722398a),(4,p 0x36c98c59121071e318a),(2,p 0xd98c608420318c)] ?_
  decide +kernel

theorem step124916 : Forces 17 181 17 [1,3,10,0,8,16,6,0,9,12,11,0,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step124917 : Forces 17 181 17 [1,3,10,0,8,0,6,16,9,12,11,0,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step153130 : Forces 17 181 18 [1,3,10,0,8,0,6,0,9,12,11,16,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step153131 : Forces 17 181 18 [1,3,10,17,8,0,6,0,9,12,11,16,0,15,5,2] [] Required := by
  refine collision 2 4 10 12 27 ?_
  decide +kernel

theorem step153132 : Forces 17 181 18 [1,3,10,0,8,17,6,0,9,12,11,16,0,15,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step153133 : Forces 17 181 18 [1,3,10,0,8,0,6,17,9,12,11,16,0,15,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step153134 : Forces 17 181 18 [1,3,10,0,8,0,6,0,9,12,11,16,17,15,5,2] [] Required := by
  refine collision 9 12 12 16 39 ?_
  decide +kernel

theorem step124918 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,12,11,16,0,15,5,2] [] Required := by
  refine splitGap ?_ step153130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153131⟩, True.intro⟩, step153132⟩, True.intro⟩, step153133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153135 : Forces 17 181 18 [1,3,10,0,8,0,6,0,9,12,11,0,16,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b143189325a0e54931478c41862083102),(4,p 0x85062c6b1431892e5a0e54831478c41862083102),(12,p 0x84e62c6b1431892e520e4c831478c41852082902),(8,p 0x366316318a2a4a0e44731458841842082102),(4,p 0x19318b22420e3c63142108),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step153136 : Forces 17 181 18 [1,3,10,17,8,0,6,0,9,12,11,0,16,15,5,2] [] Required := by
  refine collision 1 5 12 16 38 ?_
  decide +kernel

theorem step153137 : Forces 17 181 18 [1,3,10,0,8,17,6,0,9,12,11,0,16,15,5,2] [] Required := by
  refine collision 4 7 12 14 31 ?_
  decide +kernel

theorem step153138 : Forces 17 181 18 [1,3,10,0,8,0,6,17,9,12,11,0,16,15,5,2] [] Required := by
  refine collision 7 10 12 16 38 ?_
  decide +kernel

theorem step171291 : Forces 17 181 19 [1,3,10,0,8,0,6,0,9,12,11,17,16,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step171292 : Forces 17 181 19 [1,3,10,18,8,0,6,0,9,12,11,17,16,15,5,2] [] Required := by
  refine collision 2 5 12 15 36 ?_
  decide +kernel

theorem step171293 : Forces 17 181 19 [1,3,10,0,8,18,6,0,9,12,11,17,16,15,5,2] [] Required := by
  refine collision 4 7 8 11 32 ?_
  decide +kernel

theorem step171294 : Forces 17 181 19 [1,3,10,0,8,0,6,18,9,12,11,17,16,15,5,2] [] Required := by
  refine collision 6 9 11 13 33 ?_
  decide +kernel

theorem step153139 : Forces 17 181 18 [1,3,10,0,8,0,6,0,9,12,11,17,16,15,5,2] [] Required := by
  refine splitGap ?_ step171291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171292⟩, True.intro⟩, step171293⟩, True.intro⟩, step171294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124919 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,12,11,0,16,15,5,2] [] Required := by
  refine splitGap ?_ step153135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153136⟩, True.intro⟩, step153137⟩, True.intro⟩, step153138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99211 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,12,11,0,0,15,5,2] [] Required := by
  refine splitGap ?_ step124914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124915⟩, True.intro⟩, step124916⟩, True.intro⟩, step124917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124918⟩, step124919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79071 : Forces 17 181 15 [1,3,10,0,8,0,6,0,9,12,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step99205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99206⟩, True.intro⟩, step99207⟩, True.intro⟩, step99208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99209⟩, step99210⟩, step99211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62110 : Forces 17 181 14 [1,3,10,0,8,0,6,0,9,12,11,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step79071
  decide +kernel

theorem step39607 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,12,11,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step62110
  decide +kernel

theorem step39608 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,0,11,12,0,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x86141ac20d59d354932620e54931478e41872083902),(134,p 0x86141ac20d59b31492e5a0e4c931478c41852082902),(66,p 0x86141ac1cd59b31492e5a0e4c831478c41852082902),(67,p 0x86141ac1cd59b31492e520e4c831478a41852082902),(200,p 0x86141ac1ad59931492e520e4c831468a41852082902),(933,p 0x739c)] ?_
  decide +kernel

theorem step99212 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,0,11,0,12,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b3149325a0e54931478c41862083102),(4,p 0x8507350a0c59b31492e5a0e54831478c41862083102),(12,p 0x85073509cc59b31492e520e4c831478c41852082902),(8,p 0x850734d98c5992d492a4a0e44731458841842082102),(4,p 0x10738c98c597294922420e3c63142108),(2,p 0x107386318294a1084063182108)] ?_
  decide +kernel

theorem step99213 : Forces 17 181 16 [1,3,10,15,8,0,6,0,9,0,11,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a4992d072a498a1cc40c61863083182),(4,p 0x42839a85062cd98a4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b3662925ca41c99062873103186),(8,p 0x42839a6cc62cc96a495250722398a),(4,p 0x839c64c62cb94a49121071e318a),(2,p 0x839c318c14a508420318c)] ?_
  decide +kernel

theorem step99214 : Forces 17 181 16 [1,3,10,0,8,15,6,0,9,0,11,0,12,0,5,2] [] Required := by
  refine priced 9997 [(476,p 0x42839a85062cd9aa4972d0714830941478e41872083902),(476,p 0x2141cd366b165cb524992838841858841842082102),(1429,p 0x39ce18c60a5284210)] ?_
  decide +kernel

theorem step99215 : Forces 17 181 16 [1,3,10,0,8,0,6,15,9,0,11,0,12,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x42839a84e62cd98a48b5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step124920 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,15,11,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step124921 : Forces 17 181 17 [1,3,10,16,8,0,6,0,9,15,11,0,12,0,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step124922 : Forces 17 181 17 [1,3,10,0,8,16,6,0,9,15,11,0,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step124923 : Forces 17 181 17 [1,3,10,0,8,0,6,16,9,15,11,0,12,0,5,2] [] Required := by
  refine priced 9996 [(345,p 0x85073509cc58d62863124c931478a41852082902),(345,p 0x85073509ac58c62863124c931478a41852082902),(344,p 0x85073509ac58c62863124c931468a41852082902)] ?_
  decide +kernel

theorem step124924 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,15,11,16,12,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0e690730839639ca32620e54931478e41872083902),(1,p 0x850734839839cb2e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step124925 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,15,11,0,12,16,5,2] [] Required := by
  refine collision 8 11 12 16 35 ?_
  decide +kernel

theorem step99216 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,15,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step124920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124921⟩, True.intro⟩, step124922⟩, True.intro⟩, step124923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124924⟩, True.intro⟩, step124925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99217 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,0,11,15,12,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x42839a41cc20e59b35492e5a0e4c931478c41862083102),(435,p 0x42839a41cc1ce59b31492e520e4c831478a41852082902),(434,p 0x39ce14a508420318c)] ?_
  decide +kernel

theorem step124926 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,0,11,0,12,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c59b3149325a0e54931478c41862083102),(4,p 0x10a0c59b31492e5a0e54831478c41862083102),(12,p 0x109cc59b31492e520e4c831478c41852082902),(8,p 0xd98c5992d492a4a0e44731458841842082102),(4,p 0xc98c597294922420e3c63142108),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step124927 : Forces 17 181 17 [1,3,10,16,8,0,6,0,9,0,11,0,12,15,5,2] [] Required := by
  refine collision 2 5 12 16 34 ?_
  decide +kernel

theorem step124928 : Forces 17 181 17 [1,3,10,0,8,16,6,0,9,0,11,0,12,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step124929 : Forces 17 181 17 [1,3,10,0,8,0,6,16,9,0,11,0,12,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step124930 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,16,11,0,12,15,5,2] [] Required := by
  refine collision 9 11 12 14 27 ?_
  decide +kernel

theorem step124931 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,0,11,16,12,15,5,2] [] Required := by
  refine collision 10 12 12 14 27 ?_
  decide +kernel

theorem step99218 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,0,11,0,12,15,5,2] [] Required := by
  refine splitGap ?_ step124926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124927⟩, True.intro⟩, step124928⟩, True.intro⟩, step124929⟩, True.intro⟩, step124930⟩, True.intro⟩, step124931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79072 : Forces 17 181 15 [1,3,10,0,8,0,6,0,9,0,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step99212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99213⟩, True.intro⟩, step99214⟩, True.intro⟩, step99215⟩, True.intro⟩, step99216⟩, True.intro⟩, step99217⟩, True.intro⟩, step99218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62111 : Forces 17 181 14 [1,3,10,0,8,0,6,0,9,0,11,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step79072
  decide +kernel

theorem step39609 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,0,11,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step62111
  decide +kernel

theorem step99219 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,0,11,0,0,12,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e54931478c41862083102),(4,p 0x430a0c59b31492e5a0e54831478c41862083102),(12,p 0x4309cc59b31492e520e4c831478c41852082902),(8,p 0x42d98c5992d492a4a0e44731458841842082102),(4,p 0x36c98c597294922420e3c63142108),(2,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step99220 : Forces 17 181 16 [1,3,10,15,8,0,6,0,9,0,11,0,0,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x2185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x861398b3662925ca41c99062873103186),(8,p 0x216cc62cc96a495250722398a),(4,p 0x1b64c62cb94a49121071e318a),(2,p 0x1b318c14a508420318c)] ?_
  decide +kernel

theorem step99221 : Forces 17 181 16 [1,3,10,0,8,15,6,0,9,0,11,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step99222 : Forces 17 181 16 [1,3,10,0,8,0,6,15,9,0,11,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5063182108)] ?_
  decide +kernel

theorem step124932 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,15,11,0,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e54931478c41862083102),(4,p 0x2185062c6b1431892e5a0e54831478c41862083102),(12,p 0x2184e62c6b1431892e520e4c831478c41852082902),(8,p 0x10b66316318a2a4a0e44731458841842082102),(4,p 0x6d9318b22420e3c63142108),(2,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step124933 : Forces 17 181 17 [1,3,10,16,8,0,6,0,9,15,11,0,0,12,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step124934 : Forces 17 181 17 [1,3,10,0,8,16,6,0,9,15,11,0,0,12,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step124935 : Forces 17 181 17 [1,3,10,0,8,0,6,16,9,15,11,0,0,12,5,2] [] Required := by
  refine priced 8 [(1,p 0x216cd62c631444831458a41852082902),(2,p 0x6cc630318c)] ?_
  decide +kernel

theorem step171295 : Forces 17 181 19 [1,3,10,0,8,0,6,0,9,15,11,16,0,12,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step171296 : Forces 17 181 19 [1,3,10,18,8,0,6,0,9,15,11,16,0,12,5,2] [] Required := by
  refine collision 3 5 9 11 26 ?_
  decide +kernel

theorem step171297 : Forces 17 181 19 [1,3,10,0,8,18,6,0,9,15,11,16,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step171298 : Forces 17 181 19 [1,3,10,0,8,0,6,18,9,15,11,16,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step171299 : Forces 17 181 19 [1,3,10,0,8,0,6,0,9,15,11,16,18,12,5,2] [] Required := by
  refine collision 8 11 12 15 35 ?_
  decide +kernel

theorem step153140 : Forces 17 181 18 [1,3,10,0,8,0,6,0,9,15,11,16,0,12,5,2] [] Required := by
  refine splitGap ?_ step171295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171296⟩, True.intro⟩, step171297⟩, True.intro⟩, step171298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124936 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,15,11,16,0,12,5,2] [] Required := by
  refine advance 13 15 ?_ step153140
  decide +kernel

theorem step124937 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,15,11,0,16,12,5,2] [] Required := by
  refine collision 8 11 12 16 35 ?_
  decide +kernel

theorem step99223 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,15,11,0,0,12,5,2] [] Required := by
  refine splitGap ?_ step124932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124933⟩, True.intro⟩, step124934⟩, True.intro⟩, step124935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124936⟩, step124937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124938 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,0,11,15,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step124939 : Forces 17 181 17 [1,3,10,16,8,0,6,0,9,0,11,15,0,12,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step124940 : Forces 17 181 17 [1,3,10,0,8,16,6,0,9,0,11,15,0,12,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106acd98a4972d0714830941478e41872083902),(3,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step124941 : Forces 17 181 17 [1,3,10,0,8,0,6,16,9,0,11,15,0,12,5,2] [] Required := by
  refine priced 10000 [(556,p 0x10a0d60d6acc98a48b520528e4c831468a41852082902),(555,p 0x109cd60d6acc96a48a520528e4c831468a41852082902),(1111,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step171300 : Forces 17 181 19 [1,3,10,0,8,0,6,0,9,16,11,15,0,12,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step171301 : Forces 17 181 19 [1,3,10,18,8,0,6,0,9,16,11,15,0,12,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step171302 : Forces 17 181 19 [1,3,10,0,8,18,6,0,9,16,11,15,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step171303 : Forces 17 181 19 [1,3,10,0,8,0,6,18,9,16,11,15,0,12,5,2] [] Required := by
  refine collision 7 9 9 11 27 ?_
  decide +kernel

theorem step171304 : Forces 17 181 19 [1,3,10,0,8,0,6,0,9,16,11,15,18,12,5,2] [] Required := by
  refine priced 8 [(1,p 0x2a4a0e44731458a41852082902),(2,p 0x8420318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step153141 : Forces 17 181 18 [1,3,10,0,8,0,6,0,9,16,11,15,0,12,5,2] [] Required := by
  refine splitGap ?_ step171300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171301⟩, True.intro⟩, step171302⟩, True.intro⟩, step171303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124942 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,16,11,15,0,12,5,2] [] Required := by
  refine advance 13 15 ?_ step153141
  decide +kernel

theorem step124943 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,0,11,15,16,12,5,2] [] Required := by
  refine priced 9998 [(333,p 0x1b31492e5a0e4c931478e41862083102),(667,p 0x192d492a4a0e44731458a41852082902),(2000,p 0x14a508420318c)] ?_
  decide +kernel

theorem step99224 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,0,11,15,0,12,5,2] [] Required := by
  refine splitGap ?_ step124938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124939⟩, True.intro⟩, step124940⟩, True.intro⟩, step124941⟩, True.intro⟩, step124942⟩, True.intro⟩, True.intro⟩, step124943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99225 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,0,11,0,15,12,5,2] [] Required := by
  refine priced 10000 [(208,p 0x10a0c59b31492e5a0e54931478e41872083902),(834,p 0xe9ac5992d492a4a0e44731458a41852082902),(2291,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step79073 : Forces 17 181 15 [1,3,10,0,8,0,6,0,9,0,11,0,0,12,5,2] [] Required := by
  refine splitGap ?_ step99219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99220⟩, True.intro⟩, step99221⟩, True.intro⟩, step99222⟩, True.intro⟩, step99223⟩, True.intro⟩, step99224⟩, step99225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62112 : Forces 17 181 14 [1,3,10,0,8,0,6,0,9,0,11,0,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step79073
  decide +kernel

theorem step39610 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,0,11,0,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step62112
  decide +kernel

theorem step20361 : Forces 17 181 12 [1,3,10,0,8,0,6,0,9,0,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step39603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39604⟩, True.intro⟩, step39605⟩, True.intro⟩, step39606⟩, True.intro⟩, step39607⟩, True.intro⟩, step39608⟩, step39609⟩, step39610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39611 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,0,0,11,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835885b3149325a0e54931478c41862083102),(4,p 0x10c2835885b31492e5a0e54831478c41862083102),(12,p 0x10c2835875b31492e520e4c831478c41852082902),(8,p 0x10c26b586592d492a4a0e44731458841842082102),(4,p 0x426b5a657294922420e3c63142108),(2,p 0x109ad697294a1084063182108)] ?_
  decide +kernel

theorem step39612 : Forces 17 181 13 [1,3,10,12,8,0,6,0,9,0,0,11,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86141ac42d98a4992d072a498a1cc40c61863083182),(4,p 0x86141ac42d98a4972d072a418a1cc40c61863083182),(12,p 0x218506b0eb662925ca41c99062873103186),(8,p 0x86135ac32c96a495250722398a),(4,p 0x2135ad32b94a49121071e318a),(2,p 0x84d6b4b94a508420318c)] ?_
  decide +kernel

theorem step39613 : Forces 17 181 13 [1,3,10,0,8,12,6,0,9,0,0,11,0,0,5,2] [] Required := by
  refine priced 10007 [(556,p 0x86141ac42d9aa4992d0714830a41488e41872083902),(555,p 0x2135ad2ea94a4884202108),(556,p 0x426b5a5ca5284210)] ?_
  decide +kernel

theorem step39614 : Forces 17 181 13 [1,3,10,0,8,0,6,12,9,0,0,11,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x86141ac36c98a48b520528e4c931478a41852082902),(1,p 0x1d35ad2e5294)] ?_
  decide +kernel

theorem step39615 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,12,0,11,0,0,5,2] [] Required := by
  refine priced 10000 [(97,p 0x86141ac4282d4356932620e54a31488e41872083902),(97,p 0x86141ac4282d4356932620e54a31478e41872083902),(97,p 0x86141ac4272d4356932620e54a31478e41872083902),(583,p 0x86141ac3662d431692a520e4c831468a41852082902),(582,p 0xe7385ad6)] ?_
  decide +kernel

theorem step39616 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,0,12,11,0,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x86141ac20d59d354932620e54931478e41872083902),(134,p 0x86141ac20d59b31492e5a0e4c931478c41852082902),(66,p 0x86141ac1cd59b31492e5a0e4c831478c41852082902),(67,p 0x86141ac1cd59b31492e520e4c831478a41852082902),(200,p 0x86141ac1ad59931492e520e4c831468a41852082902),(933,p 0x739c)] ?_
  decide +kernel

theorem step39617 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,0,0,11,12,0,5,2] [] Required := by
  refine priced 9997 [(476,p 0x850734839875b31492e520e4c931478c41852082902),(476,p 0x850734839875b31492e520e4c831478a41852082902),(477,p 0x739c5ca528318c)] ?_
  decide +kernel

theorem step39618 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,0,0,11,0,12,5,2] [] Required := by
  refine priced 10003 [(128,p 0x42835885b31492e520e4c931478c41852082902),(128,p 0x42835875b31492e520e4c831478a41852082902),(385,p 0x4283586d931492e520e4c831478a41852082902),(385,p 0x4283586d931492a520e4c831468a41852082902),(897,p 0x5ca528318c),(513,p 0x5ad6)] ?_
  decide +kernel

theorem step20362 : Forces 17 181 12 [1,3,10,0,8,0,6,0,9,0,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step39611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39612⟩, True.intro⟩, step39613⟩, True.intro⟩, step39614⟩, True.intro⟩, step39615⟩, step39616⟩, True.intro⟩, step39617⟩, step39618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39619 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,0,0,0,11,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a185b3149325a0e54931478c41862083102),(4,p 0x10a0e6a185b31492e5a0e54831478c41862083102),(12,p 0x10a0e6a175b31492e520e4c831478c41852082902),(8,p 0x10a0e69b6592d492a4a0e44731458841842082102),(4,p 0x20e719657294922420e3c63142108),(2,p 0x839c657294a1084063182108)] ?_
  decide +kernel

theorem step39620 : Forces 17 181 13 [1,3,10,12,8,0,6,0,9,0,0,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x8507350c2d98a4992d072a498a1cc40c61863083182),(4,p 0x8507350c2d98a4972d072a418a1cc40c61863083182),(12,p 0x2141cd42eb662925ca41c99062873103186),(8,p 0x850734db2c96a495250722398a),(4,p 0x10738cb2b94a49121071e318a),(2,p 0x41ce32b94a508420318c)] ?_
  decide +kernel

theorem step39621 : Forces 17 181 13 [1,3,10,0,8,12,6,0,9,0,0,0,11,0,5,2] [] Required := by
  refine priced 10001 [(208,p 0x8507350c2d9aa4992d0714830a41488e41872083902),(209,p 0x8507350c2d9aa4972d0714830a41488e41872083902),(208,p 0x8507350c2d98a4972d0714830941478c41862083102),(208,p 0x10738caea94a4884202108),(417,p 0x839c65754a5244210),(208,p 0x20e7195ca5284210)] ?_
  decide +kernel

theorem step39622 : Forces 17 181 13 [1,3,10,0,8,0,6,12,9,0,0,0,11,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0x8507350bad98a48b5205a8e54931478c41852082902),(135,p 0x8507350bad98a48b520528e54931468a41852082902),(136,p 0x8507350bad98a48b520528e4c931468a41852082902),(135,p 0x8507350b6c96a48b520528e4c931468a41852082902),(135,p 0x8507350b6c96a48a520528e4c831468a41852082902),(135,p 0x8507350b6c96a48a520528e4c831458a41852082902),(135,p 0x850734eb6c96a48a520528e4c831458a41852082902),(946,p 0x5ad6)] ?_
  decide +kernel

theorem step99226 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,12,0,0,11,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step99227 : Forces 17 181 16 [1,3,10,15,8,0,6,0,9,12,0,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d072a498a1cc40c61863083182),(4,p 0x42839a861356a18b4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a174d5a862d25ca41c99062873103186),(8,p 0x42839a6d9316a16b495250722398a),(4,p 0x41ce32c96b51121071e318a),(2,p 0x10738c96b588420318c)] ?_
  decide +kernel

theorem step99228 : Forces 17 181 16 [1,3,10,0,8,15,6,0,9,12,0,0,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step99229 : Forces 17 181 16 [1,3,10,0,8,0,6,15,9,12,0,0,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step124944 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,12,15,0,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step124945 : Forces 17 181 17 [1,3,10,16,8,0,6,0,9,12,15,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d072a498a1cc40c61863083182),(4,p 0x2141cd428316358a18c4972d072a418a1cc40c61863083182),(12,p 0x85073509cc58d62863125ca41c99062873103186),(8,p 0x10a0e69b318b18c515250722398a),(4,p 0x10738c98c59121071e318a),(2,p 0x41ce18c608420318c)] ?_
  decide +kernel

theorem step124946 : Forces 17 181 17 [1,3,10,0,8,16,6,0,9,12,15,0,11,0,5,2] [] Required := by
  refine priced 10004 [(465,p 0x2141cd428316358a1ac4992d0714830a41478e41872083902),(233,p 0x2141cd427316358a18c4972d0714830941478c41852082902)] ?_
  decide +kernel

theorem step124947 : Forces 17 181 17 [1,3,10,0,8,0,6,16,9,12,15,0,11,0,5,2] [] Required := by
  refine priced 9996 [(345,p 0x85073509cc58d62863124c931478a41852082902),(345,p 0x85073509ac58c62863124c931478a41852082902),(344,p 0x85073509ac58c62863124c931468a41852082902)] ?_
  decide +kernel

theorem step124948 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,12,15,16,11,0,5,2] [] Required := by
  refine collision 9 11 11 13 27 ?_
  decide +kernel

theorem step124949 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,12,15,0,11,16,5,2] [] Required := by
  refine collision 8 10 13 15 21 ?_
  decide +kernel

theorem step99230 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,12,15,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step124944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124945⟩, True.intro⟩, step124946⟩, True.intro⟩, step124947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124948⟩, True.intro⟩, step124949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99231 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,12,0,15,11,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x42839a41cc366ad431692e520e4c831478c41852082902),(1,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(2,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step99232 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,12,0,0,11,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x10b662d42d692a520e4c831468a41852082902),(1,p 0x64b5ac318c)] ?_
  decide +kernel

theorem step79074 : Forces 17 181 15 [1,3,10,0,8,0,6,0,9,12,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step99226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99227⟩, True.intro⟩, step99228⟩, True.intro⟩, step99229⟩, True.intro⟩, True.intro⟩, step99230⟩, step99231⟩, True.intro⟩, step99232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62113 : Forces 17 181 14 [1,3,10,0,8,0,6,0,9,12,0,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step79074
  decide +kernel

theorem step39623 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,12,0,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step62113
  decide +kernel

theorem step99233 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,0,12,0,11,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b3149325a0e54931478c41862083102),(4,p 0x8507350a0c59b31492e5a0e54831478c41862083102),(12,p 0x85073509cc59b31492e520e4c831478c41852082902),(8,p 0x850734d98c5992d492a4a0e44731458841842082102),(4,p 0x10738c98c597294922420e3c63142108),(2,p 0x107386318294a1084063182108)] ?_
  decide +kernel

theorem step99234 : Forces 17 181 16 [1,3,10,15,8,0,6,0,9,0,12,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a4992d072a498a1cc40c61863083182),(4,p 0x42839a85062cd98a4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b3662925ca41c99062873103186),(8,p 0x42839a6cc62cc96a495250722398a),(4,p 0x839c64c62cb94a49121071e318a),(2,p 0x839c318c14a508420318c)] ?_
  decide +kernel

theorem step99235 : Forces 17 181 16 [1,3,10,0,8,15,6,0,9,0,12,0,11,0,5,2] [] Required := by
  refine priced 9997 [(476,p 0x42839a85062cd9aa4972d0714830941478e41872083902),(476,p 0x2141cd366b165cb524992838841858841842082102),(1429,p 0x39ce18c60a5284210)] ?_
  decide +kernel

theorem step99236 : Forces 17 181 16 [1,3,10,0,8,0,6,15,9,0,12,0,11,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x42839a84e62cd98a48b5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step124950 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,15,12,0,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step124951 : Forces 17 181 17 [1,3,10,16,8,0,6,0,9,15,12,0,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step124952 : Forces 17 181 17 [1,3,10,0,8,16,6,0,9,15,12,0,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step124953 : Forces 17 181 17 [1,3,10,0,8,0,6,16,9,15,12,0,11,0,5,2] [] Required := by
  refine priced 9996 [(345,p 0x85073509cc58d62863124c931478a41852082902),(345,p 0x85073509ac58c62863124c931478a41852082902),(344,p 0x85073509ac58c62863124c931468a41852082902)] ?_
  decide +kernel

theorem step124954 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,15,12,16,11,0,5,2] [] Required := by
  refine collision 9 11 11 13 27 ?_
  decide +kernel

theorem step124955 : Forces 17 181 17 [1,3,10,0,8,0,6,0,9,15,12,0,11,16,5,2] [] Required := by
  refine collision 9 11 12 14 27 ?_
  decide +kernel

theorem step99237 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,15,12,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step124950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124951⟩, True.intro⟩, step124952⟩, True.intro⟩, step124953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124954⟩, True.intro⟩, step124955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99238 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,0,12,15,11,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x42839a41cc20e59b35492e5a0e4c931478c41862083102),(435,p 0x42839a41cc1ce59b31492e520e4c831478a41852082902),(434,p 0x39ce14a508420318c)] ?_
  decide +kernel

theorem step99239 : Forces 17 181 16 [1,3,10,0,8,0,6,0,9,0,12,0,11,15,5,2] [] Required := by
  refine priced 9998 [(208,p 0x10a0c59b35492e5a0e4c931478e41862083102),(417,p 0x109cc59b31492e520e4c831478a41852082902),(208,p 0xd98c5972d49264a0e3c731458841842082102),(625,p 0x3663165cb524992838f1cc5162106)] ?_
  decide +kernel

theorem step79075 : Forces 17 181 15 [1,3,10,0,8,0,6,0,9,0,12,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step99233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99234⟩, True.intro⟩, step99235⟩, True.intro⟩, step99236⟩, True.intro⟩, step99237⟩, True.intro⟩, step99238⟩, True.intro⟩, step99239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62114 : Forces 17 181 14 [1,3,10,0,8,0,6,0,9,0,12,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step79075
  decide +kernel

theorem step39624 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,0,12,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step62114
  decide +kernel

theorem step39625 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,0,0,12,11,0,5,2] [] Required := by
  refine priced 9997 [(476,p 0x850734839875b31492e520e4c931478c41852082902),(476,p 0x850734839875b31492e520e4c831478a41852082902),(477,p 0x739c5ca528318c)] ?_
  decide +kernel

theorem step39626 : Forces 17 181 13 [1,3,10,0,8,0,6,0,9,0,0,0,11,12,5,2] [] Required := by
  refine priced 10000 [(714,p 0x2175b31492e520e4c831478c41852082902),(715,p 0x6d95cb524992838f1cc5162106)] ?_
  decide +kernel

theorem step20363 : Forces 17 181 12 [1,3,10,0,8,0,6,0,9,0,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step39619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39620⟩, True.intro⟩, step39621⟩, True.intro⟩, step39622⟩, True.intro⟩, step39623⟩, step39624⟩, step39625⟩, True.intro⟩, step39626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20364 : Forces 17 181 12 [1,3,10,0,8,0,6,0,9,0,0,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b657294a1084063182108)] ?_
  decide +kernel

theorem step8484 : Forces 17 181 11 [1,3,10,0,8,0,6,0,9,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step20356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20357⟩, True.intro⟩, step20358⟩, True.intro⟩, step20359⟩, True.intro⟩, step20360⟩, step20361⟩, step20362⟩, step20363⟩, step20364⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
