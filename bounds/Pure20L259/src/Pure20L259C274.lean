import Pure20L259C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11100 : Forces 20 259 16 [1,3,6,0,0,0,11,0,14,0,0,12,0,8,0,0,13,5,2] [15] Required := by
  refine priced 46 [(1,p 0x13ce9bdc9d06b0fba6a9264b41caa688e41872083902),(1,p 0x13ce9bdc8cf6b0fba6a9264b41caa678e41862083102),(1,p 0x13ce83dc7cf6b0eb662925ca41c9a268a41852082902),(1,p 0x13c27bdc74e6b0db2529254941c89a58841842082102),(1,p 0x109ef78d6b4b94a5084206962108)] ?_
  decide +kernel

theorem step11101 : Forces 20 259 16 [1,3,6,15,0,0,11,0,14,0,0,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x427bde35ad2e529421081a294a)] ?_
  decide +kernel

theorem step11102 : Forces 20 259 16 [1,3,6,0,15,0,11,0,14,0,0,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 10003 [(470,p 0x9e74dee4683587dd3549325a0e54931478e41872083902),(113,p 0x9e74dee427b5875b31492e520e4c831468c41852082902),(169,p 0x9e341ee3e73586d92d492a4a0e44731458a41852082902),(150,p 0x21080e6b4b94a508420318c),(151,p 0x108406b5a5ca5284210),(357,p 0x6b5a5ca5284210),(150,p 0x5ca5284210)] ?_
  decide +kernel

theorem step11103 : Forces 20 259 16 [1,3,6,0,0,15,11,0,14,0,0,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 9996 [(286,p 0x9e74dee4e83587dd354932620e2d062688e41872083902),(285,p 0x9e74dee467b587dd3549325a0e29062678e41862083102),(286,p 0x4ef9ef71d39ac32b94a49325071a48841842082102)] ?_
  decide +kernel

theorem step14779 : Forces 20 259 17 [1,3,6,0,0,0,11,15,14,0,0,12,0,8,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee4e83587dd354918a40b51caa688e41872083902),(1,p 0x9e74dee467b587dd354918a40b51caa678e41862083102),(1,p 0x9e741ee3e7b5875b314916a40a51c9a268a41852082902),(1,p 0x4f09ef71d39ac36c94a48a52089a58841842082102),(1,p 0x84f7bc6b5a5ca5286962108)] ?_
  decide +kernel

theorem step14780 : Forces 20 259 17 [1,3,6,16,0,0,11,15,14,0,0,12,0,8,0,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 26 ?_
  decide +kernel

theorem step14781 : Forces 20 259 17 [1,3,6,0,16,0,11,15,14,0,0,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 10004 [(44,p 0x4f3a6f72741ac3ee9ca48c520628e54931488e41872083902),(109,p 0x4f3a6f72741ac3ee9aa48c520628e54931488e41872083902),(131,p 0x4f3a6f72341ac3ee9aa48c520628e54931488e41872083902),(66,p 0x4f3a6f72341ac3ee9aa48c5205a8e54931488e41872083902),(44,p 0x4f3a6f72341ac3ee9aa48c5205a8e54931478e41872083902),(22,p 0x4f3a2f71f3dac3ac98a48b520528e4c831468a41852082902),(394,p 0x4f1a0f71f39ac3ac96a48a520528e44731458a41852082902),(809,p 0x84f7bc6b5a5ca528318c)] ?_
  decide +kernel

theorem step14782 : Forces 20 259 17 [1,3,6,0,0,16,11,15,14,0,0,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 10006 [(90,p 0x4f3a6f72141ac3ee9aa48c5205a8e29462688e41872083902),(451,p 0x4f3a6f72141ac3ee9aa48c5205a8e29462678e41862083102),(270,p 0x9e13dee3a735865729491a48841842082102),(270,p 0x8df3dee3a6b5865529491a48841842082102),(541,p 0x84f7bc6b5a5ca528294a)] ?_
  decide +kernel

theorem step17202 : Forces 20 259 18 [1,3,6,0,0,0,11,15,14,16,0,12,0,8,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3a6f72741ac3e72d4356918b40b59caa688e41872083902),(1,p 0x4f3a6f7233dac3e72d4356918b40b59caa678e41862083102),(1,p 0x279d07b8f9ed61d356a18b48b5a09a268a41852082902),(1,p 0x9e13dee3a73586cc5a889a58841842082102),(1,p 0x213def1ad68b5ac6962108)] ?_
  decide +kernel

theorem step17203 : Forces 20 259 18 [1,3,6,17,0,0,11,15,14,16,0,12,0,8,0,0,13,5,2] [] Required := by
  refine collision 1 4 6 8 26 ?_
  decide +kernel

theorem step17204 : Forces 20 259 18 [1,3,6,0,17,0,11,15,14,16,0,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 80 [(3,p 0x279d37b91a0d61f396a1ab48c5a062ce54931478e41872083902),(2,p 0x9e341ee3e7b586cc5a85ad244731458a41852082902),(2,p 0x9e141ee3e73586cc5a85ad244731458a41852082902),(8,p 0x213def1ad68b5ac318c),(1,p 0x21080d6b4318c)] ?_
  decide +kernel

theorem step17205 : Forces 20 259 18 [1,3,6,0,0,17,11,15,14,16,0,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 10000 [(500,p 0x13ce9bdc8d06b0f9cb50d5a462d031672678e41872083902),(333,p 0x2784f7b8e9cd6192d6a1a48841842082102),(167,p 0x85f3dee3a6b58316b1648841842082102),(667,p 0x213def1ad68b5ac294a)] ?_
  decide +kernel

theorem step17206 : Forces 20 259 18 [1,3,6,0,0,0,11,15,14,16,17,12,0,8,0,0,13,5,2] [] Required := by
  refine collision 7 9 10 12 29 ?_
  decide +kernel

theorem step17207 : Forces 20 259 18 [1,3,6,0,0,0,11,15,14,16,0,12,17,8,0,0,13,5,2] [] Required := by
  refine collision 7 9 11 13 29 ?_
  decide +kernel

theorem step17208 : Forces 20 259 18 [1,3,6,0,0,0,11,15,14,16,0,12,0,8,17,0,13,5,2] [] Required := by
  refine priced 68 [(2,p 0x274e0f27072341ac3e72d4356918b40b59caa678e41862083102),(2,p 0x274e0f27072141ac3e72d4356918b40b59caa678e41862083102),(1,p 0x9d383c841c7cf6b0d98b50b5a499e58a41852082902),(1,p 0x10840e9ad60c5ac79648841842082102)] ?_
  decide +kernel

theorem step17209 : Forces 20 259 18 [1,3,6,0,0,0,11,15,14,16,0,12,0,8,0,17,13,5,2] [] Required := by
  refine collision 8 10 15 17 30 ?_
  decide +kernel

theorem step14783 : Forces 20 259 17 [1,3,6,0,0,0,11,15,14,16,0,12,0,8,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step17202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17203⟩, step17204⟩, step17205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17206⟩, True.intro⟩, step17207⟩, True.intro⟩, step17208⟩, step17209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17210 : Forces 20 259 18 [1,3,6,0,0,0,11,15,14,0,16,12,0,8,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3a6f72741ac1ed59d354918a40b51caa688e41872083902),(1,p 0x4f3a6f7233dac1ed59d354918a40b51caa678e41862083102),(1,p 0x4f3a0f71f3dac1cd59b314916a40a51c9a268a41852082902),(1,p 0x2784f7b8e9cd60d6acc94a48a52089a58841842082102),(1,p 0x213def1ad68a5286962108)] ?_
  decide +kernel

theorem step17211 : Forces 20 259 18 [1,3,6,17,0,0,11,15,14,0,16,12,0,8,0,0,13,5,2] [] Required := by
  refine collision 1 4 6 8 26 ?_
  decide +kernel

theorem step17212 : Forces 20 259 18 [1,3,6,0,17,0,11,15,14,0,16,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 10004 [(270,p 0x279d37b92a0d60f6ace9aa48c520628e54931478e41872083902),(271,p 0x279d37b909ed60f6ace98a48c5205a8e4c931478c41862083102),(270,p 0x13c283dc7ce6b0735664b524529044731458a41852082902),(270,p 0x213def1ad68a528318c),(270,p 0x42101ad68a528318c)] ?_
  decide +kernel

theorem step17213 : Forces 20 259 18 [1,3,6,0,0,17,11,15,14,0,16,12,0,8,0,0,13,5,2] [] Required := by
  refine collision 5 7 10 12 28 ?_
  decide +kernel

theorem step17214 : Forces 20 259 18 [1,3,6,0,0,0,11,15,14,17,16,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 125 [(5,p 0x9e74dee427b583dab1cd50d6a4aa678e41862083102),(1,p 0x4f3a6f7213dac1cd58e6a89a268a41852082902),(3,p 0x4f3a0f71f3dac1cd58d6a89a268a41852082902),(3,p 0x2784f7b8e9cd60d6ac89a58841842082102),(1,p 0x10be7bdc74d6b079648841842082102),(4,p 0x427bde35ad1a294a)] ?_
  decide +kernel

theorem step17215 : Forces 20 259 18 [1,3,6,0,0,0,11,15,14,0,16,12,17,8,0,0,13,5,2] [] Required := by
  refine collision 7 9 11 13 29 ?_
  decide +kernel

theorem step17216 : Forces 20 259 18 [1,3,6,0,0,0,11,15,14,0,16,12,0,8,17,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x42101ad68a5286962108)] ?_
  decide +kernel

theorem step17217 : Forces 20 259 18 [1,3,6,0,0,0,11,15,14,0,16,12,0,8,0,17,13,5,2] [] Required := by
  refine priced 9994 [(110,p 0x13a6f72741ac1ed59d354918a40b51caa688e41872083902),(387,p 0x13a2f71f39ac1cd599314916a40a51c9a268a41852082902),(276,p 0x8d07b8f9cd60e6acc96a48a52089e58a41852082902),(277,p 0x213dee3a73585ca52489a48841842082102),(55,p 0x1f3dee3a6b585ca52489a48841842082102),(276,p 0x1f3dee3a6b585ca52479a48841842082102),(1381,p 0xf7bc6b5a294a1a294a)] ?_
  decide +kernel

theorem step14784 : Forces 20 259 17 [1,3,6,0,0,0,11,15,14,0,16,12,0,8,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step17210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17211⟩, step17212⟩, step17213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17214⟩, True.intro⟩, True.intro⟩, step17215⟩, True.intro⟩, step17216⟩, step17217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14785 : Forces 20 259 17 [1,3,6,0,0,0,11,15,14,0,0,12,16,8,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x427bde5ca5286962108)] ?_
  decide +kernel

theorem step14786 : Forces 20 259 17 [1,3,6,0,0,0,11,15,14,0,0,12,0,8,16,0,13,5,2] [] Required := by
  refine priced 25 [(1,p 0x4e9c1e4e0e4283587dd354918a40b51caa678e41862083102),(1,p 0x4e9c1e460e3e7b58759314914a40a51c9a268a41852082902),(1,p 0x42103a6b5865529491e5922106)] ?_
  decide +kernel

theorem step14787 : Forces 20 259 17 [1,3,6,0,0,0,11,15,14,0,0,12,0,8,0,16,13,5,2] [] Required := by
  refine collision 7 9 15 17 29 ?_
  decide +kernel

theorem step11104 : Forces 20 259 16 [1,3,6,0,0,0,11,15,14,0,0,12,0,8,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step14779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14780⟩, step14781⟩, step14782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14783⟩, step14784⟩, True.intro⟩, step14785⟩, True.intro⟩, step14786⟩, step14787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11105 : Forces 20 259 16 [1,3,6,0,0,0,11,0,14,15,0,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 10001 [(359,p 0x9e74dee4a83587ce5a872d264c41caa678e41872083902),(150,p 0x9e74dee4683587ce5a86ad264c41caa678e41872083902),(30,p 0x9e749ee3e7b5874d5a862d25ca41c9a268a41852082902),(90,p 0x9e341ee3e73586cc5a85ad254a41c89e58a41852082902),(30,p 0x4f09ef71d39ac3262d454941c89a58841842082102),(179,p 0x4f09ef71d39ac325ad44c941c79a48841842082102)] ?_
  decide +kernel

theorem step11106 : Forces 20 259 16 [1,3,6,0,0,0,11,0,14,0,15,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 10006 [(265,p 0x9e74dee4a83583dab3a729264c41caa678e41872083902),(52,p 0x9e74dee4683583dab3a729264c41caa678e41872083902),(186,p 0x9e74dee4683583dab3a6a9264c41caa678e41872083902),(53,p 0x9e749ee3e7b5839ab3662925ca41c9a268a41852082902),(79,p 0x9e341ee3e735839ab325a9254941c89e58a41852082902),(212,p 0x4f09ef71d39ac2e52924c941c79a48841842082102)] ?_
  decide +kernel

theorem step11107 : Forces 20 259 16 [1,3,6,0,0,0,11,0,14,0,0,12,15,8,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bcb94a5084206962108)] ?_
  decide +kernel

theorem step11108 : Forces 20 259 16 [1,3,6,0,0,0,11,0,14,0,0,12,0,8,15,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x21080d6b4b94a5084206962108)] ?_
  decide +kernel

theorem step11109 : Forces 20 259 16 [1,3,6,0,0,0,11,0,14,0,0,12,0,8,0,15,13,5,2] [] Required := by
  refine priced 9999 [(146,p 0x4e9bdc9d16b0fba729264c41caa688e41872083902),(65,p 0x4e9bdc9d16b0fba729264c41caa678e41872083902),(146,p 0x4e9bdc9d06b0fba6a9264b41caa678e41872083902),(152,p 0x4e9bdc84f6b0eb662925ca41c9a268a41852082902),(135,p 0x4283dc74e6b0db25a9254941c89e58a41852082902),(423,p 0x3e7bdc74d6b0cae52924c941c79a48841842082102),(43,p 0x35ad2e529421081a294a),(579,p 0x2e529421081a294a)] ?_
  decide +kernel

theorem step7641 : Forces 20 259 15 [1,3,6,0,0,0,11,0,14,0,0,12,0,8,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step11100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11101⟩, step11102⟩, step11103⟩, True.intro⟩, step11104⟩, True.intro⟩, step11105⟩, step11106⟩, True.intro⟩, step11107⟩, True.intro⟩, step11108⟩, step11109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11110 : Forces 20 259 16 [1,3,6,0,0,0,11,0,0,14,0,12,0,8,0,0,13,5,2] [15] Required := by
  refine priced 46 [(1,p 0x13ce9bdc9d06b0f9cb51b64b41caa688e41872083902),(1,p 0x13ce9bdc8cf6b0f9cb51b64b41caa678e41862083102),(1,p 0x13ce83dc7cf6b0e9ab5195ca41c9a268a41852082902),(1,p 0x13c27bdc74e6b0d98b51554941c89a58841842082102),(1,p 0x109ef78d6b45ad64c84206962108)] ?_
  decide +kernel

theorem step11111 : Forces 20 259 16 [1,3,6,15,0,0,11,0,0,14,0,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x427bde35ad16b59321081a294a)] ?_
  decide +kernel

theorem step11112 : Forces 20 259 16 [1,3,6,0,15,0,11,0,0,14,0,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 10003 [(166,p 0x9e74dee4e83587ce5a8eb2620e54931478e41872083902),(250,p 0x9e74dee4683587ce5a8db25a0e54931478e41872083902),(83,p 0x9e74dee467b587ce5a8db25a0e54931478e41862083102),(83,p 0x9e74dee427b5874e5a8cae5a0e4c831478c41862083102),(138,p 0x9e141ee3e73586cc5a8baa4a0e44731458a41852082902),(360,p 0x108406b5a2d6b264210)] ?_
  decide +kernel

theorem step11113 : Forces 20 259 16 [1,3,6,0,0,15,11,0,0,14,0,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 21 [(1,p 0x9e74dee4683587ce5a8db25a0e29062678e41872083902),(1,p 0x9e141ee3e73586cc5a8baa4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step14788 : Forces 20 259 17 [1,3,6,0,0,0,11,15,0,14,0,12,0,8,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee4e83587ce5a8d98940b49caa688e41872083902),(1,p 0x9e74dee467b587ce5a8d98940b49caa678e41862083102),(1,p 0x9e741ee3e7b5874d5a8c96940a49c9a268a41852082902),(1,p 0x9e13dee3a73586cc5a8a94940949c89a58841842082102),(1,p 0x427bde35ad16b5894a46962108)] ?_
  decide +kernel

theorem step14789 : Forces 20 259 17 [1,3,6,16,0,0,11,15,0,14,0,12,0,8,0,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 26 ?_
  decide +kernel

theorem step14790 : Forces 20 259 17 [1,3,6,0,16,0,11,15,0,14,0,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 10004 [(58,p 0x4f3a6f72745ac3e7ad474d4a0624e54a31488e41872083902),(231,p 0x4f3a6f72341ac3e72d46cc4a05a4e54931478e41872083902),(116,p 0x4f3a6f72141ac3e72d46cc4a05a4e54931478e41862083102),(173,p 0x4f1a0f71f39ac3662d45ca4a04a4e44731458a41852082902),(289,p 0x4f0a0f71f39ac3662d45ca4a04a4e44731458a41852082902),(925,p 0x427bde35ad16b5894a4318c)] ?_
  decide +kernel

theorem step14791 : Forces 20 259 17 [1,3,6,0,0,16,11,15,0,14,0,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 80 [(4,p 0x4f3a6f72341ac3e72d46cc4a05a4e29262678e41872083902),(1,p 0x2784f7b8e9cd619316a2a525025271e48841842082102),(1,p 0x13c27bdc74e6b0c98b51525281a48841842082102),(2,p 0x11be7bdc74d6b0c96b51525281648841842082102),(5,p 0x427bde35ad16b5894a4294a),(1,p 0x213def1ad68b5ac4a52)] ?_
  decide +kernel

theorem step17218 : Forces 20 259 18 [1,3,6,0,0,0,11,15,16,14,0,12,0,8,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3a6f72741ac3e72d4356918b40b59caa688e41872083902),(1,p 0x4f3a6f7233dac3e72d4356918b40b59caa678e41862083102),(1,p 0x279d07b8f9ed61d356a18b48b5a09a268a41852082902),(1,p 0x9e13dee3a73586cc5a889a58841842082102),(1,p 0x213def1ad68b5ac6962108)] ?_
  decide +kernel

theorem step17219 : Forces 20 259 18 [1,3,6,17,0,0,11,15,16,14,0,12,0,8,0,0,13,5,2] [] Required := by
  refine collision 1 4 6 8 26 ?_
  decide +kernel

theorem step17220 : Forces 20 259 18 [1,3,6,0,17,0,11,15,16,14,0,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 80 [(3,p 0x279d37b91a0d61f396a1ab48c5a062ce54931478e41872083902),(2,p 0x9e341ee3e7b586cc5a85ad244731458a41852082902),(2,p 0x9e141ee3e73586cc5a85ad244731458a41852082902),(8,p 0x213def1ad68b5ac318c),(1,p 0x21080d6b4318c)] ?_
  decide +kernel

theorem step17221 : Forces 20 259 18 [1,3,6,0,0,17,11,15,16,14,0,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 10000 [(500,p 0x13ce9bdc8d06b0f9cb50d5a462d031672678e41872083902),(333,p 0x2784f7b8e9cd6192d6a1a48841842082102),(167,p 0x85f3dee3a6b58316b1648841842082102),(667,p 0x213def1ad68b5ac294a)] ?_
  decide +kernel

theorem step17222 : Forces 20 259 18 [1,3,6,0,0,0,11,15,16,14,17,12,0,8,0,0,13,5,2] [] Required := by
  refine collision 7 9 9 11 31 ?_
  decide +kernel

theorem step17223 : Forces 20 259 18 [1,3,6,0,0,0,11,15,16,14,0,12,17,8,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x109ef78b5ac6962108)] ?_
  decide +kernel

theorem step17224 : Forces 20 259 18 [1,3,6,0,0,0,11,15,16,14,0,12,0,8,17,0,13,5,2] [] Required := by
  refine priced 68 [(2,p 0x274e0f27072341ac3e72d4356918b40b59caa678e41862083102),(2,p 0x274e0f27072141ac3e72d4356918b40b59caa678e41862083102),(1,p 0x9d383c841c7cf6b0d98b50b5a499e58a41852082902),(1,p 0x10840e9ad60c5ac79648841842082102)] ?_
  decide +kernel

theorem step17225 : Forces 20 259 18 [1,3,6,0,0,0,11,15,16,14,0,12,0,8,0,17,13,5,2] [] Required := by
  refine collision 8 10 15 17 30 ?_
  decide +kernel

theorem step14792 : Forces 20 259 17 [1,3,6,0,0,0,11,15,16,14,0,12,0,8,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step17218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17219⟩, step17220⟩, step17221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17222⟩, True.intro⟩, step17223⟩, True.intro⟩, step17224⟩, step17225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14793 : Forces 20 259 17 [1,3,6,0,0,0,11,15,0,14,16,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 10000 [(175,p 0x4f3a6f7213dac1ed58e6a8c98940b49caa278e41862083102),(351,p 0x4f3a6f7213dac1ed58e6a8c98940b49caa278c41862083102),(176,p 0x278507b8f9cd60e6acb94940949c89e58a41852082902),(175,p 0x2784f7b8e9cd60d6aca92940949c89a58841842082102),(176,p 0x8df3dee3a73585494a079a48841842082102),(877,p 0x84f7bc6b5a25291a294a)] ?_
  decide +kernel

theorem step14794 : Forces 20 259 17 [1,3,6,0,0,0,11,15,0,14,0,12,16,8,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x213def16b5894a46962108)] ?_
  decide +kernel

theorem step14795 : Forces 20 259 17 [1,3,6,0,0,0,11,15,0,14,0,12,0,8,16,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x842035ad16b5894a46962108)] ?_
  decide +kernel

theorem step14796 : Forces 20 259 17 [1,3,6,0,0,0,11,15,0,14,0,12,0,8,0,16,13,5,2] [] Required := by
  refine priced 10002 [(228,p 0x274dee4e83587ce5a8d98940b49caa688e41872083902),(48,p 0x274dee427b5874e5a8c98940b49caa278c41862083102),(163,p 0x274dee427b5874e5a8c96940a49c9a268a41852082902),(179,p 0x2341ee3e735874c5a8b94940a49c89e58a41852082902),(520,p 0x2141ee3a735864c5a8a94940949c89e58841842082102),(472,p 0xd6b45ad625291a294a)] ?_
  decide +kernel

theorem step11114 : Forces 20 259 16 [1,3,6,0,0,0,11,15,0,14,0,12,0,8,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step14788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14789⟩, step14790⟩, step14791⟩, True.intro⟩, True.intro⟩, step14792⟩, True.intro⟩, step14793⟩, True.intro⟩, step14794⟩, True.intro⟩, step14795⟩, step14796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11115 : Forces 20 259 16 [1,3,6,0,0,0,11,0,15,14,0,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 10003 [(424,p 0x9e74dee4a83587ce5a872d264c41caa678e41872083902),(47,p 0x9e74dee4683587ce5a86ad264b41caa678e41872083902),(70,p 0x9e74dee427b5874e5a862d264b41caa278c41862083102),(94,p 0x9e341ee3e73586cc5a85ad254a41c89e58a41852082902),(47,p 0x4f09ef71d39ac3262d454941c89a58841842082102),(142,p 0x4f09ef71d39ac325ad454941c79a48841842082102)] ?_
  decide +kernel

theorem step11116 : Forces 20 259 16 [1,3,6,0,0,0,11,0,0,14,15,12,0,8,0,0,13,5,2] [] Required := by
  refine priced 10003 [(179,p 0x9e74dee4e83583dab1ed51d64c41cba688e41872083902),(59,p 0x9e74dee427b583dab1cd51b64b41caa278e41872083902),(119,p 0x9e74dee427b583dab1cd51b64b41caa278c41862083102),(179,p 0x9e74dee427b5839ab1cd51964b41caa278c41862083102),(178,p 0x4f1a0f71f39ac1cd59754941c89e58a41852082902),(179,p 0x277cf7b8e9cd6154c841c79a48841842082102),(357,p 0x213def1ad69321081a294a)] ?_
  decide +kernel

theorem step11117 : Forces 20 259 16 [1,3,6,0,0,0,11,0,0,14,0,12,15,8,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bc5ad64c84206962108)] ?_
  decide +kernel

theorem step11118 : Forces 20 259 16 [1,3,6,0,0,0,11,0,0,14,0,12,0,8,15,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x21080d6b45ad64c84206962108)] ?_
  decide +kernel

theorem step11119 : Forces 20 259 16 [1,3,6,0,0,0,11,0,0,14,0,12,0,8,0,15,13,5,2] [] Required := by
  refine priced 5003 [(175,p 0x4e9bdc9d06b0f9cb51b64b41caa688e41872083902),(70,p 0x4e9bdc84f6b0e9cb5195ca41c9a268a41852082902),(52,p 0x4283dc74e6b0c98b51754941c89e58a41852082902),(245,p 0x427bdc74e6b0c98b5154c841c79a48841842082102),(70,p 0x35ad16b59321081a294a),(227,p 0x16b59321081a294a),(70,p 0x5ad64c8420294a)] ?_
  decide +kernel

theorem step7642 : Forces 20 259 15 [1,3,6,0,0,0,11,0,0,14,0,12,0,8,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step11110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11111⟩, step11112⟩, step11113⟩, True.intro⟩, step11114⟩, step11115⟩, True.intro⟩, step11116⟩, True.intro⟩, step11117⟩, True.intro⟩, step11118⟩, step11119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure20L259
