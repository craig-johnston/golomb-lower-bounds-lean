import Pure20L259C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10000 : Forces 20 259 16 [1,3,6,0,0,0,11,0,0,12,0,8,0,14,0,0,13,5,2] [15] Required := by
  refine priced 46 [(1,p 0x13ce9bdc9d06b0f9cb51b64b41caa688e41872083902),(1,p 0x13ce9bdc8cf6b0f9cb51b64b41caa678e41862083102),(1,p 0x13ce83dc7cf6b0e9ab5195ca41c9a268a41852082902),(1,p 0x13c27bdc74e6b0d98b51554941c89a58841842082102),(1,p 0x109ef78d6b45ad64c84206962108)] ?_
  decide +kernel

theorem step10001 : Forces 20 259 16 [1,3,6,15,0,0,11,0,0,12,0,8,0,14,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x427bde35ad16b59321081a294a)] ?_
  decide +kernel

theorem step10002 : Forces 20 259 16 [1,3,6,0,15,0,11,0,0,12,0,8,0,14,0,0,13,5,2] [] Required := by
  refine priced 10000 [(348,p 0x9e74dee4683587ce5a8db25a0e54931478e41872083902),(199,p 0x9e741ee3e7b5874d5a8cae520e4c831468a41852082902),(249,p 0x9e741ee3e7b5874d5a8caa520e44831468a41852082902),(50,p 0x9e13dee3a73586cc5a8baa4a0e44731458a41852082902),(249,p 0x109ef78d6b45ad64c8420318c),(248,p 0x108406b5a4c8420318c)] ?_
  decide +kernel

theorem step10003 : Forces 20 259 16 [1,3,6,0,0,15,11,0,0,12,0,8,0,14,0,0,13,5,2] [] Required := by
  refine priced 9997 [(43,p 0x9e74dee4e9b5884f5a8eb6620e2d062a89041882084102),(43,p 0x9e74dee4e9b5884f5a8eb6620e2d062a89041872083902),(431,p 0x9e74dee4683587ce5a8db2620e29062678e41872083902),(86,p 0x9e13dee3a73586cc5a8aaa4a0e21061e58841842082102),(87,p 0x9e13dee3a735864c5a8aaa4a0e21061a48841842082102),(172,p 0x9e13dee3a735864b5a8aa6420e21061a48841842082102)] ?_
  decide +kernel

theorem step13690 : Forces 20 259 17 [1,3,6,0,0,0,11,15,0,12,0,8,0,14,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee4e83587ce5a8d98940b49caa688e41872083902),(1,p 0x9e74dee467b587ce5a8d98940b49caa678e41862083102),(1,p 0x9e741ee3e7b5874d5a8c96940a49c9a268a41852082902),(1,p 0x9e13dee3a73586cc5a8a94940949c89a58841842082102),(1,p 0x427bde35ad16b5894a46962108)] ?_
  decide +kernel

theorem step13691 : Forces 20 259 17 [1,3,6,16,0,0,11,15,0,12,0,8,0,14,0,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 26 ?_
  decide +kernel

theorem step13692 : Forces 20 259 17 [1,3,6,0,16,0,11,15,0,12,0,8,0,14,0,0,13,5,2] [] Required := by
  refine priced 9999 [(270,p 0x4f3a6f72341ac3e72d46cc4a05a4e54931478e41872083902),(541,p 0x4f3a0f71f3dac3a6ad464a4a0524e4c831468a41852082902),(135,p 0x4f09ef71d39ac3662d454a4a04a4e44731458a41842082102),(405,p 0x427bde35ad16b5894a4318c)] ?_
  decide +kernel

theorem step13693 : Forces 20 259 17 [1,3,6,0,0,16,11,15,0,12,0,8,0,14,0,0,13,5,2] [] Required := by
  refine priced 9997 [(526,p 0x4f3a6f72341ac3e72d46cc4a0624e29262678e41872083902),(351,p 0x13c27bdc74e6b0c98b51525281a48841842082102),(176,p 0x427bde6cd6b05ad62529162108),(175,p 0x213def1ad6894a4294a),(176,p 0x1ef78d6b44a52)] ?_
  decide +kernel

theorem step13694 : Forces 20 259 17 [1,3,6,0,0,0,11,15,16,12,0,8,0,14,0,0,13,5,2] [] Required := by
  refine priced 10002 [(345,p 0x4f3a6f72341ac3e72d4356918b40c59caa678e41872083902),(345,p 0x13ce83dc7cf6b0e9ab50c5a49a258a41852082902),(344,p 0x9e13dee3a735864c5a889a58841842082102),(345,p 0x7bde35ad1a294a)] ?_
  decide +kernel

theorem step13695 : Forces 20 259 17 [1,3,6,0,0,0,11,15,0,12,16,8,0,14,0,0,13,5,2] [] Required := by
  refine priced 9997 [(263,p 0x4f3a6f72141ac1ed58e6a8d98940c49caa678e41872083902),(526,p 0x4f3a0f71f3dac1cd58d6a8c94940a49c8a258a41852082902),(132,p 0x2784f7b8e9cd60d6aca94940949c89a58841842082102),(921,p 0x213def1ad6894a47962108)] ?_
  decide +kernel

theorem step13696 : Forces 20 259 17 [1,3,6,0,0,0,11,15,0,12,0,8,16,14,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x213def16b5894a46962108)] ?_
  decide +kernel

theorem step16594 : Forces 20 259 18 [1,3,6,0,0,0,11,15,0,12,0,8,0,14,16,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4e9c1e4e0e4e83587ce5a8d98940b49caa688e41872083902),(1,p 0x4e9c1e4e0e467b587ce5a8d98940b49caa678e41862083102),(1,p 0x4e9c1e420e3e7b5874d5a8c96940a49c9a268a41852082902),(1,p 0x27420f3a73586cc5a8a94940949c89a58841842082102),(1,p 0x842035ad16b5894a46962108)] ?_
  decide +kernel

theorem step16595 : Forces 20 259 18 [1,3,6,17,0,0,11,15,0,12,0,8,0,14,16,0,13,5,2] [] Required := by
  refine collision 1 4 6 8 26 ?_
  decide +kernel

theorem step16596 : Forces 20 259 18 [1,3,6,0,17,0,11,15,0,12,0,8,0,14,16,0,13,5,2] [] Required := by
  refine priced 10001 [(373,p 0x274e0f27072341ac3e72d46cc4a05a4e54931478e41872083902),(149,p 0x274e0f23071f3dac3a6ad464b4a0524e4c831468a41852082902),(150,p 0x274e0f21071f3dac3a6ad464b4a0524e4c831468a41852082902),(149,p 0x274e0f21071f3dac3a6ad464a4a0524e44831468a41852082902),(75,p 0x21081b35ac16b5894a4318c),(149,p 0x42101ad6894a4318c)] ?_
  decide +kernel

theorem step18044 : Forces 20 259 20 [1,3,6,0,0,17,11,15,0,12,0,8,0,14,16,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x274e0f27072741ac3e72d46cc4a05a4e29262688e41872083902),(1,p 0x274e0f2707233dac3e72d46cc4a05a4e29262678e41862083102),(1,p 0x274e0f21071f3dac3a6ad464b4a0524e25262268a41852082902),(1,p 0x9d083ce9cd61b316a2a525025271a58841842082102),(1,p 0x21080d6b45ad62529162108)] ?_
  decide +kernel

theorem step18045 : Forces 20 259 20 [1,3,6,19,0,17,11,15,0,12,0,8,0,14,16,0,13,5,2] [] Required := by
  refine collision 1 4 5 7 28 ?_
  decide +kernel

theorem step18046 : Forces 20 259 20 [1,3,6,0,19,17,11,15,0,12,0,8,0,14,16,0,13,5,2] [] Required := by
  refine priced 9997 [(588,p 0x13a707938391a0d61f396a3662502d2714930949488e41872083902),(1177,p 0x42101ad68b5ac4a52)] ?_
  decide +kernel

theorem step18047 : Forces 20 259 20 [1,3,6,0,0,17,11,15,19,12,0,8,0,14,16,0,13,5,2] [] Required := by
  refine priced 10000 [(444,p 0x9d383c9c1c8d06b0f9cb50d5a462d031672678e41872083902),(223,p 0x274e0f23071f3dac3a6ad431692268a41852082902),(222,p 0x9d083ce9cd619316a1a48841842082102),(444,p 0x6b5a)] ?_
  decide +kernel

theorem step18048 : Forces 20 259 20 [1,3,6,0,0,17,11,15,0,12,19,8,0,14,16,0,13,5,2] [] Required := by
  refine priced 14 [(1,p 0x13a707938390a0d60f6ac73546cc4a05a4e29262278e41862083102)] ?_
  decide +kernel

theorem step18301 : Forces 20 259 22 [1,3,6,0,0,17,11,15,0,12,0,8,19,14,16,0,13,5,2] [21] Required := by
  refine priced 46 [(1,p 0x13a707938389c1a420c3e72d46cc4a05a4e29262688e41872083902),(1,p 0x9d383c9c1c460d3e72d46cc4a05a4e29262678e41862083102),(1,p 0x4e9c1e420e3a6ad464b4a0524e25262268a41852082902),(1,p 0x13a1079b316a2a525025271a58841842082102),(1,p 0x108405ad62529162108)] ?_
  decide +kernel

theorem step18302 : Forces 20 259 22 [1,3,6,21,0,17,11,15,0,12,0,8,19,14,16,0,13,5,2] [] Required := by
  refine collision 1 4 13 15 30 ?_
  decide +kernel

theorem step18303 : Forces 20 259 22 [1,3,6,0,21,17,11,15,0,12,0,8,19,14,16,0,13,5,2] [] Required := by
  refine collision 4 7 12 15 49 ?_
  decide +kernel

theorem step18304 : Forces 20 259 22 [1,3,6,0,0,17,11,15,21,12,0,8,19,14,16,0,13,5,2] [] Required := by
  refine collision 8 10 12 14 33 ?_
  decide +kernel

theorem step18305 : Forces 20 259 22 [1,3,6,0,0,17,11,15,0,12,21,8,19,14,16,0,13,5,2] [] Required := by
  refine collision 9 11 12 14 33 ?_
  decide +kernel

theorem step18306 : Forces 20 259 22 [1,3,6,0,0,17,11,15,0,12,0,8,19,14,16,21,13,5,2] [] Required := by
  refine collision 11 14 15 19 41 ?_
  decide +kernel

theorem step18175 : Forces 20 259 21 [1,3,6,0,0,17,11,15,0,12,0,8,19,14,16,0,13,5,2] [] Required := by
  refine splitGap ?_ step18301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18302⟩, step18303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18304⟩, True.intro⟩, step18305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18049 : Forces 20 259 20 [1,3,6,0,0,17,11,15,0,12,0,8,19,14,16,0,13,5,2] [] Required := by
  refine advance 16 19 ?_ step18175
  decide +kernel

theorem step18050 : Forces 20 259 20 [1,3,6,0,0,17,11,15,0,12,0,8,0,14,16,19,13,5,2] [] Required := by
  refine priced 10000 [(20,p 0x2741ac3e72d46cc4a0624e2d262688e41872083902),(225,p 0x2741ac3e72d46cc4a0624e29262688e41872083902),(40,p 0x2741ac3e72d46cc4a0624e29262678e41872083902),(82,p 0x2541ac3e72d46cc4a0624e29262678e41872083902),(61,p 0x1f3dac3a6ad464b4a0524e25262278a41852082902),(102,p 0x1f3dac3a6ad464b4a0524e25262268a41852082902),(102,p 0xf9cd61b316a2e525029271e58a41842082102),(265,p 0xf9cd61b316a2e525025271e58a41842082102),(20,p 0x6cd6b062d62929162108),(102,p 0xd6b462d62529162108),(31,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step17552 : Forces 20 259 19 [1,3,6,0,0,17,11,15,0,12,0,8,0,14,16,0,13,5,2] [] Required := by
  refine splitGap ?_ step18044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18045⟩, step18046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18047⟩, True.intro⟩, step18048⟩, True.intro⟩, step18049⟩, True.intro⟩, True.intro⟩, step18050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16597 : Forces 20 259 18 [1,3,6,0,0,17,11,15,0,12,0,8,0,14,16,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17552
  decide +kernel

theorem step16598 : Forces 20 259 18 [1,3,6,0,0,0,11,15,17,12,0,8,0,14,16,0,13,5,2] [] Required := by
  refine priced 9997 [(196,p 0x274e0f27072341ac3e72d4356918b40b59caa678e41872083902),(588,p 0x13a70790838f9ed61d356a18b48b5a09a268a41852082902),(196,p 0x9d383c841c7cf6b0d98b50b5a499e58a41852082902),(393,p 0xd6b4318c)] ?_
  decide +kernel

theorem step16599 : Forces 20 259 18 [1,3,6,0,0,0,11,15,0,12,17,8,0,14,16,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x42101ad6894a46962108)] ?_
  decide +kernel

theorem step16600 : Forces 20 259 18 [1,3,6,0,0,0,11,15,0,12,0,8,17,14,16,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x421016b5894a46962108)] ?_
  decide +kernel

theorem step16601 : Forces 20 259 18 [1,3,6,0,0,0,11,15,0,12,0,8,0,14,16,17,13,5,2] [] Required := by
  refine collision 13 15 15 17 30 ?_
  decide +kernel

theorem step13697 : Forces 20 259 17 [1,3,6,0,0,0,11,15,0,12,0,8,0,14,16,0,13,5,2] [] Required := by
  refine splitGap ?_ step16594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16595⟩, step16596⟩, step16597⟩, True.intro⟩, True.intro⟩, step16598⟩, True.intro⟩, step16599⟩, True.intro⟩, step16600⟩, True.intro⟩, True.intro⟩, step16601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13698 : Forces 20 259 17 [1,3,6,0,0,0,11,15,0,12,0,8,0,14,0,16,13,5,2] [] Required := by
  refine priced 10002 [(870,p 0x2745ee3e7b5874d5a8c94940a49c9a268a41852082902),(434,p 0x213dee3a735864c5a8a94940949c89e58841842082102),(435,p 0x6b5a2d6b1a294a)] ?_
  decide +kernel

theorem step10004 : Forces 20 259 16 [1,3,6,0,0,0,11,15,0,12,0,8,0,14,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step13690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13691⟩, step13692⟩, step13693⟩, True.intro⟩, True.intro⟩, step13694⟩, True.intro⟩, step13695⟩, True.intro⟩, step13696⟩, True.intro⟩, step13697⟩, step13698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10005 : Forces 20 259 16 [1,3,6,0,0,0,11,0,15,12,0,8,0,14,0,0,13,5,2] [] Required := by
  refine priced 10002 [(31,p 0x9e74dee4a83587ce5a872d264c41caa678e41872083902),(368,p 0x9e74dee4683587ce5a86ad264c41caa678e41872083902),(61,p 0x9e741ee3e7b5874d5a862d254a41c9a268a41852082902),(153,p 0x9e741ee3e7b5874d5a862d254a41c99e68a41852082902),(62,p 0x9e741ee3e7b5874d5a862d254a41c99e58a41852082902),(31,p 0x4f09ef71f39ac3662d454941c89e58841842082102),(61,p 0x4f09ef71f39ac3662d454941c89a58841842082102),(31,p 0x4f09ef71d39ac3662d454941c89a58841842082102),(92,p 0x4f09ef71d39ac3262d454941c89a58841842082102),(30,p 0x4f09ef71d39ac3262d454941c89a48841842082102),(276,p 0x84f7bc6b5a21081a294a)] ?_
  decide +kernel

theorem step10006 : Forces 20 259 16 [1,3,6,0,0,0,11,0,0,12,15,8,0,14,0,0,13,5,2] [] Required := by
  refine priced 9998 [(365,p 0x9e74dee4283583dab1cd51b64c41caa278e41872083902),(161,p 0x9e74dee4283583dab1cd51b64b41caa278c41862083102),(15,p 0x9e741ee3e7b5839ab1ad5195ca41c9a268a41852082902),(146,p 0x9e341ee3e735839ab1ad51954941c89e58a41852082902),(117,p 0x4f09ef71d39ac1ad5954c841c89a48841842082102),(73,p 0x2784f7b8e9ad6154c841c79a48841842082102),(527,p 0x213def1ad69321081a294a)] ?_
  decide +kernel

theorem step10007 : Forces 20 259 16 [1,3,6,0,0,0,11,0,0,12,0,8,15,14,0,0,13,5,2] [] Required := by
  refine priced 10005 [(70,p 0x9e74dee26f6917b0f9eb51d6cc41caaa88e41872083902),(315,p 0x9e74dee22f6907b0f9cb51b64b41caa678e41872083902),(174,p 0x9e741ee1ef68f7b0e9ab51954a41c89e58a41852082902),(105,p 0x4f09ef70f7b4d98b51754941c89e58a41842082102),(350,p 0x4f09ef70f7b4d98b51554941c89e58841842082102),(175,p 0x109ef79321081a294a)] ?_
  decide +kernel

theorem step10008 : Forces 20 259 16 [1,3,6,0,0,0,11,0,0,12,0,8,0,14,15,0,13,5,2] [] Required := by
  refine priced 10001 [(250,p 0x9d383c9c1c8d06b0f9cb51b64c41caa678e41872083902),(167,p 0x9d383c9c1c8d06b0f9cb51b64b41caa278e41872083902),(83,p 0x9d383c9c1c8d06b0f9cb51b64b41caa278c41862083102),(250,p 0x9d383c8c1c7cf6b0e9ab51954a41c99e68a41852082902),(250,p 0x6b5a4c8420318c)] ?_
  decide +kernel

theorem step10009 : Forces 20 259 16 [1,3,6,0,0,0,11,0,0,12,0,8,0,14,0,15,13,5,2] [] Required := by
  refine priced 9999 [(85,p 0x4e9bdc8d06b0f9cb51b64b41caa678e41872083902),(423,p 0x4e9bdc8506b0e9cb51b64a41caa278c41862083102),(170,p 0x4e8bdc7cf6b0e9ab51954a41c8a268a41852082902),(254,p 0x427bdc74e6b0c98b51554941c89e58841842082102),(85,p 0x427bdc74e6b0c98b5154c841c79a48841842082102),(339,p 0x35ad16b59321081a294a)] ?_
  decide +kernel

theorem step6896 : Forces 20 259 15 [1,3,6,0,0,0,11,0,0,12,0,8,0,14,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step10000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10001⟩, step10002⟩, step10003⟩, True.intro⟩, step10004⟩, step10005⟩, True.intro⟩, step10006⟩, True.intro⟩, step10007⟩, True.intro⟩, step10008⟩, step10009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6897 : Forces 20 259 15 [1,3,6,0,0,0,11,0,0,12,0,8,0,0,14,0,13,5,2] [] Required := by
  refine priced 9997 [(294,p 0x13a707a78d06b0f9cb51b64c41caa678e41872083902),(294,p 0x13a707a37cf6b0e9ab51954a41c9a268a41852082902),(294,p 0x13a707a17cf6b0e9ab51954a41c99e68a41852082902),(294,p 0xe9ad688420318c),(295,p 0x8420318c)] ?_
  decide +kernel

theorem step6898 : Forces 20 259 15 [1,3,6,0,0,0,11,0,0,12,0,8,0,0,0,14,13,5,2] [] Required := by
  refine priced 10001 [(42,p 0x9e79d06b0f9cb51b64c41caa688e41872083902),(43,p 0x9e78d06b0f9cb51b64c41caa688e41872083902),(42,p 0x9e78d06b0f9cb51b64b41caa688e41872083902),(138,p 0x9e78d06b0f9cb51b64b41caa678e41862083102),(96,p 0x9e78d06b0e9cb51b64b41caa678e41862083102),(296,p 0x9e37cf6b0e9ab51954a41c9a268a41852082902),(32,p 0x9e17cf6b0e9ab51954941c99e58a41852082902),(265,p 0x85f74e6b0d98b51554941c89e58841842082102),(64,p 0x85f74e6b0d98b5154c841c89e58841842082102)] ?_
  decide +kernel

theorem step3013 : Forces 20 259 13 [1,3,6,0,0,0,11,0,0,0,12,8,0,0,0,0,0,5,2] [] Required := by
  refine priced 61 [(2,p 0x9e79e78d06b07b5675b64c41caa678e41872083902),(2,p 0x9e79e37cf6b073566d95ca41c9a268a41852082902),(2,p 0x9e785f7ce6b06b566554c941c89e58841842082102),(1,p 0x4f0bee9ad6954c84206962108)] ?_
  decide +kernel

theorem step3014 : Forces 20 259 13 [1,3,6,0,0,0,11,0,0,0,0,8,12,0,0,0,0,5,2] [] Required := by
  refine priced 238 [(1,p 0x9e79e74dcd20e61f75d64c41caa678e41872083902),(7,p 0x9e79e745cd20e61f75b64b41caa678e41872083902),(4,p 0x9e79e13dcd1ee61d6d954a41c9a268a41852082902),(6,p 0x9e79e13dcd1ee61d6d954a41c9a258a41852082902),(4,p 0x9e785f39cd1ce61b65554941c89a58841842082102),(5,p 0x4f0bee9ce69755344841c7962108),(1,p 0x4f0be739c5d54c84207962108)] ?_
  decide +kernel

theorem step4650 : Forces 20 259 14 [1,3,6,0,0,0,11,0,0,0,0,8,0,12,0,0,0,5,2] [13] Required := by
  refine priced 46 [(1,p 0x9e79d37b93a0d61f75b64b41caa688e41872083902),(1,p 0x9e79d37b919ed61f75b64b41caa678e41862083102),(1,p 0x9e79d07b8f9ed61d6d95ca41c9a268a41852082902),(1,p 0x9e784f7b8e9cd61b65554941c89a58841842082102),(1,p 0x2784f7bc6b5a5d54c84206962108)] ?_
  decide +kernel

theorem step4651 : Forces 20 259 14 [1,3,6,13,0,0,11,0,0,0,0,8,0,12,0,0,0,5,2] [] Required := by
  refine priced 9999 [(476,p 0x4f3ce9bdc8506b0fbadb25a0e5531ca40e51862883142),(476,p 0x13cf0a0f71f39ac36caaa9283913c52902946),(477,p 0x9e13def1ad69755321081a294a)] ?_
  decide +kernel

theorem step4652 : Forces 20 259 14 [1,3,6,0,13,0,11,0,0,0,0,8,0,12,0,0,0,5,2] [] Required := by
  refine priced 9996 [(43,p 0x4f3ce9bdc9d36b10beeb6620e5ca31489041882084102),(131,p 0x4f3ce9bdc8d06b0fbadb25a0e54931478e41872083902),(304,p 0x4f3ce9bdc8506b0fbadb25a0e54931478e41862083102),(174,p 0x4f3c683dc7ce6b0eb2baa4a0e44731458a41852082902),(131,p 0x4f3c683dc7ce6b0db2baa4a0e44731458a41852082902),(43,p 0x4f3c283dc7ce6b0db2baa4a0e44731458a41852082902),(304,p 0x2784f7bc6b5a5d54c8420318c),(174,p 0x2742101ad6954c8420318c),(44,p 0x4631264210)] ?_
  decide +kernel

theorem step4653 : Forces 20 259 14 [1,3,6,0,0,13,11,0,0,0,0,8,0,12,0,0,0,5,2] [] Required := by
  refine priced 9996 [(286,p 0x4f3ce9bdc8d06b0fbadb25a0e29062678e41872083902),(285,p 0x4f3ce9bdc8d06b0fbadb25a0e29062678e41862083102),(286,p 0x4f3c27bdc74e6b0db2aaa4a0e21061a58841842082102),(286,p 0x118c44210)] ?_
  decide +kernel

end Pure20L259
