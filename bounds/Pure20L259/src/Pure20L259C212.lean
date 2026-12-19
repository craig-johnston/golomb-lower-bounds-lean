import Pure20L259C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10300 : Forces 20 259 16 [1,3,6,0,0,0,14,12,0,11,0,8,0,0,0,0,13,5,2] [15] Required := by
  refine priced 46 [(1,p 0x13cf3ce83587ce5a8d98940b49caa688e41872083902),(1,p 0x13cf3c67b587ce5a8d98940b49caa678e41862083102),(1,p 0x13cf0be7b5874d5a8c96940a49c9a268a41852082902),(1,p 0x13c2fba73586cc5a8a94940949c89a58841842082102),(1,p 0x217dd35ad16b5894a46962108)] ?_
  decide +kernel

theorem step10301 : Forces 20 259 16 [1,3,6,15,0,0,14,12,0,11,0,8,0,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x85f74d6b45ad625291a294a)] ?_
  decide +kernel

theorem step10302 : Forces 20 259 16 [1,3,6,0,15,0,14,12,0,11,0,8,0,0,0,0,13,5,2] [] Required := by
  refine priced 10000 [(189,p 0x9e79e141ac3a72d46cc4a05a4e54931488e41872083902),(94,p 0x9e785f3dac3a6ad464b4a0524e4c831468a41852082902),(660,p 0x9e785f3dac3a6ad464a4a0524e4c831468a41852082902),(189,p 0x85f75b35ac16b5894a4318c),(94,p 0x217dd35ad16b5894a4318c),(189,p 0x10bee9ad68b5ac318c),(94,p 0x85f74d6b4318c)] ?_
  decide +kernel

theorem step13987 : Forces 20 259 17 [1,3,6,0,0,15,14,12,0,11,0,8,0,0,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e79e741ac3e72d46cc4a05a4e29262688e41872083902),(1,p 0x9e79e33dac3e72d46cc4a05a4e29262678e41862083102),(1,p 0x9e785f3dac3a6ad464b4a0524e25262268a41852082902),(1,p 0x4f0bee9cd61b316a2a525025271a58841842082102),(1,p 0x85f74d6b45ad62529162108)] ?_
  decide +kernel

theorem step13988 : Forces 20 259 17 [1,3,6,16,0,15,14,12,0,11,0,8,0,0,0,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 26 ?_
  decide +kernel

theorem step13989 : Forces 20 259 17 [1,3,6,0,16,15,14,12,0,11,0,8,0,0,0,0,13,5,2] [] Required := by
  refine priced 9998 [(769,p 0x279e37cf6b0e9ab5192d2814938949878c41862083102),(2308,p 0x10bee9ad68b5ac4a52)] ?_
  decide +kernel

theorem step13990 : Forces 20 259 17 [1,3,6,0,0,15,14,12,16,11,0,8,0,0,0,0,13,5,2] [] Required := by
  refine priced 10 [(1,p 0x13cf0be7b5874d5a862d22d682268a41852082902),(1,p 0x217dd35ad162108)] ?_
  decide +kernel

theorem step13991 : Forces 20 259 17 [1,3,6,0,0,15,14,12,0,11,16,8,0,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x42fba6b5a2529162108)] ?_
  decide +kernel

theorem step13992 : Forces 20 259 17 [1,3,6,0,0,15,14,12,0,11,0,8,16,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x217ce7385ad62529162108)] ?_
  decide +kernel

theorem step16714 : Forces 20 259 18 [1,3,6,0,0,15,14,12,0,11,0,8,0,16,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3a6f72741ac3e72d46cc4a05a4e29262688e41872083902),(1,p 0x4f3a6f7233dac3e72d46cc4a05a4e29262678e41862083102),(1,p 0x4f3a0f71f3dac3a6ad464b4a0524e25262268a41852082902),(1,p 0x2784f7b8e9cd61b316a2a525025271a58841842082102),(1,p 0x109ef78d6b45ad62529162108)] ?_
  decide +kernel

theorem step16715 : Forces 20 259 18 [1,3,6,17,0,15,14,12,0,11,0,8,0,16,0,0,13,5,2] [] Required := by
  refine collision 1 4 6 8 26 ?_
  decide +kernel

theorem step16716 : Forces 20 259 18 [1,3,6,0,17,15,14,12,0,11,0,8,0,16,0,0,13,5,2] [] Required := by
  refine priced 10001 [(110,p 0x279d37b93a6d61f3d6a3a6a50312716930a49489041882084102),(249,p 0x279d37b90a0d61f396a3662502d2714930949488e41872083902),(83,p 0x279d37b90a0d61d396a326250292714930949478c41862083102),(83,p 0x13ce9bdc84f6b0e9cb519312814938949878c41862083102),(235,p 0x9e13dee3a73586cc5a8a94940949c58a41842082102),(897,p 0x213def1ad68b5ac4a52)] ?_
  decide +kernel

theorem step16717 : Forces 20 259 18 [1,3,6,0,0,15,14,12,17,11,0,8,0,16,0,0,13,5,2] [] Required := by
  refine collision 5 7 7 9 29 ?_
  decide +kernel

theorem step16718 : Forces 20 259 18 [1,3,6,0,0,15,14,12,0,11,17,8,0,16,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bc6b5a2529162108)] ?_
  decide +kernel

theorem step16719 : Forces 20 259 18 [1,3,6,0,0,15,14,12,0,11,0,8,17,16,0,0,13,5,2] [] Required := by
  refine collision 5 8 11 14 41 ?_
  decide +kernel

theorem step16720 : Forces 20 259 18 [1,3,6,0,0,15,14,12,0,11,0,8,0,16,17,0,13,5,2] [] Required := by
  refine priced 9998 [(333,p 0x274e0f2707213dac3a72d464c4a0524e29262278c41862083102),(500,p 0x274e0f21071f3dac3a6ad464b4a0524e25262268c41852082902),(167,p 0x4e841e74e6b0c98b51529281a48841842082102),(333,p 0x842035ad16b5894a4294a),(834,p 0x6b5a)] ?_
  decide +kernel

theorem step16721 : Forces 20 259 18 [1,3,6,0,0,15,14,12,0,11,0,8,0,16,0,17,13,5,2] [] Required := by
  refine priced 9997 [(377,p 0x13a6f7213dac3a6ad464b4a0524e29262278c41862083102),(566,p 0x84f7b8e9cd619316a2a525025271e58841842082102),(566,p 0x427bdc74d6b0c98b51525281a48841842082102),(1321,p 0x7bde35ad16b5894a4294a),(378,p 0x3def1ad68b5ac294a)] ?_
  decide +kernel

theorem step13993 : Forces 20 259 17 [1,3,6,0,0,15,14,12,0,11,0,8,0,16,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step16714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16715⟩, step16716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16717⟩, True.intro⟩, step16718⟩, True.intro⟩, step16719⟩, True.intro⟩, step16720⟩, step16721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13994 : Forces 20 259 17 [1,3,6,0,0,15,14,12,0,11,0,8,0,0,16,0,13,5,2] [] Required := by
  refine priced 10004 [(323,p 0x4e9c1e9e13dac3a72d464c4a0524e29262278c41862083102),(322,p 0x4e9c1e85f3dac3a6ad464b4a0524e25262268a41852082902),(323,p 0x4e9c1e85f3dac3a6ad464a4a0524e25262268a41852082902),(645,p 0x3a6b5a)] ?_
  decide +kernel

theorem step13995 : Forces 20 259 17 [1,3,6,0,0,15,14,12,0,11,0,8,0,0,0,16,13,5,2] [] Required := by
  refine collision 5 7 15 17 29 ?_
  decide +kernel

theorem step10303 : Forces 20 259 16 [1,3,6,0,0,15,14,12,0,11,0,8,0,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step13987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13988⟩, step13989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step13990⟩, True.intro⟩, step13991⟩, True.intro⟩, step13992⟩, step13993⟩, step13994⟩, step13995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10304 : Forces 20 259 16 [1,3,6,0,0,0,14,12,15,11,0,8,0,0,0,0,13,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step10305 : Forces 20 259 16 [1,3,6,0,0,0,14,12,0,11,15,8,0,0,0,0,13,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step10306 : Forces 20 259 16 [1,3,6,0,0,0,14,12,0,11,0,8,15,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x85f39ce16b5894a46962108)] ?_
  decide +kernel

theorem step13996 : Forces 20 259 17 [1,3,6,0,0,0,14,12,0,11,0,8,0,15,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee4e83587ce5a8d98940b49caa688e41872083902),(1,p 0x9e74dee467b587ce5a8d98940b49caa678e41862083102),(1,p 0x9e741ee3e7b5874d5a8c96940a49c9a268a41852082902),(1,p 0x9e13dee3a73586cc5a8a94940949c89a58841842082102),(1,p 0x427bde35ad16b5894a46962108)] ?_
  decide +kernel

theorem step13997 : Forces 20 259 17 [1,3,6,16,0,0,14,12,0,11,0,8,0,15,0,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 26 ?_
  decide +kernel

theorem step13998 : Forces 20 259 17 [1,3,6,0,16,0,14,12,0,11,0,8,0,15,0,0,13,5,2] [] Required := by
  refine priced 100 [(2,p 0x4f3a6f7213dac3a72d464c4a0524e4c831478c41862083102),(1,p 0x4f3a2f71f3dac3a6ad464b4a0524e4c831468c41862083102),(3,p 0x4f3a2f71f3dac3a6ad464b4a0524e4c831468c41852082902),(4,p 0x4f09ef71f39ac3662d454a4a04a4e44731458a41852082902),(14,p 0x427bde35ad16b5894a4318c),(2,p 0x7bde35ad16b5894a4318c),(2,p 0x3def1ad6894a4318c)] ?_
  decide +kernel

theorem step16722 : Forces 20 259 18 [1,3,6,0,0,16,14,12,0,11,0,8,0,15,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3a6f72741ac3e72d46cc4a05a4e29262688e41872083902),(1,p 0x4f3a6f7233dac3e72d46cc4a05a4e29262678e41862083102),(1,p 0x4f3a0f71f3dac3a6ad464b4a0524e25262268a41852082902),(1,p 0x2784f7b8e9cd61b316a2a525025271a58841842082102),(1,p 0x109ef78d6b45ad62529162108)] ?_
  decide +kernel

theorem step16723 : Forces 20 259 18 [1,3,6,17,0,16,14,12,0,11,0,8,0,15,0,0,13,5,2] [] Required := by
  refine collision 1 4 6 8 26 ?_
  decide +kernel

theorem step16724 : Forces 20 259 18 [1,3,6,0,17,16,14,12,0,11,0,8,0,15,0,0,13,5,2] [] Required := by
  refine priced 10001 [(110,p 0x279d37b93a6d61f3d6a3a6a50312716930a49489041882084102),(249,p 0x279d37b90a0d61f396a3662502d2714930949488e41872083902),(83,p 0x279d37b90a0d61d396a326250292714930949478c41862083102),(83,p 0x13ce9bdc84f6b0e9cb519312814938949878c41862083102),(235,p 0x9e13dee3a73586cc5a8a94940949c58a41842082102),(897,p 0x213def1ad68b5ac4a52)] ?_
  decide +kernel

theorem step16725 : Forces 20 259 18 [1,3,6,0,0,16,14,12,17,11,0,8,0,15,0,0,13,5,2] [] Required := by
  refine priced 10006 [(323,p 0x13ce9bdc8506b0f9cb50d5a462d02d672688e41872083902),(645,p 0x2784f7b8e9cd619316a1a58841842082102),(322,p 0x237cf7b8e9cd6192d6a1a48841842082102),(1613,p 0x213def1ad68b5ac294a)] ?_
  decide +kernel

theorem step16726 : Forces 20 259 18 [1,3,6,0,0,16,14,12,0,11,17,8,0,15,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bc6b5a2529162108)] ?_
  decide +kernel

theorem step16727 : Forces 20 259 18 [1,3,6,0,0,16,14,12,0,11,0,8,17,15,0,0,13,5,2] [] Required := by
  refine priced 25 [(1,p 0x279d37b89bda4dec3e7ad474d4a0624e2d262a89041882084102),(1,p 0x4f09ef71b316a2a525025271a58841842082102)] ?_
  decide +kernel

theorem step18086 : Forces 20 259 20 [1,3,6,0,0,16,14,12,0,11,0,8,0,15,17,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x274e0f27072741ac3e72d46cc4a05a4e29262688e41872083902),(1,p 0x274e0f2707233dac3e72d46cc4a05a4e29262678e41862083102),(1,p 0x274e0f21071f3dac3a6ad464b4a0524e25262268a41852082902),(1,p 0x9d083ce9cd61b316a2a525025271a58841842082102),(1,p 0x21080d6b45ad62529162108)] ?_
  decide +kernel

theorem step18087 : Forces 20 259 20 [1,3,6,19,0,16,14,12,0,11,0,8,0,15,17,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x842035ad16b5894a4294a)] ?_
  decide +kernel

theorem step18088 : Forces 20 259 20 [1,3,6,0,19,16,14,12,0,11,0,8,0,15,17,0,13,5,2] [] Required := by
  refine priced 9997 [(588,p 0x13a707938391a0d61f396a3662502d2714930949488e41872083902),(1177,p 0x42101ad68b5ac4a52)] ?_
  decide +kernel

theorem step18089 : Forces 20 259 20 [1,3,6,0,0,16,14,12,19,11,0,8,0,15,17,0,13,5,2] [] Required := by
  refine collision 5 7 8 10 30 ?_
  decide +kernel

theorem step18090 : Forces 20 259 20 [1,3,6,0,0,16,14,12,0,11,19,8,0,15,17,0,13,5,2] [] Required := by
  refine collision 5 7 9 11 30 ?_
  decide +kernel

theorem step18091 : Forces 20 259 20 [1,3,6,0,0,16,14,12,0,11,0,8,19,15,17,0,13,5,2] [] Required := by
  refine collision 5 8 11 14 42 ?_
  decide +kernel

theorem step18092 : Forces 20 259 20 [1,3,6,0,0,16,14,12,0,11,0,8,0,15,17,19,13,5,2] [] Required := by
  refine collision 13 15 15 17 32 ?_
  decide +kernel

theorem step17579 : Forces 20 259 19 [1,3,6,0,0,16,14,12,0,11,0,8,0,15,17,0,13,5,2] [] Required := by
  refine splitGap ?_ step18086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18087⟩, step18088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18089⟩, True.intro⟩, step18090⟩, True.intro⟩, step18091⟩, True.intro⟩, True.intro⟩, step18092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16728 : Forces 20 259 18 [1,3,6,0,0,16,14,12,0,11,0,8,0,15,17,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17579
  decide +kernel

theorem step16729 : Forces 20 259 18 [1,3,6,0,0,16,14,12,0,11,0,8,0,15,0,17,13,5,2] [] Required := by
  refine collision 5 7 15 17 30 ?_
  decide +kernel

theorem step13999 : Forces 20 259 17 [1,3,6,0,0,16,14,12,0,11,0,8,0,15,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step16722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16723⟩, step16724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16725⟩, True.intro⟩, step16726⟩, True.intro⟩, step16727⟩, True.intro⟩, step16728⟩, step16729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14000 : Forces 20 259 17 [1,3,6,0,0,0,14,12,16,11,0,8,0,15,0,0,13,5,2] [] Required := by
  refine priced 9999 [(227,p 0x4f3a6f72341ac3e72d4356918b40c59caa678e41872083902),(228,p 0x279d17b8f9ed61d356a18b48b5a09a268a41852082902),(227,p 0x279d07b8f9ed61d356a18b48b5a09a268a41852082902),(454,p 0x9e13dee3a735864c5a889a58841842082102),(682,p 0x7bde35ad1a294a)] ?_
  decide +kernel

theorem step14001 : Forces 20 259 17 [1,3,6,0,0,0,14,12,0,11,16,8,0,15,0,0,13,5,2] [] Required := by
  refine priced 10007 [(62,p 0x4f3a6f72749ac20d58f6a8e9c940d49ccaa89041882084102),(307,p 0x4f3a6f7213dac1ed58e6a8c98940b49caa278c41862083102),(308,p 0x4f3a2f71f3dac1cd58e6a8c96940a49c9a268c41862082902),(31,p 0x4f3a2f71f3dac1cd58e6a8c96940a49c9a268c41852082902),(123,p 0x2784f7b8e9cd60d6aca94940949c89a58841842082102),(92,p 0x13c27bdc74e6b06b565494a089a58841842082102),(308,p 0x84f7bc6b5a25291a294a)] ?_
  decide +kernel

theorem step14002 : Forces 20 259 17 [1,3,6,0,0,0,14,12,0,11,0,8,16,15,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x213def16b5894a46962108)] ?_
  decide +kernel

theorem step14003 : Forces 20 259 17 [1,3,6,0,0,0,14,12,0,11,0,8,0,15,16,0,13,5,2] [] Required := by
  refine priced 10 [(1,p 0x4e9c1e460e3e7b5874d5a8c96940a49c9a268c41852082902),(1,p 0xd6b4318c)] ?_
  decide +kernel

theorem step14004 : Forces 20 259 17 [1,3,6,0,0,0,14,12,0,11,0,8,0,15,0,16,13,5,2] [] Required := by
  refine priced 10002 [(870,p 0x2745ee3e7b5874d5a8c94940a49c9a268a41852082902),(434,p 0x213dee3a735864c5a8a94940949c89e58841842082102),(435,p 0x6b5a2d6b1a294a)] ?_
  decide +kernel

theorem step10307 : Forces 20 259 16 [1,3,6,0,0,0,14,12,0,11,0,8,0,15,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step13996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13997⟩, step13998⟩, step13999⟩, True.intro⟩, True.intro⟩, step14000⟩, True.intro⟩, step14001⟩, True.intro⟩, step14002⟩, True.intro⟩, step14003⟩, step14004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10308 : Forces 20 259 16 [1,3,6,0,0,0,14,12,0,11,0,8,0,0,15,0,13,5,2] [] Required := by
  refine priced 9 [(1,p 0x9d383d0be7b5874d5a8c94940a49c9a268a41852082902),(1,p 0xe738318c)] ?_
  decide +kernel

theorem step10309 : Forces 20 259 16 [1,3,6,0,0,0,14,12,0,11,0,8,0,0,0,15,13,5,2] [] Required := by
  refine priced 10002 [(130,p 0x4f1be7b5874d5a8c96940a49c9a268a41852082902),(130,p 0x4f0be7b586cd5a8c94940a49c9a268a41852082902),(389,p 0x4f0be73586cd5a8b94940a49c9a268a41852082902),(130,p 0x4f0be73586cc5a8b94940a49c9a258a41852082902),(130,p 0x470ba73586cc5a8a94940949c89e58841842082102),(390,p 0x42fba73586cc5a8a94940949c89a58841842082102),(130,p 0x42fba735864c5a8a94940949c89a48841842082102),(129,p 0x1f74d6b45ad625291a294a),(910,p 0xfba6b5a2d6b1a294a),(129,p 0x7dd35ad1a294a)] ?_
  decide +kernel

theorem step7145 : Forces 20 259 15 [1,3,6,0,0,0,14,12,0,11,0,8,0,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step10300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10301⟩, step10302⟩, step10303⟩, True.intro⟩, True.intro⟩, step10304⟩, True.intro⟩, step10305⟩, True.intro⟩, step10306⟩, step10307⟩, step10308⟩, step10309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7146 : Forces 20 259 15 [1,3,6,0,0,0,0,12,14,11,0,8,0,0,0,0,13,5,2] [] Required := by
  refine priced 9997 [(147,p 0x13cf3c27b5874e5a86ad231682eaa278c41862083102),(147,p 0x13cf3c27b5874e5a862d231682aaa278c41862083102),(441,p 0x13cf0be7b5874d5a862d22d682a9a268a41852082902),(441,p 0x4f0bee9cd619316a2289a58841842082102),(883,p 0x1f74d6b479a294a)] ?_
  decide +kernel

theorem step7147 : Forces 20 259 15 [1,3,6,0,0,0,0,12,0,11,14,8,0,0,0,0,13,5,2] [] Required := by
  refine priced 9997 [(147,p 0x13cf3c27b5839ab1cd51b31282eaa278c41862083102),(147,p 0x13cf3c27b5839ab1cd51931282aaa278c41862083102),(441,p 0x13cf0be7b5839ab1ad5192d282a9a268a41852082902),(441,p 0x4f0bee9cd61529282289a58841842082102),(883,p 0x1f74d6b479a294a)] ?_
  decide +kernel

theorem step7148 : Forces 20 259 15 [1,3,6,0,0,0,0,12,0,11,0,8,14,0,0,0,13,5,2] [] Required := by
  refine priced 9998 [(143,p 0x13cf3a6e693730f9eb51d352832baa89041882084102),(18,p 0x13cf3a6e690730f9eb51d352832baa89041882084102),(269,p 0x13cf1a0e68f730e9ab5192d282a9a268c41862083102),(215,p 0x13cf09ee68f730e9ab5192d282a9a268a41852082902),(323,p 0x13c2f9ee68e730d98b51529282689a58841842082102),(322,p 0x85f39ce16b5894a479a294a)] ?_
  decide +kernel

end Pure20L259
