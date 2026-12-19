import Pure20L259C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10160 : Forces 20 259 16 [1,3,6,0,0,0,14,11,0,0,0,8,0,12,0,0,13,5,2] [15] Required := by
  refine priced 46 [(1,p 0x13ce9bdc9d06b0fbad98940b49caa688e41872083902),(1,p 0x13ce9bdc8cf6b0fbad98940b49caa678e41862083102),(1,p 0x13ce83dc7cf6b0eb6c96940a49c9a268a41852082902),(1,p 0x13c27bdc74e6b0db2a94940949c89a58841842082102),(1,p 0x213def1ad6975494a46962108)] ?_
  decide +kernel

theorem step10161 : Forces 20 259 16 [1,3,6,15,0,0,14,11,0,0,0,8,0,12,0,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step10162 : Forces 20 259 16 [1,3,6,0,15,0,14,11,0,0,0,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 9998 [(253,p 0x9e74dee4283587dd6cc4a0624e54931488e41872083902),(253,p 0x9e741ee3e7b5875b64b4a0524e4c831468a41852082902),(380,p 0x9e341ee3e73586d954a4a04a4e44731458a41852082902),(380,p 0x109ef79b35ac2ea9294863182108),(1139,p 0x213def1ad6975494a4318c)] ?_
  decide +kernel

theorem step13861 : Forces 20 259 17 [1,3,6,0,0,15,14,11,0,0,0,8,0,12,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee4e83587dd6cc4a05a4e29262688e41872083902),(1,p 0x9e74dee467b587dd6cc4a05a4e29262678e41862083102),(1,p 0x9e741ee3e7b5875b64b4a0524e25262268a41852082902),(1,p 0x4f09ef71d39ac36caa525025271a58841842082102),(1,p 0x84f7bc6b5a5d52529162108)] ?_
  decide +kernel

theorem step13862 : Forces 20 259 17 [1,3,6,16,0,15,14,11,0,0,0,8,0,12,0,0,13,5,2] [] Required := by
  refine collision 1 4 6 8 25 ?_
  decide +kernel

theorem step13863 : Forces 20 259 17 [1,3,6,0,16,15,14,11,0,0,0,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 10005 [(154,p 0x4f3a6f72741ac3eeb662502d2714930949489041872083902),(154,p 0x4f3a6f72141ac3eeb662502d2714930949489041872083902),(154,p 0x4f3a6f72141ac3eeb662502d2714930949488e41872083902),(230,p 0x13c27bdc74e6b0db2a94940949c58a41852082902),(1923,p 0x109ef78d6b4baa4a52)] ?_
  decide +kernel

theorem step13864 : Forces 20 259 17 [1,3,6,0,0,15,14,11,16,0,0,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 10007 [(455,p 0x4f3a6f72341ac3ee9aa48c520628e29462688e41872083902),(454,p 0x13c27bdc74e6b0cae529229481a48841842082102),(455,p 0x217cf7b8d9ad619294a162108),(454,p 0x84f7bc6b5a5ca528294a)] ?_
  decide +kernel

theorem step16634 : Forces 20 259 18 [1,3,6,0,0,15,14,11,0,16,0,8,0,12,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3a6f72741ac3e72d46cc4a05a4e29262688e41872083902),(1,p 0x4f3a6f7233dac3e72d46cc4a05a4e29262678e41862083102),(1,p 0x4f3a0f71f3dac3a6ad464b4a0524e25262268a41852082902),(1,p 0x2784f7b8e9cd61b316a2a525025271a58841842082102),(1,p 0x109ef78d6b45ad62529162108)] ?_
  decide +kernel

theorem step16635 : Forces 20 259 18 [1,3,6,17,0,15,14,11,0,16,0,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x427bde35ad16b5894a4294a)] ?_
  decide +kernel

theorem step16636 : Forces 20 259 18 [1,3,6,0,17,15,14,11,0,16,0,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 10001 [(110,p 0x279d37b93a6d61f3d6a3a6a50312716930a49489041882084102),(249,p 0x279d37b90a0d61f396a3662502d2714930949488e41872083902),(83,p 0x279d37b90a0d61d396a326250292714930949478c41862083102),(83,p 0x13ce9bdc84f6b0e9cb519312814938949878c41862083102),(235,p 0x9e13dee3a73586cc5a8a94940949c58a41842082102),(897,p 0x213def1ad68b5ac4a52)] ?_
  decide +kernel

theorem step16637 : Forces 20 259 18 [1,3,6,0,0,15,14,11,17,16,0,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 10006 [(323,p 0x13ce9bdc8506b0f9cb50d5a462d02d672688e41872083902),(645,p 0x2784f7b8e9cd619316a1a58841842082102),(322,p 0x237cf7b8e9cd6192d6a1a48841842082102),(1613,p 0x213def1ad68b5ac294a)] ?_
  decide +kernel

theorem step16638 : Forces 20 259 18 [1,3,6,0,0,15,14,11,0,16,17,8,0,12,0,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step16639 : Forces 20 259 18 [1,3,6,0,0,15,14,11,0,16,0,8,17,12,0,0,13,5,2] [] Required := by
  refine collision 5 7 12 14 29 ?_
  decide +kernel

theorem step16640 : Forces 20 259 18 [1,3,6,0,0,15,14,11,0,16,0,8,0,12,17,0,13,5,2] [] Required := by
  refine collision 5 7 13 15 29 ?_
  decide +kernel

theorem step16641 : Forces 20 259 18 [1,3,6,0,0,15,14,11,0,16,0,8,0,12,0,17,13,5,2] [] Required := by
  refine priced 10004 [(488,p 0x13a6f72141ac3a6ad464c4a0524e29262678c41862083102),(732,p 0x84f7b8e9cd61b316a2a525025271a58841842082102),(975,p 0x3def1ad68b5ac294a)] ?_
  decide +kernel

theorem step13865 : Forces 20 259 17 [1,3,6,0,0,15,14,11,0,16,0,8,0,12,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step16634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16635⟩, step16636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16637⟩, True.intro⟩, step16638⟩, True.intro⟩, step16639⟩, True.intro⟩, step16640⟩, step16641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13866 : Forces 20 259 17 [1,3,6,0,0,15,14,11,0,0,16,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x213def1ad6952529162108)] ?_
  decide +kernel

theorem step13867 : Forces 20 259 17 [1,3,6,0,0,15,14,11,0,0,0,8,16,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x427bde5d52529162108)] ?_
  decide +kernel

theorem step13868 : Forces 20 259 17 [1,3,6,0,0,15,14,11,0,0,0,8,0,12,16,0,13,5,2] [] Required := by
  refine priced 10004 [(103,p 0x4e9c1e4e0e4683587dd6cc4a05a4e29262688e41872083902),(103,p 0x4e9c1e4e0e4283587dd64c4a05a4e29262678e41862083102),(413,p 0x4e9c1e4e0e427b587dd64c4a0524e29262278c41862083102),(309,p 0x13a1079d39ac32baa4a5025271a48841842082102),(103,p 0x42103a6b586554c94a05922106),(515,p 0x1ad6975494a4294a),(103,p 0x35ad2a4a52)] ?_
  decide +kernel

theorem step13869 : Forces 20 259 17 [1,3,6,0,0,15,14,11,0,0,0,8,0,12,0,16,13,5,2] [] Required := by
  refine collision 5 7 15 17 29 ?_
  decide +kernel

theorem step10163 : Forces 20 259 16 [1,3,6,0,0,15,14,11,0,0,0,8,0,12,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step13861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13862⟩, step13863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step13864⟩, step13865⟩, step13866⟩, True.intro⟩, step13867⟩, True.intro⟩, step13868⟩, step13869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10164 : Forces 20 259 16 [1,3,6,0,0,0,14,11,15,0,0,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bc6b5a5ca5286962108)] ?_
  decide +kernel

theorem step13870 : Forces 20 259 17 [1,3,6,0,0,0,14,11,0,15,0,8,0,12,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee4e83587ce5a8d98940b49caa688e41872083902),(1,p 0x9e74dee467b587ce5a8d98940b49caa678e41862083102),(1,p 0x9e741ee3e7b5874d5a8c96940a49c9a268a41852082902),(1,p 0x9e13dee3a73586cc5a8a94940949c89a58841842082102),(1,p 0x427bde35ad16b5894a46962108)] ?_
  decide +kernel

theorem step13871 : Forces 20 259 17 [1,3,6,16,0,0,14,11,0,15,0,8,0,12,0,0,13,5,2] [] Required := by
  refine collision 1 4 6 8 25 ?_
  decide +kernel

theorem step13872 : Forces 20 259 17 [1,3,6,0,16,0,14,11,0,15,0,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 100 [(2,p 0x4f3a6f7213dac3a72d464c4a0524e4c831478c41862083102),(1,p 0x4f3a2f71f3dac3a6ad464b4a0524e4c831468c41862083102),(3,p 0x4f3a2f71f3dac3a6ad464b4a0524e4c831468c41852082902),(4,p 0x4f09ef71f39ac3662d454a4a04a4e44731458a41852082902),(14,p 0x427bde35ad16b5894a4318c),(2,p 0x7bde35ad16b5894a4318c),(2,p 0x3def1ad6894a4318c)] ?_
  decide +kernel

theorem step16642 : Forces 20 259 18 [1,3,6,0,0,16,14,11,0,15,0,8,0,12,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3a6f72741ac3e72d46cc4a05a4e29262688e41872083902),(1,p 0x4f3a6f7233dac3e72d46cc4a05a4e29262678e41862083102),(1,p 0x4f3a0f71f3dac3a6ad464b4a0524e25262268a41852082902),(1,p 0x2784f7b8e9cd61b316a2a525025271a58841842082102),(1,p 0x109ef78d6b45ad62529162108)] ?_
  decide +kernel

theorem step16643 : Forces 20 259 18 [1,3,6,17,0,16,14,11,0,15,0,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x427bde35ad16b5894a4294a)] ?_
  decide +kernel

theorem step16644 : Forces 20 259 18 [1,3,6,0,17,16,14,11,0,15,0,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 10001 [(110,p 0x279d37b93a6d61f3d6a3a6a50312716930a49489041882084102),(249,p 0x279d37b90a0d61f396a3662502d2714930949488e41872083902),(83,p 0x279d37b90a0d61d396a326250292714930949478c41862083102),(83,p 0x13ce9bdc84f6b0e9cb519312814938949878c41862083102),(235,p 0x9e13dee3a73586cc5a8a94940949c58a41842082102),(897,p 0x213def1ad68b5ac4a52)] ?_
  decide +kernel

theorem step16645 : Forces 20 259 18 [1,3,6,0,0,16,14,11,17,15,0,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 10006 [(323,p 0x13ce9bdc8506b0f9cb50d5a462d02d672688e41872083902),(645,p 0x2784f7b8e9cd619316a1a58841842082102),(322,p 0x237cf7b8e9cd6192d6a1a48841842082102),(1613,p 0x213def1ad68b5ac294a)] ?_
  decide +kernel

theorem step16646 : Forces 20 259 18 [1,3,6,0,0,16,14,11,0,15,17,8,0,12,0,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step16647 : Forces 20 259 18 [1,3,6,0,0,16,14,11,0,15,0,8,17,12,0,0,13,5,2] [] Required := by
  refine collision 6 8 11 13 25 ?_
  decide +kernel

theorem step16648 : Forces 20 259 18 [1,3,6,0,0,16,14,11,0,15,0,8,0,12,17,0,13,5,2] [] Required := by
  refine priced 9999 [(140,p 0x274e0f2707274dac3e7ad474d4a0624e2d262a89041882084102),(350,p 0x274e0f2707213dac3e72d464c4a0524e29262278c41862083102),(69,p 0x274e0f2707213dac3a72d464c4a0524e29262278c41862083102),(350,p 0x9d083ce9cd619316a2a525025271a58841842082102),(420,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step16649 : Forces 20 259 18 [1,3,6,0,0,16,14,11,0,15,0,8,0,12,0,17,13,5,2] [] Required := by
  refine collision 5 7 15 17 30 ?_
  decide +kernel

theorem step13873 : Forces 20 259 17 [1,3,6,0,0,16,14,11,0,15,0,8,0,12,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step16642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16643⟩, step16644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16645⟩, True.intro⟩, step16646⟩, True.intro⟩, step16647⟩, True.intro⟩, step16648⟩, step16649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13874 : Forces 20 259 17 [1,3,6,0,0,0,14,11,16,15,0,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 9999 [(227,p 0x4f3a6f72341ac3e72d4356918b40c59caa678e41872083902),(228,p 0x279d17b8f9ed61d356a18b48b5a09a268a41852082902),(227,p 0x279d07b8f9ed61d356a18b48b5a09a268a41852082902),(454,p 0x9e13dee3a735864c5a889a58841842082102),(682,p 0x7bde35ad1a294a)] ?_
  decide +kernel

theorem step13875 : Forces 20 259 17 [1,3,6,0,0,0,14,11,0,15,16,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 10007 [(62,p 0x4f3a6f72749ac20d58f6a8e9c940d49ccaa89041882084102),(307,p 0x4f3a6f7213dac1ed58e6a8c98940b49caa278c41862083102),(308,p 0x4f3a2f71f3dac1cd58e6a8c96940a49c9a268c41862082902),(31,p 0x4f3a2f71f3dac1cd58e6a8c96940a49c9a268c41852082902),(123,p 0x2784f7b8e9cd60d6aca94940949c89a58841842082102),(92,p 0x13c27bdc74e6b06b565494a089a58841842082102),(308,p 0x84f7bc6b5a25291a294a)] ?_
  decide +kernel

theorem step13876 : Forces 20 259 17 [1,3,6,0,0,0,14,11,0,15,0,8,16,12,0,0,13,5,2] [] Required := by
  refine priced 34 [(1,p 0x4f3a6f7137b49bd87cf5a8e9a940c49caaa89041882084102),(1,p 0x4f3a0f70f7b47bd874d5a8c96940a49c9a268a41852082902),(1,p 0x13c27bdc6cc5a8a94940949c89a58841842082102)] ?_
  decide +kernel

theorem step13877 : Forces 20 259 17 [1,3,6,0,0,0,14,11,0,15,0,8,0,12,16,0,13,5,2] [] Required := by
  refine priced 9997 [(191,p 0x4e9c1e4e0e4283587ce5a8c98940a49caa278c41862083102),(382,p 0x4e9c1e4e0e427b587ce5a8c98940a49caa278c41862083102),(191,p 0x4e9c1e460e3e7b5874d5a8c96940a49c9a268a41852082902),(64,p 0x27420f3e735864c5a8a94940949c89a58841842082102),(127,p 0x842074d6b062d65494a079648841842082102),(128,p 0xd6b45ad625291a294a),(382,p 0x6b5a25291a294a)] ?_
  decide +kernel

theorem step13878 : Forces 20 259 17 [1,3,6,0,0,0,14,11,0,15,0,8,0,12,0,16,13,5,2] [] Required := by
  refine priced 10002 [(870,p 0x2745ee3e7b5874d5a8c94940a49c9a268a41852082902),(434,p 0x213dee3a735864c5a8a94940949c89e58841842082102),(435,p 0x6b5a2d6b1a294a)] ?_
  decide +kernel

theorem step10165 : Forces 20 259 16 [1,3,6,0,0,0,14,11,0,15,0,8,0,12,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step13870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13871⟩, step13872⟩, step13873⟩, True.intro⟩, True.intro⟩, step13874⟩, True.intro⟩, step13875⟩, True.intro⟩, step13876⟩, True.intro⟩, step13877⟩, step13878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10166 : Forces 20 259 16 [1,3,6,0,0,0,14,11,0,0,15,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bc6b5a5494a46962108)] ?_
  decide +kernel

theorem step10167 : Forces 20 259 16 [1,3,6,0,0,0,14,11,0,0,0,8,15,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x109ef7975494a46962108)] ?_
  decide +kernel

theorem step10168 : Forces 20 259 16 [1,3,6,0,0,0,14,11,0,0,0,8,0,12,15,0,13,5,2] [] Required := by
  refine priced 10003 [(296,p 0x9d383c9c1c8506b0fbac98940b49caa278c41862083102),(371,p 0x9d383c9c1c84f6b0eb6c96940a49c9a268c41862083102),(74,p 0x9d383c8c1c7cf6b0eb6c96940a49c9a268a41852082902),(222,p 0x42103a6b586555494a079648841842082102),(74,p 0x10840e9ad61955325281e5922106),(741,p 0x6b5a5d525291a294a),(74,p 0x1ad6975494a4318c),(74,p 0x6b5a5494a4318c)] ?_
  decide +kernel

theorem step10169 : Forces 20 259 16 [1,3,6,0,0,0,14,11,0,0,0,8,0,12,0,15,13,5,2] [] Required := by
  refine priced 10004 [(556,p 0x4e9bdc84f6b0ebac96940a49c9a278c41862083102),(555,p 0x427bdc74e6b0db2a94940949c89a58841842082102),(1111,p 0xf7bc6b5a5d525291a294a)] ?_
  decide +kernel

theorem step7024 : Forces 20 259 15 [1,3,6,0,0,0,14,11,0,0,0,8,0,12,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step10160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10161⟩, step10162⟩, step10163⟩, True.intro⟩, True.intro⟩, step10164⟩, step10165⟩, step10166⟩, True.intro⟩, step10167⟩, True.intro⟩, step10168⟩, step10169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10170 : Forces 20 259 16 [1,3,6,0,0,0,0,11,14,0,0,8,0,12,0,0,13,5,2] [15] Required := by
  refine priced 46 [(1,p 0x13ce9bdc9d06b0fba6a9231482eaa688e41872083902),(1,p 0x13ce9bdc8cf6b0fba6a9231482eaa678e41862083102),(1,p 0x13ce83dc7cf6b0eb662922d482a9a268a41852082902),(1,p 0x13c27bdc74e6b0db2529229482689a58841842082102),(1,p 0x213def1ad697294a1e6962108)] ?_
  decide +kernel

theorem step10171 : Forces 20 259 16 [1,3,6,15,0,0,0,11,14,0,0,8,0,12,0,0,13,5,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step10172 : Forces 20 259 16 [1,3,6,0,15,0,0,11,14,0,0,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 10 [(1,p 0x9e741ee3e7b58759314916a4154c831468c41852082902),(1,p 0x84f7bcd9ad617294a1e318c)] ?_
  decide +kernel

theorem step10173 : Forces 20 259 16 [1,3,6,0,0,15,0,11,14,0,0,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 10001 [(402,p 0x9e74dee4283587dd354918a41728e62678e41862083102),(101,p 0x9e74dee427b587dd314918a41528e62678c41862083102),(100,p 0x9e745ee3e7b5875b314916a41524e62268c41862083102),(50,p 0x9e13dee3a73586d9294914a41320e61a58841842082102),(201,p 0x4f09ef71d39ac32b94a49320e61a48841842082102),(201,p 0x46f9ef71d39ac32a94a4911ce61a48841842082102),(402,p 0x109ef78d6b4b94a50739c294a)] ?_
  decide +kernel

theorem step10174 : Forces 20 259 16 [1,3,6,0,0,0,15,11,14,0,0,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bc6b5a5ca5286962108)] ?_
  decide +kernel

theorem step10175 : Forces 20 259 16 [1,3,6,0,0,0,0,11,14,15,0,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 9998 [(127,p 0x9e74dee42835874e5a862d231682aaa668c41862083102),(255,p 0x9e745ee427b5874d5a862d231682aaa268c41862083102),(446,p 0x9e741ee3e7b5874d5a862d22d682a9a268a41852082902),(127,p 0x2784f7b8e9cd61b316a2689a58841842082102),(128,p 0x2784f7b8e9cd6192d6a2689a48841842082102),(63,p 0x237cf7b8e9cd6192d6a2679a48841842082102),(510,p 0x1ef78d6b479a294a)] ?_
  decide +kernel

theorem step10176 : Forces 20 259 16 [1,3,6,0,0,0,0,11,14,0,15,8,0,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bc6b5a294a1e6962108)] ?_
  decide +kernel

theorem step10177 : Forces 20 259 16 [1,3,6,0,0,0,0,11,14,0,0,8,15,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x109ef797294a1e6962108)] ?_
  decide +kernel

theorem step10178 : Forces 20 259 16 [1,3,6,0,0,0,0,11,14,0,0,8,0,12,15,0,13,5,2] [] Required := by
  refine priced 10003 [(216,p 0x9d383c9c1c8cf6b0fba6a9231482eaa678e41862083102),(406,p 0x9d383c9c1c84f6b0fb6629231482aaa268c41862083102),(27,p 0x9d383c841c7cf6b0eb662922d482a9a268c41862083102),(54,p 0x9d383c841c7cf6b0eb662922d482a9a268a41852082902),(27,p 0x9d383c841c7cf6b0eb262922d482a9a268a41852082902),(108,p 0x42103a6b5865529492279a48841842082102),(621,p 0x10840d9ad617294a226962108)] ?_
  decide +kernel

theorem step10179 : Forces 20 259 16 [1,3,6,0,0,0,0,11,14,0,0,8,0,12,0,15,13,5,2] [] Required := by
  refine priced 10000 [(312,p 0x4e9bdc84f6b0eb6629231482a9a668c41862083102),(313,p 0x4e9bdc84f6b0eb662922d482a9a668c41852082902),(625,p 0x427bdc74e6b0db2529229482689a58841842082102),(312,p 0x6b5a5ca52879a294a),(1,p 0x1ad68a52879a294a),(312,p 0xd6b479a294a)] ?_
  decide +kernel

theorem step7025 : Forces 20 259 15 [1,3,6,0,0,0,0,11,14,0,0,8,0,12,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step10170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10171⟩, step10172⟩, step10173⟩, step10174⟩, True.intro⟩, True.intro⟩, step10175⟩, step10176⟩, True.intro⟩, step10177⟩, True.intro⟩, step10178⟩, step10179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure20L259
