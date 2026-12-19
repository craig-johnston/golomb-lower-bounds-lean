import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4245 : Forces 16 158 11 [1,3,0,0,0,0,9,8,0,6,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5192d281693954cf34618830c2),(4,p 0xfbef9ab5192d2814939344f34518828c2),(4,p 0xfbec96b51729281293913cb24418820c2),(2,p 0x7d92d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step9191 : Forces 16 158 12 [1,3,10,0,0,0,9,8,0,6,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96940b49caa678c41862083102),(4,p 0x7df7cd5a8c96940a49c9a278c41852082902),(4,p 0x7df64b5a8b94940949c89e58841842082102),(2,p 0x3ec96b5894a46962108)] ?_
  decide +kernel

theorem step9192 : Forces 16 158 12 [1,3,10,11,0,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(476,p 0x3efbe7ad464b4a05a4e55120a40e51862883142),(1429,p 0x3ecae5ad45494a07962948)] ?_
  decide +kernel

theorem step14997 : Forces 16 158 13 [1,3,10,0,11,0,9,8,0,6,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(4,p 0x3efbe6ad464b4a0524e4c831478c41852082902),(4,p 0x3efb25ad45ca4a04a4e44731458841842082102),(2,p 0x7d92d6b1294863182108)] ?_
  decide +kernel

theorem step14998 : Forces 16 158 13 [1,3,10,12,11,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a325a502d272a498a1cc40c61863083182),(4,p 0x7df7cd5a8c96940a49c99062873103186),(4,p 0x1f7d92d6a2e5250252722398a),(2,p 0x3ec96b5894a4318c)] ?_
  decide +kernel

theorem step14999 : Forces 16 158 13 [1,3,10,0,11,12,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(317,p 0x1f7df3d6a3262502d2714930a49488e41872083902),(318,p 0x1f7df3d6a325a502d2714930949478c41862083102),(317,p 0x3ecae5ad45494a02108),(159,p 0x3ec96b5894a42108),(952,p 0x366318)] ?_
  decide +kernel

theorem step15000 : Forces 16 158 13 [1,3,10,0,11,0,9,8,12,6,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0xfbec98b50b5a45ad044831458a41852082902),(2,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step15001 : Forces 16 158 13 [1,3,10,0,11,0,9,8,0,6,12,0,0,5,2] [] Required := by
  refine priced 10000 [(568,p 0x1f7cf62c7b1464b4a05a4e54931478c41862083102),(63,p 0x1f7cf62c6b1464b4a05a4e4c831478c41852082902),(63,p 0x1f7cf62c6b1464b4a0524e44831468a41852082902),(126,p 0x1f7cd62c63145cb4a0524e44731458a41852082902),(347,p 0x1f318c1294863182108)] ?_
  decide +kernel

theorem step15002 : Forces 16 158 13 [1,3,10,0,11,0,9,8,0,6,0,12,0,5,2] [] Required := by
  refine priced 10002 [(216,p 0x1f3dac3e7ad464c4a05a4e54931488c41862083102),(144,p 0x1f3dac3e7ad464c4a05a4e54931478c41862083102),(216,p 0x1f3dac3e6ad45cb4a0524e4c831468a41852082902),(71,p 0x1f3dac3662d45ca4a0524e44831468a41852082902),(504,p 0x1f3dac3262d454a4a04a4e44731458841842082102)] ?_
  decide +kernel

theorem step15003 : Forces 16 158 13 [1,3,10,0,11,0,9,8,0,6,0,0,12,5,2] [] Required := by
  refine collision 6 8 12 14 17 ?_
  decide +kernel

theorem step9193 : Forces 16 158 12 [1,3,10,0,11,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step14997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14998⟩, True.intro⟩, step14999⟩, True.intro⟩, True.intro⟩, step15000⟩, True.intro⟩, step15001⟩, step15002⟩, step15003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9194 : Forces 16 158 12 [1,3,10,0,0,11,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(414,p 0x3efbe7ad464c4a05a4e29262688e41862083102),(414,p 0x1f7d9316a2e525025271e58841842082102),(191,p 0x1f7d9316a2a525025271e58841842082102),(64,p 0xfb6c96b51529281a58841842082102),(63,p 0x3ecae5ad45494a06922106),(319,p 0x3ecae5ad425291a2108)] ?_
  decide +kernel

theorem step9195 : Forces 16 158 12 [1,3,10,0,0,0,9,8,11,6,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step9196 : Forces 16 158 12 [1,3,10,0,0,0,9,8,0,6,11,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step9197 : Forces 16 158 12 [1,3,10,0,0,0,9,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 10003 [(167,p 0x3e7b587cf5a8c98940b49caa678c41862083102),(333,p 0x3e7b587cf5a8c96940b49caa278c41862083102),(167,p 0x3e7b5864c5a8b94940a49c89e58a41842082102),(500,p 0x3e7b5864c5a8a94940949c89e58841842082102),(500,p 0x294a)] ?_
  decide +kernel

theorem step9198 : Forces 16 158 12 [1,3,10,0,0,0,9,8,0,6,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5894a46962108)] ?_
  decide +kernel

theorem step4246 : Forces 16 158 11 [1,3,10,0,0,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step9192⟩, step9193⟩, step9194⟩, True.intro⟩, True.intro⟩, step9195⟩, True.intro⟩, step9196⟩, step9197⟩, step9198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4247 : Forces 16 158 11 [1,3,0,10,0,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(129,p 0x7df7cf5a8c96940b49caa2414834618830c2),(389,p 0x7df7cf5a8c96940b49caa2414834618828c2),(48,p 0x7df6cc5a8b96940a49c89e31482c518828c2),(97,p 0x7df6cc5a8b94940a49c89e31482c518828c2),(49,p 0x7df64c5a8b94940a49c89e31482c518828c2),(388,p 0x7df64b5a8b94940949c89e294824418820c2),(17,p 0x3ecae5ad45494a0796294824418820c2)] ?_
  decide +kernel

theorem step9199 : Forces 16 158 12 [1,3,0,0,10,0,9,8,0,6,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96940b49ca92628f34618830c2),(4,p 0x7df7cd5a8c96940a49c990628f34518828c2),(4,p 0x7df64b5a8b94940949c88e628b24418820c2),(2,p 0xfb25ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step15004 : Forces 16 158 13 [1,3,11,0,10,0,9,8,0,6,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(4,p 0x3efbe6ad464b4a0524e4c831478c41852082902),(4,p 0x3efb25ad45ca4a04a4e44731458841842082102),(2,p 0x7d92d6b1294863182108)] ?_
  decide +kernel

theorem step15005 : Forces 16 158 13 [1,3,11,12,10,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a325a502d272a498a1cc40c61863083182),(4,p 0x7df7cd5a8c96940a49c99062873103186),(4,p 0x1f7d92d6a2e5250252722398a),(2,p 0x3ec96b5894a4318c)] ?_
  decide +kernel

theorem step15006 : Forces 16 158 13 [1,3,11,0,10,12,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(317,p 0x1f7df3d6a3262502d2714930a49488e41872083902),(318,p 0x1f7df3d6a325a502d2714930949478c41862083102),(317,p 0x3ecae5ad45494a02108),(159,p 0x3ec96b5894a42108),(952,p 0x366318)] ?_
  decide +kernel

theorem step15007 : Forces 16 158 13 [1,3,11,0,10,0,9,8,12,6,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0xfbec98b50b5a45ad044831458a41852082902),(2,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step15008 : Forces 16 158 13 [1,3,11,0,10,0,9,8,0,6,12,0,0,5,2] [] Required := by
  refine priced 10000 [(568,p 0x1f7cf62c7b1464b4a05a4e54931478c41862083102),(63,p 0x1f7cf62c6b1464b4a05a4e4c831478c41852082902),(63,p 0x1f7cf62c6b1464b4a0524e44831468a41852082902),(126,p 0x1f7cd62c63145cb4a0524e44731458a41852082902),(347,p 0x1f318c1294863182108)] ?_
  decide +kernel

theorem step15009 : Forces 16 158 13 [1,3,11,0,10,0,9,8,0,6,0,12,0,5,2] [] Required := by
  refine priced 10002 [(216,p 0x1f3dac3e7ad464c4a05a4e54931488c41862083102),(144,p 0x1f3dac3e7ad464c4a05a4e54931478c41862083102),(216,p 0x1f3dac3e6ad45cb4a0524e4c831468a41852082902),(71,p 0x1f3dac3662d45ca4a0524e44831468a41852082902),(504,p 0x1f3dac3262d454a4a04a4e44731458841842082102)] ?_
  decide +kernel

theorem step15010 : Forces 16 158 13 [1,3,11,0,10,0,9,8,0,6,0,0,12,5,2] [] Required := by
  refine collision 6 8 12 14 17 ?_
  decide +kernel

theorem step9200 : Forces 16 158 12 [1,3,11,0,10,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step15004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15005⟩, True.intro⟩, step15006⟩, True.intro⟩, True.intro⟩, step15007⟩, True.intro⟩, step15008⟩, step15009⟩, step15010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9201 : Forces 16 158 12 [1,3,0,11,10,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10001 [(111,p 0x3efbe72d464b4a05a4e549314418834618830c2),(111,p 0x3efbe6ad464b4a05a4e549314418834518828c2),(556,p 0x3efbe6ad464b4a0524e4c8314398834518828c2),(222,p 0x3efb262d45ca4a0524e44731431882c518828c2)] ?_
  decide +kernel

theorem step9202 : Forces 16 158 12 [1,3,0,0,10,11,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(601,p 0x3efbe7ad464b4a05a4e292612928f34618830c2),(109,p 0xfbec98b517292812938d2c418820c2),(110,p 0xfbec96b517292812938b24418820c2),(109,p 0xfbec96b515292812938b24418820c2),(55,p 0x7df5cb5a8a92940b24318818c2),(164,p 0x7d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step9203 : Forces 16 158 12 [1,3,0,0,10,0,9,8,11,6,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step9204 : Forces 16 158 12 [1,3,0,0,10,0,9,8,0,6,11,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step9205 : Forces 16 158 12 [1,3,0,0,10,0,9,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x3e7b587cf5a8c98940b49ca92629134618830c2),(203,p 0x3e7b587cf5a8c98940b49ca92628f34618830c2),(153,p 0x3e7b587ce5a8c96940a49c990628f2c518828c2),(101,p 0x3e7b586cc5a8b94940a49c890628d2c518828c2),(559,p 0x3e7b5864c5a8a94940949c88e628b24418820c2)] ?_
  decide +kernel

theorem step15011 : Forces 16 158 13 [1,3,0,0,10,0,9,8,0,6,0,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8c96940b49ca92628f34618830c2),(4,p 0x1f7cd5a8c96940a49c990628f34518828c2),(4,p 0x1f64b5a8b94940949c88e628b24418820c2),(2,p 0x325ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step15012 : Forces 16 158 13 [1,3,12,0,10,0,9,8,0,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step15013 : Forces 16 158 13 [1,3,0,12,10,0,9,8,0,6,0,0,11,5,2] [] Required := by
  refine priced 9999 [(56,p 0xfbe7ad464b4a05a4e54931441883c618830c2),(113,p 0xfbe7ad464b4a05a4e549314418834518828c2),(509,p 0xfbe6ad464b4a0524e4c8314398834518828c2),(169,p 0xfb662d45cb4a0524e4c831439882c518828c2),(170,p 0xfb262d45ca4a0524e44731431882c518828c2)] ?_
  decide +kernel

theorem step15014 : Forces 16 158 13 [1,3,0,0,10,12,9,8,0,6,0,0,11,5,2] [] Required := by
  refine priced 10003 [(342,p 0xfbe7ad464b4a05a4e292614929134618830c2),(342,p 0xfbe7ad464b4a0524e292612928f34618830c2),(171,p 0x1f5cb5a8a94940b1c318818c2),(427,p 0x192d6b1294891c318818c2)] ?_
  decide +kernel

theorem step15015 : Forces 16 158 13 [1,3,0,0,10,0,9,8,12,6,0,0,11,5,2] [] Required := by
  refine collision 8 10 12 15 18 ?_
  decide +kernel

theorem step15016 : Forces 16 158 13 [1,3,0,0,10,0,9,8,0,6,12,0,11,5,2] [] Required := by
  refine collision 9 11 12 15 18 ?_
  decide +kernel

theorem step15017 : Forces 16 158 13 [1,3,0,0,10,0,9,8,0,6,0,12,11,5,2] [] Required := by
  refine priced 9999 [(56,p 0x7cf5a8c96940a49ca92629134618830c2),(169,p 0x7cf5a8c96940a49ca92628f2c518828c2),(393,p 0x7cd5a8b94940a49c890628d2c518828c2),(449,p 0x6cc5a8b94940a49c890628d2c418820c2),(281,p 0x64b5a8a94940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step9206 : Forces 16 158 12 [1,3,0,0,10,0,9,8,0,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step15011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15012⟩, step15013⟩, True.intro⟩, step15014⟩, True.intro⟩, True.intro⟩, step15015⟩, True.intro⟩, step15016⟩, step15017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4248 : Forces 16 158 11 [1,3,0,0,10,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9200⟩, step9201⟩, True.intro⟩, step9202⟩, True.intro⟩, True.intro⟩, step9203⟩, True.intro⟩, step9204⟩, step9205⟩, step9206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4249 : Forces 16 158 11 [1,3,0,0,0,10,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(167,p 0x7df7cf5a8c98940b49c524c4d134618830c2),(333,p 0x7df7cf5a8c96940b49c524c45134618830c2),(167,p 0x3efb262d45ca4a04a4e3cd24418820c2),(333,p 0x3efb262d454a4a04a4e3cb24418820c2),(333,p 0x1f6572d6a2a4a503491c318818c2)] ?_
  decide +kernel

theorem step4250 : Forces 16 158 11 [1,3,0,0,0,0,9,8,10,6,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d22d6816b3954cf34618830c2),(4,p 0x3efbe6ad4316916b41344f34518828c2),(4,p 0x1f7d92d6a16b4913cb24418820c2),(2,p 0x3ec96b58d2c91c318818c2)] ?_
  decide +kernel

theorem step4251 : Forces 16 158 11 [1,3,0,0,0,0,9,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 10002 [(98,p 0x7df3d8b1ec51b31281893975513c718838c2),(158,p 0x7df3d8b1ec5192d281693954513c618830c2),(393,p 0x7df3d8b1ec5192d2816939544f34518828c2),(79,p 0x7df358b18c5172d2814939144d2c518828c2),(39,p 0x7db318b18c517292812939134b2c418820c2),(20,p 0x7db318b18c517292812939134b24418820c2),(39,p 0x3ec98c597292812939134b24418820c2),(403,p 0x1f318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step4252 : Forces 16 158 11 [1,3,0,0,0,0,9,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 9997 [(196,p 0x7cf6b0f9eb51931281893955513c618830c2),(98,p 0x7cf6b0f9eb5192d2814939344f34518828c2),(196,p 0x7cf6b0f9ab5192d2814939344f34518828c2),(98,p 0x7cf6b0f9ab5192d2814939344d2c518828c2),(588,p 0x7cf6b0c98b51529281293913cb24418820c2),(99,p 0x529418c6)] ?_
  decide +kernel

theorem step4253 : Forces 16 158 11 [1,3,0,0,0,0,9,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 6 8 12 15 17 ?_
  decide +kernel

theorem step1634 : Forces 16 158 10 [1,3,0,0,0,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4246⟩, step4247⟩, step4248⟩, step4249⟩, True.intro⟩, True.intro⟩, step4250⟩, True.intro⟩, step4251⟩, step4252⟩, step4253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1635 : Forces 16 158 10 [1,3,0,0,0,0,0,8,9,6,0,0,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0xfbef9eb50d5a462d05d555134618830c2),(208,p 0xfbed98b50b5a45ad055344d2c518828c2),(417,p 0x7df64b5a85ad24cf34b24418820c2),(208,p 0xfb25ad63cd2c91c318818c2)] ?_
  decide +kernel

theorem step1636 : Forces 16 158 10 [1,3,0,0,0,0,0,8,0,6,9,0,0,5,2] [] Required := by
  refine priced 10001 [(62,p 0xfbe7b163d8a3262505d54d134618830c2),(82,p 0xfbe7b163d8a3262505d545134618830c2),(206,p 0xfbe7b163d8a325a505d545134618830c2),(62,p 0xfbe7b163d8a325a505d544f34618830c2),(144,p 0xfbe7b163d8a325a505d544d34618830c2),(185,p 0xfbe7b16358a2e5a5055344d2c518828c2),(61,p 0xfbe6b16318a2e5a505513cd2c518828c2),(309,p 0x1f318c2a4a5044f2c91c318818c2),(41,p 0x7cc6304a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step1637 : Forces 16 158 10 [1,3,0,0,0,0,0,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 9999 [(208,p 0xf9ed61f3d6a3262505554d134618830c2),(38,p 0xf9ed61f3d6a3262505554cf34618830c2),(95,p 0xf9ed61f3d6a3262505554cd34618830c2),(38,p 0xf9ed61f356a3262505554cd34618830c2),(227,p 0xf9ed61f356a325a5055344d2c518828c2),(76,p 0xf9ed61b316a2e525055144d2c518828c2),(454,p 0xf9ed619316a2a52504d13cb24418820c2)] ?_
  decide +kernel

theorem step4254 : Forces 16 158 11 [1,3,0,0,0,0,0,8,0,6,0,0,9,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df3d6a325a505d54cf34618830c2),(4,p 0x7df356a325a5055344f34518828c2),(4,p 0x7d92d6a2e52504d13cb24418820c2),(2,p 0x64b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step4255 : Forces 16 158 11 [1,3,10,0,0,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 14 14 ?_
  decide +kernel

theorem step4256 : Forces 16 158 11 [1,3,0,10,0,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 9999 [(377,p 0x3ef9eb5192d282eaa2414834618830c2),(189,p 0x3ef9ab5172d282a9a239482c518828c2),(94,p 0x3ed98b5172d282a89e31482c518828c2),(95,p 0x3ed98b5172d282a89e31482c418820c2),(377,p 0x3ec96b51729282689a314824418820c2)] ?_
  decide +kernel

theorem step9207 : Forces 16 158 12 [1,3,0,0,10,0,0,8,0,6,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282ea92628f34618830c2),(4,p 0x3ef9ab5192d282a990628f34518828c2),(4,p 0x3ec96b51729282688e628b24418820c2),(2,p 0xc96b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step9208 : Forces 16 158 12 [1,3,11,0,10,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step9209 : Forces 16 158 12 [1,3,0,11,10,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10005 [(192,p 0x1f7cf5a8d98941754a314418834618830c2),(193,p 0x1f7cf5a8c969417549314398834618830c2),(192,p 0x1f7cd5a8b9694154c8314398834518828c2),(385,p 0x1f6cc5a8b94941544731431882c518828c2)] ?_
  decide +kernel

theorem step9210 : Forces 16 158 12 [1,3,0,0,10,11,0,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10000 [(127,p 0x1f7cf5a8c96941728e612729134618830c2),(126,p 0x1f7cf5a8c96941728e612728f34618830c2),(127,p 0x1f7cf5a8c96941528e612728f34618830c2),(253,p 0x1f7cf5a8c96941528e610728f34618830c2),(126,p 0xfae5ad454a4a088e730b24318818c2),(633,p 0xdae5ad45494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step9211 : Forces 16 158 12 [1,3,0,0,10,0,11,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f7cd5a8b96940a49c990628f2c518828c2),(834,p 0xdae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step9212 : Forces 16 158 12 [1,3,0,0,10,0,0,8,11,6,0,0,9,5,2] [] Required := by
  refine priced 9999 [(408,p 0x1f7cf5a86ad231682ea94629134618830c2),(204,p 0x1f6cc5a85ad22d682a88e628d2c518828c2),(204,p 0x7d72d6a2678c628b24318818c2),(817,p 0x6d72d6a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step9213 : Forces 16 158 12 [1,3,0,0,10,0,0,8,0,6,11,0,9,5,2] [] Required := by
  refine priced 196 [(1,p 0x1f3d8b1ec51b31282ea92628f34618830c2),(10,p 0x1f3d8b1ec5192d282ea92628f34618830c2),(1,p 0x1f3d8b1ec5192d282e990628f34518828c2),(1,p 0x1f3d8b1ac5192d282a990628d2c518828c2),(3,p 0x1f358b18c5172d282a88e628d2c518828c2),(6,p 0x18c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step9214 : Forces 16 158 12 [1,3,0,0,10,0,0,8,0,6,0,11,9,5,2] [] Required := by
  refine priced 10000 [(243,p 0xf9eb5192d282aa90629134618830c2),(278,p 0xf9cb51729282a890628f2c518828c2),(104,p 0xc98b515292826890628d2c518828c2),(1215,p 0xc96b51529282278c628b1c318818c2)] ?_
  decide +kernel

theorem step4257 : Forces 16 158 11 [1,3,0,0,10,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step9207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9208⟩, step9209⟩, True.intro⟩, step9210⟩, step9211⟩, True.intro⟩, step9212⟩, True.intro⟩, step9213⟩, step9214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9215 : Forces 16 158 12 [1,3,0,0,0,10,0,8,0,6,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282e51cc4cf34618830c2),(4,p 0x3ef9ab5192d282a49cc44f34518828c2),(4,p 0x3ec96b51729282641cc3cb24418820c2),(2,p 0xc96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step9216 : Forces 16 158 12 [1,3,11,0,0,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step9217 : Forces 16 158 12 [1,3,0,11,0,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10004 [(556,p 0x1f7cf5a8c96941728e622394834618830c2),(555,p 0x1f64b5a8b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step9218 : Forces 16 158 12 [1,3,0,0,11,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10000 [(127,p 0x1f7cf5a8c96941728e612729134618830c2),(126,p 0x1f7cf5a8c96941728e612728f34618830c2),(127,p 0x1f7cf5a8c96941528e612728f34618830c2),(253,p 0x1f7cf5a8c96941528e610728f34618830c2),(126,p 0xfae5ad454a4a088e730b24318818c2),(633,p 0xdae5ad45494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step15018 : Forces 16 158 13 [1,3,0,0,0,10,11,8,0,6,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8c96940b49c524c4cf34618830c2),(4,p 0x1f7cd5a8c96940a49c4a4c44f34518828c2),(4,p 0xfb25ad45ca4a04a4e3cb24418820c2),(2,p 0x64b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step15019 : Forces 16 158 13 [1,3,12,0,0,10,11,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step15020 : Forces 16 158 13 [1,3,0,12,0,10,11,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10004 [(556,p 0xfbe7ad464b4a05a4e292622414834618830c2),(555,p 0x7d92d6a2e525025271e294824418820c2)] ?_
  decide +kernel

theorem step15021 : Forces 16 158 13 [1,3,0,0,12,10,11,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10003 [(342,p 0xfbe7ad464b4a05a4e292614929134618830c2),(342,p 0xfbe7ad464b4a0524e292612928f34618830c2),(171,p 0x1f5cb5a8a94940b1c318818c2),(427,p 0x192d6b1294891c318818c2)] ?_
  decide +kernel

theorem step15022 : Forces 16 158 13 [1,3,0,0,0,10,11,8,12,6,0,0,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7df3d6a18b48b5a05ace4cf34618830c2),(4,p 0x3ef9ab50c5a45ad044f34518828c2),(4,p 0x1f64b5a85ad23cb24418820c2),(2,p 0x325ad62c91c318818c2)] ?_
  decide +kernel

theorem step15023 : Forces 16 158 13 [1,3,0,0,0,10,11,8,0,6,12,0,9,5,2] [] Required := by
  refine priced 10000 [(113,p 0xf9ec58f628c98940b49c524c4cf34618830c2),(452,p 0xf9ec58f628c96940b49c524c4cf34618830c2),(113,p 0xf9ec58f628c96940b49c524c44f2c518828c2),(113,p 0x3e63165ca4a04a4e3cb24418820c2),(508,p 0xc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step15024 : Forces 16 158 13 [1,3,0,0,0,10,11,8,0,6,0,12,9,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step9219 : Forces 16 158 12 [1,3,0,0,0,10,11,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step15018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15019⟩, step15020⟩, step15021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step15022⟩, True.intro⟩, step15023⟩, step15024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9220 : Forces 16 158 12 [1,3,0,0,0,10,0,8,11,6,0,0,9,5,2] [] Required := by
  refine priced 9998 [(91,p 0x1f7cf5a86ad231682e51cc4cf34618830c2),(454,p 0x1f7cf5a862d22d682e51cc4cf34618830c2),(364,p 0xfb25ad42d692641cc34d24418820c2),(182,p 0x7572d6a2239cc34b24318818c2),(182,p 0x6d72d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step9221 : Forces 16 158 12 [1,3,0,0,0,10,0,8,0,6,11,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x1f3d8b1ec5192d282e51cc44f34618830c2),(370,p 0x18c61525282239cc2c91c318818c2)] ?_
  decide +kernel

theorem step9222 : Forces 16 158 12 [1,3,0,0,0,10,0,8,0,6,0,11,9,5,2] [] Required := by
  refine priced 10001 [(231,p 0xf9eb5192d282a51cc4d134618830c2),(371,p 0xf9eb5192d282a49cc44d2c518828c2),(278,p 0xc96b51529282241cc3cd24418820c2),(139,p 0xc96b51529282241cc34b24418820c2),(324,p 0xb96b51529282241cc34b1c318818c2),(138,p 0xb96b51529282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step4258 : Forces 16 158 11 [1,3,0,0,0,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step9215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9216⟩, step9217⟩, step9218⟩, True.intro⟩, step9219⟩, True.intro⟩, step9220⟩, True.intro⟩, step9221⟩, step9222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9223 : Forces 16 158 12 [1,3,0,0,0,0,10,8,0,6,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d281693954cf34618830c2),(4,p 0x3ef9ab5192d2814939344f34518828c2),(4,p 0x3ec96b51729281293913cb24418820c2),(2,p 0x192d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step9224 : Forces 16 158 12 [1,3,11,0,0,0,10,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step9225 : Forces 16 158 12 [1,3,0,11,0,0,10,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 10002 [(234,p 0x1f7cf5a8c96940b49caa2414834618830c2),(79,p 0x1f7cf5a8c96940b49caa2414834518828c2),(312,p 0x1f7cd5a8b96940a49c9a239482c518828c2),(312,p 0x1f64c5a8b94940a49c89e31482c418820c2),(157,p 0x1f64b5a8b94940949c89e294824418820c2),(156,p 0xcae5ad429291e294a1c318818c2)] ?_
  decide +kernel

theorem step9226 : Forces 16 158 12 [1,3,0,0,11,0,10,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f7cd5a8b96940a49c990628f2c518828c2),(834,p 0xdae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step9227 : Forces 16 158 12 [1,3,0,0,0,11,10,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 9999 [(345,p 0x1f7cf5a8c96940b49c524c4d134618830c2),(287,p 0x1f7ce5a8b96940a49c524c44f2c518828c2),(230,p 0xfb25ad45ca4a04a4e3cb24418820c2),(172,p 0xfb25ad454a4a04a4e3cb24418820c2),(58,p 0x6d72d6a2a4a503491c318818c2),(230,p 0x195cb5a84a522c91c318818c2)] ?_
  decide +kernel

theorem step9228 : Forces 16 158 12 [1,3,0,0,0,0,10,8,11,6,0,0,9,5,2] [] Required := by
  refine priced 10002 [(71,p 0x1f7cf5a86ad2316816b3954cf34618830c2),(286,p 0x1f7cf5a862d22d6816b3954cf34618830c2),(72,p 0x1f7cf5a862d22d6816b39544f2c518828c2),(785,p 0x7d92d6a16b4913cb24418820c2),(357,p 0x6572d6a1a59618c6)] ?_
  decide +kernel

theorem step9229 : Forces 16 158 12 [1,3,0,0,0,0,10,8,0,6,11,0,9,5,2] [] Required := by
  refine priced 10004 [(541,p 0x1f3d8b1ec5192d281693954cf34618830c2),(180,p 0x1f3d8b1ec5192d2816939544f2c518828c2),(90,p 0xc630a92940d2c91c318818c2),(540,p 0x318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step9230 : Forces 16 158 12 [1,3,0,0,0,0,10,8,0,6,0,11,9,5,2] [] Required := by
  refine priced 10000 [(104,p 0xf9eb51b312816939544f2c518828c2),(34,p 0xf9eb5192d2814939344f2c518828c2),(208,p 0xf9eb5192d2814939344d2c518828c2),(35,p 0xf9cb517292814939344d2c518828c2),(138,p 0xd98b51729281293913cd24418820c2),(865,p 0xc98b51529281293913cd24418820c2),(138,p 0xc98b51529281293913cb24318818c2)] ?_
  decide +kernel

theorem step4259 : Forces 16 158 11 [1,3,0,0,0,0,10,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step9223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9224⟩, step9225⟩, step9226⟩, step9227⟩, True.intro⟩, True.intro⟩, step9228⟩, True.intro⟩, step9229⟩, step9230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4260 : Forces 16 158 11 [1,3,0,0,0,0,0,8,10,6,0,0,9,5,2] [] Required := by
  refine collision 8 10 12 15 16 ?_
  decide +kernel

theorem step4261 : Forces 16 158 11 [1,3,0,0,0,0,0,8,0,6,10,0,9,5,2] [] Required := by
  refine collision 9 11 12 15 16 ?_
  decide +kernel

theorem step4262 : Forces 16 158 11 [1,3,0,0,0,0,0,8,0,6,0,10,9,5,2] [] Required := by
  refine priced 10003 [(26,p 0x1f3d6a3e72505d54cf34618830c2),(25,p 0x1f3d6a36625055544f34618830c2),(52,p 0x1f3d6a36625055344f34518828c2),(25,p 0x1f3d6a325a5055344f34518828c2),(308,p 0x1f3d6a2e5a5055344f34518828c2),(77,p 0x1f3d6a2e5a5055344d2c518828c2),(461,p 0x192d6a2a525045134b24318818c2),(1000,p 0x172d6a2a4a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step1638 : Forces 16 158 10 [1,3,0,0,0,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step4254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4255⟩, step4256⟩, step4257⟩, step4258⟩, step4259⟩, True.intro⟩, step4260⟩, True.intro⟩, step4261⟩, step4262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
