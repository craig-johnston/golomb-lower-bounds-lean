import Pure20L259C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6616 : Forces 20 259 15 [1,3,6,0,0,14,0,11,0,0,8,0,12,13,0,0,0,5,2] [] Required := by
  refine priced 1000001 [(4425,p 0x279e74dee26f6a3418b3ee9c94192ce62a89041882084102),(33923,p 0x279e74dee26f6a13d8b3ae9a94172ce62688e41872083902),(2950,p 0x279e74dee22f69f3d8b3ad98941728e62678c41862083102),(16224,p 0x279e745ee20f69f398b36c96941524e62268c41862083102),(2950,p 0x279e13dee1ef69d358b32b94941320e61a58841842082102),(4425,p 0x13cf09ef71d358b2ea94941320e61a58841842082102),(16224,p 0x13cf09ef71d358b2ea92941120e61a48841842082102),(1475,p 0x13a1080c630a92948739c294a)] ?_
  decide +kernel

theorem step6617 : Forces 20 259 15 [1,3,6,0,0,0,14,11,0,0,8,0,12,13,0,0,0,5,2] [] Required := by
  refine collision 6 8 12 14 25 ?_
  decide +kernel

theorem step6618 : Forces 20 259 15 [1,3,6,0,0,0,0,11,14,0,8,0,12,13,0,0,0,5,2] [] Required := by
  refine collision 7 9 12 14 25 ?_
  decide +kernel

theorem step6619 : Forces 20 259 15 [1,3,6,0,0,0,0,11,0,14,8,0,12,13,0,0,0,5,2] [] Required := by
  refine priced 10002 [(142,p 0x279e74dee26f6a3418b1ec51d392832baa89041882084102),(71,p 0x279e74dee26f6a1418b1ec51d352832baa89041882084102),(213,p 0x279e74dee20f69f398b1cc5192d282e9a268c41862083102),(70,p 0x279e745ee20f69d398b1cc5192d282a9a268c41862083102),(142,p 0x279e741ee20f69d398b1ac5172d282a9a268a41852082902),(213,p 0x279e13dee1ef69d358b18c51729282689a58841842082102)] ?_
  decide +kernel

theorem step6620 : Forces 20 259 15 [1,3,6,0,0,0,0,11,0,0,8,14,12,13,0,0,0,5,2] [] Required := by
  refine priced 9998 [(34,p 0x279e74dee26f6907b083d67dd352832ba688e41872083902),(345,p 0x279e74dee26f6907b07bd675d35282eba688e41872083902),(46,p 0x279e74dee26f6907b07bd675b31282eaa678e41872083902),(265,p 0x9e78d07b87bda65729282689e58a41852082902),(69,p 0x9e784f7b87bda65729282689a58841842082102),(34,p 0x9e784f7b87bda5d725282689a58841842082102),(46,p 0x4f3c27bdc5d525282279a48841842082102),(138,p 0x13c27bde5494a479a294a),(23,p 0x118c439ce)] ?_
  decide +kernel

theorem step6621 : Forces 20 259 15 [1,3,6,0,0,0,0,11,0,0,8,0,12,13,14,0,0,5,2] [] Required := by
  refine priced 10000 [(117,p 0x279d383c9c1c4e0d4283167db352832ba689041872083902),(117,p 0x279d383c9c1c4e0d427b1675b35282eba688e41872083902),(234,p 0x279d383c941c420d3e7b166d92d282e9a268c41862083102),(234,p 0x13ce9c1e420e3e73166d92d282a9a268a41852082902),(58,p 0x13ce9c1e420e3e73166d72d282a9a268a41852082902),(59,p 0x9e7420f366b165d525282689a48841842082102),(58,p 0x9e3420f366b165d525282289a48841842082102),(59,p 0x8c6225291e318c)] ?_
  decide +kernel

theorem step6622 : Forces 20 259 15 [1,3,6,0,0,0,0,11,0,0,8,0,12,13,0,14,0,5,2] [] Required := by
  refine priced 10002 [(230,p 0x274e304e9bdc4ded42831675d352832ba688e41872083902),(61,p 0x274e304e9bdc4ded427b1675b35282eba688e41872083902),(2,p 0x274e304e9bdc49ed3e7b1675b31282eaa678c41862083102),(56,p 0x274e304e8bdc41ed3a73166d92d282a9a268c41852082902),(7,p 0x274e304e8bdc41ed3a73166d72d282a9a268a41852082902),(56,p 0x274e304e83dc41ed3a73166d72d282a9a268a41852082902),(353,p 0x274e304e83dc3ded3a73166d72d28269a268a41852082902),(181,p 0x13a718213dee366b165d525282279a48841842082102),(70,p 0x138c463185494a479a294a)] ?_
  decide +kernel

theorem step9600 : Forces 20 259 16 [1,3,6,0,0,0,0,11,0,0,8,0,12,13,0,0,14,5,2] [15] Required := by
  refine priced 46 [(1,p 0x13ce9bdc4ded427b1675b31282eaa688e41872083902),(1,p 0x13ce9bdc45ed3e7b1675b31282eaa678e41862083102),(1,p 0x13ce83dc3ded3e73166d92d282a9a268a41852082902),(1,p 0x9e13dee3a6b1665529282689a58841842082102),(1,p 0x213def18c61525291e6962108)] ?_
  decide +kernel

theorem step9601 : Forces 20 259 16 [1,3,6,15,0,0,0,11,0,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine collision 2 4 16 19 21 ?_
  decide +kernel

theorem step9602 : Forces 20 259 16 [1,3,6,0,15,0,0,11,0,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine priced 9998 [(141,p 0x9e74dee26f6a13d8b3ad98941754931488e41872083902),(235,p 0x9e74dee22f69f3d8b3ad98941754931478e41862083102),(187,p 0x9e74dee22f69f3d8b3ad9894174c931478c41862083102),(94,p 0x9e341ee1ef69d398b32b94941344731458a41852082902),(141,p 0x9e13dee1ef69d398b32b94941344731458a41852082902),(329,p 0x421018c61525291e318c)] ?_
  decide +kernel

theorem step13123 : Forces 20 259 17 [1,3,6,0,0,15,0,11,0,0,8,0,12,13,0,0,14,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee26f6a13d8b3ad98941728e62688e41872083902),(1,p 0x9e74dee22f69f3d8b3ad98941728e62678e41862083102),(1,p 0x9e741ee1ef69f398b36c96941524e62268a41852082902),(1,p 0x4f09ef71d358b32a94941320e61a58841842082102),(1,p 0x427bde318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step13124 : Forces 20 259 17 [1,3,6,16,0,15,0,11,0,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine collision 1 4 12 14 25 ?_
  decide +kernel

theorem step13125 : Forces 20 259 17 [1,3,6,0,16,15,0,11,0,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine priced 9995 [(126,p 0x4f3a6f7137b50a0c59f74d4a0c96730a39489041882084102),(23,p 0x4f3a6f7137b509ec59d6cd4a0b94730939488e41872083902),(207,p 0x4f3a6f7117b4f9ec59d6cc4a0b94730939478e41862083102),(57,p 0x4f3a6f7107b4f9ec59d6cc4a0b92730939478c41862083102),(287,p 0x4f3a2f7107b4f9cc59b64b4a0a92730839468c41862083102),(207,p 0x1084063185494a439ce),(126,p 0x421018c6094a439ce),(207,p 0x21080c63039ce)] ?_
  decide +kernel

theorem step13126 : Forces 20 259 17 [1,3,6,0,0,15,16,11,0,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine priced 10004 [(112,p 0x4f3a6f7137b50a0c59f74d4a0624e2d262689041882084102),(223,p 0x4f3a6f7137b509ec59d74d4a05a4e2d262688e41872083902),(168,p 0x4f3a6f7137b509ec59d6cd4a05a4e2d262688e41872083902),(112,p 0x13c27bdc74d62cbaa4a5025271a48841842082102),(55,p 0x9e13dee366b165d525281a48841842082102),(112,p 0x9df3dee366b165d525281a48841842082102),(56,p 0x1084063185494a4294a)] ?_
  decide +kernel

theorem step16050 : Forces 20 259 18 [1,3,6,0,0,15,0,11,16,0,8,0,12,13,0,0,14,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3a6f7137b509ec59d354918a41728e62688e41872083902),(1,p 0x4f3a6f7117b4f9ec59d354918a41728e62678e41862083102),(1,p 0x4f3a0f70f7b4f9cc59b314916a41524e62268a41852082902),(1,p 0x2784f7b8e9ac599294914a41320e61a58841842082102),(1,p 0x109ef78c63052941ce7162108)] ?_
  decide +kernel

theorem step16051 : Forces 20 259 18 [1,3,6,17,0,15,0,11,16,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine collision 0 4 7 9 27 ?_
  decide +kernel

theorem step16052 : Forces 20 259 18 [1,3,6,0,17,15,0,11,16,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine priced 40 [(1,p 0x279d37b88bda7cf62ce9aa48c520b94730939478e41862083102),(1,p 0x279d37b883da7cf62ce9aa48c520b94730939478e41862083102),(1,p 0x279d17b883da7ce62cd98a48b520a92730939468c41862083102),(2,p 0x21080c63039ce)] ?_
  decide +kernel

theorem step16053 : Forces 20 259 18 [1,3,6,0,0,15,17,11,16,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine priced 10002 [(513,p 0x279d37b89bda84f62ce9ca48d5205a8e2d462688e41872083902),(256,p 0x2784f7b8e9ac59729491a58841842082102)] ?_
  decide +kernel

theorem step16054 : Forces 20 259 18 [1,3,6,0,0,15,0,11,16,17,8,0,12,13,0,0,14,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step16055 : Forces 20 259 18 [1,3,6,0,0,15,0,11,16,0,8,17,12,13,0,0,14,5,2] [] Required := by
  refine collision 10 12 12 14 25 ?_
  decide +kernel

theorem step16056 : Forces 20 259 18 [1,3,6,0,0,15,0,11,16,0,8,0,12,13,17,0,14,5,2] [] Required := by
  refine priced 9999 [(240,p 0x274e0f27071383509ec59d35491aa4172ce62688e41872083902),(261,p 0x274e0f270711834f9ec59d354918a41728e62678c41862083102),(110,p 0x274e0f230710834f9ec59b314916a41524e62268c41862083102),(201,p 0x9d083ce9ac597294914a41320e61a58841842082102),(50,p 0x21081b318b16a5111ce61a48841842082102),(140,p 0xc63039ce)] ?_
  decide +kernel

theorem step16057 : Forces 20 259 18 [1,3,6,0,0,15,0,11,16,0,8,0,12,13,0,17,14,5,2] [] Required := by
  refine priced 10001 [(455,p 0x13a6f7117b4f9ec59d354918a41728e62678c41862083102),(113,p 0x13a4f7107b4f9cc59b314916a41524e62268c41862083102),(455,p 0x427bdc6cd62cb94a4911ce61a48841842082102),(227,p 0x3e7bdc6cc62cb94a4911ce61a48841842082102),(909,p 0x739c294a)] ?_
  decide +kernel

theorem step13127 : Forces 20 259 17 [1,3,6,0,0,15,0,11,16,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step16050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16051⟩, step16052⟩, True.intro⟩, step16053⟩, True.intro⟩, True.intro⟩, step16054⟩, True.intro⟩, step16055⟩, True.intro⟩, True.intro⟩, step16056⟩, step16057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13128 : Forces 20 259 17 [1,3,6,0,0,15,0,11,0,16,8,0,12,13,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x109ef78c6304a521ce7162108)] ?_
  decide +kernel

theorem step13129 : Forces 20 259 17 [1,3,6,0,0,15,0,11,0,0,8,16,12,13,0,0,14,5,2] [] Required := by
  refine priced 10003 [(155,p 0x4f3a6f7137b48bd841eb3ee9a94192ce62689041882084102),(387,p 0x4f3a6f7107b47bd83deb3ad98941724e62678c41862083102),(26,p 0x279d17b883da3dec36c96941524e62268c41862083102),(13,p 0x9e13dee32a94941320e61e58841842082102),(142,p 0x9e13dee32a92941320e61e58841842082102),(12,p 0x9e13dee32a92941320e61a58841842082102),(181,p 0x9e13dee2ea92941120e61a48841842082102)] ?_
  decide +kernel

theorem step13130 : Forces 20 259 17 [1,3,6,0,0,15,0,11,0,0,8,0,12,13,16,0,14,5,2] [] Required := by
  refine priced 9997 [(247,p 0x4e9c1e4e0e2706a1418b3ee9a94192ce62689041872083902),(123,p 0x4e9c1e4e0e2706a13d8b3ad9a94172ce62688e41872083902),(247,p 0x4e9c1e4e0e21069f3d8b36c96941724e62268c41862083102),(124,p 0x23081b318b2e99294111ce61648841842082102)] ?_
  decide +kernel

theorem step13131 : Forces 20 259 17 [1,3,6,0,0,15,0,11,0,0,8,0,12,13,0,16,14,5,2] [] Required := by
  refine priced 10002 [(149,p 0x274dee26f6a13d8b3ad98941728e62688e41872083902),(299,p 0x274dee22f69f3d8b3ad98941728e62678c41862083102),(149,p 0x2745ee20f69d398b36c96941524e62268c41862083102),(448,p 0x109ef71b358b2ea92941120e61a48841842082102),(448,p 0xc630a92948739c294a)] ?_
  decide +kernel

theorem step9603 : Forces 20 259 16 [1,3,6,0,0,15,0,11,0,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step13123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13124⟩, step13125⟩, True.intro⟩, step13126⟩, True.intro⟩, step13127⟩, step13128⟩, True.intro⟩, step13129⟩, True.intro⟩, True.intro⟩, step13130⟩, step13131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13132 : Forces 20 259 17 [1,3,6,0,0,0,15,11,0,0,8,0,12,13,0,0,14,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee26f6a13d8b3ad98940b49caa688e41872083902),(1,p 0x9e74dee22f69f3d8b3ad98940b49caa678e41862083102),(1,p 0x9e741ee1ef69f398b36c96940a49c9a268a41852082902),(1,p 0x4f09ef71d358b32a94940949c89a58841842082102),(1,p 0x84f7bc63185494a46962108)] ?_
  decide +kernel

theorem step13133 : Forces 20 259 17 [1,3,6,16,0,0,15,11,0,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine collision 1 4 12 14 25 ?_
  decide +kernel

theorem step13134 : Forces 20 259 17 [1,3,6,0,16,0,15,11,0,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine priced 10001 [(171,p 0x4f3a6f7137b509ec59d74d4a0624e5c931489041872083902),(85,p 0x4f3a6f7137b509ec59d6cc4a05a4e54931488e41872083902),(86,p 0x4f3a6f7117b4f9ec59d6cc4a05a4e54931478e41862083102),(171,p 0x4f3a6f7117b4f9ec59d6cc4a05a4e4c931478c41862083102),(256,p 0x4f1a0f70f7b4e9cc5995ca4a04a4e44731458a41852082902),(257,p 0x1084063185494a4318c)] ?_
  decide +kernel

theorem step16058 : Forces 20 259 18 [1,3,6,0,0,16,15,11,0,0,8,0,12,13,0,0,14,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3a6f7137b509ec59d6cc4a05a4e29262688e41872083902),(1,p 0x4f3a6f7117b4f9ec59d6cc4a05a4e29262678e41862083102),(1,p 0x4f3a0f70f7b4f9cc59b64b4a0524e25262268a41852082902),(1,p 0x13c27bdc74d62ccaa525025271a58841842082102),(1,p 0x213def18c6152529162108)] ?_
  decide +kernel

theorem step16059 : Forces 20 259 18 [1,3,6,17,0,16,15,11,0,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine collision 1 4 6 8 26 ?_
  decide +kernel

theorem step16060 : Forces 20 259 18 [1,3,6,0,17,16,15,11,0,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine priced 9996 [(57,p 0x279d37b89bda85062cfba6a50312716930a49489041882084102),(288,p 0x279d37b89bda85062cfba6a50312716930949489041882084102),(57,p 0x279d37b89bda84f62ceba6a50312716930949489041882084102),(115,p 0x279d37b89bda84f62ceb662502d2714930949488e41872083902),(230,p 0x8420318c2a4a52),(115,p 0x21080c6304a52),(230,p 0x108404a52)] ?_
  decide +kernel

theorem step16061 : Forces 20 259 18 [1,3,6,0,0,16,15,11,17,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine priced 10002 [(513,p 0x279d37b89bda84f62ce9ca48d5205a8e2d462688e41872083902),(256,p 0x2784f7b8e9ac59729491a58841842082102)] ?_
  decide +kernel

theorem step16062 : Forces 20 259 18 [1,3,6,0,0,16,15,11,0,17,8,0,12,13,0,0,14,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step16063 : Forces 20 259 18 [1,3,6,0,0,16,15,11,0,0,8,17,12,13,0,0,14,5,2] [] Required := by
  refine collision 10 12 12 14 25 ?_
  decide +kernel

theorem step16064 : Forces 20 259 18 [1,3,6,0,0,16,15,11,0,0,8,0,12,13,17,0,14,5,2] [] Required := by
  refine collision 5 8 12 15 42 ?_
  decide +kernel

theorem step16065 : Forces 20 259 18 [1,3,6,0,0,16,15,11,0,0,8,0,12,13,0,17,14,5,2] [] Required := by
  refine collision 5 7 15 17 31 ?_
  decide +kernel

theorem step13135 : Forces 20 259 17 [1,3,6,0,0,16,15,11,0,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step16058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16059⟩, step16060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16061⟩, step16062⟩, True.intro⟩, step16063⟩, True.intro⟩, True.intro⟩, step16064⟩, step16065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16066 : Forces 20 259 18 [1,3,6,0,0,0,15,11,16,0,8,0,12,13,0,0,14,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3a6f7137b509ec59d354918a40b51caa688e41872083902),(1,p 0x4f3a6f7117b4f9ec59d354918a40b51caa678e41862083102),(1,p 0x4f3a0f70f7b4f9cc59b314916a40a51c9a268a41852082902),(1,p 0x13c27bdc74d62cc94a48a52089a58841842082102),(1,p 0x213def18c60a5286962108)] ?_
  decide +kernel

theorem step16067 : Forces 20 259 18 [1,3,6,17,0,0,15,11,16,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine collision 0 4 7 9 27 ?_
  decide +kernel

theorem step16068 : Forces 20 259 18 [1,3,6,0,17,0,15,11,16,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine priced 73 [(1,p 0x279d37b89bda84f62ce9ca48d520628e5c931489041872083902),(1,p 0x279d37b89bda84f62ce9aa48d5205a8e5c931488e41872083902),(1,p 0x279d37b88bda7cf62ce9aa48c5205a8e54931478e41862083102),(3,p 0x13c683dc3ded3a731664b524529044731458a41852082902),(4,p 0x213def18c60a528318c)] ?_
  decide +kernel

theorem step17460 : Forces 20 259 19 [1,3,6,0,0,17,15,11,16,0,8,0,12,13,0,0,14,5,2] [18] Required := by
  refine priced 46 [(1,p 0x279d37b89bda84f62ce9aa48c5205a8e29462688e41872083902),(1,p 0x279d37b88bda7cf62ce9aa48c5205a8e29462678e41862083102),(1,p 0x13ce83dc3ded3e73166cc5245a9029472268a41852082902),(1,p 0x4f09ef71d358b32529229481a58841842082102),(1,p 0x84f7bc6318294a162108)] ?_
  decide +kernel

theorem step17461 : Forces 20 259 19 [1,3,6,18,0,17,15,11,16,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine collision 1 4 7 9 27 ?_
  decide +kernel

theorem step17462 : Forces 20 259 19 [1,3,6,0,18,17,15,11,16,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine priced 10008 [(139,p 0x9e74dee26f6a13d8b3a7292354818a38b51889041882084102),(139,p 0x9e74dee26f6a13d8b3a7292354818a38b51889041872083902),(278,p 0x9e74dee26f6a13d8b3a6a92354816a38b51888e41872083902),(555,p 0x108406318)] ?_
  decide +kernel

theorem step17463 : Forces 20 259 19 [1,3,6,0,0,17,15,11,16,18,8,0,12,13,0,0,14,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step17464 : Forces 20 259 19 [1,3,6,0,0,17,15,11,16,0,8,18,12,13,0,0,14,5,2] [] Required := by
  refine collision 5 8 11 14 43 ?_
  decide +kernel

theorem step17465 : Forces 20 259 19 [1,3,6,0,0,17,15,11,16,0,8,0,12,13,18,0,14,5,2] [] Required := by
  refine collision 5 8 12 15 43 ?_
  decide +kernel

theorem step17466 : Forces 20 259 19 [1,3,6,0,0,17,15,11,16,0,8,0,12,13,0,18,14,5,2] [] Required := by
  refine collision 5 7 15 17 32 ?_
  decide +kernel

theorem step16069 : Forces 20 259 18 [1,3,6,0,0,17,15,11,16,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step17460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17461⟩, step17462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17463⟩, True.intro⟩, step17464⟩, True.intro⟩, True.intro⟩, step17465⟩, step17466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16070 : Forces 20 259 18 [1,3,6,0,0,0,15,11,16,17,8,0,12,13,0,0,14,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step16071 : Forces 20 259 18 [1,3,6,0,0,0,15,11,16,0,8,17,12,13,0,0,14,5,2] [] Required := by
  refine collision 10 12 12 14 25 ?_
  decide +kernel

theorem step16072 : Forces 20 259 18 [1,3,6,0,0,0,15,11,16,0,8,0,12,13,17,0,14,5,2] [] Required := by
  refine collision 6 9 12 15 42 ?_
  decide +kernel

theorem step16073 : Forces 20 259 18 [1,3,6,0,0,0,15,11,16,0,8,0,12,13,0,17,14,5,2] [] Required := by
  refine priced 10000 [(833,p 0x13a0f70f7b4e9cc5992d4916a40a51c9a258a41852082902),(834,p 0x213dee366b165ca52489a48841842082102),(833,p 0xf7bc6318294a1a294a)] ?_
  decide +kernel

theorem step13136 : Forces 20 259 17 [1,3,6,0,0,0,15,11,16,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step16066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16067⟩, step16068⟩, step16069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16070⟩, True.intro⟩, step16071⟩, True.intro⟩, True.intro⟩, step16072⟩, step16073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13137 : Forces 20 259 17 [1,3,6,0,0,0,15,11,0,16,8,0,12,13,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x213def18c6094a46962108)] ?_
  decide +kernel

theorem step13138 : Forces 20 259 17 [1,3,6,0,0,0,15,11,0,0,8,16,12,13,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x427bde5494a46962108)] ?_
  decide +kernel

theorem step13139 : Forces 20 259 17 [1,3,6,0,0,0,15,11,0,0,8,0,12,13,16,0,14,5,2] [] Required := by
  refine priced 10006 [(55,p 0x4e9c1e4e0e2706a13d8b3ee9a940c49cba688e41872083902),(139,p 0x4e9c1e4e0e2706a13d8b3ad98940b49caa678e41872083902),(194,p 0x4e9c1e4e0e27069f3d8b3ad98940b49caa678e41872083902),(305,p 0x4e9c1e460e21069f398b36c96940a49c9a268a41852082902),(249,p 0x10840d98c5974c94a079648841842082102),(360,p 0x18c61525291a294a)] ?_
  decide +kernel

theorem step13140 : Forces 20 259 17 [1,3,6,0,0,0,15,11,0,0,8,0,12,13,0,16,14,5,2] [] Required := by
  refine priced 10005 [(119,p 0x274dee26f6a13d8b3ad98940b49caa688e41872083902),(60,p 0x274dee26f6a13d8b3ad98940b49caa678e41862083102),(714,p 0x2741ee1ef69d398b36b96940949c9a258a41852082902),(357,p 0x84f7b8d9ac5975494a089a48841842082102),(179,p 0x18c61525291a294a),(357,p 0x1525291a294a)] ?_
  decide +kernel

theorem step9604 : Forces 20 259 16 [1,3,6,0,0,0,15,11,0,0,8,0,12,13,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step13132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13133⟩, step13134⟩, step13135⟩, True.intro⟩, True.intro⟩, step13136⟩, step13137⟩, True.intro⟩, step13138⟩, True.intro⟩, True.intro⟩, step13139⟩, step13140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure20L259
