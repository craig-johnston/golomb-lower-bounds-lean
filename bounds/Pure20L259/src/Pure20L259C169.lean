import Pure20L259C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13501 : Forces 20 259 17 [1,3,6,0,0,15,0,12,0,0,8,0,11,14,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee26f6a13d8b3ad98941728e62688e41872083902),(1,p 0x9e74dee22f69f3d8b3ad98941728e62678e41862083102),(1,p 0x9e741ee1ef69f398b36c96941524e62268a41852082902),(1,p 0x4f09ef71d358b32a94941320e61a58841842082102),(1,p 0x427bde318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step13502 : Forces 20 259 17 [1,3,6,16,0,15,0,12,0,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine collision 1 4 12 14 25 ?_
  decide +kernel

theorem step13503 : Forces 20 259 17 [1,3,6,0,16,15,0,12,0,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine priced 9995 [(126,p 0x4f3a6f7137b50a0c59f74d4a0c96730a39489041882084102),(23,p 0x4f3a6f7137b509ec59d6cd4a0b94730939488e41872083902),(207,p 0x4f3a6f7117b4f9ec59d6cc4a0b94730939478e41862083102),(57,p 0x4f3a6f7107b4f9ec59d6cc4a0b92730939478c41862083102),(287,p 0x4f3a2f7107b4f9cc59b64b4a0a92730839468c41862083102),(207,p 0x1084063185494a439ce),(126,p 0x421018c6094a439ce),(207,p 0x21080c63039ce)] ?_
  decide +kernel

theorem step16434 : Forces 20 259 18 [1,3,6,0,0,15,16,12,0,0,8,0,11,14,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3a6f7137b509ec59d6cc4a05a4e29262688e41872083902),(1,p 0x4f3a6f7117b4f9ec59d6cc4a05a4e29262678e41862083102),(1,p 0x4f3a0f70f7b4f9cc59b64b4a0524e25262268a41852082902),(1,p 0x13c27bdc74d62ccaa525025271a58841842082102),(1,p 0x213def18c6152529162108)] ?_
  decide +kernel

theorem step16435 : Forces 20 259 18 [1,3,6,17,0,15,16,12,0,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bc63185494a4294a)] ?_
  decide +kernel

theorem step16436 : Forces 20 259 18 [1,3,6,0,17,15,16,12,0,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine priced 10007 [(185,p 0x279d37b89bda8d062cfba6a50312716930a49489041882084102),(185,p 0x279d37b89bda84f62ceb662502d2714930949488e41872083902),(186,p 0x279d37b88bda7cf62ceb662502d2714930949488e41872083902),(555,p 0x8420318c2a4a52),(185,p 0x21080c6304a52)] ?_
  decide +kernel

theorem step16437 : Forces 20 259 18 [1,3,6,0,0,15,16,12,17,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine priced 10005 [(435,p 0x279d37b89bda84f62ce9ca48d5205a8e2d462689041872083902),(435,p 0x4f09ef70f7b4e9ac5972d491a58841842082102),(434,p 0x213def18c60a528294a)] ?_
  decide +kernel

theorem step16438 : Forces 20 259 18 [1,3,6,0,0,15,16,12,0,17,8,0,11,14,0,0,13,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step16439 : Forces 20 259 18 [1,3,6,0,0,15,16,12,0,0,8,17,11,14,0,0,13,5,2] [] Required := by
  refine collision 10 12 12 14 25 ?_
  decide +kernel

theorem step16440 : Forces 20 259 18 [1,3,6,0,0,15,16,12,0,0,8,0,11,14,17,0,13,5,2] [] Required := by
  refine collision 5 7 13 15 31 ?_
  decide +kernel

theorem step16441 : Forces 20 259 18 [1,3,6,0,0,15,16,12,0,0,8,0,11,14,0,17,13,5,2] [] Required := by
  refine priced 9997 [(476,p 0x13a6f7137b509ec59d6cd4a05a4e2d262688e41872083902),(476,p 0x213dee366b165d525281a48841842082102),(477,p 0x63185494a4294a)] ?_
  decide +kernel

theorem step13504 : Forces 20 259 17 [1,3,6,0,0,15,16,12,0,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step16434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16435⟩, step16436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16437⟩, step16438⟩, True.intro⟩, step16439⟩, True.intro⟩, True.intro⟩, step16440⟩, step16441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16442 : Forces 20 259 18 [1,3,6,0,0,15,0,12,16,0,8,0,11,14,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3a6f7137b509ec59d354918a41728e62688e41872083902),(1,p 0x4f3a6f7117b4f9ec59d354918a41728e62678e41862083102),(1,p 0x4f3a0f70f7b4f9cc59b314916a41524e62268a41852082902),(1,p 0x2784f7b8e9ac599294914a41320e61a58841842082102),(1,p 0x109ef78c63052941ce7162108)] ?_
  decide +kernel

theorem step16443 : Forces 20 259 18 [1,3,6,17,0,15,0,12,16,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x427bde318c14a50739c294a)] ?_
  decide +kernel

theorem step16444 : Forces 20 259 18 [1,3,6,0,17,15,0,12,16,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine priced 10001 [(31,p 0x279d37b88bda7cf62ce9aa48c520b94730939488e41872083902),(441,p 0x279d37b88bda7cf62ce9aa48c520b94730939478e41862083102),(94,p 0x279d37b883da7cf62ce9aa48c520b92730939478e41862083102),(94,p 0x279d17b883da7ce62cd98a48b520a92730839468c41862083102),(95,p 0x278d07b87bda74e62cc96a48b520992730839468a41852082902),(471,p 0x21080c63039ce)] ?_
  decide +kernel

theorem step16445 : Forces 20 259 18 [1,3,6,0,0,15,17,12,16,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine priced 10006 [(220,p 0x279d37b89bda84f62ce9ca48d5205a8e2d462688e41872083902),(220,p 0x279d37b89bda84f62ce9aa48d5205a8e2d462688e41872083902),(109,p 0x9e13dee1ef69d398b325a9229481e58a41852082902),(330,p 0x4f09ef70f7b4e9ac5972d491a58841842082102),(330,p 0x213def18c60a528294a)] ?_
  decide +kernel

theorem step16446 : Forces 20 259 18 [1,3,6,0,0,15,0,12,16,17,8,0,11,14,0,0,13,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step16447 : Forces 20 259 18 [1,3,6,0,0,15,0,12,16,0,8,17,11,14,0,0,13,5,2] [] Required := by
  refine collision 10 12 12 14 25 ?_
  decide +kernel

theorem step16448 : Forces 20 259 18 [1,3,6,0,0,15,0,12,16,0,8,0,11,14,17,0,13,5,2] [] Required := by
  refine priced 10001 [(429,p 0x274e0f270711834f9ec59d354918a41728e62678c41862083102),(285,p 0x274e0f230710834f9ec59b314916a41524e62268c41862083102),(143,p 0x4e841e6cd62cb96a49320e61a58841842082102),(72,p 0x23081b318b16a5111ce61a48841842082102),(71,p 0xc63039ce),(857,p 0x39ce)] ?_
  decide +kernel

theorem step16449 : Forces 20 259 18 [1,3,6,0,0,15,0,12,16,0,8,0,11,14,0,17,13,5,2] [] Required := by
  refine priced 10001 [(455,p 0x13a6f7117b4f9ec59d354918a41728e62678c41862083102),(113,p 0x13a4f7107b4f9cc59b314916a41524e62268c41862083102),(455,p 0x427bdc6cd62cb94a4911ce61a48841842082102),(227,p 0x3e7bdc6cc62cb94a4911ce61a48841842082102),(909,p 0x739c294a)] ?_
  decide +kernel

theorem step13505 : Forces 20 259 17 [1,3,6,0,0,15,0,12,16,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step16442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16443⟩, step16444⟩, True.intro⟩, step16445⟩, True.intro⟩, True.intro⟩, step16446⟩, True.intro⟩, step16447⟩, True.intro⟩, True.intro⟩, step16448⟩, step16449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13506 : Forces 20 259 17 [1,3,6,0,0,15,0,12,0,16,8,0,11,14,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x109ef78c6304a521ce7162108)] ?_
  decide +kernel

theorem step13507 : Forces 20 259 17 [1,3,6,0,0,15,0,12,0,0,8,16,11,14,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x213def2a4a521ce7162108)] ?_
  decide +kernel

theorem step13508 : Forces 20 259 17 [1,3,6,0,0,15,0,12,0,0,8,0,11,14,16,0,13,5,2] [] Required := by
  refine priced 9997 [(247,p 0x4e9c1e4e0e2706a1418b3ee9a94192ce62689041872083902),(123,p 0x4e9c1e4e0e2706a13d8b3ad9a94172ce62688e41872083902),(247,p 0x4e9c1e4e0e21069f3d8b36c96941724e62268c41862083102),(124,p 0x23081b318b2e99294111ce61648841842082102)] ?_
  decide +kernel

theorem step13509 : Forces 20 259 17 [1,3,6,0,0,15,0,12,0,0,8,0,11,14,0,16,13,5,2] [] Required := by
  refine priced 10002 [(149,p 0x274dee26f6a13d8b3ad98941728e62688e41872083902),(299,p 0x274dee22f69f3d8b3ad98941728e62678c41862083102),(149,p 0x2745ee20f69d398b36c96941524e62268c41862083102),(448,p 0x109ef71b358b2ea92941120e61a48841842082102),(448,p 0xc630a92948739c294a)] ?_
  decide +kernel

theorem step9853 : Forces 20 259 16 [1,3,6,0,0,15,0,12,0,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step13501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13502⟩, step13503⟩, True.intro⟩, step13504⟩, True.intro⟩, step13505⟩, step13506⟩, True.intro⟩, step13507⟩, True.intro⟩, True.intro⟩, step13508⟩, step13509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13510 : Forces 20 259 17 [1,3,6,0,0,0,15,12,0,0,8,0,11,14,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee26f6a13d8b3ad98940b49caa688e41872083902),(1,p 0x9e74dee22f69f3d8b3ad98940b49caa678e41862083102),(1,p 0x9e741ee1ef69f398b36c96940a49c9a268a41852082902),(1,p 0x4f09ef71d358b32a94940949c89a58841842082102),(1,p 0x84f7bc63185494a46962108)] ?_
  decide +kernel

theorem step13511 : Forces 20 259 17 [1,3,6,16,0,0,15,12,0,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine collision 1 4 12 14 25 ?_
  decide +kernel

theorem step13512 : Forces 20 259 17 [1,3,6,0,16,0,15,12,0,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine priced 200 [(5,p 0x4f3a6f7137b509ec59d74d4a0624e5c931488e41872083902),(2,p 0x4f3a6f7137b509ec59d6cc4a05a4e54931488e41872083902),(1,p 0x4f3a6f7117b4f9ec59d6cc4a05a4e54931478e41872083902),(1,p 0x4f3a0f70f7b4e9cc59b5cb4a0524e4c831468a41852082902),(7,p 0x4f1a0f70f7b4e9cc5995ca4a04a4e44731458a41852082902),(9,p 0x84f7bc63185494a4318c)] ?_
  decide +kernel

theorem step16450 : Forces 20 259 18 [1,3,6,0,0,16,15,12,0,0,8,0,11,14,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3a6f7137b509ec59d6cc4a05a4e29262688e41872083902),(1,p 0x4f3a6f7117b4f9ec59d6cc4a05a4e29262678e41862083102),(1,p 0x4f3a0f70f7b4f9cc59b64b4a0524e25262268a41852082902),(1,p 0x13c27bdc74d62ccaa525025271a58841842082102),(1,p 0x213def18c6152529162108)] ?_
  decide +kernel

theorem step16451 : Forces 20 259 18 [1,3,6,17,0,16,15,12,0,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 27 ?_
  decide +kernel

theorem step16452 : Forces 20 259 18 [1,3,6,0,17,16,15,12,0,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine priced 10007 [(185,p 0x279d37b89bda8d062cfba6a50312716930a49489041882084102),(185,p 0x279d37b89bda84f62ceb662502d2714930949488e41872083902),(186,p 0x279d37b88bda7cf62ceb662502d2714930949488e41872083902),(555,p 0x8420318c2a4a52),(185,p 0x21080c6304a52)] ?_
  decide +kernel

theorem step16453 : Forces 20 259 18 [1,3,6,0,0,16,15,12,17,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine priced 10006 [(220,p 0x279d37b89bda84f62ce9ca48d5205a8e2d462688e41872083902),(220,p 0x279d37b89bda84f62ce9aa48d5205a8e2d462688e41872083902),(109,p 0x9e13dee1ef69d398b325a9229481e58a41852082902),(330,p 0x4f09ef70f7b4e9ac5972d491a58841842082102),(330,p 0x213def18c60a528294a)] ?_
  decide +kernel

theorem step16454 : Forces 20 259 18 [1,3,6,0,0,16,15,12,0,17,8,0,11,14,0,0,13,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step16455 : Forces 20 259 18 [1,3,6,0,0,16,15,12,0,0,8,17,11,14,0,0,13,5,2] [] Required := by
  refine collision 10 12 12 14 25 ?_
  decide +kernel

theorem step16456 : Forces 20 259 18 [1,3,6,0,0,16,15,12,0,0,8,0,11,14,17,0,13,5,2] [] Required := by
  refine collision 5 7 13 15 31 ?_
  decide +kernel

theorem step16457 : Forces 20 259 18 [1,3,6,0,0,16,15,12,0,0,8,0,11,14,0,17,13,5,2] [] Required := by
  refine priced 9997 [(476,p 0x13a6f7137b509ec59d6cd4a05a4e2d262688e41872083902),(476,p 0x213dee366b165d525281a48841842082102),(477,p 0x63185494a4294a)] ?_
  decide +kernel

theorem step13513 : Forces 20 259 17 [1,3,6,0,0,16,15,12,0,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step16450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16451⟩, step16452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16453⟩, step16454⟩, True.intro⟩, step16455⟩, True.intro⟩, True.intro⟩, step16456⟩, step16457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16458 : Forces 20 259 18 [1,3,6,0,0,0,15,12,16,0,8,0,11,14,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3a6f7137b509ec59d354918a40b51caa688e41872083902),(1,p 0x4f3a6f7117b4f9ec59d354918a40b51caa678e41862083102),(1,p 0x4f3a0f70f7b4f9cc59b314916a40a51c9a268a41852082902),(1,p 0x13c27bdc74d62cc94a48a52089a58841842082102),(1,p 0x213def18c60a5286962108)] ?_
  decide +kernel

theorem step16459 : Forces 20 259 18 [1,3,6,17,0,0,15,12,16,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 27 ?_
  decide +kernel

theorem step16460 : Forces 20 259 18 [1,3,6,0,17,0,15,12,16,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine priced 73 [(1,p 0x279d37b89bda84f62ce9ca48d520628e5c931489041872083902),(1,p 0x279d37b89bda84f62ce9aa48d5205a8e5c931488e41872083902),(1,p 0x279d37b88bda7cf62ce9aa48c5205a8e54931478e41862083102),(3,p 0x13c683dc3ded3a731664b524529044731458a41852082902),(4,p 0x213def18c60a528318c)] ?_
  decide +kernel

theorem step16461 : Forces 20 259 18 [1,3,6,0,0,17,15,12,16,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine priced 10006 [(220,p 0x279d37b89bda84f62ce9ca48d5205a8e2d462688e41872083902),(220,p 0x279d37b89bda84f62ce9aa48d5205a8e2d462688e41872083902),(109,p 0x9e13dee1ef69d398b325a9229481e58a41852082902),(330,p 0x4f09ef70f7b4e9ac5972d491a58841842082102),(330,p 0x213def18c60a528294a)] ?_
  decide +kernel

theorem step16462 : Forces 20 259 18 [1,3,6,0,0,0,15,12,16,17,8,0,11,14,0,0,13,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step16463 : Forces 20 259 18 [1,3,6,0,0,0,15,12,16,0,8,17,11,14,0,0,13,5,2] [] Required := by
  refine collision 10 12 12 14 25 ?_
  decide +kernel

theorem step16464 : Forces 20 259 18 [1,3,6,0,0,0,15,12,16,0,8,0,11,14,17,0,13,5,2] [] Required := by
  refine priced 10003 [(53,p 0x274e0f27071383509ec59f39491aa40c51cba688e41872083902),(107,p 0x274e0f27071383509ec59d354918a40b51caa688e41872083902),(161,p 0x274e0f270712834f9ec59d354918a40b51caa678e41862083102),(160,p 0x274e0f270712834f9ec59d354918a40b51c9a678c41862083102),(161,p 0x274e0f270711834f9ec59d354918a40b51c9a678c41862083102),(214,p 0x10840d98c58b52879648841842082102)] ?_
  decide +kernel

theorem step16465 : Forces 20 259 18 [1,3,6,0,0,0,15,12,16,0,8,0,11,14,0,17,13,5,2] [] Required := by
  refine priced 10000 [(833,p 0x13a0f70f7b4e9cc5992d4916a40a51c9a258a41852082902),(834,p 0x213dee366b165ca52489a48841842082102),(833,p 0xf7bc6318294a1a294a)] ?_
  decide +kernel

theorem step13514 : Forces 20 259 17 [1,3,6,0,0,0,15,12,16,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step16458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16459⟩, step16460⟩, step16461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16462⟩, True.intro⟩, step16463⟩, True.intro⟩, True.intro⟩, step16464⟩, step16465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13515 : Forces 20 259 17 [1,3,6,0,0,0,15,12,0,16,8,0,11,14,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x213def18c6094a46962108)] ?_
  decide +kernel

theorem step13516 : Forces 20 259 17 [1,3,6,0,0,0,15,12,0,0,8,16,11,14,0,0,13,5,2] [] Required := by
  refine collision 6 8 11 13 27 ?_
  decide +kernel

theorem step13517 : Forces 20 259 17 [1,3,6,0,0,0,15,12,0,0,8,0,11,14,16,0,13,5,2] [] Required := by
  refine priced 10004 [(53,p 0x4e9c1e4e0e2706a13d8b3ed9a940c49cba688e41872083902),(53,p 0x4e9c1e4e0e2706a13d8b3ad9a940b49cba688e41872083902),(159,p 0x4e9c1e4e0e23069f3d8b3ad98940b49caa678c41862083102),(423,p 0x4e9c1e4e0e21069f3d8b36c96940b49c9a268c41862083102),(53,p 0x13a1079b358b2ea92940949c89a48841842082102),(211,p 0x10840d98c5974c94a079648841842082102),(477,p 0x18c61525291a294a)] ?_
  decide +kernel

theorem step13518 : Forces 20 259 17 [1,3,6,0,0,0,15,12,0,0,8,0,11,14,0,16,13,5,2] [] Required := by
  refine priced 10005 [(119,p 0x274dee26f6a13d8b3ad98940b49caa688e41872083902),(60,p 0x274dee26f6a13d8b3ad98940b49caa678e41862083102),(714,p 0x2741ee1ef69d398b36b96940949c9a258a41852082902),(357,p 0x84f7b8d9ac5975494a089a48841842082102),(179,p 0x18c61525291a294a),(357,p 0x1525291a294a)] ?_
  decide +kernel

theorem step9854 : Forces 20 259 16 [1,3,6,0,0,0,15,12,0,0,8,0,11,14,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step13510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13511⟩, step13512⟩, step13513⟩, True.intro⟩, True.intro⟩, step13514⟩, step13515⟩, True.intro⟩, step13516⟩, True.intro⟩, True.intro⟩, step13517⟩, step13518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure20L259
