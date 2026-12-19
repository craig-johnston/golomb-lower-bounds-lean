import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step84442 : Forces 17 181 15 [1,3,8,0,0,0,9,0,10,0,6,13,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835841ab36629264b41caa678c41862083102),(4,p 0x10c2835841ab3662925cb41caa278c41862083102),(12,p 0x10c2835839ab3662925ca41c9a278c41852082902),(8,p 0x86135ac325a9254941c89e58841842082102),(4,p 0x2135ad2e529244841c79a2108),(2,p 0x2135ad14a5084206962108)] ?_
  decide +kernel

theorem step84443 : Forces 17 181 15 [1,3,8,14,0,0,9,0,10,0,6,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac1cd59b31492e520e4d11ca40c51852882942),(769,p 0x216cd6b0b94a49321071e314a)] ?_
  decide +kernel

theorem step84444 : Forces 17 181 15 [1,3,8,0,14,0,9,0,10,0,6,13,0,0,5,2] [] Required := by
  refine priced 10003 [(57,p 0x86141ac20d59d354932620e54931478e41872083902),(189,p 0x86141ac20d59b3549325a0e4c931478c41862083102),(455,p 0x86141ac20d59b3149325a0e4c931478c41862083102),(19,p 0x86135ac1ad59931492a4a0e44731458a41852082902),(94,p 0x109ad697294926420e1cc6122106),(379,p 0x426b5a2d4a1084063182108)] ?_
  decide +kernel

theorem step84445 : Forces 17 181 15 [1,3,8,0,0,14,9,0,10,0,6,13,0,0,5,2] [] Required := by
  refine priced 9999 [(562,p 0x86141ac20d59b3549325a0e29062678e41862083102),(241,p 0x86135ac1ad5992d49264a0e21061e58841842082102),(81,p 0x216cd6b0b94a49321071648841842082102),(80,p 0x2135ad2e52924c841c5922106),(442,p 0x84d6b452942108162108)] ?_
  decide +kernel

theorem step84446 : Forces 17 181 15 [1,3,8,0,0,0,9,14,10,0,6,13,0,0,5,2] [] Required := by
  refine priced 10002 [(129,p 0x86141ac20d59b354918a40b51caa678c41862083102),(454,p 0x86141ac20d59b314918a40b51c9a678c41862083102),(64,p 0x86141ac1cd59b314916a40b51c9a268a41852082902),(33,p 0x86139ac1ad599314916a40a51c99e58a41852082902),(161,p 0x4309ad60d6acc96a48a52089e58841842082102),(389,p 0x426b5a2d4a1e5922106)] ?_
  decide +kernel

theorem step84447 : Forces 17 181 15 [1,3,8,0,0,0,9,0,10,14,6,13,0,0,5,2] [] Required := by
  refine priced 10003 [(419,p 0x86141ac20d58f6a86b5264c41cba678e41872083902),(21,p 0x86141ac20d58d6a86b5264b41c9a278c41862083102),(105,p 0x430a0d60e6ac6b545cb41c99e68a41852082902),(146,p 0x2184e6b06b565ca41c89e58a41852082902),(84,p 0x2174d6b06b564c941c79a58841842082102),(492,p 0x109ad6884206962108)] ?_
  decide +kernel

theorem step84448 : Forces 17 181 15 [1,3,8,0,0,0,9,0,10,0,6,13,14,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x850734839841cb366a9264b41c9a678c41862083102),(555,p 0x2141cd325a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step84449 : Forces 17 181 15 [1,3,8,0,0,0,9,0,10,0,6,13,0,14,5,2] [] Required := by
  refine collision 10 12 13 15 19 ?_
  decide +kernel

theorem step68000 : Forces 17 181 14 [1,3,8,0,0,0,9,0,10,0,6,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step84442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84443⟩, step84444⟩, step84445⟩, True.intro⟩, step84446⟩, True.intro⟩, step84447⟩, True.intro⟩, True.intro⟩, step84448⟩, step84449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68001 : Forces 17 181 14 [1,3,8,0,0,0,9,0,10,0,6,0,13,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x10a0e6a1418b366a9264b41caa678e41862083102),(334,p 0x10a0e69b358b325a9254941c89e58a41842082102),(666,p 0x10a0e69b358b325a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step68002 : Forces 17 181 14 [1,3,8,0,0,0,9,0,10,0,6,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084206962108)] ?_
  decide +kernel

theorem step10459 : Forces 17 181 11 [1,3,8,0,0,0,9,0,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xeb663184c84206962108)] ?_
  decide +kernel

theorem step10460 : Forces 17 181 11 [1,3,8,0,0,0,9,0,0,0,6,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xe9ad6954c84206962108)] ?_
  decide +kernel

theorem step10461 : Forces 17 181 11 [1,3,8,0,0,0,9,0,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2141cd4283166db5cb41c9a678c41862083102),(416,p 0x2141cd366b1665754941c89e58a41842082102),(417,p 0x2141cd366b166574c941c89e58841842082102),(417,p 0x529421081a294a)] ?_
  decide +kernel

theorem step10462 : Forces 17 181 11 [1,3,8,0,0,0,9,0,0,0,6,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6154c84206962108)] ?_
  decide +kernel

theorem step10463 : Forces 17 181 11 [1,3,8,0,0,0,0,9,0,0,6,0,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430c283166d931282eaa678c41862083102),(4,p 0x430c283166d92d282eaa278c41862083102),(12,p 0x430c273166d92d282a9a278c41852082902),(8,p 0x430b6631665729282689e58841842082102),(4,p 0x10b6c98c59729292279a2108),(2,p 0x42d98c61525291e6962108)] ?_
  decide +kernel

theorem step10464 : Forces 17 181 11 [1,3,8,10,0,0,0,9,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(18,p 0x21861418b3ad98941755320a41051872883942),(114,p 0x21861418b36d9894175531ca40e51872883942),(18,p 0x21861418b36c9894175531ca40e51872883942),(246,p 0x21861398b36c96941555118a40c51862883142),(13,p 0x21861398b36c9694154d118a40c51852882942),(42,p 0x2185d358b32b96941344f18a40a51852882942),(464,p 0x86174d62ccae52504d13c52902946),(41,p 0x8616cd62ccae52504d13c52902946),(5,p 0x85d6cc62ccaa4a5044f3452902946),(36,p 0x85b6cc62ccaa4a5044f3452902946),(5,p 0x85b6cc62cbaa4a5044f3452902946),(39,p 0x85b64c62cbaa4a5044f3452902946),(4,p 0x10b6c98c5975494a089e314a),(41,p 0x10b6c98c5975494a089e294a),(91,p 0x42db263165c94a489a294a),(5,p 0x42db263165494a489a294a),(986,p 0xeb663185494a479a294a),(135,p 0x39ce18c61525291e318c)] ?_
  decide +kernel

theorem step10465 : Forces 17 181 11 [1,3,8,0,10,0,0,9,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10004 [(201,p 0x21861418b36c9894174c931478c41862083102),(135,p 0x21861418b36c9894174c831478c41862083102),(67,p 0x21861418b36c9694174c831478c41862083102),(268,p 0x2185d358b32b96941344831468a41852082902),(269,p 0x2185b358b32b96941344831458a41852082902),(201,p 0x85b64c62cb9294913463142108),(1074,p 0x3ad98c61525291e318c),(134,p 0x39ce)] ?_
  decide +kernel

theorem step68003 : Forces 17 181 14 [1,3,8,0,0,10,0,9,0,0,6,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x21861418b36c98941728e62678c41862083102),(4,p 0x21861418b36c96941728e62278c41862083102),(12,p 0x21861398b36c96941524e62278c41852082902),(8,p 0x2185b318b32b94941320e61e58841842082102),(4,p 0x85b64c62cb9494911ce61a2108),(2,p 0x85b318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step68004 : Forces 17 181 14 [1,3,8,13,0,10,0,9,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(157,p 0x10c30a0c59b64c4a0b9473131ca40c51862883142),(471,p 0x10c30a0c59b64b4a0b9473111ca40c51862883142),(105,p 0x10c2d9ac5995cb4a0990730d18a40a51852882942),(105,p 0x2185b358b32b94941120e61a2948),(261,p 0x85d64c62cbaa4a50447398314a),(53,p 0x216d9318b2e5252447398314a)] ?_
  decide +kernel

theorem step84450 : Forces 17 181 15 [1,3,8,0,13,10,0,9,0,0,6,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b64c4a0b94730939478c41862083102),(4,p 0x10c30a0c59b64b4a0b94730839478c41862083102),(12,p 0x10c309cc59b64b4a0a92730839478c41852082902),(8,p 0x10c2d98c5995ca4a0990730739458841842082102),(4,p 0x216d9318b2e52524473982108),(2,p 0x216cc630a92948739c2108)] ?_
  decide +kernel

theorem step84451 : Forces 17 181 15 [1,3,8,14,13,10,0,9,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b64c4a0b94730939439c8),(4,p 0x10c30a0c59b64b4a0b94730839439c8),(12,p 0x10c309cc59b64b4a0a92730839439c8),(8,p 0x8616cc62ccae52504c839839ca),(4,p 0x10b6c98c59729292239cc),(2,p 0x10b663185494a439ce)] ?_
  decide +kernel

theorem step84452 : Forces 17 181 15 [1,3,8,0,13,10,14,9,0,0,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step84453 : Forces 17 181 15 [1,3,8,0,13,10,0,9,14,0,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step104664 : Forces 17 181 16 [1,3,8,0,13,10,0,9,0,14,6,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939478c41862083102),(4,p 0x86185062c6b1464b4a0b94730839478c41862083102),(12,p 0x86184e62c6b1464b4a0a92730839478c41852082902),(8,p 0x8616cc62c63145ca4a0990730739458841842082102),(4,p 0x85b64c62c52524473982108),(2,p 0x85b318c12948739c2108)] ?_
  decide +kernel

theorem step104665 : Forces 17 181 16 [1,3,8,15,13,10,0,9,0,14,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step104666 : Forces 17 181 16 [1,3,8,0,13,10,15,9,0,14,6,0,0,0,5,2] [] Required := by
  refine priced 10007 [(504,p 0x430c28316398a3662502d2716930949488e41872083902),(72,p 0x10c2d9ac58c628b96940949c68a41852082902),(791,p 0x10b6c98c5894a42108),(647,p 0x74d6b44a52)] ?_
  decide +kernel

theorem step104667 : Forces 17 181 16 [1,3,8,0,13,10,0,9,15,14,6,0,0,0,5,2] [] Required := by
  refine priced 10004 [(656,p 0x430c28316358a18c48c620b94730939478c41862083102),(164,p 0x10c2d9ac58c628990730739468a41852082902),(491,p 0x74d6b439ce)] ?_
  decide +kernel

theorem step104668 : Forces 17 181 16 [1,3,8,0,13,10,0,9,0,14,6,15,0,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0x430a0d6106ac6b5464c4a0b94730939478c41862083102),(371,p 0x430a0d6106ac6b5464b4a0b94730839478c41862083102),(370,p 0x2135ad12948739c2108)] ?_
  decide +kernel

theorem step132284 : Forces 17 181 17 [1,3,8,0,13,10,0,9,0,14,6,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step132285 : Forces 17 181 17 [1,3,8,16,13,10,0,9,0,14,6,0,15,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step157805 : Forces 17 181 18 [1,3,8,0,13,10,16,9,0,14,6,0,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step157806 : Forces 17 181 18 [1,3,8,17,13,10,16,9,0,14,6,0,15,0,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step157807 : Forces 17 181 18 [1,3,8,0,13,10,16,9,17,14,6,0,15,0,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step157808 : Forces 17 181 18 [1,3,8,0,13,10,16,9,0,14,6,17,15,0,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step157809 : Forces 17 181 18 [1,3,8,0,13,10,16,9,0,14,6,0,15,17,5,2] [] Required := by
  refine collision 4 7 12 16 39 ?_
  decide +kernel

theorem step132286 : Forces 17 181 17 [1,3,8,0,13,10,16,9,0,14,6,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step157805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157807⟩, True.intro⟩, True.intro⟩, step157808⟩, True.intro⟩, step157809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132287 : Forces 17 181 17 [1,3,8,0,13,10,0,9,16,14,6,0,15,0,5,2] [] Required := by
  refine priced 10004 [(656,p 0x2141cd428316358a18c48c620b94730939478c41862083102),(164,p 0x850734d9ac58c628990730739468a41852082902),(491,p 0xe73839ce)] ?_
  decide +kernel

theorem step132288 : Forces 17 181 17 [1,3,8,0,13,10,0,9,0,14,6,16,15,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0x10a0e690730839664c4a0b94730939478c41862083102),(371,p 0x10a0e690730839664b4a0b94730839478c41862083102),(370,p 0x41ce12948739c2108)] ?_
  decide +kernel

theorem step132289 : Forces 17 181 17 [1,3,8,0,13,10,0,9,0,14,6,0,15,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step104669 : Forces 17 181 16 [1,3,8,0,13,10,0,9,0,14,6,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step132284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132285⟩, True.intro⟩, True.intro⟩, step132286⟩, True.intro⟩, step132287⟩, True.intro⟩, True.intro⟩, step132288⟩, True.intro⟩, step132289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104670 : Forces 17 181 16 [1,3,8,0,13,10,0,9,0,14,6,0,0,15,5,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step84454 : Forces 17 181 15 [1,3,8,0,13,10,0,9,0,14,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step104664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104665⟩, True.intro⟩, True.intro⟩, step104666⟩, True.intro⟩, step104667⟩, True.intro⟩, True.intro⟩, step104668⟩, step104669⟩, step104670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84455 : Forces 17 181 15 [1,3,8,0,13,10,0,9,0,0,6,14,0,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0x86141ac20d59b64c4a0b94730939478c41862083102),(371,p 0x86141ac20d59b64b4a0b94730839478c41862083102),(370,p 0x84d6b4a92948739c2108)] ?_
  decide +kernel

theorem step84456 : Forces 17 181 15 [1,3,8,0,13,10,0,9,0,0,6,0,14,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x8507350a0c59b64b4a0b92730939478c41862083102),(1,p 0x739c5494a439ce)] ?_
  decide +kernel

theorem step84457 : Forces 17 181 15 [1,3,8,0,13,10,0,9,0,0,6,0,0,14,5,2] [] Required := by
  refine priced 10003 [(488,p 0x430a0c59b64b4a0a92730839478c41862083102),(244,p 0x42e9ac5995cb4a0990730839468a41852082902),(731,p 0x1b64c62cba64a504473982108),(732,p 0x6cc630b92948739c2108),(488,p 0x6b5a5494a439ce)] ?_
  decide +kernel

theorem step68005 : Forces 17 181 14 [1,3,8,0,13,10,0,9,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step84450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84451⟩, True.intro⟩, True.intro⟩, step84452⟩, True.intro⟩, step84453⟩, step84454⟩, True.intro⟩, step84455⟩, step84456⟩, step84457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84458 : Forces 17 181 15 [1,3,8,0,0,10,13,9,0,0,6,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b64c4a05a4e29262678c41862083102),(4,p 0x10c30a0c59b64b4a05a4e29262278c41862083102),(12,p 0x10c309cc59b64b4a0524e25262278c41852082902),(8,p 0x8616cc62ccae525025271e58841842082102),(4,p 0x10b6c98c59729291a2108),(2,p 0x42d98c6152529162108)] ?_
  decide +kernel

theorem step84459 : Forces 17 181 15 [1,3,8,14,0,10,13,9,0,0,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step84460 : Forces 17 181 15 [1,3,8,0,14,10,13,9,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 9997 [(526,p 0x86185062ceb262502d2716930949488e41872083902),(1053,p 0x10b6c98c5974c94a02108)] ?_
  decide +kernel

theorem step84461 : Forces 17 181 15 [1,3,8,0,0,10,13,9,14,0,6,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step104671 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,14,6,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a05a4e29262678c41862083102),(4,p 0x86185062c6b1464b4a05a4e29262278c41862083102),(12,p 0x86184e62c6b1464b4a0524e25262278c41852082902),(8,p 0x430b66316318a2e525025271e58841842082102),(4,p 0x42db2631629291a2108),(2,p 0x10b663182529162108)] ?_
  decide +kernel

theorem step104672 : Forces 17 181 16 [1,3,8,15,0,10,13,9,0,14,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step104673 : Forces 17 181 16 [1,3,8,0,15,10,13,9,0,14,6,0,0,0,5,2] [] Required := by
  refine priced 10007 [(504,p 0x430c28316398a3662502d2716930949488e41872083902),(72,p 0x10c2d9ac58c628b96940949c68a41852082902),(791,p 0x10b6c98c5894a42108),(647,p 0x74d6b44a52)] ?_
  decide +kernel

theorem step104674 : Forces 17 181 16 [1,3,8,0,0,10,13,9,15,14,6,0,0,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x10c30a0c58d628631231882678c41862083102),(555,p 0x430b66316318a1e58841842082102)] ?_
  decide +kernel

theorem step104675 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,14,6,15,0,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x430a0d6106ac83546cd4a0624e2d262688e41872083902),(1,p 0x430a0d6106ac83546cc4a0624e2d262688e41872083902),(1,p 0x42e9ad61525281a48841842082102),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step132290 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,14,6,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step132291 : Forces 17 181 17 [1,3,8,16,0,10,13,9,0,14,6,0,15,0,5,2] [] Required := by
  refine priced 10001 [(234,p 0x2141cd428316358a3262502d2714931320a40e51872883942),(79,p 0x2141cd428316358a3262502d271493111ca40c51862883142),(234,p 0x2141cd428316358a325a502d271493111ca40c51862883142),(859,p 0x2139cd3663165494a0314a)] ?_
  decide +kernel

theorem step157810 : Forces 17 181 18 [1,3,8,0,16,10,13,9,0,14,6,0,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step157811 : Forces 17 181 18 [1,3,8,17,16,10,13,9,0,14,6,0,15,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac519312816938a4984a4a),(4,p 0x8507350a0c58d628c96940b49c524c),(12,p 0x85073509cc58d628c96940a49c4a4c),(8,p 0x42839a6cc62c63145ca4a04a4e),(4,p 0x839c64c62c5252),(2,p 0x20e70c6304a52)] ?_
  decide +kernel

theorem step157812 : Forces 17 181 18 [1,3,8,0,16,10,13,9,17,14,6,0,15,0,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step157813 : Forces 17 181 18 [1,3,8,0,16,10,13,9,0,14,6,17,15,0,5,2] [] Required := by
  refine collision 5 8 11 13 32 ?_
  decide +kernel

theorem step157814 : Forces 17 181 18 [1,3,8,0,16,10,13,9,0,14,6,0,15,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step132292 : Forces 17 181 17 [1,3,8,0,16,10,13,9,0,14,6,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step157810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157812⟩, True.intro⟩, True.intro⟩, step157813⟩, True.intro⟩, step157814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132293 : Forces 17 181 17 [1,3,8,0,0,10,13,9,16,14,6,0,15,0,5,2] [] Required := by
  refine priced 10005 [(182,p 0x8507350a0c58e6286b1231882688e41872083902),(182,p 0x8507350a0c58d628631231882678c41862083102),(909,p 0x2141cd366b16318a1e58841842082102)] ?_
  decide +kernel

theorem step132294 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,14,6,16,15,0,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step132295 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,14,6,0,15,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step104676 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,14,6,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step132290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132291⟩, step132292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132293⟩, True.intro⟩, True.intro⟩, step132294⟩, True.intro⟩, step132295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104677 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,14,6,0,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step84462 : Forces 17 181 15 [1,3,8,0,0,10,13,9,0,14,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step104671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104672⟩, step104673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104674⟩, True.intro⟩, True.intro⟩, step104675⟩, step104676⟩, step104677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84463 : Forces 17 181 15 [1,3,8,0,0,10,13,9,0,0,6,14,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x86141ac20d59b64c4a05a4e29262278c41862083102),(370,p 0x109ad6952529162108)] ?_
  decide +kernel

theorem step104678 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,0,6,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b64c4a05a4e29262678c41862083102),(4,p 0x8507350a0c59b64b4a05a4e29262278c41862083102),(12,p 0x85073509cc59b64b4a0524e25262278c41852082902),(8,p 0x42839a6cc62ccae525025271e58841842082102),(4,p 0x10738c98c59729291a2108),(2,p 0x41ce18c6152529162108)] ?_
  decide +kernel

theorem step104679 : Forces 17 181 16 [1,3,8,15,0,10,13,9,0,0,6,0,14,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step132296 : Forces 17 181 17 [1,3,8,0,15,10,13,9,0,0,6,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cdb262502d2714930949478c41862083102),(4,p 0x2141cd4283166d92d2816938a49878c41862083102),(12,p 0x2141cd4273166d92d2814938949878c41852082902),(8,p 0x10a0e69b318b32b94940949c58841842082102),(4,p 0x41ce3263165ca4a42108),(2,p 0x1073863185494a42108)] ?_
  decide +kernel

theorem step132297 : Forces 17 181 17 [1,3,8,16,15,10,13,9,0,0,6,0,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd4283166d9312816938a4984a4a),(4,p 0x10a0e6a1418b36c96940b49c524c),(12,p 0x10a0e6a1398b36c96940a49c4a4c),(8,p 0x850734d98c5995ca4a04a4e),(4,p 0x20e719318b2e5252),(2,p 0x839c318c2a4a52)] ?_
  decide +kernel

theorem step132298 : Forces 17 181 17 [1,3,8,0,15,10,13,9,16,0,6,0,14,0,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step132299 : Forces 17 181 17 [1,3,8,0,15,10,13,9,0,16,6,0,14,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step132300 : Forces 17 181 17 [1,3,8,0,15,10,13,9,0,0,6,16,14,0,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step132301 : Forces 17 181 17 [1,3,8,0,15,10,13,9,0,0,6,0,14,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step104680 : Forces 17 181 16 [1,3,8,0,15,10,13,9,0,0,6,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step132296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132298⟩, step132299⟩, True.intro⟩, step132300⟩, True.intro⟩, step132301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104681 : Forces 17 181 16 [1,3,8,0,0,10,13,9,15,0,6,0,14,0,5,2] [] Required := by
  refine priced 9999 [(98,p 0x42839a85062cd98a48c5205a8e2d462688e41872083902),(392,p 0x42839a85062cd98a48c5205a8e29462678c41862083102),(392,p 0x10a0e69b358b325a9229481e58841842082102),(229,p 0x850734d9ac5972d491e58841842082102),(131,p 0x41ce3263162d4a1a2108)] ?_
  decide +kernel

theorem step132302 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,15,6,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step132303 : Forces 17 181 17 [1,3,8,16,0,10,13,9,0,15,6,0,14,0,5,2] [] Required := by
  refine priced 10001 [(234,p 0x2141cd428316358a3262502d2714931320a40e51872883942),(79,p 0x2141cd428316358a3262502d271493111ca40c51862883142),(234,p 0x2141cd428316358a325a502d271493111ca40c51862883142),(859,p 0x2139cd3663165494a0314a)] ?_
  decide +kernel

theorem step157815 : Forces 17 181 18 [1,3,8,0,16,10,13,9,0,15,6,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step157816 : Forces 17 181 18 [1,3,8,17,16,10,13,9,0,15,6,0,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac519312816938a4984a4a),(4,p 0x8507350a0c58d628c96940b49c524c),(12,p 0x85073509cc58d628c96940a49c4a4c),(8,p 0x42839a6cc62c63145ca4a04a4e),(4,p 0x839c64c62c5252),(2,p 0x20e70c6304a52)] ?_
  decide +kernel

theorem step157817 : Forces 17 181 18 [1,3,8,0,16,10,13,9,17,15,6,0,14,0,5,2] [] Required := by
  refine collision 5 8 8 10 32 ?_
  decide +kernel

theorem step157818 : Forces 17 181 18 [1,3,8,0,16,10,13,9,0,15,6,17,14,0,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step157819 : Forces 17 181 18 [1,3,8,0,16,10,13,9,0,15,6,0,14,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step132304 : Forces 17 181 17 [1,3,8,0,16,10,13,9,0,15,6,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step157815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157817⟩, True.intro⟩, True.intro⟩, step157818⟩, True.intro⟩, step157819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132305 : Forces 17 181 17 [1,3,8,0,0,10,13,9,16,15,6,0,14,0,5,2] [] Required := by
  refine priced 10005 [(182,p 0x8507350a0c58e6286b1231882688e41872083902),(182,p 0x8507350a0c58d628631231882678c41862083102),(909,p 0x2141cd366b16318a1e58841842082102)] ?_
  decide +kernel

theorem step132306 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,15,6,16,14,0,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step132307 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,15,6,0,14,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step104682 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,15,6,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step132302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132303⟩, step132304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132305⟩, True.intro⟩, True.intro⟩, step132306⟩, True.intro⟩, step132307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104683 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,0,6,15,14,0,5,2] [] Required := by
  refine priced 10003 [(222,p 0x42839a41cc20e59b64c4a05a4e29262678c41862083102),(445,p 0x42839a41cc20e59b64c4a05a4e25262278c41862083102),(222,p 0x850734cae525025271e58841842082102),(222,p 0x20e7172529162108)] ?_
  decide +kernel

theorem step104684 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,0,6,0,14,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step84464 : Forces 17 181 15 [1,3,8,0,0,10,13,9,0,0,6,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step104678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104679⟩, step104680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104681⟩, step104682⟩, True.intro⟩, step104683⟩, True.intro⟩, step104684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84465 : Forces 17 181 15 [1,3,8,0,0,10,13,9,0,0,6,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6152529162108)] ?_
  decide +kernel

theorem step68006 : Forces 17 181 14 [1,3,8,0,0,10,13,9,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step84458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84459⟩, step84460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84461⟩, step84462⟩, True.intro⟩, step84463⟩, step84464⟩, step84465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84466 : Forces 17 181 15 [1,3,8,0,0,10,0,9,13,0,6,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b314918a41728e62678c41862083102),(4,p 0x10c30a0c59b314916a41728e62278c41862083102),(12,p 0x10c309cc59b314916a41524e62278c41852082902),(8,p 0x10c2d98c5992d4914a41320e61e58841842082102),(4,p 0x85b64c62cb94a4911ce61a2108),(2,p 0x216cc63052941ce7162108)] ?_
  decide +kernel

theorem step84467 : Forces 17 181 15 [1,3,8,14,0,10,0,9,13,0,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step84468 : Forces 17 181 15 [1,3,8,0,14,10,0,9,13,0,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(635,p 0x86185062cd98a48c520b94730939478c41862083102),(159,p 0x8616cd62cc96a48b520990730739468a41852082902),(317,p 0x85b318c16a50739c2108),(476,p 0x74d6b439ce)] ?_
  decide +kernel

theorem step84469 : Forces 17 181 15 [1,3,8,0,0,10,14,9,13,0,6,0,0,0,5,2] [] Required := by
  refine priced 9996 [(72,p 0x86185062cd9aa48c5205a8e2d462688e41872083902),(218,p 0x86185062cd98a48c5205a8e29462678c41862083102),(217,p 0x86185062cd98a48b5205a8e29462678c41862083102),(435,p 0x2185b358b325a9229481e58841842082102),(72,p 0x10c2d9ac5972d491e58841842082102),(290,p 0x10b6c98c58b5286922106)] ?_
  decide +kernel

theorem step84470 : Forces 17 181 15 [1,3,8,0,0,10,0,9,13,14,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0x86185062c6b14318918c41728e62678c41862083102),(124,p 0x86185062c6b14318918c41728e62278c41862083102),(123,p 0x2185b358b18c51320e61e68a41852082902),(432,p 0x2185b358b18c51320e61e58841842082102),(62,p 0x42db263164473986922106),(185,p 0x10b663181ce71a2108)] ?_
  decide +kernel

theorem step84471 : Forces 17 181 15 [1,3,8,0,0,10,0,9,13,0,6,14,0,0,5,2] [] Required := by
  refine priced 10005 [(498,p 0x86141ac20d59b314918a41728e62678c41862083102),(199,p 0x86141ac20d59b314918a41724e62268c41862083102),(99,p 0x86135ac1ad5992d4914a41320e61a58841842082102),(100,p 0x84d6b4b94a4911ce61648841842082102),(248,p 0x84d6b452941ce7162108)] ?_
  decide +kernel

theorem step84472 : Forces 17 181 15 [1,3,8,0,0,10,0,9,13,0,6,0,14,0,5,2] [] Required := by
  refine priced 9998 [(563,p 0x8507350a0c59b314918a41728e62678c41862083102),(36,p 0x850734e9ac5992d4916a41324e61e68a41852082902),(70,p 0x850734d9ac5992d4916a41320e61e58a41842082102),(70,p 0x850734d9ac5972d4914a41320e61e58841842082102),(317,p 0x850734d9ac5972d4914a41320e61a58841842082102),(247,p 0xe738294a)] ?_
  decide +kernel

theorem step104685 : Forces 17 181 16 [1,3,8,0,0,10,0,9,13,0,6,0,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a41728e62678c41862083102),(4,p 0x430a0c59b314916a41728e62278c41862083102),(12,p 0x4309cc59b314916a41524e62278c41852082902),(8,p 0x42d98c5992d4914a41320e61e58841842082102),(4,p 0x1b64c62cb94a4911ce61a2108),(2,p 0x6cc63052941ce7162108)] ?_
  decide +kernel

theorem step104686 : Forces 17 181 16 [1,3,8,15,0,10,0,9,13,0,6,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a50739c294a)] ?_
  decide +kernel

theorem step132308 : Forces 17 181 17 [1,3,8,0,15,10,0,9,13,0,6,0,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c520b94730939478c41862083102),(4,p 0x2185062cd98a48b520b94730839478c41862083102),(12,p 0x2184e62cd98a48b520a92730839478c41852082902),(8,p 0x216cc62cc96a48a520990730739458841842082102),(4,p 0x6d9318b2e52924473982108),(2,p 0x1b318c14a50739c2108)] ?_
  decide +kernel

theorem step132309 : Forces 17 181 17 [1,3,8,16,15,10,0,9,13,0,6,0,0,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c520b94730939439c8),(4,p 0x2185062cd98a48b520b94730839439c8),(12,p 0x2184e62cd98a48b520a92730839439c8),(8,p 0x10b6631664b52452904c839839ca),(4,p 0x36c98c59729492239cc),(2,p 0xd98c60a52839ce)] ?_
  decide +kernel

theorem step132310 : Forces 17 181 17 [1,3,8,0,15,10,16,9,13,0,6,0,0,14,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step132311 : Forces 17 181 17 [1,3,8,0,15,10,0,9,13,16,6,0,0,14,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step132312 : Forces 17 181 17 [1,3,8,0,15,10,0,9,13,0,6,16,0,14,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step157820 : Forces 17 181 18 [1,3,8,0,15,10,0,9,13,0,6,0,16,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062cd98a48c520b94730939478c41862083102),(4,p 0x85062cd98a48b520b94730839478c41862083102),(12,p 0x84e62cd98a48b520a92730839478c41852082902),(8,p 0x6cc62cc96a48a520990730739458841842082102),(4,p 0x19318b2e52924473982108),(2,p 0x318c14a50739c2108)] ?_
  decide +kernel

theorem step157821 : Forces 17 181 18 [1,3,8,17,15,10,0,9,13,0,6,0,16,14,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step157822 : Forces 17 181 18 [1,3,8,0,15,10,17,9,13,0,6,0,16,14,5,2] [] Required := by
  refine priced 25 [(1,p 0x21418b3662922d4816a38a51878c41862083102),(1,p 0x74d62cc96a48b52068a41852082902),(3,p 0xc98c58b5282108)] ?_
  decide +kernel

theorem step157823 : Forces 17 181 18 [1,3,8,0,15,10,0,9,13,17,6,0,16,14,5,2] [] Required := by
  refine collision 8 10 12 14 30 ?_
  decide +kernel

theorem step157824 : Forces 17 181 18 [1,3,8,0,15,10,0,9,13,0,6,17,16,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step132313 : Forces 17 181 17 [1,3,8,0,15,10,0,9,13,0,6,0,16,14,5,2] [] Required := by
  refine splitGap ?_ step157820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157821⟩, True.intro⟩, True.intro⟩, step157822⟩, True.intro⟩, True.intro⟩, step157823⟩, True.intro⟩, step157824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104687 : Forces 17 181 16 [1,3,8,0,15,10,0,9,13,0,6,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step132308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132309⟩, True.intro⟩, True.intro⟩, step132310⟩, True.intro⟩, True.intro⟩, step132311⟩, True.intro⟩, step132312⟩, step132313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104688 : Forces 17 181 16 [1,3,8,0,0,10,15,9,13,0,6,0,0,14,5,2] [] Required := by
  refine priced 73 [(1,p 0x2185062cd98a48b5205a8e29462678e41862083102),(7,p 0x42d9ac5972d491e58841842082102),(3,p 0x3ac98c59729491a48841842082102),(12,p 0xdb263162d4a1a2108)] ?_
  decide +kernel

theorem step104689 : Forces 17 181 16 [1,3,8,0,0,10,0,9,13,15,6,0,0,14,5,2] [] Required := by
  refine collision 9 11 13 16 21 ?_
  decide +kernel

theorem step104690 : Forces 17 181 16 [1,3,8,0,0,10,0,9,13,0,6,15,0,14,5,2] [] Required := by
  refine collision 10 12 13 16 21 ?_
  decide +kernel

theorem step132314 : Forces 17 181 17 [1,3,8,0,0,10,0,9,13,0,6,0,15,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c59b314918a41728e62678c41862083102),(4,p 0x10a0c59b314916a41728e62278c41862083102),(12,p 0x109cc59b314916a41524e62278c41852082902),(8,p 0xd98c5992d4914a41320e61e58841842082102),(4,p 0x64c62cb94a4911ce61a2108),(2,p 0xc63052941ce7162108)] ?_
  decide +kernel

theorem step132315 : Forces 17 181 17 [1,3,8,16,0,10,0,9,13,0,6,0,15,14,5,2] [] Required := by
  refine priced 3 [(1,p 0x19318b2e5292447398314a)] ?_
  decide +kernel

theorem step157825 : Forces 17 181 18 [1,3,8,0,16,10,0,9,13,0,6,0,15,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062cd98a48c520b94730939478c41862083102),(4,p 0x85062cd98a48b520b94730839478c41862083102),(12,p 0x84e62cd98a48b520a92730839478c41852082902),(8,p 0x6cc62cc96a48a520990730739458841842082102),(4,p 0x19318b2e52924473982108),(2,p 0x318c14a50739c2108)] ?_
  decide +kernel

theorem step157826 : Forces 17 181 18 [1,3,8,17,16,10,0,9,13,0,6,0,15,14,5,2] [] Required := by
  refine collision 0 4 12 14 29 ?_
  decide +kernel

theorem step157827 : Forces 17 181 18 [1,3,8,0,16,10,17,9,13,0,6,0,15,14,5,2] [] Required := by
  refine collision 5 8 12 16 36 ?_
  decide +kernel

theorem step157828 : Forces 17 181 18 [1,3,8,0,16,10,0,9,13,17,6,0,15,14,5,2] [] Required := by
  refine collision 8 11 12 16 36 ?_
  decide +kernel

theorem step157829 : Forces 17 181 18 [1,3,8,0,16,10,0,9,13,0,6,17,15,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step132316 : Forces 17 181 17 [1,3,8,0,16,10,0,9,13,0,6,0,15,14,5,2] [] Required := by
  refine splitGap ?_ step157825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157826⟩, True.intro⟩, True.intro⟩, step157827⟩, True.intro⟩, True.intro⟩, step157828⟩, True.intro⟩, step157829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132317 : Forces 17 181 17 [1,3,8,0,0,10,16,9,13,0,6,0,15,14,5,2] [] Required := by
  refine priced 9997 [(333,p 0x4283166cc5245a902d472678c41862083102),(1000,p 0x1b358b2e5a9229481e58841842082102),(667,p 0x3263162d4a1a2108)] ?_
  decide +kernel

theorem step132318 : Forces 17 181 17 [1,3,8,0,0,10,0,9,13,16,6,0,15,14,5,2] [] Required := by
  refine collision 8 10 12 14 29 ?_
  decide +kernel

theorem step132319 : Forces 17 181 17 [1,3,8,0,0,10,0,9,13,0,6,16,15,14,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step104691 : Forces 17 181 16 [1,3,8,0,0,10,0,9,13,0,6,0,15,14,5,2] [] Required := by
  refine splitGap ?_ step132314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132315⟩, step132316⟩, True.intro⟩, step132317⟩, True.intro⟩, True.intro⟩, step132318⟩, True.intro⟩, step132319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84473 : Forces 17 181 15 [1,3,8,0,0,10,0,9,13,0,6,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step104685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104686⟩, step104687⟩, True.intro⟩, step104688⟩, True.intro⟩, True.intro⟩, step104689⟩, True.intro⟩, step104690⟩, step104691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68007 : Forces 17 181 14 [1,3,8,0,0,10,0,9,13,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step84466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84467⟩, step84468⟩, True.intro⟩, step84469⟩, True.intro⟩, True.intro⟩, step84470⟩, True.intro⟩, step84471⟩, step84472⟩, step84473⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
