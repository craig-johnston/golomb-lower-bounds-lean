import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step80676 : Forces 17 181 15 [1,3,9,0,0,8,0,6,0,10,11,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941728e62678c41862083102),(4,p 0x10c30a0c58d628c96941728e62278c41862083102),(12,p 0x10c309cc58d628c96941524e62278c41852082902),(8,p 0x10c2d98c58c628b94941320e61e58841842082102),(4,p 0x216d9318b1494911ce61a2108),(2,p 0x216cc6304a521ce7162108)] ?_
  decide +kernel

theorem step80677 : Forces 17 181 15 [1,3,9,14,0,8,0,6,0,10,11,0,0,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x8616cd62c63145ca4a0990730f18a40a51852882942),(1429,p 0x85d6cc62ca94941120e61a2948)] ?_
  decide +kernel

theorem step100862 : Forces 17 181 16 [1,3,9,0,14,8,0,6,0,10,11,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939478c41862083102),(4,p 0x86185062c6b1464b4a0b94730839478c41862083102),(12,p 0x86184e62c6b1464b4a0a92730839478c41852082902),(8,p 0x8616cc62c63145ca4a0990730739458841842082102),(4,p 0x85b64c62c52524473982108),(2,p 0x85b318c12948739c2108)] ?_
  decide +kernel

theorem step100863 : Forces 17 181 16 [1,3,9,15,14,8,0,6,0,10,11,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939439c8),(4,p 0x86185062c6b1464b4a0b94730839439c8),(12,p 0x86184e62c6b1464b4a0a92730839439c8),(8,p 0x430b66316318a2e52504c839839ca),(4,p 0x42db2631629292239cc),(2,p 0x42d98c6094a439ce)] ?_
  decide +kernel

theorem step100864 : Forces 17 181 16 [1,3,9,0,14,8,15,6,0,10,11,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step100865 : Forces 17 181 16 [1,3,9,0,14,8,0,6,15,10,11,0,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step100866 : Forces 17 181 16 [1,3,9,0,14,8,0,6,0,10,11,15,0,0,5,2] [] Required := by
  refine priced 14 [(1,p 0x430a0d6106ac735464c4a0b94730939488c41862083102)] ?_
  decide +kernel

theorem step127386 : Forces 17 181 17 [1,3,9,0,14,8,0,6,0,10,11,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127387 : Forces 17 181 17 [1,3,9,16,14,8,0,6,0,10,11,0,15,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step127388 : Forces 17 181 17 [1,3,9,0,14,8,16,6,0,10,11,0,15,0,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step127389 : Forces 17 181 17 [1,3,9,0,14,8,0,6,16,10,11,0,15,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step127390 : Forces 17 181 17 [1,3,9,0,14,8,0,6,0,10,11,16,15,0,5,2] [] Required := by
  refine priced 9998 [(577,p 0x10a0e690730839664c4a0b94730939478c41862083102),(192,p 0x10a0e690730739664b4a0a92730839478c41862083102),(577,p 0xe73839ce)] ?_
  decide +kernel

theorem step127391 : Forces 17 181 17 [1,3,9,0,14,8,0,6,0,10,11,0,15,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step100867 : Forces 17 181 16 [1,3,9,0,14,8,0,6,0,10,11,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step127386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127387⟩, True.intro⟩, True.intro⟩, step127388⟩, True.intro⟩, step127389⟩, True.intro⟩, True.intro⟩, step127390⟩, True.intro⟩, step127391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100868 : Forces 17 181 16 [1,3,9,0,14,8,0,6,0,10,11,0,0,15,5,2] [] Required := by
  refine collision 4 6 13 16 22 ?_
  decide +kernel

theorem step80678 : Forces 17 181 15 [1,3,9,0,14,8,0,6,0,10,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step100862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100863⟩, True.intro⟩, True.intro⟩, step100864⟩, True.intro⟩, step100865⟩, True.intro⟩, True.intro⟩, step100866⟩, step100867⟩, step100868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100869 : Forces 17 181 16 [1,3,9,0,0,8,14,6,0,10,11,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a05a4e29262678c41862083102),(4,p 0x86185062c6b1464b4a05a4e29262278c41862083102),(12,p 0x86184e62c6b1464b4a0524e25262278c41852082902),(8,p 0x430b66316318a2e525025271e58841842082102),(4,p 0x42db2631629291a2108),(2,p 0x10b663182529162108)] ?_
  decide +kernel

theorem step100870 : Forces 17 181 16 [1,3,9,15,0,8,14,6,0,10,11,0,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step100871 : Forces 17 181 16 [1,3,9,0,15,8,14,6,0,10,11,0,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430c28316358a3262502d2714930949488e41862083102),(1,p 0x42db263164c94a02108),(1,p 0x3a6b5a)] ?_
  decide +kernel

theorem step100872 : Forces 17 181 16 [1,3,9,0,0,8,14,6,15,10,11,0,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step100873 : Forces 17 181 16 [1,3,9,0,0,8,14,6,0,10,11,15,0,0,5,2] [] Required := by
  refine priced 9997 [(335,p 0x430a0d6106ac83546cd4a0624e2d262a89041882084102),(447,p 0x10c26b5835ab2e525025271e58841842082102),(112,p 0x42e9ad61525281a48841842082102),(614,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step127392 : Forces 17 181 17 [1,3,9,0,0,8,14,6,0,10,11,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step127393 : Forces 17 181 17 [1,3,9,16,0,8,14,6,0,10,11,0,15,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step127394 : Forces 17 181 17 [1,3,9,0,16,8,14,6,0,10,11,0,15,0,5,2] [] Required := by
  refine priced 2499 [(111,p 0x2141cd428316418a366a50312716930b49489041882084102),(278,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step127395 : Forces 17 181 17 [1,3,9,0,0,8,14,6,16,10,11,0,15,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step154613 : Forces 17 181 18 [1,3,9,0,0,8,14,6,0,10,11,16,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154614 : Forces 17 181 18 [1,3,9,17,0,8,14,6,0,10,11,16,15,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x10a0e690730839641ca366a50312716931320a41051882884142),(667,p 0x42839a5ca4a04a4e3c52902946),(667,p 0x109ce69525281a2948)] ?_
  decide +kernel

theorem step154615 : Forces 17 181 18 [1,3,9,0,17,8,14,6,0,10,11,16,15,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0e690730839641ca366a50312716930a49489041882084102),(1,p 0x850734839841cb3262502d2714930949478c41862083102)] ?_
  decide +kernel

theorem step154616 : Forces 17 181 18 [1,3,9,0,0,8,14,6,17,10,11,16,15,0,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step154617 : Forces 17 181 18 [1,3,9,0,0,8,14,6,0,10,11,16,15,17,5,2] [] Required := by
  refine collision 5 7 13 15 22 ?_
  decide +kernel

theorem step127396 : Forces 17 181 17 [1,3,9,0,0,8,14,6,0,10,11,16,15,0,5,2] [] Required := by
  refine splitGap ?_ step154613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154614⟩, step154615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127397 : Forces 17 181 17 [1,3,9,0,0,8,14,6,0,10,11,0,15,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step100874 : Forces 17 181 16 [1,3,9,0,0,8,14,6,0,10,11,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step127392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127393⟩, step127394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127395⟩, True.intro⟩, True.intro⟩, step127396⟩, True.intro⟩, step127397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100875 : Forces 17 181 16 [1,3,9,0,0,8,14,6,0,10,11,0,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step80679 : Forces 17 181 15 [1,3,9,0,0,8,14,6,0,10,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step100869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100870⟩, step100871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100872⟩, True.intro⟩, True.intro⟩, step100873⟩, step100874⟩, step100875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80680 : Forces 17 181 15 [1,3,9,0,0,8,0,6,14,10,11,0,0,0,5,2] [] Required := by
  refine priced 99 [(6,p 0x86185062c6b14318918c41728e62678c41862083102),(2,p 0x2185b318b18c51320e61e58841842082102),(2,p 0x10c2d98c59120e61a58841842082102),(1,p 0x10b663181ce7162108)] ?_
  decide +kernel

theorem step100876 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,10,11,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step100877 : Forces 17 181 16 [1,3,9,15,0,8,0,6,0,10,11,14,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d6106ac6b5464b4a0b9473111ca40c51862883142),(1,p 0x2174d6b0a94941120e61a2948)] ?_
  decide +kernel

theorem step100878 : Forces 17 181 16 [1,3,9,0,15,8,0,6,0,10,11,14,0,0,5,2] [] Required := by
  refine priced 14 [(1,p 0x430a0d6106ac735464c4a0b94730939488c41862083102)] ?_
  decide +kernel

theorem step100879 : Forces 17 181 16 [1,3,9,0,0,8,15,6,0,10,11,14,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step100880 : Forces 17 181 16 [1,3,9,0,0,8,0,6,15,10,11,14,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step100881 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,10,11,14,15,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x42839a41cc20e58e728c98941728e62278c41862083102)] ?_
  decide +kernel

theorem step127398 : Forces 17 181 17 [1,3,9,0,0,8,0,6,0,10,11,14,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x2141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x2141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x84d6b0b94941320e61e58841842082102),(4,p 0x35ad1494911ce61a2108),(2,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step127399 : Forces 17 181 17 [1,3,9,16,0,8,0,6,0,10,11,14,0,15,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step154618 : Forces 17 181 18 [1,3,9,0,16,8,0,6,0,10,11,14,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x10a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x426b585ca4a0990730739458841842082102),(4,p 0xd6b452524473982108),(2,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step154619 : Forces 17 181 18 [1,3,9,17,16,8,0,6,0,10,11,14,0,15,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939439c8),(4,p 0x10a0d6106ac6b5464b4a0b94730839439c8),(12,p 0x10a0d60e6ac6b5464b4a0a92730839439c8),(8,p 0x2135ac2e52504c839839ca),(4,p 0x6b5a29292239cc),(2,p 0x1ad6894a439ce)] ?_
  decide +kernel

theorem step154620 : Forces 17 181 18 [1,3,9,0,16,8,17,6,0,10,11,14,0,15,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step154621 : Forces 17 181 18 [1,3,9,0,16,8,0,6,17,10,11,14,0,15,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d58d6a8b94730839478c41862083102),(370,p 0x6b5a4473982108)] ?_
  decide +kernel

theorem step154622 : Forces 17 181 18 [1,3,9,0,16,8,0,6,0,10,11,14,17,15,5,2] [] Required := by
  refine priced 13 [(1,p 0x64c4a0b94730839478c41862083102)] ?_
  decide +kernel

theorem step127400 : Forces 17 181 17 [1,3,9,0,16,8,0,6,0,10,11,14,0,15,5,2] [] Required := by
  refine splitGap ?_ step154618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154619⟩, True.intro⟩, True.intro⟩, step154620⟩, True.intro⟩, step154621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127401 : Forces 17 181 17 [1,3,9,0,0,8,16,6,0,10,11,14,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step127402 : Forces 17 181 17 [1,3,9,0,0,8,0,6,16,10,11,14,0,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step127403 : Forces 17 181 17 [1,3,9,0,0,8,0,6,0,10,11,14,16,15,5,2] [] Required := by
  refine priced 13 [(1,p 0xc98941728e62278c41862083102)] ?_
  decide +kernel

theorem step100882 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,10,11,14,0,15,5,2] [] Required := by
  refine splitGap ?_ step127398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127399⟩, step127400⟩, True.intro⟩, step127401⟩, True.intro⟩, step127402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80681 : Forces 17 181 15 [1,3,9,0,0,8,0,6,0,10,11,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step100876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100877⟩, step100878⟩, True.intro⟩, step100879⟩, True.intro⟩, step100880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100881⟩, step100882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100883 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,10,11,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step100884 : Forces 17 181 16 [1,3,9,15,0,8,0,6,0,10,11,0,14,0,5,2] [] Required := by
  refine priced 10002 [(652,p 0x42839a84e62c6b1464b4a0a92731118a40c51862883142),(73,p 0x42839a6cd62c63145cb4a0990730f18a40c51852882942),(471,p 0x850734d9ac58c628b94941320e61a2948),(36,p 0x42839a6cc62ca94941120e61a2948)] ?_
  decide +kernel

theorem step127404 : Forces 17 181 17 [1,3,9,0,15,8,0,6,0,10,11,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127405 : Forces 17 181 17 [1,3,9,16,15,8,0,6,0,10,11,0,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step154623 : Forces 17 181 18 [1,3,9,0,15,8,16,6,0,10,11,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154624 : Forces 17 181 18 [1,3,9,17,15,8,16,6,0,10,11,0,14,0,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step154625 : Forces 17 181 18 [1,3,9,0,15,8,16,6,17,10,11,0,14,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step154626 : Forces 17 181 18 [1,3,9,0,15,8,16,6,0,10,11,17,14,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0e690730839641ca366a50312716930a49489041882084102),(1,p 0x850734839841cb3262502d2714930949478c41862083102)] ?_
  decide +kernel

theorem step154627 : Forces 17 181 18 [1,3,9,0,15,8,16,6,0,10,11,0,14,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step127406 : Forces 17 181 17 [1,3,9,0,15,8,16,6,0,10,11,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step154623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154625⟩, True.intro⟩, True.intro⟩, step154626⟩, True.intro⟩, step154627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127407 : Forces 17 181 17 [1,3,9,0,15,8,0,6,16,10,11,0,14,0,5,2] [] Required := by
  refine priced 9998 [(625,p 0x2141cd428316358a18c48c620b94730939478c41862083102),(208,p 0x850734e9ac58c628a92730839468a41852082902)] ?_
  decide +kernel

theorem step127408 : Forces 17 181 17 [1,3,9,0,15,8,0,6,0,10,11,16,14,0,5,2] [] Required := by
  refine priced 9998 [(192,p 0x2141cd20e61072c739464c4a0b94730939488c41862083102),(385,p 0x2141cd20e61072c739464c4a0b94730939478c41862083102),(192,p 0x10a0e690730739664b4a0a92730839468c41862083102),(577,p 0xe73839ce)] ?_
  decide +kernel

theorem step127409 : Forces 17 181 17 [1,3,9,0,15,8,0,6,0,10,11,0,14,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step100885 : Forces 17 181 16 [1,3,9,0,15,8,0,6,0,10,11,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step127404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127405⟩, True.intro⟩, True.intro⟩, step127406⟩, True.intro⟩, step127407⟩, True.intro⟩, True.intro⟩, step127408⟩, True.intro⟩, step127409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100886 : Forces 17 181 16 [1,3,9,0,0,8,15,6,0,10,11,0,14,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step100887 : Forces 17 181 16 [1,3,9,0,0,8,0,6,15,10,11,0,14,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step127410 : Forces 17 181 17 [1,3,9,0,0,8,0,6,0,10,11,15,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step127411 : Forces 17 181 17 [1,3,9,16,0,8,0,6,0,10,11,15,14,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step127412 : Forces 17 181 17 [1,3,9,0,16,8,0,6,0,10,11,15,14,0,5,2] [] Required := by
  refine priced 9998 [(192,p 0x2141cd20e61072c739464c4a0b94730939488c41862083102),(385,p 0x2141cd20e61072c739464c4a0b94730939478c41862083102),(192,p 0x10a0e690730739664b4a0a92730839468c41862083102),(577,p 0xe73839ce)] ?_
  decide +kernel

theorem step154628 : Forces 17 181 18 [1,3,9,0,0,8,16,6,0,10,11,15,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154629 : Forces 17 181 18 [1,3,9,17,0,8,16,6,0,10,11,15,14,0,5,2] [] Required := by
  refine collision 1 4 11 13 29 ?_
  decide +kernel

theorem step154630 : Forces 17 181 18 [1,3,9,0,17,8,16,6,0,10,11,15,14,0,5,2] [] Required := by
  refine priced 38 [(1,p 0x10a0e690730839641ca366a50312716930a49489041882084102),(1,p 0x10a0e690730839641ca366a50312716930a49489041872083902)] ?_
  decide +kernel

theorem step154631 : Forces 17 181 18 [1,3,9,0,0,8,16,6,17,10,11,15,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x850734839841cb2678c41862083102),(4,p 0x850734839841cb2278c41862083102),(12,p 0x850734839839cb2278c41852082902),(8,p 0x2141cd1e58841842082102),(4,p 0x41ce1a2108),(2,p 0x41ce162108)] ?_
  decide +kernel

theorem step154632 : Forces 17 181 18 [1,3,9,0,0,8,16,6,0,10,11,15,14,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step127413 : Forces 17 181 17 [1,3,9,0,0,8,16,6,0,10,11,15,14,0,5,2] [] Required := by
  refine splitGap ?_ step154628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154629⟩, step154630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127414 : Forces 17 181 17 [1,3,9,0,0,8,0,6,16,10,11,15,14,0,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step127415 : Forces 17 181 17 [1,3,9,0,0,8,0,6,0,10,11,15,14,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step100888 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,10,11,15,14,0,5,2] [] Required := by
  refine splitGap ?_ step127410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127411⟩, step127412⟩, True.intro⟩, step127413⟩, True.intro⟩, step127414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127416 : Forces 17 181 17 [1,3,9,0,0,8,0,6,0,10,11,0,14,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c58d628c98941728e62678c41862083102),(4,p 0x10a0c58d628c96941728e62278c41862083102),(12,p 0x109cc58d628c96941524e62278c41852082902),(8,p 0xd98c58c628b94941320e61e58841842082102),(4,p 0x19318b1494911ce61a2108),(2,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step127417 : Forces 17 181 17 [1,3,9,16,0,8,0,6,0,10,11,0,14,15,5,2] [] Required := by
  refine collision 0 4 12 14 29 ?_
  decide +kernel

theorem step154633 : Forces 17 181 18 [1,3,9,0,16,8,0,6,0,10,11,0,14,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154634 : Forces 17 181 18 [1,3,9,17,16,8,0,6,0,10,11,0,14,15,5,2] [] Required := by
  refine collision 1 4 12 14 29 ?_
  decide +kernel

theorem step171763 : Forces 17 181 19 [1,3,9,0,16,8,17,6,0,10,11,0,14,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x428316358a3262502d2714930949478c41862083102),(4,p 0x21418b1ac5192d2816938a49878c41862083102),(12,p 0x21398b1ac5192d2814938949878c41852082902),(8,p 0xd98c58c628b94940949c58841842082102),(4,p 0xc98c58a4a42108),(2,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step171764 : Forces 17 181 19 [1,3,9,18,16,8,17,6,0,10,11,0,14,15,5,2] [] Required := by
  refine collision 3 5 12 15 34 ?_
  decide +kernel

theorem step171765 : Forces 17 181 19 [1,3,9,0,16,8,17,6,18,10,11,0,14,15,5,2] [] Required := by
  refine collision 7 10 12 15 34 ?_
  decide +kernel

theorem step171766 : Forces 17 181 19 [1,3,9,0,16,8,17,6,0,10,11,18,14,15,5,2] [] Required := by
  refine collision 10 12 12 14 29 ?_
  decide +kernel

theorem step154635 : Forces 17 181 18 [1,3,9,0,16,8,17,6,0,10,11,0,14,15,5,2] [] Required := by
  refine splitGap ?_ step171763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171765⟩, True.intro⟩, True.intro⟩, step171766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171767 : Forces 17 181 19 [1,3,9,0,16,8,0,6,17,10,11,0,14,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x428316358a18c48c620b94730939478c41862083102),(4,p 0x21418b1ac50c624b94730839478c41862083102),(12,p 0x21398b1ac50c624a92730839478c41852082902),(8,p 0xd98c58c628990730739458841842082102),(4,p 0x3263164473982108),(2,p 0x18c60739c2108)] ?_
  decide +kernel

theorem step171768 : Forces 17 181 19 [1,3,9,18,16,8,0,6,17,10,11,0,14,15,5,2] [] Required := by
  refine collision 3 5 12 15 34 ?_
  decide +kernel

theorem step171769 : Forces 17 181 19 [1,3,9,0,16,8,18,6,17,10,11,0,14,15,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step171770 : Forces 17 181 19 [1,3,9,0,16,8,0,6,17,10,11,18,14,15,5,2] [] Required := by
  refine collision 10 12 12 14 29 ?_
  decide +kernel

theorem step154636 : Forces 17 181 18 [1,3,9,0,16,8,0,6,17,10,11,0,14,15,5,2] [] Required := by
  refine splitGap ?_ step171767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171768⟩, True.intro⟩, True.intro⟩, step171769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171771 : Forces 17 181 19 [1,3,9,0,16,8,0,6,0,10,11,17,14,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x64c4a0b94730939478c41862083102),(4,p 0x64b4a0b94730839478c41862083102),(12,p 0x64b4a0a92730839478c41852082902),(8,p 0x5ca4a0990730739458841842082102),(4,p 0x52524473982108),(2,p 0x12948739c2108)] ?_
  decide +kernel

theorem step171772 : Forces 17 181 19 [1,3,9,18,16,8,0,6,0,10,11,17,14,15,5,2] [] Required := by
  refine collision 3 5 12 15 34 ?_
  decide +kernel

theorem step171773 : Forces 17 181 19 [1,3,9,0,16,8,18,6,0,10,11,17,14,15,5,2] [] Required := by
  refine collision 4 7 10 13 42 ?_
  decide +kernel

theorem step171774 : Forces 17 181 19 [1,3,9,0,16,8,0,6,18,10,11,17,14,15,5,2] [] Required := by
  refine collision 7 10 12 15 34 ?_
  decide +kernel

theorem step154637 : Forces 17 181 18 [1,3,9,0,16,8,0,6,0,10,11,17,14,15,5,2] [] Required := by
  refine splitGap ?_ step171771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171772⟩, True.intro⟩, True.intro⟩, step171773⟩, True.intro⟩, step171774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127418 : Forces 17 181 17 [1,3,9,0,16,8,0,6,0,10,11,0,14,15,5,2] [] Required := by
  refine splitGap ?_ step154633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154634⟩, True.intro⟩, True.intro⟩, step154635⟩, True.intro⟩, step154636⟩, True.intro⟩, True.intro⟩, step154637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127419 : Forces 17 181 17 [1,3,9,0,0,8,16,6,0,10,11,0,14,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step127420 : Forces 17 181 17 [1,3,9,0,0,8,0,6,16,10,11,0,14,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step154638 : Forces 17 181 18 [1,3,9,0,0,8,0,6,0,10,11,16,14,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0xc98941728e62678c41862083102),(4,p 0xc96941728e62278c41862083102),(12,p 0xc96941524e62278c41852082902),(8,p 0xb94941320e61e58841842082102),(4,p 0x1494911ce61a2108),(2,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step154639 : Forces 17 181 18 [1,3,9,17,0,8,0,6,0,10,11,16,14,15,5,2] [] Required := by
  refine collision 1 4 12 14 29 ?_
  decide +kernel

theorem step171775 : Forces 17 181 19 [1,3,9,0,17,8,0,6,0,10,11,16,14,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x64c4a0b94730939478c41862083102),(4,p 0x64b4a0b94730839478c41862083102),(12,p 0x64b4a0a92730839478c41852082902),(8,p 0x5ca4a0990730739458841842082102),(4,p 0x52524473982108),(2,p 0x12948739c2108)] ?_
  decide +kernel

theorem step171776 : Forces 17 181 19 [1,3,9,18,17,8,0,6,0,10,11,16,14,15,5,2] [] Required := by
  refine collision 2 6 11 16 52 ?_
  decide +kernel

theorem step176877 : Forces 17 181 20 [1,3,9,0,17,8,18,6,0,10,11,16,14,15,5,2] [19] Required := by
  refine priced 282 [(4,p 0x3262502d2714930949478c41862083102),(4,p 0x192d2816938a49878c41862083102),(12,p 0x192d2814938949878c41852082902),(8,p 0xb94940949c58841842082102),(4,p 0xa4a42108),(2,p 0x94a42108)] ?_
  decide +kernel

theorem step176878 : Forces 17 181 20 [1,3,9,19,17,8,18,6,0,10,11,16,14,15,5,2] [] Required := by
  refine collision 3 5 12 16 36 ?_
  decide +kernel

theorem step176879 : Forces 17 181 20 [1,3,9,0,17,8,18,6,19,10,11,16,14,15,5,2] [] Required := by
  refine collision 8 10 12 14 29 ?_
  decide +kernel

theorem step171777 : Forces 17 181 19 [1,3,9,0,17,8,18,6,0,10,11,16,14,15,5,2] [] Required := by
  refine splitGap ?_ step176877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171778 : Forces 17 181 19 [1,3,9,0,17,8,0,6,18,10,11,16,14,15,5,2] [] Required := by
  refine collision 7 10 12 15 34 ?_
  decide +kernel

theorem step154640 : Forces 17 181 18 [1,3,9,0,17,8,0,6,0,10,11,16,14,15,5,2] [] Required := by
  refine splitGap ?_ step171775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171776⟩, True.intro⟩, True.intro⟩, step171777⟩, True.intro⟩, step171778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154641 : Forces 17 181 18 [1,3,9,0,0,8,17,6,0,10,11,16,14,15,5,2] [] Required := by
  refine priced 4 [(1,p 0x1529281a48841842082102)] ?_
  decide +kernel

theorem step154642 : Forces 17 181 18 [1,3,9,0,0,8,0,6,17,10,11,16,14,15,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step127421 : Forces 17 181 17 [1,3,9,0,0,8,0,6,0,10,11,16,14,15,5,2] [] Required := by
  refine splitGap ?_ step154638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154639⟩, step154640⟩, True.intro⟩, step154641⟩, True.intro⟩, step154642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100889 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,10,11,0,14,15,5,2] [] Required := by
  refine splitGap ?_ step127416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127417⟩, step127418⟩, True.intro⟩, step127419⟩, True.intro⟩, step127420⟩, True.intro⟩, True.intro⟩, step127421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80682 : Forces 17 181 15 [1,3,9,0,0,8,0,6,0,10,11,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step100883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100884⟩, step100885⟩, True.intro⟩, step100886⟩, True.intro⟩, step100887⟩, True.intro⟩, True.intro⟩, step100888⟩, True.intro⟩, step100889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80683 : Forces 17 181 15 [1,3,9,0,0,8,0,6,0,10,11,0,0,14,5,2] [] Required := by
  refine collision 9 11 13 16 21 ?_
  decide +kernel

theorem step64023 : Forces 17 181 14 [1,3,9,0,0,8,0,6,0,10,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80677⟩, step80678⟩, True.intro⟩, step80679⟩, True.intro⟩, step80680⟩, True.intro⟩, True.intro⟩, step80681⟩, step80682⟩, step80683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42321 : Forces 17 181 13 [1,3,9,0,0,8,0,6,0,10,11,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step64023
  decide +kernel

theorem step22016 : Forces 17 181 12 [1,3,9,0,0,8,0,6,0,10,11,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step42321
  decide +kernel

end Pure17L181
