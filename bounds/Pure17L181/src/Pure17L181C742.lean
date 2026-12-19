import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step84474 : Forces 17 181 15 [1,3,8,0,0,10,0,9,0,13,6,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941728e62678c41862083102),(4,p 0x10c30a0c58d628c96941728e62278c41862083102),(12,p 0x10c309cc58d628c96941524e62278c41852082902),(8,p 0x10c2d98c58c628b94941320e61e58841842082102),(4,p 0x216d9318b1494911ce61a2108),(2,p 0x216cc6304a521ce7162108)] ?_
  decide +kernel

theorem step84475 : Forces 17 181 15 [1,3,8,14,0,10,0,9,0,13,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(59,p 0x86185062c6b1464c4a0b94731320a40e51872883942),(493,p 0x86185062c6b1464b4a0b9473111ca40c51862883142),(99,p 0x8616cd62c63145cb4a0990730f18a40c51862883142),(296,p 0x10c2d9ac58c628b94941320e61a2948),(118,p 0x216db318b2a4a50447398314a),(99,p 0x85b64c62c5252447398314a),(118,p 0x85b64c62c5252447398294a)] ?_
  decide +kernel

theorem step104692 : Forces 17 181 16 [1,3,8,0,14,10,0,9,0,13,6,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939478c41862083102),(4,p 0x86185062c6b1464b4a0b94730839478c41862083102),(12,p 0x86184e62c6b1464b4a0a92730839478c41852082902),(8,p 0x8616cc62c63145ca4a0990730739458841842082102),(4,p 0x85b64c62c52524473982108),(2,p 0x85b318c12948739c2108)] ?_
  decide +kernel

theorem step104693 : Forces 17 181 16 [1,3,8,15,14,10,0,9,0,13,6,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939439c8),(4,p 0x86185062c6b1464b4a0b94730839439c8),(12,p 0x86184e62c6b1464b4a0a92730839439c8),(8,p 0x430b66316318a2e52504c839839ca),(4,p 0x42db2631629292239cc),(2,p 0x42d98c6094a439ce)] ?_
  decide +kernel

theorem step104694 : Forces 17 181 16 [1,3,8,0,14,10,15,9,0,13,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step104695 : Forces 17 181 16 [1,3,8,0,14,10,0,9,15,13,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step104696 : Forces 17 181 16 [1,3,8,0,14,10,0,9,0,13,6,15,0,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0x430a0d6106ac6b5464c4a0b94730939478c41862083102),(371,p 0x430a0d6106ac6b5464b4a0b94730839478c41862083102),(370,p 0x2135ad12948739c2108)] ?_
  decide +kernel

theorem step132320 : Forces 17 181 17 [1,3,8,0,14,10,0,9,0,13,6,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step132321 : Forces 17 181 17 [1,3,8,16,14,10,0,9,0,13,6,0,15,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step157830 : Forces 17 181 18 [1,3,8,0,14,10,16,9,0,13,6,0,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step157831 : Forces 17 181 18 [1,3,8,17,14,10,16,9,0,13,6,0,15,0,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step157832 : Forces 17 181 18 [1,3,8,0,14,10,16,9,17,13,6,0,15,0,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step157833 : Forces 17 181 18 [1,3,8,0,14,10,16,9,0,13,6,17,15,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x850734839841cb1ce519312816938a49878c41862083102)] ?_
  decide +kernel

theorem step157834 : Forces 17 181 18 [1,3,8,0,14,10,16,9,0,13,6,0,15,17,5,2] [] Required := by
  refine collision 4 6 13 16 24 ?_
  decide +kernel

theorem step132322 : Forces 17 181 17 [1,3,8,0,14,10,16,9,0,13,6,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step157830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157832⟩, True.intro⟩, True.intro⟩, step157833⟩, True.intro⟩, step157834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132323 : Forces 17 181 17 [1,3,8,0,14,10,0,9,16,13,6,0,15,0,5,2] [] Required := by
  refine priced 10004 [(656,p 0x2141cd428316358a18c48c620b94730939478c41862083102),(164,p 0x850734d9ac58c628990730739468a41852082902),(491,p 0xe73839ce)] ?_
  decide +kernel

theorem step132324 : Forces 17 181 17 [1,3,8,0,14,10,0,9,0,13,6,16,15,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0x10a0e690730839664c4a0b94730939478c41862083102),(371,p 0x10a0e690730839664b4a0b94730839478c41862083102),(370,p 0x41ce12948739c2108)] ?_
  decide +kernel

theorem step157835 : Forces 17 181 18 [1,3,8,0,14,10,0,9,0,13,6,0,15,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step157836 : Forces 17 181 18 [1,3,8,17,14,10,0,9,0,13,6,0,15,16,5,2] [] Required := by
  refine collision 3 5 12 14 31 ?_
  decide +kernel

theorem step157837 : Forces 17 181 18 [1,3,8,0,14,10,17,9,0,13,6,0,15,16,5,2] [] Required := by
  refine collision 5 8 12 15 36 ?_
  decide +kernel

theorem step157838 : Forces 17 181 18 [1,3,8,0,14,10,0,9,17,13,6,0,15,16,5,2] [] Required := by
  refine collision 8 11 12 15 36 ?_
  decide +kernel

theorem step157839 : Forces 17 181 18 [1,3,8,0,14,10,0,9,0,13,6,17,15,16,5,2] [] Required := by
  refine collision 10 12 13 16 23 ?_
  decide +kernel

theorem step132325 : Forces 17 181 17 [1,3,8,0,14,10,0,9,0,13,6,0,15,16,5,2] [] Required := by
  refine splitGap ?_ step157835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157836⟩, True.intro⟩, True.intro⟩, step157837⟩, True.intro⟩, step157838⟩, True.intro⟩, True.intro⟩, step157839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104697 : Forces 17 181 16 [1,3,8,0,14,10,0,9,0,13,6,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step132320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132321⟩, True.intro⟩, True.intro⟩, step132322⟩, True.intro⟩, step132323⟩, True.intro⟩, True.intro⟩, step132324⟩, True.intro⟩, step132325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104698 : Forces 17 181 16 [1,3,8,0,14,10,0,9,0,13,6,0,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step84476 : Forces 17 181 15 [1,3,8,0,14,10,0,9,0,13,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step104692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104693⟩, True.intro⟩, True.intro⟩, step104694⟩, True.intro⟩, step104695⟩, True.intro⟩, True.intro⟩, step104696⟩, step104697⟩, step104698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104699 : Forces 17 181 16 [1,3,8,0,0,10,14,9,0,13,6,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a05a4e29262678c41862083102),(4,p 0x86185062c6b1464b4a05a4e29262278c41862083102),(12,p 0x86184e62c6b1464b4a0524e25262278c41852082902),(8,p 0x430b66316318a2e525025271e58841842082102),(4,p 0x42db2631629291a2108),(2,p 0x10b663182529162108)] ?_
  decide +kernel

theorem step104700 : Forces 17 181 16 [1,3,8,15,0,10,14,9,0,13,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step104701 : Forces 17 181 16 [1,3,8,0,15,10,14,9,0,13,6,0,0,0,5,2] [] Required := by
  refine priced 10007 [(504,p 0x430c28316398a3662502d2716930949488e41872083902),(72,p 0x10c2d9ac58c628b96940949c68a41852082902),(791,p 0x10b6c98c5894a42108),(647,p 0x74d6b44a52)] ?_
  decide +kernel

theorem step104702 : Forces 17 181 16 [1,3,8,0,0,10,14,9,15,13,6,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step104703 : Forces 17 181 16 [1,3,8,0,0,10,14,9,0,13,6,15,0,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x430a0d6106ac83546cd4a0624e2d262688e41872083902),(1,p 0x430a0d6106ac83546cc4a0624e2d262688e41872083902),(1,p 0x42e9ad61525281a48841842082102),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step132326 : Forces 17 181 17 [1,3,8,0,0,10,14,9,0,13,6,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step132327 : Forces 17 181 17 [1,3,8,16,0,10,14,9,0,13,6,0,15,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step157840 : Forces 17 181 18 [1,3,8,0,16,10,14,9,0,13,6,0,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step157841 : Forces 17 181 18 [1,3,8,17,16,10,14,9,0,13,6,0,15,0,5,2] [] Required := by
  refine collision 3 5 5 8 33 ?_
  decide +kernel

theorem step157842 : Forces 17 181 18 [1,3,8,0,16,10,14,9,17,13,6,0,15,0,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step157843 : Forces 17 181 18 [1,3,8,0,16,10,14,9,0,13,6,17,15,0,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step157844 : Forces 17 181 18 [1,3,8,0,16,10,14,9,0,13,6,0,15,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step132328 : Forces 17 181 17 [1,3,8,0,16,10,14,9,0,13,6,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step157840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157842⟩, True.intro⟩, True.intro⟩, step157843⟩, True.intro⟩, step157844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132329 : Forces 17 181 17 [1,3,8,0,0,10,14,9,16,13,6,0,15,0,5,2] [] Required := by
  refine priced 10005 [(182,p 0x8507350a0c58e6286b1231882688e41872083902),(182,p 0x8507350a0c58d628631231882678c41862083102),(909,p 0x2141cd366b16318a1e58841842082102)] ?_
  decide +kernel

theorem step132330 : Forces 17 181 17 [1,3,8,0,0,10,14,9,0,13,6,16,15,0,5,2] [] Required := by
  refine priced 9996 [(444,p 0x2141cd20e61072c83946cc4a05a4e2d262688e41872083902),(445,p 0x2141cd2e525025271e58841842082102),(222,p 0x839c2529162108)] ?_
  decide +kernel

theorem step132331 : Forces 17 181 17 [1,3,8,0,0,10,14,9,0,13,6,0,15,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step104704 : Forces 17 181 16 [1,3,8,0,0,10,14,9,0,13,6,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step132326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132327⟩, step132328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132329⟩, True.intro⟩, True.intro⟩, step132330⟩, True.intro⟩, step132331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104705 : Forces 17 181 16 [1,3,8,0,0,10,14,9,0,13,6,0,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182529162108)] ?_
  decide +kernel

theorem step84477 : Forces 17 181 15 [1,3,8,0,0,10,14,9,0,13,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step104699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104700⟩, step104701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104702⟩, True.intro⟩, True.intro⟩, step104703⟩, step104704⟩, step104705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84478 : Forces 17 181 15 [1,3,8,0,0,10,0,9,14,13,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0x86185062c6b14318918c41728e62678c41862083102),(124,p 0x86185062c6b14318918c41728e62278c41862083102),(123,p 0x2185b358b18c51320e61e68a41852082902),(432,p 0x2185b358b18c51320e61e58841842082102),(62,p 0x42db263164473986922106),(185,p 0x10b663181ce71a2108)] ?_
  decide +kernel

theorem step84479 : Forces 17 181 15 [1,3,8,0,0,10,0,9,0,13,6,14,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(370,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step104706 : Forces 17 181 16 [1,3,8,0,0,10,0,9,0,13,6,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step104707 : Forces 17 181 16 [1,3,8,15,0,10,0,9,0,13,6,0,14,0,5,2] [] Required := by
  refine priced 10002 [(118,p 0x42839a85062c73146cc4a0b9473111ca40c51862883142),(353,p 0x42839a85062c6b1464b4a0b9473111ca40c51862883142),(294,p 0x42839a6cd62c63145cb4a0990730f18a40c51852882942),(411,p 0x850734d9ac58c628b94941120e61a2948)] ?_
  decide +kernel

theorem step132332 : Forces 17 181 17 [1,3,8,0,15,10,0,9,0,13,6,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step132333 : Forces 17 181 17 [1,3,8,16,15,10,0,9,0,13,6,0,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step132334 : Forces 17 181 17 [1,3,8,0,15,10,16,9,0,13,6,0,14,0,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step132335 : Forces 17 181 17 [1,3,8,0,15,10,0,9,16,13,6,0,14,0,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step132336 : Forces 17 181 17 [1,3,8,0,15,10,0,9,0,13,6,16,14,0,5,2] [] Required := by
  refine priced 9998 [(385,p 0x2141cd20e61072c73946cc4a0b94730839478c41862083102),(384,p 0x2141cd20e61072c739464c4a0b92730839478c41862083102)] ?_
  decide +kernel

theorem step157845 : Forces 17 181 18 [1,3,8,0,15,10,0,9,0,13,6,0,14,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step157846 : Forces 17 181 18 [1,3,8,17,15,10,0,9,0,13,6,0,14,16,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step172596 : Forces 17 181 19 [1,3,8,0,15,10,17,9,0,13,6,0,14,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x428316358a3262502d2714930949478c41862083102),(4,p 0x21418b1ac5192d2816938a49878c41862083102),(12,p 0x21398b1ac5192d2814938949878c41852082902),(8,p 0xd98c58c628b94940949c58841842082102),(4,p 0xc98c58a4a42108),(2,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step172597 : Forces 17 181 19 [1,3,8,18,15,10,17,9,0,13,6,0,14,16,5,2] [] Required := by
  refine collision 0 4 12 14 30 ?_
  decide +kernel

theorem step172598 : Forces 17 181 19 [1,3,8,0,15,10,17,9,18,13,6,0,14,16,5,2] [] Required := by
  refine collision 8 11 12 16 37 ?_
  decide +kernel

theorem step172599 : Forces 17 181 19 [1,3,8,0,15,10,17,9,0,13,6,18,14,16,5,2] [] Required := by
  refine collision 9 12 12 16 37 ?_
  decide +kernel

theorem step157847 : Forces 17 181 18 [1,3,8,0,15,10,17,9,0,13,6,0,14,16,5,2] [] Required := by
  refine splitGap ?_ step172596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172598⟩, True.intro⟩, True.intro⟩, step172599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157848 : Forces 17 181 18 [1,3,8,0,15,10,0,9,17,13,6,0,14,16,5,2] [] Required := by
  refine collision 8 10 12 14 30 ?_
  decide +kernel

theorem step157849 : Forces 17 181 18 [1,3,8,0,15,10,0,9,0,13,6,17,14,16,5,2] [] Required := by
  refine collision 10 12 13 16 23 ?_
  decide +kernel

theorem step132337 : Forces 17 181 17 [1,3,8,0,15,10,0,9,0,13,6,0,14,16,5,2] [] Required := by
  refine splitGap ?_ step157845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157846⟩, True.intro⟩, True.intro⟩, step157847⟩, True.intro⟩, step157848⟩, True.intro⟩, True.intro⟩, step157849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104708 : Forces 17 181 16 [1,3,8,0,15,10,0,9,0,13,6,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step132332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132333⟩, True.intro⟩, True.intro⟩, step132334⟩, True.intro⟩, step132335⟩, True.intro⟩, True.intro⟩, step132336⟩, True.intro⟩, step132337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132338 : Forces 17 181 17 [1,3,8,0,0,10,15,9,0,13,6,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step132339 : Forces 17 181 17 [1,3,8,16,0,10,15,9,0,13,6,0,14,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step157850 : Forces 17 181 18 [1,3,8,0,16,10,15,9,0,13,6,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step157851 : Forces 17 181 18 [1,3,8,17,16,10,15,9,0,13,6,0,14,0,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step157852 : Forces 17 181 18 [1,3,8,0,16,10,15,9,17,13,6,0,14,0,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step157853 : Forces 17 181 18 [1,3,8,0,16,10,15,9,0,13,6,17,14,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step157854 : Forces 17 181 18 [1,3,8,0,16,10,15,9,0,13,6,0,14,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step132340 : Forces 17 181 17 [1,3,8,0,16,10,15,9,0,13,6,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step157850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157852⟩, True.intro⟩, True.intro⟩, step157853⟩, True.intro⟩, step157854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132341 : Forces 17 181 17 [1,3,8,0,0,10,15,9,16,13,6,0,14,0,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step132342 : Forces 17 181 17 [1,3,8,0,0,10,15,9,0,13,6,16,14,0,5,2] [] Required := by
  refine priced 38 [(2,p 0x2141cd20e61072c73946cc4a05a4e29262278c41862083102),(1,p 0x10a0e690730839664b4a0524e25262268c41862083102)] ?_
  decide +kernel

theorem step132343 : Forces 17 181 17 [1,3,8,0,0,10,15,9,0,13,6,0,14,16,5,2] [] Required := by
  refine priced 10 [(1,p 0x366b16318a2e525025271e58841842082102),(1,p 0x1b358b18c51725281e58841842082102)] ?_
  decide +kernel

theorem step104709 : Forces 17 181 16 [1,3,8,0,0,10,15,9,0,13,6,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step132338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132339⟩, step132340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132341⟩, True.intro⟩, True.intro⟩, step132342⟩, True.intro⟩, step132343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104710 : Forces 17 181 16 [1,3,8,0,0,10,0,9,15,13,6,0,14,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x42839a85062c6b14318918c41728e62278c41862083102),(104,p 0x10a0e69b358b18c51320e61e68a41852082902),(729,p 0x10a0e69b358b18c51320e61e58841842082102)] ?_
  decide +kernel

theorem step104711 : Forces 17 181 16 [1,3,8,0,0,10,0,9,0,13,6,15,14,0,5,2] [] Required := by
  refine priced 38 [(1,p 0x42839a41cc20e58e728d98941728e62278c41862083102),(1,p 0x42839a41cc20e58e728c98941728e62278c41862083102),(1,p 0x2141cd20e61072cc96941724e62268c41862083102)] ?_
  decide +kernel

theorem step104712 : Forces 17 181 16 [1,3,8,0,0,10,0,9,0,13,6,0,14,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step84480 : Forces 17 181 15 [1,3,8,0,0,10,0,9,0,13,6,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step104706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104707⟩, step104708⟩, True.intro⟩, step104709⟩, True.intro⟩, step104710⟩, True.intro⟩, True.intro⟩, step104711⟩, True.intro⟩, step104712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84481 : Forces 17 181 15 [1,3,8,0,0,10,0,9,0,13,6,0,0,14,5,2] [] Required := by
  refine collision 9 11 13 15 19 ?_
  decide +kernel

theorem step68008 : Forces 17 181 14 [1,3,8,0,0,10,0,9,0,13,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step84474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84475⟩, step84476⟩, True.intro⟩, step84477⟩, True.intro⟩, step84478⟩, True.intro⟩, True.intro⟩, step84479⟩, step84480⟩, step84481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68009 : Forces 17 181 14 [1,3,8,0,0,10,0,9,0,0,6,13,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x10c2835841ab36c98941728e62278c41862083102),(370,p 0x2135ad2a4a521ce7162108)] ?_
  decide +kernel

theorem step84482 : Forces 17 181 15 [1,3,8,0,0,10,0,9,0,0,6,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b36c98941728e62678c41862083102),(4,p 0x10a0e6a1418b36c96941728e62278c41862083102),(12,p 0x10a0e6a1398b36c96941524e62278c41852082902),(8,p 0x10a0e69b318b32b94941320e61e58841842082102),(4,p 0x839c64c62cb9494911ce61a2108),(2,p 0x839c318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step84483 : Forces 17 181 15 [1,3,8,14,0,10,0,9,0,0,6,0,13,0,5,2] [] Required := by
  refine priced 10002 [(625,p 0x8507350a0c59b64b4a0b9473111ca40c51862883142),(104,p 0x850734d9ac5995cb4a0990730d18a40a51852882942),(104,p 0x2141cd366b166572d282641cc3462902946),(209,p 0x10a0e69b358b2eb94941120e61a2948)] ?_
  decide +kernel

theorem step84484 : Forces 17 181 15 [1,3,8,0,14,10,0,9,0,0,6,0,13,0,5,2] [] Required := by
  refine priced 10003 [(225,p 0x8507350a0c59b64c4a0b94730939478c41862083102),(505,p 0x8507350a0c59b64b4a0b92730839478c41862083102),(57,p 0x850734d9ac5995cb4a0990730839468a41852082902),(898,p 0x739c5494a439ce),(225,p 0xa52839ce)] ?_
  decide +kernel

theorem step104713 : Forces 17 181 16 [1,3,8,0,0,10,14,9,0,0,6,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b64c4a05a4e29262678c41862083102),(4,p 0x8507350a0c59b64b4a05a4e29262278c41862083102),(12,p 0x85073509cc59b64b4a0524e25262278c41852082902),(8,p 0x42839a6cc62ccae525025271e58841842082102),(4,p 0x10738c98c59729291a2108),(2,p 0x41ce18c6152529162108)] ?_
  decide +kernel

theorem step104714 : Forces 17 181 16 [1,3,8,15,0,10,14,9,0,0,6,0,13,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step132344 : Forces 17 181 17 [1,3,8,0,15,10,14,9,0,0,6,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cdb262502d2714930949478c41862083102),(4,p 0x2141cd4283166d92d2816938a49878c41862083102),(12,p 0x2141cd4273166d92d2814938949878c41852082902),(8,p 0x10a0e69b318b32b94940949c58841842082102),(4,p 0x41ce3263165ca4a42108),(2,p 0x1073863185494a42108)] ?_
  decide +kernel

theorem step132345 : Forces 17 181 17 [1,3,8,16,15,10,14,9,0,0,6,0,13,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step132346 : Forces 17 181 17 [1,3,8,0,15,10,14,9,16,0,6,0,13,0,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step157855 : Forces 17 181 18 [1,3,8,0,15,10,14,9,0,16,6,0,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step157856 : Forces 17 181 18 [1,3,8,17,15,10,14,9,0,16,6,0,13,0,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step157857 : Forces 17 181 18 [1,3,8,0,15,10,14,9,17,16,6,0,13,0,5,2] [] Required := by
  refine collision 4 7 8 11 39 ?_
  decide +kernel

theorem step157858 : Forces 17 181 18 [1,3,8,0,15,10,14,9,0,16,6,17,13,0,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step157859 : Forces 17 181 18 [1,3,8,0,15,10,14,9,0,16,6,0,13,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step132347 : Forces 17 181 17 [1,3,8,0,15,10,14,9,0,16,6,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step157855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157857⟩, True.intro⟩, True.intro⟩, step157858⟩, True.intro⟩, step157859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132348 : Forces 17 181 17 [1,3,8,0,15,10,14,9,0,0,6,16,13,0,5,2] [] Required := by
  refine priced 10006 [(233,p 0x2141cd20e61072ceb662502d2714930949488e41872083902),(465,p 0x10a0e69073083966d92d2816938949878c41862083102),(1395,p 0x39ce2a4a52)] ?_
  decide +kernel

theorem step132349 : Forces 17 181 17 [1,3,8,0,15,10,14,9,0,0,6,0,13,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step104715 : Forces 17 181 16 [1,3,8,0,15,10,14,9,0,0,6,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step132344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132346⟩, step132347⟩, True.intro⟩, step132348⟩, True.intro⟩, step132349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104716 : Forces 17 181 16 [1,3,8,0,0,10,14,9,15,0,6,0,13,0,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step132350 : Forces 17 181 17 [1,3,8,0,0,10,14,9,0,15,6,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step132351 : Forces 17 181 17 [1,3,8,16,0,10,14,9,0,15,6,0,13,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step157860 : Forces 17 181 18 [1,3,8,0,16,10,14,9,0,15,6,0,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step157861 : Forces 17 181 18 [1,3,8,17,16,10,14,9,0,15,6,0,13,0,5,2] [] Required := by
  refine collision 3 5 5 8 33 ?_
  decide +kernel

theorem step157862 : Forces 17 181 18 [1,3,8,0,16,10,14,9,17,15,6,0,13,0,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step157863 : Forces 17 181 18 [1,3,8,0,16,10,14,9,0,15,6,17,13,0,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step157864 : Forces 17 181 18 [1,3,8,0,16,10,14,9,0,15,6,0,13,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step132352 : Forces 17 181 17 [1,3,8,0,16,10,14,9,0,15,6,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step157860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157862⟩, True.intro⟩, True.intro⟩, step157863⟩, True.intro⟩, step157864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132353 : Forces 17 181 17 [1,3,8,0,0,10,14,9,16,15,6,0,13,0,5,2] [] Required := by
  refine priced 10005 [(182,p 0x8507350a0c58e6286b1231882688e41872083902),(182,p 0x8507350a0c58d628631231882678c41862083102),(909,p 0x2141cd366b16318a1e58841842082102)] ?_
  decide +kernel

theorem step132354 : Forces 17 181 17 [1,3,8,0,0,10,14,9,0,15,6,16,13,0,5,2] [] Required := by
  refine priced 38 [(2,p 0x2141cd20e61072c73946cc4a05a4e29262278c41862083102),(1,p 0x10a0e690730839664b4a0524e25262268c41862083102)] ?_
  decide +kernel

theorem step132355 : Forces 17 181 17 [1,3,8,0,0,10,14,9,0,15,6,0,13,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step104717 : Forces 17 181 16 [1,3,8,0,0,10,14,9,0,15,6,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step132350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132351⟩, step132352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132353⟩, True.intro⟩, True.intro⟩, step132354⟩, True.intro⟩, step132355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104718 : Forces 17 181 16 [1,3,8,0,0,10,14,9,0,0,6,15,13,0,5,2] [] Required := by
  refine priced 10003 [(222,p 0x42839a41cc20e59b64c4a05a4e29262678c41862083102),(445,p 0x42839a41cc20e59b64c4a05a4e25262278c41862083102),(222,p 0x850734cae525025271e58841842082102),(222,p 0x20e7172529162108)] ?_
  decide +kernel

theorem step104719 : Forces 17 181 16 [1,3,8,0,0,10,14,9,0,0,6,0,13,15,5,2] [] Required := by
  refine collision 5 8 12 15 33 ?_
  decide +kernel

theorem step84485 : Forces 17 181 15 [1,3,8,0,0,10,14,9,0,0,6,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step104713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104714⟩, step104715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104716⟩, step104717⟩, True.intro⟩, step104718⟩, True.intro⟩, step104719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104720 : Forces 17 181 16 [1,3,8,0,0,10,0,9,14,0,6,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b314918a41728e62678c41862083102),(4,p 0x8507350a0c59b314916a41728e62278c41862083102),(12,p 0x85073509cc59b314916a41524e62278c41852082902),(8,p 0x850734d98c5992d4914a41320e61e58841842082102),(4,p 0x839c64c62cb94a4911ce61a2108),(2,p 0x20e70c63052941ce7162108)] ?_
  decide +kernel

theorem step104721 : Forces 17 181 16 [1,3,8,15,0,10,0,9,14,0,6,0,13,0,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step132356 : Forces 17 181 17 [1,3,8,0,15,10,0,9,14,0,6,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a48c520b94730939478c41862083102),(4,p 0x42839a85062cd98a48b520b94730839478c41862083102),(12,p 0x42839a84e62cd98a48b520a92730839478c41852082902),(8,p 0x42839a6cc62cc96a48a520990730739458841842082102),(4,p 0x20e719318b2e52924473982108),(2,p 0x839c318c14a50739c2108)] ?_
  decide +kernel

theorem step132357 : Forces 17 181 17 [1,3,8,16,15,10,0,9,14,0,6,0,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a48c520b94730939439c8),(4,p 0x42839a85062cd98a48b520b94730839439c8),(12,p 0x42839a84e62cd98a48b520a92730839439c8),(8,p 0x2141cd36631664b52452904c839839ca),(4,p 0x10738c98c59729492239cc),(2,p 0x41ce18c60a52839ce)] ?_
  decide +kernel

theorem step132358 : Forces 17 181 17 [1,3,8,0,15,10,16,9,14,0,6,0,13,0,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step132359 : Forces 17 181 17 [1,3,8,0,15,10,0,9,14,16,6,0,13,0,5,2] [] Required := by
  refine priced 10004 [(656,p 0x2141cd428316358a18c48c620b94730939478c41862083102),(164,p 0x850734d9ac58c628990730739468a41852082902),(491,p 0xe73839ce)] ?_
  decide +kernel

theorem step132360 : Forces 17 181 17 [1,3,8,0,15,10,0,9,14,0,6,16,13,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141cd20e61072cd98a48c520b94730939478c41862083102)] ?_
  decide +kernel

theorem step132361 : Forces 17 181 17 [1,3,8,0,15,10,0,9,14,0,6,0,13,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step104722 : Forces 17 181 16 [1,3,8,0,15,10,0,9,14,0,6,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step132356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132357⟩, True.intro⟩, True.intro⟩, step132358⟩, True.intro⟩, True.intro⟩, step132359⟩, True.intro⟩, step132360⟩, True.intro⟩, step132361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104723 : Forces 17 181 16 [1,3,8,0,0,10,15,9,14,0,6,0,13,0,5,2] [] Required := by
  refine priced 9997 [(236,p 0x42839a85062cd98a48c5205a8e29462678c41862083102),(236,p 0x2141cd4283166cc5245a902d472678c41862083102),(79,p 0x10a0e69d358b325a922d482268a41852082902),(630,p 0x10a0e69b358b325a9229481e58841842082102)] ?_
  decide +kernel

theorem step104724 : Forces 17 181 16 [1,3,8,0,0,10,0,9,14,15,6,0,13,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x42839a85062c6b14318918c41728e62278c41862083102),(104,p 0x10a0e69b358b18c51320e61e68a41852082902),(729,p 0x10a0e69b358b18c51320e61e58841842082102)] ?_
  decide +kernel

theorem step104725 : Forces 17 181 16 [1,3,8,0,0,10,0,9,14,0,6,15,13,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0x42839a41cc20e59b314918a41728e62678c41862083102),(322,p 0x42839a41cc20e59b314916a41728e62278c41862083102),(323,p 0x10a0e6992d4914a41320e61e58841842082102)] ?_
  decide +kernel

theorem step104726 : Forces 17 181 16 [1,3,8,0,0,10,0,9,14,0,6,0,13,15,5,2] [] Required := by
  refine priced 10001 [(513,p 0x10a0c59b314916a41524e62268c41862083102),(256,p 0xd9ac5992d4914a41320e61e58841842082102),(513,p 0xd9ac5972d4914a41320e61e58841842082102),(769,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step84486 : Forces 17 181 15 [1,3,8,0,0,10,0,9,14,0,6,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step104720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104721⟩, step104722⟩, True.intro⟩, step104723⟩, True.intro⟩, True.intro⟩, step104724⟩, True.intro⟩, step104725⟩, True.intro⟩, step104726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104727 : Forces 17 181 16 [1,3,8,0,0,10,0,9,0,14,6,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step104728 : Forces 17 181 16 [1,3,8,15,0,10,0,9,0,14,6,0,13,0,5,2] [] Required := by
  refine priced 10002 [(118,p 0x42839a85062c73146cc4a0b9473111ca40c51862883142),(353,p 0x42839a85062c6b1464b4a0b9473111ca40c51862883142),(294,p 0x42839a6cd62c63145cb4a0990730f18a40c51852882942),(411,p 0x850734d9ac58c628b94941120e61a2948)] ?_
  decide +kernel

theorem step132362 : Forces 17 181 17 [1,3,8,0,15,10,0,9,0,14,6,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step132363 : Forces 17 181 17 [1,3,8,16,15,10,0,9,0,14,6,0,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step132364 : Forces 17 181 17 [1,3,8,0,15,10,16,9,0,14,6,0,13,0,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step132365 : Forces 17 181 17 [1,3,8,0,15,10,0,9,16,14,6,0,13,0,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step132366 : Forces 17 181 17 [1,3,8,0,15,10,0,9,0,14,6,16,13,0,5,2] [] Required := by
  refine priced 9998 [(385,p 0x2141cd20e61072c73946cc4a0b94730839478c41862083102),(384,p 0x2141cd20e61072c739464c4a0b92730839478c41862083102)] ?_
  decide +kernel

theorem step157865 : Forces 17 181 18 [1,3,8,0,15,10,0,9,0,14,6,0,13,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step157866 : Forces 17 181 18 [1,3,8,17,15,10,0,9,0,14,6,0,13,16,5,2] [] Required := by
  refine collision 0 4 12 14 29 ?_
  decide +kernel

theorem step157867 : Forces 17 181 18 [1,3,8,0,15,10,17,9,0,14,6,0,13,16,5,2] [] Required := by
  refine collision 5 8 12 16 36 ?_
  decide +kernel

theorem step172600 : Forces 17 181 19 [1,3,8,0,15,10,0,9,17,14,6,0,13,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x428316358a18c48c620b94730939478c41862083102),(4,p 0x21418b1ac50c624b94730839478c41862083102),(12,p 0x21398b1ac50c624a92730839478c41852082902),(8,p 0xd98c58c628990730739458841842082102),(4,p 0x3263164473982108),(2,p 0x18c60739c2108)] ?_
  decide +kernel

theorem step172601 : Forces 17 181 19 [1,3,8,18,15,10,0,9,17,14,6,0,13,16,5,2] [] Required := by
  refine collision 1 4 12 14 29 ?_
  decide +kernel

theorem step172602 : Forces 17 181 19 [1,3,8,0,15,10,18,9,17,14,6,0,13,16,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step172603 : Forces 17 181 19 [1,3,8,0,15,10,0,9,17,14,6,18,13,16,5,2] [] Required := by
  refine collision 8 10 11 13 31 ?_
  decide +kernel

theorem step157868 : Forces 17 181 18 [1,3,8,0,15,10,0,9,17,14,6,0,13,16,5,2] [] Required := by
  refine splitGap ?_ step172600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172601⟩, True.intro⟩, True.intro⟩, step172602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157869 : Forces 17 181 18 [1,3,8,0,15,10,0,9,0,14,6,17,13,16,5,2] [] Required := by
  refine collision 10 12 13 16 23 ?_
  decide +kernel

theorem step132367 : Forces 17 181 17 [1,3,8,0,15,10,0,9,0,14,6,0,13,16,5,2] [] Required := by
  refine splitGap ?_ step157865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157866⟩, True.intro⟩, True.intro⟩, step157867⟩, True.intro⟩, step157868⟩, True.intro⟩, True.intro⟩, step157869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104729 : Forces 17 181 16 [1,3,8,0,15,10,0,9,0,14,6,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step132362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132363⟩, True.intro⟩, True.intro⟩, step132364⟩, True.intro⟩, step132365⟩, True.intro⟩, True.intro⟩, step132366⟩, True.intro⟩, step132367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132368 : Forces 17 181 17 [1,3,8,0,0,10,15,9,0,14,6,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step132369 : Forces 17 181 17 [1,3,8,16,0,10,15,9,0,14,6,0,13,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step157870 : Forces 17 181 18 [1,3,8,0,16,10,15,9,0,14,6,0,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step157871 : Forces 17 181 18 [1,3,8,17,16,10,15,9,0,14,6,0,13,0,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step157872 : Forces 17 181 18 [1,3,8,0,16,10,15,9,17,14,6,0,13,0,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step157873 : Forces 17 181 18 [1,3,8,0,16,10,15,9,0,14,6,17,13,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step157874 : Forces 17 181 18 [1,3,8,0,16,10,15,9,0,14,6,0,13,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step132370 : Forces 17 181 17 [1,3,8,0,16,10,15,9,0,14,6,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step157870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157872⟩, True.intro⟩, True.intro⟩, step157873⟩, True.intro⟩, step157874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132371 : Forces 17 181 17 [1,3,8,0,0,10,15,9,16,14,6,0,13,0,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step132372 : Forces 17 181 17 [1,3,8,0,0,10,15,9,0,14,6,16,13,0,5,2] [] Required := by
  refine priced 38 [(2,p 0x2141cd20e61072c73946cc4a05a4e29262278c41862083102),(1,p 0x10a0e690730839664b4a0524e25262268c41862083102)] ?_
  decide +kernel

theorem step132373 : Forces 17 181 17 [1,3,8,0,0,10,15,9,0,14,6,0,13,16,5,2] [] Required := by
  refine collision 5 8 12 15 34 ?_
  decide +kernel

theorem step104730 : Forces 17 181 16 [1,3,8,0,0,10,15,9,0,14,6,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step132368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132369⟩, step132370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132371⟩, True.intro⟩, True.intro⟩, step132372⟩, True.intro⟩, step132373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104731 : Forces 17 181 16 [1,3,8,0,0,10,0,9,15,14,6,0,13,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x42839a85062c6b14318918c41728e62278c41862083102),(104,p 0x10a0e69b358b18c51320e61e68a41852082902),(729,p 0x10a0e69b358b18c51320e61e58841842082102)] ?_
  decide +kernel

theorem step104732 : Forces 17 181 16 [1,3,8,0,0,10,0,9,0,14,6,15,13,0,5,2] [] Required := by
  refine priced 38 [(1,p 0x42839a41cc20e58e728d98941728e62278c41862083102),(1,p 0x42839a41cc20e58e728c98941728e62278c41862083102),(1,p 0x2141cd20e61072cc96941724e62268c41862083102)] ?_
  decide +kernel

theorem step104733 : Forces 17 181 16 [1,3,8,0,0,10,0,9,0,14,6,0,13,15,5,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step84487 : Forces 17 181 15 [1,3,8,0,0,10,0,9,0,14,6,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step104727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104728⟩, step104729⟩, True.intro⟩, step104730⟩, True.intro⟩, step104731⟩, True.intro⟩, True.intro⟩, step104732⟩, True.intro⟩, step104733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84488 : Forces 17 181 15 [1,3,8,0,0,10,0,9,0,0,6,14,13,0,5,2] [] Required := by
  refine priced 294 [(2,p 0x850734839841cb42d98941728e62678c41862083102),(10,p 0x850734839841cb36c98941728e62678c41862083102),(8,p 0x850734839841cb36c96941728e62278c41862083102),(1,p 0x850734839841cb36c96941524e62268c41852082902),(6,p 0x2141cd32a92941120e61a48841842082102)] ?_
  decide +kernel

theorem step84489 : Forces 17 181 15 [1,3,8,0,0,10,0,9,0,0,6,0,13,14,5,2] [] Required := by
  refine priced 10004 [(556,p 0x21418b36c96941724e62278c41862083102),(555,p 0x1b358b32b94941320e61e58841842082102),(556,p 0xa92948739c294a)] ?_
  decide +kernel

theorem step68010 : Forces 17 181 14 [1,3,8,0,0,10,0,9,0,0,6,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step84482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84483⟩, step84484⟩, True.intro⟩, step84485⟩, True.intro⟩, step84486⟩, step84487⟩, True.intro⟩, step84488⟩, True.intro⟩, step84489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68011 : Forces 17 181 14 [1,3,8,0,0,10,0,9,0,0,6,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2a4a521ce7162108)] ?_
  decide +kernel

end Pure17L181
