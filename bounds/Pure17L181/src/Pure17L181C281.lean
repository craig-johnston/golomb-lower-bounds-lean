import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step60690 : Forces 17 181 14 [1,3,8,0,0,6,0,0,0,10,9,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x21861418b1ac51965728e62678c41862083102),(4,p 0x21861418b1ac5195d728e62278c41862083102),(12,p 0x21861398b1ac5195d524e62278c41852082902),(8,p 0x2185b318b18c51755320e61e58841842082102),(4,p 0x10b6c98c5954511ce61a2108),(2,p 0x10b663184d11ce7162108)] ?_
  decide +kernel

theorem step60691 : Forces 17 181 14 [1,3,8,13,0,6,0,0,0,10,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10c30a0c58d628caeb9473111ca40c51862883142),(666,p 0x42db26316551447398314a)] ?_
  decide +kernel

theorem step60692 : Forces 17 181 14 [1,3,8,0,13,6,0,0,0,10,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step60693 : Forces 17 181 14 [1,3,8,0,0,6,13,0,0,10,9,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step77472 : Forces 17 181 15 [1,3,8,0,0,6,0,13,0,10,9,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941728e62678c41862083102),(4,p 0x10c30a0c58d628c96941728e62278c41862083102),(12,p 0x10c309cc58d628c96941524e62278c41852082902),(8,p 0x10c2d98c58c628b94941320e61e58841842082102),(4,p 0x216d9318b1494911ce61a2108),(2,p 0x216cc6304a521ce7162108)] ?_
  decide +kernel

theorem step77473 : Forces 17 181 15 [1,3,8,14,0,6,0,13,0,10,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x86184d62c6b1464b4a0a92730f18a40c51862883142),(666,p 0x216db318b2a4a50448398314a),(667,p 0x85b64c62c5252447398314a)] ?_
  decide +kernel

theorem step77474 : Forces 17 181 15 [1,3,8,0,14,6,0,13,0,10,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(482,p 0x86185062c6b1464c4a0b94730939478c41862083102),(120,p 0x86184e62c6b1464b4a0a94730939478c41862083102),(121,p 0x86184e62c6b1464b4a0a92730839478c41862083102),(482,p 0x216cc6304a523c73982108),(120,p 0x85b318c12948739c2108)] ?_
  decide +kernel

theorem step77475 : Forces 17 181 15 [1,3,8,0,0,6,14,13,0,10,9,0,0,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x86185062c83146cc4a05a4e2d262688e41872083902),(277,p 0x430b66316318a2e525025271e58841842082102),(278,p 0x2185b318b18c51729281e58841842082102),(139,p 0x42db2631629291a2108)] ?_
  decide +kernel

theorem step96809 : Forces 17 181 16 [1,3,8,0,0,6,0,13,14,10,9,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b14318918c41728e62678c41862083102),(4,p 0x430c28316358a18c49728e62278c41862083102),(12,p 0x430c27316358a18c49524e62278c41852082902),(8,p 0x2185b318b18c51320e61e58841842082102),(4,p 0x10b6c98c5911ce61a2108),(2,p 0x10b663181ce7162108)] ?_
  decide +kernel

theorem step96810 : Forces 17 181 16 [1,3,8,15,0,6,0,13,14,10,9,0,0,0,5,2] [] Required := by
  refine collision 0 4 7 9 27 ?_
  decide +kernel

theorem step96811 : Forces 17 181 16 [1,3,8,0,15,6,0,13,14,10,9,0,0,0,5,2] [] Required := by
  refine priced 10004 [(541,p 0x430c28316358a18c48c620b94730939478c41862083102),(180,p 0x21861358b1ac50c624b94730839478c41862083102),(180,p 0x10b663183c73982108),(450,p 0x42d98c60739c2108)] ?_
  decide +kernel

theorem step96812 : Forces 17 181 16 [1,3,8,0,0,6,15,13,14,10,9,0,0,0,5,2] [] Required := by
  refine priced 9997 [(134,p 0x10c30a0c58e6286b1231882a88e41872083902),(312,p 0x10c30a0c58e6286b1231882678e41862083102),(611,p 0x430b66316318a1e58841842082102),(44,p 0x42eb66316318a1a48841842082102),(119,p 0x216d9318b1a2108)] ?_
  decide +kernel

theorem step96813 : Forces 17 181 16 [1,3,8,0,0,6,0,13,14,10,9,15,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step122127 : Forces 17 181 17 [1,3,8,0,0,6,0,13,14,10,9,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b14318918c41728e62678c41862083102),(4,p 0x2141cd428316358a18c49728e62278c41862083102),(12,p 0x2141cd427316358a18c49524e62278c41852082902),(8,p 0x10a0e69b318b18c51320e61e58841842082102),(4,p 0x10738c98c5911ce61a2108),(2,p 0x1073863181ce7162108)] ?_
  decide +kernel

theorem step122128 : Forces 17 181 17 [1,3,8,16,0,6,0,13,14,10,9,0,15,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step122129 : Forces 17 181 17 [1,3,8,0,16,6,0,13,14,10,9,0,15,0,5,2] [] Required := by
  refine priced 10002 [(62,p 0x2141cd428316398a1ac48c620b96730939488e41872083902),(267,p 0x2141cd428316398a1ac48c620b94730939478c41862083102),(369,p 0x10a0e6a1398b1ac50c624a94730839478c41862083102),(678,p 0x1073863183c73982108)] ?_
  decide +kernel

theorem step122130 : Forces 17 181 17 [1,3,8,0,0,6,16,13,14,10,9,0,15,0,5,2] [] Required := by
  refine priced 9999 [(476,p 0x8507350a0c58d6286b1231882678e41862083102),(635,p 0x2141cd366316318a1e58841842082102),(159,p 0x20e719318b1a2108)] ?_
  decide +kernel

theorem step122131 : Forces 17 181 17 [1,3,8,0,0,6,0,13,14,10,9,16,15,0,5,2] [] Required := by
  refine priced 42 [(2,p 0x850734839841cb1ce5172ce62678c41862083102),(1,p 0x42839a41cc1ce59528e62268c41862083102),(1,p 0x10a0e69120e61a48841842082102)] ?_
  decide +kernel

theorem step122132 : Forces 17 181 17 [1,3,8,0,0,6,0,13,14,10,9,0,15,16,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b318b18c51120e61a58841842082102),(1428,p 0xc98c58f1ce61a2108),(1429,p 0x63181ce71a2108)] ?_
  decide +kernel

theorem step96814 : Forces 17 181 16 [1,3,8,0,0,6,0,13,14,10,9,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step122127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122128⟩, step122129⟩, True.intro⟩, step122130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122131⟩, True.intro⟩, step122132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96815 : Forces 17 181 16 [1,3,8,0,0,6,0,13,14,10,9,0,0,15,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x85b318b18c51120e61a58841842082102),(1428,p 0x36c98c58f1ce61a2108),(1429,p 0x3663181ce71a2108)] ?_
  decide +kernel

theorem step77476 : Forces 17 181 15 [1,3,8,0,0,6,0,13,14,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step96809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96810⟩, step96811⟩, True.intro⟩, step96812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96813⟩, step96814⟩, step96815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77477 : Forces 17 181 15 [1,3,8,0,0,6,0,13,0,10,9,14,0,0,5,2] [] Required := by
  refine priced 9999 [(704,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(141,p 0x2174d6b0a92941120e61a48841842082102),(282,p 0x2135ad1294911ce61a2108),(141,p 0xe9ad6894a439ce)] ?_
  decide +kernel

theorem step96816 : Forces 17 181 16 [1,3,8,0,0,6,0,13,0,10,9,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step96817 : Forces 17 181 16 [1,3,8,15,0,6,0,13,0,10,9,0,14,0,5,2] [] Required := by
  refine priced 5001 [(135,p 0x42839a84e62c6b1464b4a0a9473111ca40c51862883142),(203,p 0x42839a84e62c6b1464b4a0a92731118a40c51862883142),(405,p 0x109ce69b318b2a4a50448398314a),(68,p 0x18c6094a439ce)] ?_
  decide +kernel

theorem step96818 : Forces 17 181 16 [1,3,8,0,15,6,0,13,0,10,9,0,14,0,5,2] [] Required := by
  refine priced 10003 [(566,p 0x42839a84e62c6b1464b4a0a94730839478c41862083102),(189,p 0x42839a84e62c6b1464b4a0a92730839468c41862083102),(188,p 0x20e70c63052523c73982108),(189,p 0x20e70c6304a523c73982108),(1321,p 0x39ce18c6094a439ce)] ?_
  decide +kernel

theorem step96819 : Forces 17 181 16 [1,3,8,0,0,6,15,13,0,10,9,0,14,0,5,2] [] Required := by
  refine priced 49 [(2,p 0x42839a85062c83146cc4a05a4e2d262688e41872083902),(3,p 0x10a0e69b318b18c51729281e58841842082102),(1,p 0x39ce18c6094a4294a)] ?_
  decide +kernel

theorem step122133 : Forces 17 181 17 [1,3,8,0,0,6,0,13,15,10,9,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b14318918c41728e62678c41862083102),(4,p 0x2141cd428316358a18c49728e62278c41862083102),(12,p 0x2141cd427316358a18c49524e62278c41852082902),(8,p 0x10a0e69b318b18c51320e61e58841842082102),(4,p 0x10738c98c5911ce61a2108),(2,p 0x1073863181ce7162108)] ?_
  decide +kernel

theorem step122134 : Forces 17 181 17 [1,3,8,16,0,6,0,13,15,10,9,0,14,0,5,2] [] Required := by
  refine collision 0 4 7 9 28 ?_
  decide +kernel

theorem step151449 : Forces 17 181 18 [1,3,8,0,16,6,0,13,15,10,9,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c48c620b94730939478c41862083102),(4,p 0x10a0e6a1418b1ac50c624b94730839478c41862083102),(12,p 0x10a0e6a1398b1ac50c624a92730839478c41852082902),(8,p 0x850734d98c58c628990730739458841842082102),(4,p 0x41ce3263164473982108),(2,p 0x41ce18c60739c2108)] ?_
  decide +kernel

theorem step151450 : Forces 17 181 18 [1,3,8,17,16,6,0,13,15,10,9,0,14,0,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step151451 : Forces 17 181 18 [1,3,8,0,16,6,17,13,15,10,9,0,14,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x2141cd4283163d8a1ac48c62088e41872083902)] ?_
  decide +kernel

theorem step151452 : Forces 17 181 18 [1,3,8,0,16,6,0,13,15,10,9,17,14,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141cd20e61072cb94730939478c41862083102)] ?_
  decide +kernel

theorem step151453 : Forces 17 181 18 [1,3,8,0,16,6,0,13,15,10,9,0,14,17,5,2] [] Required := by
  refine collision 4 6 13 15 22 ?_
  decide +kernel

theorem step122135 : Forces 17 181 17 [1,3,8,0,16,6,0,13,15,10,9,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step151449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151450⟩, True.intro⟩, True.intro⟩, step151451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151452⟩, True.intro⟩, step151453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151454 : Forces 17 181 18 [1,3,8,0,0,6,16,13,15,10,9,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631231882678c41862083102),(4,p 0x42839a85062c6b1431892278c41862083102),(12,p 0x42839a84e62c6b1431892278c41852082902),(8,p 0x2141cd366316318a1e58841842082102),(4,p 0x20e719318b1a2108),(2,p 0x839c318c162108)] ?_
  decide +kernel

theorem step151455 : Forces 17 181 18 [1,3,8,17,0,6,16,13,15,10,9,0,14,0,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step151456 : Forces 17 181 18 [1,3,8,0,17,6,16,13,15,10,9,0,14,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x2141cd4283163d8a1ac48c62088e41872083902)] ?_
  decide +kernel

theorem step151457 : Forces 17 181 18 [1,3,8,0,0,6,16,13,15,10,9,17,14,0,5,2] [] Required := by
  refine collision 5 9 9 13 50 ?_
  decide +kernel

theorem step151458 : Forces 17 181 18 [1,3,8,0,0,6,16,13,15,10,9,0,14,17,5,2] [] Required := by
  refine collision 5 7 13 15 22 ?_
  decide +kernel

theorem step122136 : Forces 17 181 17 [1,3,8,0,0,6,16,13,15,10,9,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step151454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151455⟩, step151456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151457⟩, True.intro⟩, step151458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122137 : Forces 17 181 17 [1,3,8,0,0,6,0,13,15,10,9,16,14,0,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step122138 : Forces 17 181 17 [1,3,8,0,0,6,0,13,15,10,9,0,14,16,5,2] [] Required := by
  refine priced 5 [(1,p 0x1b358b18c51120e61e58841842082102)] ?_
  decide +kernel

theorem step96820 : Forces 17 181 16 [1,3,8,0,0,6,0,13,15,10,9,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step122133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122134⟩, step122135⟩, True.intro⟩, step122136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122137⟩, True.intro⟩, step122138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96821 : Forces 17 181 16 [1,3,8,0,0,6,0,13,0,10,9,15,14,0,5,2] [] Required := by
  refine priced 9999 [(357,p 0x42839a41cc20e58e728d98941728e62678c41862083102),(179,p 0x2141cd20e61072cc98941528e62278c41862083102),(178,p 0x2141cd20e61072cc96941528e62278c41862083102),(179,p 0x850734a92941120e61a48841842082102)] ?_
  decide +kernel

theorem step96822 : Forces 17 181 16 [1,3,8,0,0,6,0,13,0,10,9,0,14,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step77478 : Forces 17 181 15 [1,3,8,0,0,6,0,13,0,10,9,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step96816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96817⟩, step96818⟩, True.intro⟩, step96819⟩, True.intro⟩, step96820⟩, True.intro⟩, True.intro⟩, step96821⟩, True.intro⟩, step96822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77479 : Forces 17 181 15 [1,3,8,0,0,6,0,13,0,10,9,0,0,14,5,2] [] Required := by
  refine collision 9 11 13 15 19 ?_
  decide +kernel

theorem step60694 : Forces 17 181 14 [1,3,8,0,0,6,0,13,0,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step77472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77473⟩, step77474⟩, True.intro⟩, step77475⟩, True.intro⟩, step77476⟩, True.intro⟩, True.intro⟩, step77477⟩, step77478⟩, step77479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60695 : Forces 17 181 14 [1,3,8,0,0,6,0,0,13,10,9,0,0,0,5,2] [] Required := by
  refine priced 9997 [(381,p 0x10c30a0c58e6286b126572ce62678e41862083102),(190,p 0x10c309cc58d62863125d528e62278c41862083102),(96,p 0x8616cc62c631455120e61e58841842082102),(285,p 0x8616cc62c631455120e61a58841842082102),(286,p 0x10b6631844f1ce61a2108)] ?_
  decide +kernel

theorem step60696 : Forces 17 181 14 [1,3,8,0,0,6,0,0,0,10,9,13,0,0,5,2] [] Required := by
  refine priced 10000 [(46,p 0x10c2835841ab20d51b6592ce62688e41872083902),(138,p 0x10c2835841ab20d51b6572ce62688e41872083902),(231,p 0x10c2835841ab1cd51b65728e62278c41862083102),(184,p 0x10c283583dab1ad51965528e62278c41862083102),(277,p 0x42e9ad6154d120e61a48841842082102),(368,p 0x109ad69544f1ce61a2108)] ?_
  decide +kernel

theorem step77480 : Forces 17 181 15 [1,3,8,0,0,6,0,0,0,10,9,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac51965728e62678c41862083102),(4,p 0x10a0e6a1418b1ac5195d728e62278c41862083102),(12,p 0x10a0e6a1398b1ac5195d524e62278c41852082902),(8,p 0x10a0e69b318b18c51755320e61e58841842082102),(4,p 0x10738c98c5954511ce61a2108),(2,p 0x1073863184d11ce7162108)] ?_
  decide +kernel

theorem step77481 : Forces 17 181 15 [1,3,8,14,0,6,0,0,0,10,9,0,13,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x8507350a0c58d628caeb9473111ca40c51862883142),(666,p 0x41ce326316551447398314a)] ?_
  decide +kernel

theorem step77482 : Forces 17 181 15 [1,3,8,0,14,6,0,0,0,10,9,0,13,0,5,2] [] Required := by
  refine priced 9998 [(65,p 0x8507350a0c58e628db2b96730a39488e41872083902),(65,p 0x8507350a0c58d628cb2b94730939478c41862083102),(584,p 0x8507350a0c58d628caeb94730839478c41862083102),(455,p 0x1073863185513c73982108)] ?_
  decide +kernel

theorem step77483 : Forces 17 181 15 [1,3,8,0,0,6,14,0,0,10,9,0,13,0,5,2] [] Required := by
  refine priced 10004 [(144,p 0x8507350a0c590628db25a0e2d062a88e41872083902),(144,p 0x8507350a0c590628db25a0e2d062678e41872083902),(144,p 0x8507350a0c58f628db25a0e2d062678e41872083902),(575,p 0x850734d98c58c628baa420e21061e58841842082102),(72,p 0x41ce18c6132108162108)] ?_
  decide +kernel

theorem step96823 : Forces 17 181 16 [1,3,8,0,0,6,0,14,0,10,9,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step96824 : Forces 17 181 16 [1,3,8,15,0,6,0,14,0,10,9,0,13,0,5,2] [] Required := by
  refine priced 5001 [(135,p 0x42839a84e62c6b1464b4a0a9473111ca40c51862883142),(203,p 0x42839a84e62c6b1464b4a0a92731118a40c51862883142),(405,p 0x109ce69b318b2a4a50448398314a),(68,p 0x18c6094a439ce)] ?_
  decide +kernel

theorem step96825 : Forces 17 181 16 [1,3,8,0,15,6,0,14,0,10,9,0,13,0,5,2] [] Required := by
  refine priced 10003 [(566,p 0x42839a84e62c6b1464b4a0a94730839478c41862083102),(189,p 0x42839a84e62c6b1464b4a0a92730839468c41862083102),(188,p 0x20e70c63052523c73982108),(189,p 0x20e70c6304a523c73982108),(1321,p 0x39ce18c6094a439ce)] ?_
  decide +kernel

theorem step96826 : Forces 17 181 16 [1,3,8,0,0,6,15,14,0,10,9,0,13,0,5,2] [] Required := by
  refine priced 49 [(2,p 0x42839a85062c83146cc4a05a4e2d262688e41872083902),(3,p 0x10a0e69b318b18c51729281e58841842082102),(1,p 0x39ce18c6094a4294a)] ?_
  decide +kernel

theorem step122139 : Forces 17 181 17 [1,3,8,0,0,6,0,14,15,10,9,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b14318918c41728e62678c41862083102),(4,p 0x2141cd428316358a18c49728e62278c41862083102),(12,p 0x2141cd427316358a18c49524e62278c41852082902),(8,p 0x10a0e69b318b18c51320e61e58841842082102),(4,p 0x10738c98c5911ce61a2108),(2,p 0x1073863181ce7162108)] ?_
  decide +kernel

theorem step122140 : Forces 17 181 17 [1,3,8,16,0,6,0,14,15,10,9,0,13,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x10a0e6a1398b1ac50c624a92731118a40c51862883142),(715,p 0x2139cd366316447398314a)] ?_
  decide +kernel

theorem step122141 : Forces 17 181 17 [1,3,8,0,16,6,0,14,15,10,9,0,13,0,5,2] [] Required := by
  refine priced 10002 [(310,p 0x2141cd428316398a1ac48c620b96730939478e41862083102),(221,p 0x10a0e6a1398b1ac50c624a94730839478c41862083102),(177,p 0x10a0e6a1398b1ac50c624a92730839468c41862083102),(664,p 0x1073863183c73982108)] ?_
  decide +kernel

theorem step122142 : Forces 17 181 17 [1,3,8,0,0,6,16,14,15,10,9,0,13,0,5,2] [] Required := by
  refine priced 10001 [(400,p 0x8507350a0c58e6286b1231882678e41872083902),(667,p 0x2141cd366b16318a1e58841842082102),(266,p 0x839c318c1a2108)] ?_
  decide +kernel

theorem step122143 : Forces 17 181 17 [1,3,8,0,0,6,0,14,15,10,9,16,13,0,5,2] [] Required := by
  refine collision 7 9 11 13 29 ?_
  decide +kernel

theorem step122144 : Forces 17 181 17 [1,3,8,0,0,6,0,14,15,10,9,0,13,16,5,2] [] Required := by
  refine collision 8 11 12 15 34 ?_
  decide +kernel

theorem step96827 : Forces 17 181 16 [1,3,8,0,0,6,0,14,15,10,9,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step122139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122140⟩, step122141⟩, True.intro⟩, step122142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122143⟩, True.intro⟩, step122144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96828 : Forces 17 181 16 [1,3,8,0,0,6,0,14,0,10,9,15,13,0,5,2] [] Required := by
  refine priced 9999 [(357,p 0x42839a41cc20e58e728d98941728e62678c41862083102),(179,p 0x2141cd20e61072cc98941528e62278c41862083102),(178,p 0x2141cd20e61072cc96941528e62278c41862083102),(179,p 0x850734a92941120e61a48841842082102)] ?_
  decide +kernel

theorem step96829 : Forces 17 181 16 [1,3,8,0,0,6,0,14,0,10,9,0,13,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step77484 : Forces 17 181 15 [1,3,8,0,0,6,0,14,0,10,9,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step96823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96824⟩, step96825⟩, True.intro⟩, step96826⟩, True.intro⟩, step96827⟩, True.intro⟩, True.intro⟩, step96828⟩, True.intro⟩, step96829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77485 : Forces 17 181 15 [1,3,8,0,0,6,0,0,14,10,9,0,13,0,5,2] [] Required := by
  refine priced 10000 [(263,p 0x8507350a0c58e6286b126572ce62678e41862083102),(263,p 0x85073509cc58d62863125d528e62278c41862083102),(527,p 0x42839a6cd62c631455120e61e58841842082102),(263,p 0x10738631844f1ce61a2108)] ?_
  decide +kernel

theorem step77486 : Forces 17 181 15 [1,3,8,0,0,6,0,0,0,10,9,14,13,0,5,2] [] Required := by
  refine priced 9997 [(256,p 0x850734839841cb20e51b65728e62278c41862083102),(513,p 0x42839a41cc20e5995d728e62278c41862083102)] ?_
  decide +kernel

theorem step77487 : Forces 17 181 15 [1,3,8,0,0,6,0,0,0,10,9,0,13,14,5,2] [] Required := by
  refine collision 9 11 13 15 19 ?_
  decide +kernel

theorem step60697 : Forces 17 181 14 [1,3,8,0,0,6,0,0,0,10,9,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step77480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77481⟩, step77482⟩, True.intro⟩, step77483⟩, step77484⟩, step77485⟩, True.intro⟩, True.intro⟩, step77486⟩, True.intro⟩, step77487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60698 : Forces 17 181 14 [1,3,8,0,0,6,0,0,0,10,9,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663184d11ce7162108)] ?_
  decide +kernel

theorem step37680 : Forces 17 181 13 [1,3,8,0,0,6,0,0,0,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60691⟩, step60692⟩, True.intro⟩, step60693⟩, step60694⟩, step60695⟩, True.intro⟩, True.intro⟩, step60696⟩, step60697⟩, step60698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18818 : Forces 17 181 12 [1,3,8,0,0,6,0,0,0,10,9,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37680
  decide +kernel

theorem step7869 : Forces 17 181 11 [1,3,8,0,0,6,0,0,0,10,9,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step18818
  decide +kernel

theorem step7870 : Forces 17 181 11 [1,3,8,0,0,6,0,0,0,0,9,10,0,0,5,2] [] Required := by
  refine priced 10003 [(241,p 0x218506b0835675b65728e62678e41862083102),(402,p 0x218506b083566d965728e62278c41862083102),(40,p 0x218506b083566d95d524e62278c41862083102),(120,p 0x10b66b585d54d120e61a48841842082102),(402,p 0x426b5a55344f1ce6162108),(120,p 0x2239ce)] ?_
  decide +kernel

theorem step7871 : Forces 17 181 11 [1,3,8,0,0,6,0,0,0,0,9,0,10,0,5,2] [] Required := by
  refine priced 10000 [(645,p 0x2141cd4283166d95d528e62278c41862083102),(323,p 0x2141cd366b1665755320e61e58841842082102),(322,p 0x739c55344739c294a),(645,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step7872 : Forces 17 181 11 [1,3,8,0,0,6,0,0,0,0,9,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6154d11ce7162108)] ?_
  decide +kernel

theorem step7873 : Forces 17 181 11 [1,3,8,0,0,6,0,0,0,0,0,9,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430a0d6216d965728e62678c41862083102),(4,p 0x430a0d6216d95d728e62278c41862083102),(12,p 0x430a0d61d6d95d524e62278c41852082902),(8,p 0x4309ad61965755320e61e58841842082102),(4,p 0x109ad6995d54511ce61a2108),(2,p 0x426b5a5d54d11ce7162108)] ?_
  decide +kernel

theorem step7874 : Forces 17 181 11 [1,3,8,10,0,6,0,0,0,0,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x218506b0eb6caea9273111ca40c51852882942),(769,p 0x10b66b58657553447398314a)] ?_
  decide +kernel

theorem step7875 : Forces 17 181 11 [1,3,8,0,10,6,0,0,0,0,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(41,p 0x218506b10b6cb2b94730a39478e41862083102),(246,p 0x218506b10b6cb2b94730939478c41862083102),(42,p 0x218506b10b6caeb94730939478c41862083102),(369,p 0x218506b10b6caeb94730839478c41862083102),(41,p 0x218506b0db2caaa94730839478c41862083102),(206,p 0x426b5a5d54d13c73982108),(143,p 0x109ad69755344739c2108),(206,p 0x1d35ad2a9a239ce)] ?_
  decide +kernel

theorem step7876 : Forces 17 181 11 [1,3,8,0,0,6,10,0,0,0,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(270,p 0x218506b10b6db25a0e29062678e41872083902),(135,p 0x218506b10b6cae520e29062278c41862083102),(136,p 0x218506b0eb6cae520e29062278c41862083102),(270,p 0x2174d6b0caeaa6420e21061a48841842082102),(270,p 0x109ad6975532108162108),(811,p 0xe9ad6975532108162108),(270,p 0x3a6b5a5d54c8420294a),(811,p 0x1d35ad2eaa64210),(270,p 0x5294)] ?_
  decide +kernel

theorem step7877 : Forces 17 181 11 [1,3,8,0,0,6,0,10,0,0,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(625,p 0x218506b10b6c98941528e62678c41862083102),(313,p 0x2174d6b0caea92941120e61a48841842082102),(312,p 0x85d35ac32baa4a504483986922106),(625,p 0x5294)] ?_
  decide +kernel

theorem step60699 : Forces 17 181 14 [1,3,8,0,0,6,0,0,10,0,0,9,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x218506b10b6629265728e62678c41862083102),(4,p 0x218506b10b662925d728e62278c41862083102),(12,p 0x218506b0eb662925d524e62278c41852082902),(8,p 0x2184d6b0cb25a9255320e61e58841842082102),(4,p 0x84d6b4cae52924511ce61a2108),(2,p 0x84d6b4b94a5111ce7162108)] ?_
  decide +kernel

theorem step60700 : Forces 17 181 14 [1,3,8,13,0,6,0,0,10,0,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835875b31492ea9273111ca40c51852882942),(769,p 0x85b35ac32b94a493447398314a)] ?_
  decide +kernel

theorem step60701 : Forces 17 181 14 [1,3,8,0,13,6,0,0,10,0,0,9,0,0,5,2] [] Required := by
  refine priced 200 [(2,p 0x10c2835885d354932b94730939478e41872083902),(6,p 0x10c2835885b314932b94730939478c41862083102),(2,p 0x10c2835885b314932a94730939478c41862083102),(1,p 0x10c283587db31492ea94730939478c41862083102),(2,p 0x10c283587db31492ea92730839478c41862083102),(1,p 0x10c283586db31492ea92730839478c41862083102),(4,p 0x85b35ac32a94a4933c73982108),(4,p 0x85b35ac2ea94a4933c73982108),(4,p 0x2135ad2ea94a4913c73982108)] ?_
  decide +kernel

theorem step77488 : Forces 17 181 15 [1,3,8,0,0,6,13,0,10,0,0,9,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835885b3149325a0e29062678c41862083102),(4,p 0x10c2835885b31492e5a0e29062278c41862083102),(12,p 0x10c2835875b31492e520e25062278c41852082902),(8,p 0x10c26b586592d492a4a0e21061e58841842082102),(4,p 0x2135ad32b94a49121071a2108),(2,p 0x2135ad2e52942108162108)] ?_
  decide +kernel

theorem step77489 : Forces 17 181 15 [1,3,8,14,0,6,13,0,10,0,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3ad98a49729071283111ca40c51852882942),(769,p 0x216cd6b0cae52924c841c314a)] ?_
  decide +kernel

theorem step77490 : Forces 17 181 15 [1,3,8,0,14,6,13,0,10,0,0,9,0,0,5,2] [] Required := by
  refine priced 9998 [(217,p 0x86141ac42d9aa497290714830941478e41872083902),(435,p 0x86141ac3ad98a497290714830941478e41862083102),(435,p 0x84d6b4b94a5084202108),(1739,p 0x3a6b5a5ca5284210)] ?_
  decide +kernel

theorem step77491 : Forces 17 181 15 [1,3,8,0,0,6,13,14,10,0,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(325,p 0x86141ac42d9aa48c5205a8e29462678c41862083102),(238,p 0x86141ac3ad98a48b520528e29462678c41862083102),(86,p 0x2184e6b0db25a9229481e58841842082102),(455,p 0x10ba6b5865729491a48841842082102),(433,p 0x10b66b5865529491a2108)] ?_
  decide +kernel

theorem step96830 : Forces 17 181 16 [1,3,8,0,0,6,13,0,10,14,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step96831 : Forces 17 181 16 [1,3,8,15,0,6,13,0,10,14,0,9,0,0,5,2] [] Required := by
  refine priced 10005 [(556,p 0x430a0d61b356a18b49729071483111ca40c51862883142),(1111,p 0x85b35ac325ad44c841c314a),(555,p 0x2135ad16b588420294a)] ?_
  decide +kernel

theorem step96832 : Forces 17 181 16 [1,3,8,0,15,6,13,0,10,14,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(328,p 0x430a0d621356a1ab499290714830941478e41872083902),(328,p 0x430a0d61b356a18b497290714830841478c41862083102),(492,p 0x2135ad16b5884202108),(1639,p 0xe9ad68b5ac4210)] ?_
  decide +kernel

theorem step122145 : Forces 17 181 17 [1,3,8,0,0,6,13,15,10,14,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step122146 : Forces 17 181 17 [1,3,8,16,0,6,13,15,10,14,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step122147 : Forces 17 181 17 [1,3,8,0,16,6,13,15,10,14,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x430a0d61d356a18b48b5a078c41862083102),(370,p 0x426b5a64b5a82108),(1482,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step122148 : Forces 17 181 17 [1,3,8,0,0,6,13,15,10,14,16,9,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step122149 : Forces 17 181 17 [1,3,8,0,0,6,13,15,10,14,0,9,16,0,5,2] [] Required := by
  refine collision 7 9 11 13 25 ?_
  decide +kernel

theorem step122150 : Forces 17 181 17 [1,3,8,0,0,6,13,15,10,14,0,9,0,16,5,2] [] Required := by
  refine priced 2 [(1,p 0xd9ad60c5ac6922106)] ?_
  decide +kernel

theorem step96833 : Forces 17 181 16 [1,3,8,0,0,6,13,15,10,14,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step122145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122146⟩, step122147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122148⟩, True.intro⟩, step122149⟩, step122150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96834 : Forces 17 181 16 [1,3,8,0,0,6,13,0,10,14,15,9,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step96835 : Forces 17 181 16 [1,3,8,0,0,6,13,0,10,14,0,9,15,0,5,2] [] Required := by
  refine collision 8 10 11 13 24 ?_
  decide +kernel

theorem step96836 : Forces 17 181 16 [1,3,8,0,0,6,13,0,10,14,0,9,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step77492 : Forces 17 181 15 [1,3,8,0,0,6,13,0,10,14,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step96830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96831⟩, step96832⟩, True.intro⟩, True.intro⟩, step96833⟩, True.intro⟩, True.intro⟩, step96834⟩, True.intro⟩, step96835⟩, step96836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77493 : Forces 17 181 15 [1,3,8,0,0,6,13,0,10,0,14,9,0,0,5,2] [] Required := by
  refine priced 10001 [(597,p 0x86141ac20d59b3549325a0e29062678e41862083102),(299,p 0x2174d6b0b94a49321071a48841842082102),(447,p 0x84d6b452942108162108),(299,p 0xe9ad68a5284210)] ?_
  decide +kernel

theorem step77494 : Forces 17 181 15 [1,3,8,0,0,6,13,0,10,0,0,9,14,0,5,2] [] Required := by
  refine priced 49 [(2,p 0x850734839885b35492e520e29062678c41862083102),(1,p 0x85073483987db31492e520e29062278c41862083102),(2,p 0x85073473986d92d492a4a0e25061e58841842082102)] ?_
  decide +kernel

theorem step77495 : Forces 17 181 15 [1,3,8,0,0,6,13,0,10,0,0,9,0,14,5,2] [] Required := by
  refine collision 5 7 13 15 19 ?_
  decide +kernel

theorem step60702 : Forces 17 181 14 [1,3,8,0,0,6,13,0,10,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step77488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77489⟩, step77490⟩, True.intro⟩, True.intro⟩, step77491⟩, True.intro⟩, step77492⟩, step77493⟩, True.intro⟩, step77494⟩, step77495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60703 : Forces 17 181 14 [1,3,8,0,0,6,0,13,10,0,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(614,p 0x10c2835885b314918a41528e62678c41862083102),(88,p 0x10c273586d92d4914a41324e61e58841842082102),(351,p 0x85d35ac32b94a49120e61a48841842082102),(175,p 0x85b35ac32a94a4911ce61a2108),(88,p 0x739c5ca52839ce)] ?_
  decide +kernel

theorem step77496 : Forces 17 181 15 [1,3,8,0,0,6,0,0,10,13,0,9,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d265728e62678c41862083102),(4,p 0x10c2835884d5a862d25d728e62278c41862083102),(12,p 0x10c2835874d5a862d25d524e62278c41852082902),(8,p 0x10c26b5864c5a85ad255320e61e58841842082102),(4,p 0x2135ad325ad44511ce61a2108),(2,p 0x2135ad16b5911ce7162108)] ?_
  decide +kernel

theorem step77497 : Forces 17 181 15 [1,3,8,14,0,6,0,0,10,13,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad431692ea9273111ca40c51852882942),(769,p 0x216cd6b0c96b513447398314a)] ?_
  decide +kernel

theorem step77498 : Forces 17 181 15 [1,3,8,0,14,6,0,0,10,13,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(244,p 0x86141ac3a6ad431692ea94730839478c41862083102),(244,p 0x86141ac366ad431692ea94730839478c41862083102),(244,p 0x86141ac366ad431692ea92730839468c41862083102),(731,p 0x216cd6b0c96b5113c73982108),(976,p 0x3a6b5a2d6b2239ce)] ?_
  decide +kernel

theorem step96837 : Forces 17 181 16 [1,3,8,0,0,6,14,0,10,13,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step96838 : Forces 17 181 16 [1,3,8,15,0,6,14,0,10,13,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step96839 : Forces 17 181 16 [1,3,8,0,15,6,14,0,10,13,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(328,p 0x430a0d621356a1ab499290714830941478e41872083902),(328,p 0x430a0d61b356a18b497290714830841478c41862083102),(492,p 0x2135ad16b5884202108),(1639,p 0xe9ad68b5ac4210)] ?_
  decide +kernel

theorem step122151 : Forces 17 181 17 [1,3,8,0,0,6,14,15,10,13,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step122152 : Forces 17 181 17 [1,3,8,16,0,6,14,15,10,13,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad4316916b4111ca40c51852882942),(769,p 0x10b66b5864b5a8314a)] ?_
  decide +kernel

theorem step122153 : Forces 17 181 17 [1,3,8,0,16,6,14,15,10,13,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x430a0d61d356a18b48b5a078c41862083102),(370,p 0x426b5a64b5a82108),(1482,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step122154 : Forces 17 181 17 [1,3,8,0,0,6,14,15,10,13,16,9,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step122155 : Forces 17 181 17 [1,3,8,0,0,6,14,15,10,13,0,9,16,0,5,2] [] Required := by
  refine collision 7 9 11 13 25 ?_
  decide +kernel

theorem step122156 : Forces 17 181 17 [1,3,8,0,0,6,14,15,10,13,0,9,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step96840 : Forces 17 181 16 [1,3,8,0,0,6,14,15,10,13,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step122151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122152⟩, step122153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122154⟩, True.intro⟩, step122155⟩, step122156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96841 : Forces 17 181 16 [1,3,8,0,0,6,14,0,10,13,15,9,0,0,5,2] [] Required := by
  refine priced 10001 [(415,p 0x430a0d6106ac6b5435a9325a0e29062678c41862083102),(103,p 0x430a0d6106ac6b5435a932520e29062278c41862083102),(52,p 0x218506b0735635aa2e520e29062278c41862083102),(207,p 0x42d9ad61321071a48841842082102),(881,p 0x42d9ad6094206922106)] ?_
  decide +kernel

theorem step96842 : Forces 17 181 16 [1,3,8,0,0,6,14,0,10,13,0,9,15,0,5,2] [] Required := by
  refine priced 51 [(2,p 0x42839a41cc426ad4356932520e29062678c41862083102),(1,p 0x42839a41cc3a6ad431692e520e29062278c41862083102),(1,p 0x42839a41cc3662d431692a4a0e25061e68a41842082102),(1,p 0x42839a3dcc3662d42d692a4a0e25061e58841842082102)] ?_
  decide +kernel

theorem step96843 : Forces 17 181 16 [1,3,8,0,0,6,14,0,10,13,0,9,0,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step77499 : Forces 17 181 15 [1,3,8,0,0,6,14,0,10,13,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step96837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96838⟩, step96839⟩, True.intro⟩, True.intro⟩, step96840⟩, True.intro⟩, True.intro⟩, step96841⟩, True.intro⟩, step96842⟩, step96843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96844 : Forces 17 181 16 [1,3,8,0,0,6,0,14,10,13,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad4316918b41728e62678c41862083102),(4,p 0x86141ac426ad4316916b41728e62278c41862083102),(12,p 0x86141ac3a6ad4316916b41524e62278c41852082902),(8,p 0x4309ad619316a16b49320e61e58841842082102),(4,p 0x84d6b4c96b5111ce61a2108),(2,p 0x84d6b45ad61ce7162108)] ?_
  decide +kernel

theorem step96845 : Forces 17 181 16 [1,3,8,15,0,6,0,14,10,13,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step96846 : Forces 17 181 16 [1,3,8,0,15,6,0,14,10,13,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(370,p 0x430a0d61d356a18b48b5a0a94730839478c41862083102),(371,p 0x430a0d61b356a18b48b5a0a94730839468c41862083102),(740,p 0x85b35ac325ad43c73982108),(741,p 0xe9ad68b5ac39ce)] ?_
  decide +kernel

theorem step122157 : Forces 17 181 17 [1,3,8,0,0,6,15,14,10,13,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step122158 : Forces 17 181 17 [1,3,8,16,0,6,15,14,10,13,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step122159 : Forces 17 181 17 [1,3,8,0,16,6,15,14,10,13,0,9,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step122160 : Forces 17 181 17 [1,3,8,0,0,6,15,14,10,13,16,9,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 29 ?_
  decide +kernel

theorem step122161 : Forces 17 181 17 [1,3,8,0,0,6,15,14,10,13,0,9,16,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x850734839874d5a862d22d682268c41862083102),(1667,p 0xe7385ad6)] ?_
  decide +kernel

theorem step122162 : Forces 17 181 17 [1,3,8,0,0,6,15,14,10,13,0,9,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step96847 : Forces 17 181 16 [1,3,8,0,0,6,15,14,10,13,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step122157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122158⟩, step122159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122160⟩, True.intro⟩, step122161⟩, step122162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96848 : Forces 17 181 16 [1,3,8,0,0,6,0,14,10,13,15,9,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step96849 : Forces 17 181 16 [1,3,8,0,0,6,0,14,10,13,0,9,15,0,5,2] [] Required := by
  refine collision 7 9 11 13 24 ?_
  decide +kernel

theorem step96850 : Forces 17 181 16 [1,3,8,0,0,6,0,14,10,13,0,9,0,15,5,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad4316916b41528e62268c41862083102),(1,p 0x74d6b0c96b5111ce61a48841842082102),(1,p 0x1b35ac325ad44473986922106),(2,p 0x1b35ac18b58f1ce61a2108)] ?_
  decide +kernel

theorem step77500 : Forces 17 181 15 [1,3,8,0,0,6,0,14,10,13,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step96844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96845⟩, step96846⟩, True.intro⟩, step96847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96848⟩, True.intro⟩, step96849⟩, step96850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77501 : Forces 17 181 15 [1,3,8,0,0,6,0,0,10,13,14,9,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step77502 : Forces 17 181 15 [1,3,8,0,0,6,0,0,10,13,0,9,14,0,5,2] [] Required := by
  refine collision 8 10 11 13 23 ?_
  decide +kernel

theorem step77503 : Forces 17 181 15 [1,3,8,0,0,6,0,0,10,13,0,9,0,14,5,2] [] Required := by
  refine priced 9997 [(370,p 0x42835874d5a862d25d528e62278c41862083102),(741,p 0x1d35ac325ad44d11ce61a48841842082102),(370,p 0x6cd6b0c96b5133c73986922106),(1482,p 0x6cd6b062d64cf1ce61a2108)] ?_
  decide +kernel

theorem step60704 : Forces 17 181 14 [1,3,8,0,0,6,0,0,10,13,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step77496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77497⟩, step77498⟩, True.intro⟩, step77499⟩, step77500⟩, True.intro⟩, True.intro⟩, step77501⟩, True.intro⟩, step77502⟩, step77503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60705 : Forces 17 181 14 [1,3,8,0,0,6,0,0,10,0,13,9,0,0,5,2] [] Required := by
  refine priced 9999 [(238,p 0x10c2835841ab366a9265728e62678c41862083102),(357,p 0x10c2835841ab36629265528e62678c41862083102),(357,p 0x85d35ac2e52924d11ce61a48841842082102),(358,p 0x216cd6b0b94a4933c73986922106),(119,p 0x85b35ac2a52924cf1ce61a2108)] ?_
  decide +kernel

theorem step60706 : Forces 17 181 14 [1,3,8,0,0,6,0,0,10,0,0,9,13,0,5,2] [] Required := by
  refine priced 10001 [(397,p 0x10a0e6907310b66a925d528e62678c41862083102),(238,p 0x10a0e690730eb662925d528e62268c41852082902),(159,p 0x10a0e690730db662925d524e61e68c41852082902),(158,p 0x10a0e690730db25a9255324e61e58841842082102),(80,p 0x2e529444739c2108)] ?_
  decide +kernel

theorem step60707 : Forces 17 181 14 [1,3,8,0,0,6,0,0,10,0,0,9,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4b94a5111ce7162108)] ?_
  decide +kernel

theorem step37681 : Forces 17 181 13 [1,3,8,0,0,6,0,0,10,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step60699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60700⟩, step60701⟩, True.intro⟩, step60702⟩, step60703⟩, True.intro⟩, step60704⟩, step60705⟩, True.intro⟩, step60706⟩, step60707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18819 : Forces 17 181 12 [1,3,8,0,0,6,0,0,10,0,0,9,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37681
  decide +kernel

theorem step7878 : Forces 17 181 11 [1,3,8,0,0,6,0,0,10,0,0,9,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step18819
  decide +kernel

end Pure17L181
