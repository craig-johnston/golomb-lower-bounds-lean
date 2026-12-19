import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step80540 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,13,10,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941728e62678c41862083102),(4,p 0x10c30a0c58d628c96941728e62278c41862083102),(12,p 0x10c309cc58d628c96941524e62278c41852082902),(8,p 0x10c2d98c58c628b94941320e61e58841842082102),(4,p 0x216d9318b1494911ce61a2108),(2,p 0x216cc6304a521ce7162108)] ?_
  decide +kernel

theorem step80541 : Forces 17 181 15 [1,3,8,14,0,9,0,6,0,13,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x8616cd62c63145ca4a0990730f18a40a51852882942),(1429,p 0x85d6cc62ca94941120e61a2948)] ?_
  decide +kernel

theorem step80542 : Forces 17 181 15 [1,3,8,0,14,9,0,6,0,13,10,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step80543 : Forces 17 181 15 [1,3,8,0,0,9,14,6,0,13,10,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step80544 : Forces 17 181 15 [1,3,8,0,0,9,0,6,14,13,10,0,0,0,5,2] [] Required := by
  refine priced 99 [(6,p 0x86185062c6b14318918c41728e62678c41862083102),(2,p 0x2185b318b18c51320e61e58841842082102),(2,p 0x10c2d98c59120e61a58841842082102),(1,p 0x10b663181ce7162108)] ?_
  decide +kernel

theorem step100554 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,13,10,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step100555 : Forces 17 181 16 [1,3,8,15,0,9,0,6,0,13,10,14,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step100556 : Forces 17 181 16 [1,3,8,0,15,9,0,6,0,13,10,14,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step100557 : Forces 17 181 16 [1,3,8,0,0,9,15,6,0,13,10,14,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step100558 : Forces 17 181 16 [1,3,8,0,0,9,0,6,15,13,10,14,0,0,5,2] [] Required := by
  refine priced 5000 [(373,p 0x10c283583dab1ad51728e62268c41862083102),(75,p 0x4309ad61320e61a58841842082102),(149,p 0x109ad6911ce61a2108)] ?_
  decide +kernel

theorem step126882 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,13,10,14,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step126883 : Forces 17 181 17 [1,3,8,16,0,9,0,6,0,13,10,14,15,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step126884 : Forces 17 181 17 [1,3,8,0,16,9,0,6,0,13,10,14,15,0,5,2] [] Required := by
  refine priced 9995 [(526,p 0x10a0e690730839664c4a0b94730939478c41862083102),(263,p 0x10a0e6907307b9664b4a0a92730839468c41862083102),(790,p 0xe73839ce)] ?_
  decide +kernel

theorem step154158 : Forces 17 181 18 [1,3,8,0,0,9,16,6,0,13,10,14,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154159 : Forces 17 181 18 [1,3,8,17,0,9,16,6,0,13,10,14,15,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step154160 : Forces 17 181 18 [1,3,8,0,17,9,16,6,0,13,10,14,15,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x42839a41cc20e599312816938a49878c41862083102)] ?_
  decide +kernel

theorem step154161 : Forces 17 181 18 [1,3,8,0,0,9,16,6,17,13,10,14,15,0,5,2] [] Required := by
  refine collision 6 9 10 13 39 ?_
  decide +kernel

theorem step154162 : Forces 17 181 18 [1,3,8,0,0,9,16,6,0,13,10,14,15,17,5,2] [] Required := by
  refine collision 10 12 13 16 24 ?_
  decide +kernel

theorem step126885 : Forces 17 181 17 [1,3,8,0,0,9,16,6,0,13,10,14,15,0,5,2] [] Required := by
  refine splitGap ?_ step154158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154159⟩, step154160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126886 : Forces 17 181 17 [1,3,8,0,0,9,0,6,16,13,10,14,15,0,5,2] [] Required := by
  refine collision 8 10 11 13 29 ?_
  decide +kernel

theorem step126887 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,13,10,14,15,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step100559 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,13,10,14,15,0,5,2] [] Required := by
  refine splitGap ?_ step126882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126883⟩, step126884⟩, True.intro⟩, step126885⟩, True.intro⟩, step126886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126888 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,13,10,14,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x2141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x2141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x84d6b0b94941320e61e58841842082102),(4,p 0x35ad1494911ce61a2108),(2,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step126889 : Forces 17 181 17 [1,3,8,16,0,9,0,6,0,13,10,14,0,15,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step126890 : Forces 17 181 17 [1,3,8,0,16,9,0,6,0,13,10,14,0,15,5,2] [] Required := by
  refine priced 40 [(1,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(2,p 0x10a0d60f6ac6b5464b4a0a92730839468c41862083102),(3,p 0x35ad264a504473982108)] ?_
  decide +kernel

theorem step126891 : Forces 17 181 17 [1,3,8,0,0,9,16,6,0,13,10,14,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step126892 : Forces 17 181 17 [1,3,8,0,0,9,0,6,16,13,10,14,0,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step154163 : Forces 17 181 18 [1,3,8,0,0,9,0,6,0,13,10,14,16,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0xc98941728e62678c41862083102),(4,p 0xc96941728e62278c41862083102),(12,p 0xc96941524e62278c41852082902),(8,p 0xb94941320e61e58841842082102),(4,p 0x1494911ce61a2108),(2,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step154164 : Forces 17 181 18 [1,3,8,17,0,9,0,6,0,13,10,14,16,15,5,2] [] Required := by
  refine priced 10005 [(556,p 0x64b4a0a92731118a40c51862883142),(1111,p 0xa94941120e61a2948)] ?_
  decide +kernel

theorem step154165 : Forces 17 181 18 [1,3,8,0,17,9,0,6,0,13,10,14,16,15,5,2] [] Required := by
  refine priced 13 [(1,p 0x64c4a0a92730839468c41862083102),(1,p 0x264a504473982108)] ?_
  decide +kernel

theorem step154166 : Forces 17 181 18 [1,3,8,0,0,9,17,6,0,13,10,14,16,15,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step154167 : Forces 17 181 18 [1,3,8,0,0,9,0,6,17,13,10,14,16,15,5,2] [] Required := by
  refine collision 7 10 12 15 36 ?_
  decide +kernel

theorem step126893 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,13,10,14,16,15,5,2] [] Required := by
  refine splitGap ?_ step154163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154164⟩, step154165⟩, True.intro⟩, step154166⟩, True.intro⟩, step154167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100560 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,13,10,14,0,15,5,2] [] Required := by
  refine splitGap ?_ step126888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126889⟩, step126890⟩, True.intro⟩, step126891⟩, True.intro⟩, step126892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80545 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,13,10,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step100554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100555⟩, step100556⟩, True.intro⟩, step100557⟩, True.intro⟩, step100558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100559⟩, step100560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100561 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,13,10,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step100562 : Forces 17 181 16 [1,3,8,15,0,9,0,6,0,13,10,0,14,0,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step126894 : Forces 17 181 17 [1,3,8,0,15,9,0,6,0,13,10,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step126895 : Forces 17 181 17 [1,3,8,16,15,9,0,6,0,13,10,0,14,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step154168 : Forces 17 181 18 [1,3,8,0,15,9,16,6,0,13,10,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154169 : Forces 17 181 18 [1,3,8,17,15,9,16,6,0,13,10,0,14,0,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step154170 : Forces 17 181 18 [1,3,8,0,15,9,16,6,17,13,10,0,14,0,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step154171 : Forces 17 181 18 [1,3,8,0,15,9,16,6,0,13,10,17,14,0,5,2] [] Required := by
  refine collision 5 8 11 13 31 ?_
  decide +kernel

theorem step154172 : Forces 17 181 18 [1,3,8,0,15,9,16,6,0,13,10,0,14,17,5,2] [] Required := by
  refine collision 4 6 13 16 24 ?_
  decide +kernel

theorem step126896 : Forces 17 181 17 [1,3,8,0,15,9,16,6,0,13,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step154168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154170⟩, True.intro⟩, True.intro⟩, step154171⟩, True.intro⟩, step154172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126897 : Forces 17 181 17 [1,3,8,0,15,9,0,6,16,13,10,0,14,0,5,2] [] Required := by
  refine priced 9998 [(625,p 0x2141cd428316358a18c48c620b94730939478c41862083102),(208,p 0x850734e9ac58c628a92730839468a41852082902)] ?_
  decide +kernel

theorem step126898 : Forces 17 181 17 [1,3,8,0,15,9,0,6,0,13,10,16,14,0,5,2] [] Required := by
  refine priced 9995 [(526,p 0x10a0e690730839664c4a0b94730939478c41862083102),(263,p 0x10a0e6907307b9664b4a0a92730839468c41862083102),(790,p 0xe73839ce)] ?_
  decide +kernel

theorem step126899 : Forces 17 181 17 [1,3,8,0,15,9,0,6,0,13,10,0,14,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step100563 : Forces 17 181 16 [1,3,8,0,15,9,0,6,0,13,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step126894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126895⟩, True.intro⟩, True.intro⟩, step126896⟩, True.intro⟩, step126897⟩, True.intro⟩, True.intro⟩, step126898⟩, True.intro⟩, step126899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126900 : Forces 17 181 17 [1,3,8,0,0,9,15,6,0,13,10,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step126901 : Forces 17 181 17 [1,3,8,16,0,9,15,6,0,13,10,0,14,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step154173 : Forces 17 181 18 [1,3,8,0,16,9,15,6,0,13,10,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154174 : Forces 17 181 18 [1,3,8,17,16,9,15,6,0,13,10,0,14,0,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step154175 : Forces 17 181 18 [1,3,8,0,16,9,15,6,17,13,10,0,14,0,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step154176 : Forces 17 181 18 [1,3,8,0,16,9,15,6,0,13,10,17,14,0,5,2] [] Required := by
  refine collision 4 7 9 12 40 ?_
  decide +kernel

theorem step154177 : Forces 17 181 18 [1,3,8,0,16,9,15,6,0,13,10,0,14,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step126902 : Forces 17 181 17 [1,3,8,0,16,9,15,6,0,13,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step154173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154175⟩, True.intro⟩, True.intro⟩, step154176⟩, True.intro⟩, step154177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126903 : Forces 17 181 17 [1,3,8,0,0,9,15,6,16,13,10,0,14,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x8507350a0c58d628631231882678c41862083102),(555,p 0x2141cd366316318a1e58841842082102)] ?_
  decide +kernel

theorem step126904 : Forces 17 181 17 [1,3,8,0,0,9,15,6,0,13,10,16,14,0,5,2] [] Required := by
  refine collision 5 8 11 13 30 ?_
  decide +kernel

theorem step126905 : Forces 17 181 17 [1,3,8,0,0,9,15,6,0,13,10,0,14,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step100564 : Forces 17 181 16 [1,3,8,0,0,9,15,6,0,13,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step126900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126901⟩, step126902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126903⟩, True.intro⟩, True.intro⟩, step126904⟩, True.intro⟩, step126905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100565 : Forces 17 181 16 [1,3,8,0,0,9,0,6,15,13,10,0,14,0,5,2] [] Required := by
  refine priced 98 [(6,p 0x42839a85062c6b14318918c41728e62678c41862083102),(1,p 0x10a0e69b358b18c51320e61a58841842082102),(3,p 0x850734d98c59320e61a58841842082102),(2,p 0xe738294a)] ?_
  decide +kernel

theorem step126906 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,13,10,15,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step126907 : Forces 17 181 17 [1,3,8,16,0,9,0,6,0,13,10,15,14,0,5,2] [] Required := by
  refine priced 10002 [(656,p 0x10a0e690730739664b4a0a92731118a40c51862883142),(164,p 0x850734b94941320e61a2948),(819,p 0x41ce2a4a50448398314a)] ?_
  decide +kernel

theorem step126908 : Forces 17 181 17 [1,3,8,0,16,9,0,6,0,13,10,15,14,0,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step126909 : Forces 17 181 17 [1,3,8,0,0,9,16,6,0,13,10,15,14,0,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step126910 : Forces 17 181 17 [1,3,8,0,0,9,0,6,16,13,10,15,14,0,5,2] [] Required := by
  refine collision 8 10 11 13 29 ?_
  decide +kernel

theorem step126911 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,13,10,15,14,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step100566 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,13,10,15,14,0,5,2] [] Required := by
  refine splitGap ?_ step126906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126907⟩, step126908⟩, True.intro⟩, step126909⟩, True.intro⟩, step126910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126912 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,13,10,0,14,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c58d628c98941728e62678c41862083102),(4,p 0x10a0c58d628c96941728e62278c41862083102),(12,p 0x109cc58d628c96941524e62278c41852082902),(8,p 0xd98c58c628b94941320e61e58841842082102),(4,p 0x19318b1494911ce61a2108),(2,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step126913 : Forces 17 181 17 [1,3,8,16,0,9,0,6,0,13,10,0,14,15,5,2] [] Required := by
  refine priced 4 [(1,p 0x6cc62ca94941120e61a2948)] ?_
  decide +kernel

theorem step154178 : Forces 17 181 18 [1,3,8,0,16,9,0,6,0,13,10,0,14,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154179 : Forces 17 181 18 [1,3,8,17,16,9,0,6,0,13,10,0,14,15,5,2] [] Required := by
  refine collision 0 4 12 14 29 ?_
  decide +kernel

theorem step154180 : Forces 17 181 18 [1,3,8,0,16,9,17,6,0,13,10,0,14,15,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step154181 : Forces 17 181 18 [1,3,8,0,16,9,0,6,17,13,10,0,14,15,5,2] [] Required := by
  refine collision 7 10 12 16 36 ?_
  decide +kernel

theorem step171615 : Forces 17 181 19 [1,3,8,0,16,9,0,6,0,13,10,17,14,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x64c4a0b94730939478c41862083102),(4,p 0x64b4a0b94730839478c41862083102),(12,p 0x64b4a0a92730839478c41852082902),(8,p 0x5ca4a0990730739458841842082102),(4,p 0x52524473982108),(2,p 0x12948739c2108)] ?_
  decide +kernel

theorem step171616 : Forces 17 181 19 [1,3,8,18,16,9,0,6,0,13,10,17,14,15,5,2] [] Required := by
  refine collision 3 5 12 15 34 ?_
  decide +kernel

theorem step171617 : Forces 17 181 19 [1,3,8,0,16,9,18,6,0,13,10,17,14,15,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step171618 : Forces 17 181 19 [1,3,8,0,16,9,0,6,18,13,10,17,14,15,5,2] [] Required := by
  refine collision 8 10 11 13 31 ?_
  decide +kernel

theorem step154182 : Forces 17 181 18 [1,3,8,0,16,9,0,6,0,13,10,17,14,15,5,2] [] Required := by
  refine splitGap ?_ step171615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171616⟩, True.intro⟩, True.intro⟩, step171617⟩, True.intro⟩, step171618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126914 : Forces 17 181 17 [1,3,8,0,16,9,0,6,0,13,10,0,14,15,5,2] [] Required := by
  refine splitGap ?_ step154178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154179⟩, True.intro⟩, True.intro⟩, step154180⟩, True.intro⟩, step154181⟩, True.intro⟩, True.intro⟩, step154182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126915 : Forces 17 181 17 [1,3,8,0,0,9,16,6,0,13,10,0,14,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step126916 : Forces 17 181 17 [1,3,8,0,0,9,0,6,16,13,10,0,14,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step154183 : Forces 17 181 18 [1,3,8,0,0,9,0,6,0,13,10,16,14,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0xc98941728e62678c41862083102),(4,p 0xc96941728e62278c41862083102),(12,p 0xc96941524e62278c41852082902),(8,p 0xb94941320e61e58841842082102),(4,p 0x1494911ce61a2108),(2,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step154184 : Forces 17 181 18 [1,3,8,17,0,9,0,6,0,13,10,16,14,15,5,2] [] Required := by
  refine collision 0 4 12 14 29 ?_
  decide +kernel

theorem step154185 : Forces 17 181 18 [1,3,8,0,17,9,0,6,0,13,10,16,14,15,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step154186 : Forces 17 181 18 [1,3,8,0,0,9,17,6,0,13,10,16,14,15,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step154187 : Forces 17 181 18 [1,3,8,0,0,9,0,6,17,13,10,16,14,15,5,2] [] Required := by
  refine collision 7 10 12 16 36 ?_
  decide +kernel

theorem step126917 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,13,10,16,14,15,5,2] [] Required := by
  refine splitGap ?_ step154183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154184⟩, step154185⟩, True.intro⟩, step154186⟩, True.intro⟩, step154187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100567 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,13,10,0,14,15,5,2] [] Required := by
  refine splitGap ?_ step126912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126913⟩, step126914⟩, True.intro⟩, step126915⟩, True.intro⟩, step126916⟩, True.intro⟩, True.intro⟩, step126917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80546 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,13,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step100561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100562⟩, step100563⟩, True.intro⟩, step100564⟩, True.intro⟩, step100565⟩, True.intro⟩, True.intro⟩, step100566⟩, True.intro⟩, step100567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100568 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,13,10,0,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e62678c41862083102),(4,p 0x430a0c58d628c96941728e62278c41862083102),(12,p 0x4309cc58d628c96941524e62278c41852082902),(8,p 0x42d98c58c628b94941320e61e58841842082102),(4,p 0x6d9318b1494911ce61a2108),(2,p 0x6cc6304a521ce7162108)] ?_
  decide +kernel

theorem step100569 : Forces 17 181 16 [1,3,8,15,0,9,0,6,0,13,10,0,0,14,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step126918 : Forces 17 181 17 [1,3,8,0,15,9,0,6,0,13,10,0,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a0b94730939478c41862083102),(4,p 0x2185062c6b1464b4a0b94730839478c41862083102),(12,p 0x2184e62c6b1464b4a0a92730839478c41852082902),(8,p 0x216cc62c63145ca4a0990730739458841842082102),(4,p 0x1b64c62c52524473982108),(2,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step126919 : Forces 17 181 17 [1,3,8,16,15,9,0,6,0,13,10,0,0,14,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step126920 : Forces 17 181 17 [1,3,8,0,15,9,16,6,0,13,10,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step126921 : Forces 17 181 17 [1,3,8,0,15,9,0,6,16,13,10,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c60739c2108)] ?_
  decide +kernel

theorem step126922 : Forces 17 181 17 [1,3,8,0,15,9,0,6,0,13,10,16,0,14,5,2] [] Required := by
  refine priced 40 [(1,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(2,p 0x10a0d60f6ac6b5464b4a0a92730839468c41862083102),(3,p 0x35ad264a504473982108)] ?_
  decide +kernel

theorem step154188 : Forces 17 181 18 [1,3,8,0,15,9,0,6,0,13,10,0,16,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154189 : Forces 17 181 18 [1,3,8,17,15,9,0,6,0,13,10,0,16,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939439c8),(4,p 0x85062c6b1464b4a0b94730839439c8),(12,p 0x84e62c6b1464b4a0a92730839439c8),(8,p 0x366316318a2e52504c839839ca),(4,p 0x32631629292239cc),(2,p 0x18c6094a439ce)] ?_
  decide +kernel

theorem step154190 : Forces 17 181 18 [1,3,8,0,15,9,17,6,0,13,10,0,16,14,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step154191 : Forces 17 181 18 [1,3,8,0,15,9,0,6,17,13,10,0,16,14,5,2] [] Required := by
  refine collision 8 10 12 14 30 ?_
  decide +kernel

theorem step171619 : Forces 17 181 19 [1,3,8,0,15,9,0,6,0,13,10,17,16,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x64c4a0b94730939478c41862083102),(4,p 0x64b4a0b94730839478c41862083102),(12,p 0x64b4a0a92730839478c41852082902),(8,p 0x5ca4a0990730739458841842082102),(4,p 0x52524473982108),(2,p 0x12948739c2108)] ?_
  decide +kernel

theorem step171620 : Forces 17 181 19 [1,3,8,18,15,9,0,6,0,13,10,17,16,14,5,2] [] Required := by
  refine collision 0 4 12 14 30 ?_
  decide +kernel

theorem step171621 : Forces 17 181 19 [1,3,8,0,15,9,18,6,0,13,10,17,16,14,5,2] [] Required := by
  refine collision 5 8 11 13 33 ?_
  decide +kernel

theorem step171622 : Forces 17 181 19 [1,3,8,0,15,9,0,6,18,13,10,17,16,14,5,2] [] Required := by
  refine collision 7 10 12 16 37 ?_
  decide +kernel

theorem step154192 : Forces 17 181 18 [1,3,8,0,15,9,0,6,0,13,10,17,16,14,5,2] [] Required := by
  refine splitGap ?_ step171619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171620⟩, True.intro⟩, True.intro⟩, step171621⟩, True.intro⟩, step171622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126923 : Forces 17 181 17 [1,3,8,0,15,9,0,6,0,13,10,0,16,14,5,2] [] Required := by
  refine splitGap ?_ step154188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154189⟩, True.intro⟩, True.intro⟩, step154190⟩, True.intro⟩, step154191⟩, True.intro⟩, True.intro⟩, step154192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100570 : Forces 17 181 16 [1,3,8,0,15,9,0,6,0,13,10,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step126918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126919⟩, True.intro⟩, True.intro⟩, step126920⟩, True.intro⟩, step126921⟩, True.intro⟩, True.intro⟩, step126922⟩, step126923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100571 : Forces 17 181 16 [1,3,8,0,0,9,15,6,0,13,10,0,0,14,5,2] [] Required := by
  refine collision 6 8 13 16 21 ?_
  decide +kernel

theorem step100572 : Forces 17 181 16 [1,3,8,0,0,9,0,6,15,13,10,0,0,14,5,2] [] Required := by
  refine collision 7 9 13 16 21 ?_
  decide +kernel

theorem step126924 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,13,10,15,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x2141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x2141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x84d6b0b94941320e61e58841842082102),(4,p 0x35ad1494911ce61a2108),(2,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step126925 : Forces 17 181 17 [1,3,8,16,0,9,0,6,0,13,10,15,0,14,5,2] [] Required := by
  refine priced 4 [(1,p 0x7cd6b0a94941120e61a2948)] ?_
  decide +kernel

theorem step126926 : Forces 17 181 17 [1,3,8,0,16,9,0,6,0,13,10,15,0,14,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step126927 : Forces 17 181 17 [1,3,8,0,0,9,16,6,0,13,10,15,0,14,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step126928 : Forces 17 181 17 [1,3,8,0,0,9,0,6,16,13,10,15,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a1ce7162108)] ?_
  decide +kernel

theorem step126929 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,13,10,15,16,14,5,2] [] Required := by
  refine priced 9999 [(526,p 0xc98941524e62268c41862083102),(527,p 0xa94941120e61a58841842082102),(1052,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step100573 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,13,10,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step126924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126925⟩, step126926⟩, True.intro⟩, step126927⟩, True.intro⟩, step126928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126930 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,13,10,0,15,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c58d628c98941728e62678c41862083102),(4,p 0x10a0c58d628c96941728e62278c41862083102),(12,p 0x109cc58d628c96941524e62278c41852082902),(8,p 0xd98c58c628b94941320e61e58841842082102),(4,p 0x19318b1494911ce61a2108),(2,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step126931 : Forces 17 181 17 [1,3,8,16,0,9,0,6,0,13,10,0,15,14,5,2] [] Required := by
  refine priced 4 [(1,p 0x6cc62ca94941120e61a2948)] ?_
  decide +kernel

theorem step154193 : Forces 17 181 18 [1,3,8,0,16,9,0,6,0,13,10,0,15,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154194 : Forces 17 181 18 [1,3,8,17,16,9,0,6,0,13,10,0,15,14,5,2] [] Required := by
  refine collision 0 4 12 14 29 ?_
  decide +kernel

theorem step154195 : Forces 17 181 18 [1,3,8,0,16,9,17,6,0,13,10,0,15,14,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step154196 : Forces 17 181 18 [1,3,8,0,16,9,0,6,17,13,10,0,15,14,5,2] [] Required := by
  refine collision 7 10 12 16 36 ?_
  decide +kernel

theorem step171623 : Forces 17 181 19 [1,3,8,0,16,9,0,6,0,13,10,17,15,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x64c4a0b94730939478c41862083102),(4,p 0x64b4a0b94730839478c41862083102),(12,p 0x64b4a0a92730839478c41852082902),(8,p 0x5ca4a0990730739458841842082102),(4,p 0x52524473982108),(2,p 0x12948739c2108)] ?_
  decide +kernel

theorem step171624 : Forces 17 181 19 [1,3,8,18,16,9,0,6,0,13,10,17,15,14,5,2] [] Required := by
  refine collision 3 5 12 15 34 ?_
  decide +kernel

theorem step171625 : Forces 17 181 19 [1,3,8,0,16,9,18,6,0,13,10,17,15,14,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step171626 : Forces 17 181 19 [1,3,8,0,16,9,0,6,18,13,10,17,15,14,5,2] [] Required := by
  refine priced 9997 [(833,p 0xa92730839468c41862083102),(2500,p 0x39ce)] ?_
  decide +kernel

theorem step154197 : Forces 17 181 18 [1,3,8,0,16,9,0,6,0,13,10,17,15,14,5,2] [] Required := by
  refine splitGap ?_ step171623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171624⟩, True.intro⟩, True.intro⟩, step171625⟩, True.intro⟩, step171626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126932 : Forces 17 181 17 [1,3,8,0,16,9,0,6,0,13,10,0,15,14,5,2] [] Required := by
  refine splitGap ?_ step154193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154194⟩, True.intro⟩, True.intro⟩, step154195⟩, True.intro⟩, step154196⟩, True.intro⟩, True.intro⟩, step154197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126933 : Forces 17 181 17 [1,3,8,0,0,9,16,6,0,13,10,0,15,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x63182529162108)] ?_
  decide +kernel

theorem step126934 : Forces 17 181 17 [1,3,8,0,0,9,0,6,16,13,10,0,15,14,5,2] [] Required := by
  refine collision 8 10 12 14 29 ?_
  decide +kernel

theorem step126935 : Forces 17 181 17 [1,3,8,0,0,9,0,6,0,13,10,16,15,14,5,2] [] Required := by
  refine priced 10005 [(556,p 0xc96941524e62268c41862083102),(277,p 0xa94941120e61a48841842082102),(556,p 0xa92941120e61a48841842082102),(1667,p 0x12948739c294a)] ?_
  decide +kernel

theorem step100574 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,13,10,0,15,14,5,2] [] Required := by
  refine splitGap ?_ step126930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126931⟩, step126932⟩, True.intro⟩, step126933⟩, True.intro⟩, step126934⟩, True.intro⟩, True.intro⟩, step126935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80547 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,13,10,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step100568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100569⟩, step100570⟩, True.intro⟩, step100571⟩, True.intro⟩, step100572⟩, True.intro⟩, True.intro⟩, step100573⟩, step100574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63965 : Forces 17 181 14 [1,3,8,0,0,9,0,6,0,13,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80541⟩, step80542⟩, True.intro⟩, step80543⟩, True.intro⟩, step80544⟩, True.intro⟩, True.intro⟩, step80545⟩, step80546⟩, step80547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80548 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,0,10,13,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835841ab36c98941728e62678c41862083102),(4,p 0x10c2835841ab36c96941728e62278c41862083102),(12,p 0x10c2835839ab36c96941524e62278c41852082902),(8,p 0x86135ac32b94941320e61e58841842082102),(4,p 0x84d6b4b9494911ce61a2108),(2,p 0x2135ad2a4a521ce7162108)] ?_
  decide +kernel

theorem step80549 : Forces 17 181 15 [1,3,8,14,0,9,0,6,0,0,10,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac1cd59b64b4a0a9273111ca40c51852882942),(769,p 0x216cd6b0baa4a50447398314a)] ?_
  decide +kernel

theorem step80550 : Forces 17 181 15 [1,3,8,0,14,9,0,6,0,0,10,13,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step80551 : Forces 17 181 15 [1,3,8,0,0,9,14,6,0,0,10,13,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step80552 : Forces 17 181 15 [1,3,8,0,0,9,0,6,14,0,10,13,0,0,5,2] [] Required := by
  refine priced 9999 [(652,p 0x86141ac20d59b314918a41728e62678c41862083102),(73,p 0x86139ac1ad5992d4914a41320e61e58841842082102),(72,p 0x4309ad6192d4914a41320e61a58841842082102),(145,p 0x2174d6b0b94a4911ce61648841842082102),(217,p 0x84d6b452941ce7162108)] ?_
  decide +kernel

theorem step100575 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,14,10,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step100576 : Forces 17 181 16 [1,3,8,15,0,9,0,6,0,14,10,13,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 23 ?_
  decide +kernel

theorem step100577 : Forces 17 181 16 [1,3,8,0,15,9,0,6,0,14,10,13,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step100578 : Forces 17 181 16 [1,3,8,0,0,9,15,6,0,14,10,13,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step100579 : Forces 17 181 16 [1,3,8,0,0,9,0,6,15,14,10,13,0,0,5,2] [] Required := by
  refine priced 5000 [(373,p 0x10c283583dab1ad51728e62268c41862083102),(75,p 0x4309ad61320e61a58841842082102),(149,p 0x109ad6911ce61a2108)] ?_
  decide +kernel

theorem step100580 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,14,10,13,15,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141cd20e61072cc98941728e62278c41862083102),(1,p 0xe73839ce)] ?_
  decide +kernel

theorem step100581 : Forces 17 181 16 [1,3,8,0,0,9,0,6,0,14,10,13,0,15,5,2] [] Required := by
  refine priced 5002 [(304,p 0x2141ac20d58d6a8c98941728e62278c41862083102),(34,p 0x2141ac20d58d6a8c96941524e62278c41862083102),(101,p 0x74d6b0a92941120e61a48841842082102),(203,p 0xd6b499294111ce61a2108)] ?_
  decide +kernel

theorem step80553 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,14,10,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step100575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100576⟩, step100577⟩, True.intro⟩, step100578⟩, True.intro⟩, step100579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100580⟩, step100581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80554 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,0,10,13,14,0,5,2] [] Required := by
  refine priced 28 [(2,p 0x850734839841cb36c98941728e62278c41862083102),(1,p 0x84e734ba64a504483986922106)] ?_
  decide +kernel

theorem step80555 : Forces 17 181 15 [1,3,8,0,0,9,0,6,0,0,10,13,0,14,5,2] [] Required := by
  refine priced 10004 [(115,p 0x42835841ab3ac98941728e62678c41862083102),(115,p 0x42835841ab36c98941728e62678c41862083102),(115,p 0x42835841ab36c98941728e62278c41862083102),(345,p 0x42835841ab36c98941524e62278c41862083102),(115,p 0x1d35ac2ea92941120e61a48841842082102),(574,p 0x35ad2e99294111ce6162108)] ?_
  decide +kernel

theorem step63966 : Forces 17 181 14 [1,3,8,0,0,9,0,6,0,0,10,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step80548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80549⟩, step80550⟩, True.intro⟩, step80551⟩, True.intro⟩, step80552⟩, step80553⟩, True.intro⟩, True.intro⟩, step80554⟩, step80555⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
