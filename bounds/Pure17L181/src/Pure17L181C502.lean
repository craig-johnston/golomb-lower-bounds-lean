import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step80684 : Forces 17 181 15 [1,3,9,0,0,8,0,6,0,10,0,11,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step80685 : Forces 17 181 15 [1,3,9,14,0,8,0,6,0,10,0,11,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step80686 : Forces 17 181 15 [1,3,9,0,14,8,0,6,0,10,0,11,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x86141ac3e6ad464c4a0a94730939478c41862083102),(1,p 0xe9ad68b5ac39ce)] ?_
  decide +kernel

theorem step100890 : Forces 17 181 16 [1,3,9,0,0,8,14,6,0,10,0,11,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step100891 : Forces 17 181 16 [1,3,9,15,0,8,14,6,0,10,0,11,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step100892 : Forces 17 181 16 [1,3,9,0,15,8,14,6,0,10,0,11,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x430a0d61d356a325a50292714930949478c41862083102),(715,p 0x85b35ac325ad44c94a02108),(714,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step100893 : Forces 17 181 16 [1,3,9,0,0,8,14,6,15,10,0,11,0,0,5,2] [] Required := by
  refine priced 10003 [(337,p 0x10c2835874d5a862d231682668c41862083102),(450,p 0x10c283586cd5a862d22d682268a41852082902),(224,p 0x42e9ad6192d6a1a48841842082102),(450,p 0x10b66b5864b5a86922106),(112,p 0x10b66b58316b1a2108)] ?_
  decide +kernel

theorem step127422 : Forces 17 181 17 [1,3,9,0,0,8,14,6,0,10,15,11,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step127423 : Forces 17 181 17 [1,3,9,16,0,8,14,6,0,10,15,11,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step127424 : Forces 17 181 17 [1,3,9,0,16,8,14,6,0,10,15,11,0,0,5,2] [] Required := by
  refine priced 10004 [(488,p 0x218506b0835641aa366a50312716930a49489041882084102),(244,p 0x426b5a5494a02108),(975,p 0x3a6b5a)] ?_
  decide +kernel

theorem step127425 : Forces 17 181 17 [1,3,9,0,0,8,14,6,16,10,15,11,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step154643 : Forces 17 181 18 [1,3,9,0,0,8,14,6,0,10,15,11,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154644 : Forces 17 181 18 [1,3,9,17,0,8,14,6,0,10,15,11,16,0,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step154645 : Forces 17 181 18 [1,3,9,0,17,8,14,6,0,10,15,11,16,0,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step154646 : Forces 17 181 18 [1,3,9,0,0,8,14,6,17,10,15,11,16,0,5,2] [] Required := by
  refine collision 8 10 11 13 27 ?_
  decide +kernel

theorem step154647 : Forces 17 181 18 [1,3,9,0,0,8,14,6,0,10,15,11,16,17,5,2] [] Required := by
  refine collision 5 7 13 15 22 ?_
  decide +kernel

theorem step127426 : Forces 17 181 17 [1,3,9,0,0,8,14,6,0,10,15,11,16,0,5,2] [] Required := by
  refine splitGap ?_ step154643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154644⟩, step154645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127427 : Forces 17 181 17 [1,3,9,0,0,8,14,6,0,10,15,11,0,16,5,2] [] Required := by
  refine priced 2 [(1,p 0x366b584c94a06922106)] ?_
  decide +kernel

theorem step100894 : Forces 17 181 16 [1,3,9,0,0,8,14,6,0,10,15,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step127422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127423⟩, step127424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127426⟩, step127427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127428 : Forces 17 181 17 [1,3,9,0,0,8,14,6,0,10,0,11,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step127429 : Forces 17 181 17 [1,3,9,16,0,8,14,6,0,10,0,11,15,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step127430 : Forces 17 181 17 [1,3,9,0,16,8,14,6,0,10,0,11,15,0,5,2] [] Required := by
  refine priced 10002 [(134,p 0x2141cd20e621416a366a50312716930a49489041882084102),(806,p 0x10a0e690730d9ab5172d2814938949868a41852082902),(67,p 0x41ce325ad45494a02108),(537,p 0xe7385ad6)] ?_
  decide +kernel

theorem step127431 : Forces 17 181 17 [1,3,9,0,0,8,14,6,16,10,0,11,15,0,5,2] [] Required := by
  refine collision 8 10 11 13 26 ?_
  decide +kernel

theorem step127432 : Forces 17 181 17 [1,3,9,0,0,8,14,6,0,10,16,11,15,0,5,2] [] Required := by
  refine collision 9 11 11 13 26 ?_
  decide +kernel

theorem step127433 : Forces 17 181 17 [1,3,9,0,0,8,14,6,0,10,0,11,15,16,5,2] [] Required := by
  refine priced 10001 [(714,p 0x366ad45cb4a0524e25262268a41852082902),(715,p 0x1b316a2a525025271e58841842082102),(714,p 0xb5ac294a)] ?_
  decide +kernel

theorem step100895 : Forces 17 181 16 [1,3,9,0,0,8,14,6,0,10,0,11,15,0,5,2] [] Required := by
  refine splitGap ?_ step127428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127429⟩, step127430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127431⟩, True.intro⟩, step127432⟩, True.intro⟩, True.intro⟩, step127433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100896 : Forces 17 181 16 [1,3,9,0,0,8,14,6,0,10,0,11,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step80687 : Forces 17 181 15 [1,3,9,0,0,8,14,6,0,10,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step100890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100891⟩, step100892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100893⟩, True.intro⟩, step100894⟩, True.intro⟩, step100895⟩, step100896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80688 : Forces 17 181 15 [1,3,9,0,0,8,0,6,14,10,0,11,0,0,5,2] [] Required := by
  refine priced 10000 [(357,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(134,p 0x86141ac3a6ad4316918b41528e62268c41852082902),(357,p 0x86141ac366ad4316916b41528e62268c41852082902),(90,p 0x4309ad619316a16b49320e61a48841842082102),(133,p 0x85d35ac325ad44483986922106),(179,p 0x84d6b4c96b5111ce61a2108)] ?_
  decide +kernel

theorem step100897 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,10,14,11,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step100898 : Forces 17 181 16 [1,3,9,15,0,8,0,6,0,10,14,11,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step100899 : Forces 17 181 16 [1,3,9,0,15,8,0,6,0,10,14,11,0,0,5,2] [] Required := by
  refine priced 14 [(1,p 0x430a0d6106ac735464c4a0b94730939488c41862083102)] ?_
  decide +kernel

theorem step127434 : Forces 17 181 17 [1,3,9,0,0,8,15,6,0,10,14,11,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step127435 : Forces 17 181 17 [1,3,9,16,0,8,15,6,0,10,14,11,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step127436 : Forces 17 181 17 [1,3,9,0,16,8,15,6,0,10,14,11,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step127437 : Forces 17 181 17 [1,3,9,0,0,8,15,6,16,10,14,11,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa2678c41862083102),(4,p 0x218506b0835635aa2278c41862083102),(12,p 0x218506b0735635aa2278c41852082902),(8,p 0x86135ac1e58841842082102),(4,p 0x2135ad1a2108),(2,p 0x2135ad162108)] ?_
  decide +kernel

theorem step154648 : Forces 17 181 18 [1,3,9,0,0,8,15,6,0,10,14,11,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154649 : Forces 17 181 18 [1,3,9,17,0,8,15,6,0,10,14,11,16,0,5,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step154650 : Forces 17 181 18 [1,3,9,0,17,8,15,6,0,10,14,11,16,0,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step154651 : Forces 17 181 18 [1,3,9,0,0,8,15,6,17,10,14,11,16,0,5,2] [] Required := by
  refine collision 8 10 11 13 27 ?_
  decide +kernel

theorem step154652 : Forces 17 181 18 [1,3,9,0,0,8,15,6,0,10,14,11,16,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step127438 : Forces 17 181 17 [1,3,9,0,0,8,15,6,0,10,14,11,16,0,5,2] [] Required := by
  refine splitGap ?_ step154648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154649⟩, step154650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127439 : Forces 17 181 17 [1,3,9,0,0,8,15,6,0,10,14,11,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step100900 : Forces 17 181 16 [1,3,9,0,0,8,15,6,0,10,14,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step127434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127435⟩, step127436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127438⟩, step127439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100901 : Forces 17 181 16 [1,3,9,0,0,8,0,6,15,10,14,11,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step100902 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,10,14,11,15,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x42839a41cc20e58e728c98941728e62278c41862083102)] ?_
  decide +kernel

theorem step127440 : Forces 17 181 17 [1,3,9,0,0,8,0,6,0,10,14,11,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x2141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x2141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x84d6b0b94941320e61e58841842082102),(4,p 0x35ad1494911ce61a2108),(2,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step127441 : Forces 17 181 17 [1,3,9,16,0,8,0,6,0,10,14,11,0,15,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step127442 : Forces 17 181 17 [1,3,9,0,16,8,0,6,0,10,14,11,0,15,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step127443 : Forces 17 181 17 [1,3,9,0,0,8,16,6,0,10,14,11,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step127444 : Forces 17 181 17 [1,3,9,0,0,8,0,6,16,10,14,11,0,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step127445 : Forces 17 181 17 [1,3,9,0,0,8,0,6,0,10,14,11,16,15,5,2] [] Required := by
  refine priced 9998 [(357,p 0xc98941728e62678c41862083102),(357,p 0xc98941528e62278c41862083102),(179,p 0xa94941120e61a48841842082102)] ?_
  decide +kernel

theorem step100903 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,10,14,11,0,15,5,2] [] Required := by
  refine splitGap ?_ step127440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127441⟩, step127442⟩, True.intro⟩, step127443⟩, True.intro⟩, step127444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80689 : Forces 17 181 15 [1,3,9,0,0,8,0,6,0,10,14,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step100897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100898⟩, step100899⟩, True.intro⟩, step100900⟩, True.intro⟩, step100901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100902⟩, step100903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100904 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,10,0,11,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a8c98941728e62678c41862083102),(4,p 0x850734839884d5a8c96941728e62278c41862083102),(12,p 0x850734839874d5a8c96941524e62278c41852082902),(8,p 0x42839a64c5a8b94941320e61e58841842082102),(4,p 0x20e7192d6a1494911ce61a2108),(2,p 0x20e70b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step100905 : Forces 17 181 16 [1,3,9,15,0,8,0,6,0,10,0,11,14,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x42839a41cc3a6ad464c4a0a9473111ca40c51862883142),(1,p 0x42839a64c5a8a94941120e61a2948),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step100906 : Forces 17 181 16 [1,3,9,0,15,8,0,6,0,10,0,11,14,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0x42839a41cc426ad464c4a0a94730939478c41862083102),(454,p 0x42839a41cc366ad45cb4a0a92730839468a41852082902),(455,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step127446 : Forces 17 181 17 [1,3,9,0,0,8,15,6,0,10,0,11,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step127447 : Forces 17 181 17 [1,3,9,16,0,8,15,6,0,10,0,11,14,0,5,2] [] Required := by
  refine collision 2 4 11 13 25 ?_
  decide +kernel

theorem step127448 : Forces 17 181 17 [1,3,9,0,16,8,15,6,0,10,0,11,14,0,5,2] [] Required := by
  refine priced 10002 [(134,p 0x2141cd20e621416a366a50312716930a49489041882084102),(806,p 0x10a0e690730d9ab5172d2814938949868a41852082902),(67,p 0x41ce325ad45494a02108),(537,p 0xe7385ad6)] ?_
  decide +kernel

theorem step127449 : Forces 17 181 17 [1,3,9,0,0,8,15,6,16,10,0,11,14,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x85073483986cd5a862d22d682268c41852082902),(417,p 0x109ce6992d6a1a48841842082102),(833,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step154653 : Forces 17 181 18 [1,3,9,0,0,8,15,6,0,10,16,11,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154654 : Forces 17 181 18 [1,3,9,17,0,8,15,6,0,10,16,11,14,0,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step154655 : Forces 17 181 18 [1,3,9,0,17,8,15,6,0,10,16,11,14,0,5,2] [] Required := by
  refine collision 4 6 11 13 25 ?_
  decide +kernel

theorem step154656 : Forces 17 181 18 [1,3,9,0,0,8,15,6,17,10,16,11,14,0,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step171779 : Forces 17 181 19 [1,3,9,0,0,8,15,6,0,10,16,11,14,17,5,2] [18] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e29262678c41862083102),(4,p 0x64b4a05a4e29262278c41862083102),(12,p 0x64b4a0524e25262278c41852082902),(8,p 0x2e525025271e58841842082102),(4,p 0x29291a2108),(2,p 0x2529162108)] ?_
  decide +kernel

theorem step171780 : Forces 17 181 19 [1,3,9,18,0,8,15,6,0,10,16,11,14,17,5,2] [] Required := by
  refine collision 0 4 12 14 31 ?_
  decide +kernel

theorem step171781 : Forces 17 181 19 [1,3,9,0,18,8,15,6,0,10,16,11,14,17,5,2] [] Required := by
  refine collision 4 8 11 15 47 ?_
  decide +kernel

theorem step171782 : Forces 17 181 19 [1,3,9,0,0,8,15,6,18,10,16,11,14,17,5,2] [] Required := by
  refine collision 7 9 13 16 24 ?_
  decide +kernel

theorem step154657 : Forces 17 181 18 [1,3,9,0,0,8,15,6,0,10,16,11,14,17,5,2] [] Required := by
  refine splitGap ?_ step171779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171780⟩, step171781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127450 : Forces 17 181 17 [1,3,9,0,0,8,15,6,0,10,16,11,14,0,5,2] [] Required := by
  refine splitGap ?_ step154653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154654⟩, step154655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127451 : Forces 17 181 17 [1,3,9,0,0,8,15,6,0,10,0,11,14,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step100907 : Forces 17 181 16 [1,3,9,0,0,8,15,6,0,10,0,11,14,0,5,2] [] Required := by
  refine splitGap ?_ step127446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127447⟩, step127448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127449⟩, True.intro⟩, step127450⟩, True.intro⟩, True.intro⟩, step127451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100908 : Forces 17 181 16 [1,3,9,0,0,8,0,6,15,10,0,11,14,0,5,2] [] Required := by
  refine collision 8 10 11 13 25 ?_
  decide +kernel

theorem step100909 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,10,15,11,14,0,5,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step100910 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,10,0,11,14,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x74d5a8b96941524e62268a41852082902)] ?_
  decide +kernel

theorem step80690 : Forces 17 181 15 [1,3,9,0,0,8,0,6,0,10,0,11,14,0,5,2] [] Required := by
  refine splitGap ?_ step100904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100905⟩, step100906⟩, True.intro⟩, step100907⟩, True.intro⟩, step100908⟩, True.intro⟩, step100909⟩, True.intro⟩, True.intro⟩, step100910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100911 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,10,0,11,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step100912 : Forces 17 181 16 [1,3,9,15,0,8,0,6,0,10,0,11,0,14,5,2] [] Required := by
  refine priced 10005 [(556,p 0x2141ac366ad464b4a0a92731118a40c51862883142),(1111,p 0x3a6b5864b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step127452 : Forces 17 181 17 [1,3,9,0,15,8,0,6,0,10,0,11,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step127453 : Forces 17 181 17 [1,3,9,16,15,8,0,6,0,10,0,11,0,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c8),(4,p 0x2141ac426ad464b4a0b94730839439c8),(12,p 0x2141ac3a6ad464b4a0a92730839439c8),(8,p 0x109ad619316a2e52504c839839ca),(4,p 0x35ad325ad429292239cc),(2,p 0x35ad16b5894a439ce)] ?_
  decide +kernel

theorem step154658 : Forces 17 181 18 [1,3,9,0,15,8,16,6,0,10,0,11,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step154659 : Forces 17 181 18 [1,3,9,17,15,8,16,6,0,10,0,11,0,14,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step154660 : Forces 17 181 18 [1,3,9,0,15,8,16,6,17,10,0,11,0,14,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step171783 : Forces 17 181 19 [1,3,9,0,15,8,16,6,0,10,17,11,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step171784 : Forces 17 181 19 [1,3,9,18,15,8,16,6,0,10,17,11,0,14,5,2] [] Required := by
  refine collision 2 4 9 11 27 ?_
  decide +kernel

theorem step171785 : Forces 17 181 19 [1,3,9,0,15,8,16,6,18,10,17,11,0,14,5,2] [] Required := by
  refine collision 8 10 10 12 28 ?_
  decide +kernel

theorem step171786 : Forces 17 181 19 [1,3,9,0,15,8,16,6,0,10,17,11,18,14,5,2] [] Required := by
  refine collision 4 7 12 16 39 ?_
  decide +kernel

theorem step154661 : Forces 17 181 18 [1,3,9,0,15,8,16,6,0,10,17,11,0,14,5,2] [] Required := by
  refine splitGap ?_ step171783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171787 : Forces 17 181 19 [1,3,9,0,15,8,16,6,0,10,0,11,17,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x21356a3262502d2714930949478c41862083102),(4,p 0x109ab5192d2816938a49878c41862083102),(12,p 0xe9ab5192d2814938949878c41852082902),(8,p 0x64c5a8b94940949c58841842082102),(4,p 0xc96b50a4a42108),(2,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step171788 : Forces 17 181 19 [1,3,9,18,15,8,16,6,0,10,0,11,17,14,5,2] [] Required := by
  refine collision 0 4 12 14 31 ?_
  decide +kernel

theorem step171789 : Forces 17 181 19 [1,3,9,0,15,8,16,6,18,10,0,11,17,14,5,2] [] Required := by
  refine collision 8 10 11 13 28 ?_
  decide +kernel

theorem step171790 : Forces 17 181 19 [1,3,9,0,15,8,16,6,0,10,18,11,17,14,5,2] [] Required := by
  refine collision 9 11 11 13 28 ?_
  decide +kernel

theorem step154662 : Forces 17 181 18 [1,3,9,0,15,8,16,6,0,10,0,11,17,14,5,2] [] Required := by
  refine splitGap ?_ step171787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171789⟩, True.intro⟩, step171790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127454 : Forces 17 181 17 [1,3,9,0,15,8,16,6,0,10,0,11,0,14,5,2] [] Required := by
  refine splitGap ?_ step154658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154660⟩, True.intro⟩, step154661⟩, True.intro⟩, step154662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127455 : Forces 17 181 17 [1,3,9,0,15,8,0,6,16,10,0,11,0,14,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0d61d356a18b48c5a0a94730939468c41862083102),(834,p 0x1ad68b5ac39ce)] ?_
  decide +kernel

theorem step154663 : Forces 17 181 18 [1,3,9,0,15,8,0,6,0,10,16,11,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x10a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x426b585ca4a0990730739458841842082102),(4,p 0xd6b452524473982108),(2,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step154664 : Forces 17 181 18 [1,3,9,17,15,8,0,6,0,10,16,11,0,14,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step154665 : Forces 17 181 18 [1,3,9,0,15,8,17,6,0,10,16,11,0,14,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step154666 : Forces 17 181 18 [1,3,9,0,15,8,0,6,17,10,16,11,0,14,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step171791 : Forces 17 181 19 [1,3,9,0,15,8,0,6,0,10,16,11,17,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x64c4a0b94730939478c41862083102),(4,p 0x64b4a0b94730839478c41862083102),(12,p 0x64b4a0a92730839478c41852082902),(8,p 0x5ca4a0990730739458841842082102),(4,p 0x52524473982108),(2,p 0x12948739c2108)] ?_
  decide +kernel

theorem step171792 : Forces 17 181 19 [1,3,9,18,15,8,0,6,0,10,16,11,17,14,5,2] [] Required := by
  refine collision 0 4 12 14 31 ?_
  decide +kernel

theorem step171793 : Forces 17 181 19 [1,3,9,0,15,8,18,6,0,10,16,11,17,14,5,2] [] Required := by
  refine collision 4 8 11 15 47 ?_
  decide +kernel

theorem step171794 : Forces 17 181 19 [1,3,9,0,15,8,0,6,18,10,16,11,17,14,5,2] [] Required := by
  refine collision 8 10 11 13 28 ?_
  decide +kernel

theorem step154667 : Forces 17 181 18 [1,3,9,0,15,8,0,6,0,10,16,11,17,14,5,2] [] Required := by
  refine splitGap ?_ step171791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171792⟩, True.intro⟩, True.intro⟩, step171793⟩, True.intro⟩, step171794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127456 : Forces 17 181 17 [1,3,9,0,15,8,0,6,0,10,16,11,0,14,5,2] [] Required := by
  refine splitGap ?_ step154663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154664⟩, True.intro⟩, True.intro⟩, step154665⟩, True.intro⟩, step154666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154668 : Forces 17 181 18 [1,3,9,0,15,8,0,6,0,10,0,11,16,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x426ad464c4a0b94730939478c41862083102),(4,p 0x426ad464b4a0b94730839478c41862083102),(12,p 0x3a6ad464b4a0a92730839478c41852082902),(8,p 0x3262d45ca4a0990730739458841842082102),(4,p 0x64b5a852524473982108),(2,p 0x2d6b12948739c2108)] ?_
  decide +kernel

theorem step154669 : Forces 17 181 18 [1,3,9,17,15,8,0,6,0,10,0,11,16,14,5,2] [] Required := by
  refine collision 0 4 12 14 30 ?_
  decide +kernel

theorem step154670 : Forces 17 181 18 [1,3,9,0,15,8,17,6,0,10,0,11,16,14,5,2] [] Required := by
  refine collision 4 8 11 15 46 ?_
  decide +kernel

theorem step154671 : Forces 17 181 18 [1,3,9,0,15,8,0,6,17,10,0,11,16,14,5,2] [] Required := by
  refine collision 8 10 11 13 27 ?_
  decide +kernel

theorem step154672 : Forces 17 181 18 [1,3,9,0,15,8,0,6,0,10,17,11,16,14,5,2] [] Required := by
  refine collision 9 11 11 13 27 ?_
  decide +kernel

theorem step127457 : Forces 17 181 17 [1,3,9,0,15,8,0,6,0,10,0,11,16,14,5,2] [] Required := by
  refine splitGap ?_ step154668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154669⟩, True.intro⟩, True.intro⟩, step154670⟩, True.intro⟩, step154671⟩, True.intro⟩, step154672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100913 : Forces 17 181 16 [1,3,9,0,15,8,0,6,0,10,0,11,0,14,5,2] [] Required := by
  refine splitGap ?_ step127452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127453⟩, True.intro⟩, True.intro⟩, step127454⟩, True.intro⟩, step127455⟩, True.intro⟩, step127456⟩, True.intro⟩, step127457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100914 : Forces 17 181 16 [1,3,9,0,0,8,15,6,0,10,0,11,0,14,5,2] [] Required := by
  refine collision 6 8 13 16 21 ?_
  decide +kernel

theorem step100915 : Forces 17 181 16 [1,3,9,0,0,8,0,6,15,10,0,11,0,14,5,2] [] Required := by
  refine collision 7 9 13 16 21 ?_
  decide +kernel

theorem step127458 : Forces 17 181 17 [1,3,9,0,0,8,0,6,0,10,15,11,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x2141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x2141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x84d6b0b94941320e61e58841842082102),(4,p 0x35ad1494911ce61a2108),(2,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step127459 : Forces 17 181 17 [1,3,9,16,0,8,0,6,0,10,15,11,0,14,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step154673 : Forces 17 181 18 [1,3,9,0,16,8,0,6,0,10,15,11,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x10a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x426b585ca4a0990730739458841842082102),(4,p 0xd6b452524473982108),(2,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step154674 : Forces 17 181 18 [1,3,9,17,16,8,0,6,0,10,15,11,0,14,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step154675 : Forces 17 181 18 [1,3,9,0,16,8,17,6,0,10,15,11,0,14,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step154676 : Forces 17 181 18 [1,3,9,0,16,8,0,6,17,10,15,11,0,14,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d58d6a8b94730939478c41862083102)] ?_
  decide +kernel

theorem step154677 : Forces 17 181 18 [1,3,9,0,16,8,0,6,0,10,15,11,17,14,5,2] [] Required := by
  refine collision 9 12 12 15 36 ?_
  decide +kernel

theorem step127460 : Forces 17 181 17 [1,3,9,0,16,8,0,6,0,10,15,11,0,14,5,2] [] Required := by
  refine splitGap ?_ step154673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154674⟩, True.intro⟩, True.intro⟩, step154675⟩, True.intro⟩, step154676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154678 : Forces 17 181 18 [1,3,9,0,0,8,16,6,0,10,15,11,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x10a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x2135ac2e525025271e58841842082102),(4,p 0x6b5a29291a2108),(2,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step154679 : Forces 17 181 18 [1,3,9,17,0,8,16,6,0,10,15,11,0,14,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step154680 : Forces 17 181 18 [1,3,9,0,17,8,16,6,0,10,15,11,0,14,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step154681 : Forces 17 181 18 [1,3,9,0,0,8,16,6,17,10,15,11,0,14,5,2] [] Required := by
  refine priced 2 [(1,p 0x6cd6b06922106)] ?_
  decide +kernel

theorem step154682 : Forces 17 181 18 [1,3,9,0,0,8,16,6,0,10,15,11,17,14,5,2] [] Required := by
  refine collision 9 12 12 15 36 ?_
  decide +kernel

theorem step127461 : Forces 17 181 17 [1,3,9,0,0,8,16,6,0,10,15,11,0,14,5,2] [] Required := by
  refine splitGap ?_ step154678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154679⟩, step154680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127462 : Forces 17 181 17 [1,3,9,0,0,8,0,6,16,10,15,11,0,14,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step127463 : Forces 17 181 17 [1,3,9,0,0,8,0,6,0,10,15,11,16,14,5,2] [] Required := by
  refine priced 9999 [(645,p 0xc98941528e62278c41862083102),(323,p 0xa94941120e61a48841842082102),(322,p 0xa92941120e61a2108),(323,p 0x739c294a)] ?_
  decide +kernel

theorem step100916 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,10,15,11,0,14,5,2] [] Required := by
  refine splitGap ?_ step127458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127459⟩, step127460⟩, True.intro⟩, step127461⟩, True.intro⟩, step127462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100917 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,10,0,11,15,14,5,2] [] Required := by
  refine priced 10000 [(667,p 0x74d5a8c96941524e62268c41852082902),(166,p 0x6cd5a8b96941524e62268a41852082902),(334,p 0x64c5a8a94941120e61e58841842082102),(166,p 0x64b5a8a92941120e61a2108),(167,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step80691 : Forces 17 181 15 [1,3,9,0,0,8,0,6,0,10,0,11,0,14,5,2] [] Required := by
  refine splitGap ?_ step100911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100912⟩, step100913⟩, True.intro⟩, step100914⟩, True.intro⟩, step100915⟩, True.intro⟩, step100916⟩, True.intro⟩, step100917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64024 : Forces 17 181 14 [1,3,9,0,0,8,0,6,0,10,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step80684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80685⟩, step80686⟩, True.intro⟩, step80687⟩, True.intro⟩, step80688⟩, True.intro⟩, step80689⟩, True.intro⟩, step80690⟩, step80691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42322 : Forces 17 181 13 [1,3,9,0,0,8,0,6,0,10,0,11,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step64024
  decide +kernel

theorem step22017 : Forces 17 181 12 [1,3,9,0,0,8,0,6,0,10,0,11,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step42322
  decide +kernel

theorem step22018 : Forces 17 181 12 [1,3,9,0,0,8,0,6,0,10,0,0,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e6a16cd5a8b96941524e62268a41852082902),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step22019 : Forces 17 181 12 [1,3,9,0,0,8,0,6,0,10,0,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac4a521ce7162108)] ?_
  decide +kernel

end Pure17L181
