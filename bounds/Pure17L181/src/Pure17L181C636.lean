import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step82256 : Forces 17 181 15 [1,3,9,0,0,8,0,10,0,6,0,0,11,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8c98941728e62678c41862083102),(4,p 0x10a0e6a184d5a8c96941728e62278c41862083102),(12,p 0x10a0e6a174d5a8c96941524e62278c41852082902),(8,p 0x10a0e69b64c5a8b94941320e61e58841842082102),(4,p 0x839c6592d6a1494911ce61a2108),(2,p 0x839c64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step82257 : Forces 17 181 15 [1,3,9,14,0,8,0,10,0,6,0,0,11,0,5,2] [] Required := by
  refine priced 10000 [(465,p 0x8507350b66ad464b4a0a9473111ca40c51862883142),(233,p 0x850734eb66ad45ca4a0990730f18a40a51852882942),(697,p 0x10a0e69b64c5a8b94941120e61a2948),(698,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step103063 : Forces 17 181 16 [1,3,9,0,14,8,0,10,0,6,0,0,11,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a0b94730939478c41862083102),(4,p 0x8507350c26ad464b4a0b94730839478c41862083102),(12,p 0x8507350ba6ad464b4a0a92730839478c41852082902),(8,p 0x850734db262d45ca4a0990730739458841842082102),(4,p 0x20e71964b5a852524473982108),(2,p 0x20e7192d6b12948739c2108)] ?_
  decide +kernel

theorem step103064 : Forces 17 181 16 [1,3,9,15,14,8,0,10,0,6,0,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a0b94730939439c8),(4,p 0x8507350c26ad464b4a0b94730839439c8),(12,p 0x8507350ba6ad464b4a0a92730839439c8),(8,p 0x42839a6d9316a2e52504c839839ca),(4,p 0x10738cb25ad429292239cc),(2,p 0x10738c96b5894a439ce)] ?_
  decide +kernel

theorem step130263 : Forces 17 181 17 [1,3,9,0,14,8,15,10,0,6,0,0,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a861356a3262502d2714930949478c41862083102),(4,p 0x2141cd4309ab5192d2816938a49878c41862083102),(12,p 0x2141cd42e9ab5192d2814938949878c41852082902),(8,p 0x10a0e69b64c5a8b94940949c58841842082102),(4,p 0x41ce32c96b50a4a42108),(2,p 0x10738c96b5894a42108)] ?_
  decide +kernel

theorem step130264 : Forces 17 181 17 [1,3,9,16,14,8,15,10,0,6,0,0,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step130265 : Forces 17 181 17 [1,3,9,0,14,8,15,10,16,6,0,0,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step130266 : Forces 17 181 17 [1,3,9,0,14,8,15,10,0,6,16,0,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step130267 : Forces 17 181 17 [1,3,9,0,14,8,15,10,0,6,0,16,11,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0e690730e9ab5192d2814938a49878c41862083102),(1539,p 0x1ce70b5ac4a52),(769,p 0xe7385ad6)] ?_
  decide +kernel

theorem step130268 : Forces 17 181 17 [1,3,9,0,14,8,15,10,0,6,0,0,11,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step103065 : Forces 17 181 16 [1,3,9,0,14,8,15,10,0,6,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step130263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130265⟩, True.intro⟩, step130266⟩, step130267⟩, True.intro⟩, step130268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103066 : Forces 17 181 16 [1,3,9,0,14,8,0,10,15,6,0,0,11,0,5,2] [] Required := by
  refine priced 5001 [(111,p 0x42839a861396a1ab48c5a0b94730a39478c41862083102),(278,p 0x42839a85b356a18b48b5a0a94730839468c41862083102),(222,p 0x84e734dae5ad44473982108)] ?_
  decide +kernel

theorem step130269 : Forces 17 181 17 [1,3,9,0,14,8,0,10,0,6,15,0,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step130270 : Forces 17 181 17 [1,3,9,16,14,8,0,10,0,6,15,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step156700 : Forces 17 181 18 [1,3,9,0,14,8,16,10,0,6,15,0,11,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step156701 : Forces 17 181 18 [1,3,9,17,14,8,16,10,0,6,15,0,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step156702 : Forces 17 181 18 [1,3,9,0,14,8,16,10,17,6,15,0,11,0,5,2] [] Required := by
  refine collision 4 7 8 11 38 ?_
  decide +kernel

theorem step156703 : Forces 17 181 18 [1,3,9,0,14,8,16,10,0,6,15,17,11,0,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step156704 : Forces 17 181 18 [1,3,9,0,14,8,16,10,0,6,15,0,11,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step130271 : Forces 17 181 17 [1,3,9,0,14,8,16,10,0,6,15,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step156700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156702⟩, True.intro⟩, True.intro⟩, step156703⟩, True.intro⟩, step156704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130272 : Forces 17 181 17 [1,3,9,0,14,8,0,10,16,6,15,0,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step130273 : Forces 17 181 17 [1,3,9,0,14,8,0,10,0,6,15,16,11,0,5,2] [] Required := by
  refine priced 9998 [(56,p 0x2141cd20e61072c83946cd4a0b96730a39488e41872083902),(226,p 0x2141cd20e61072c7b946cc4a0b94730939478c41862083102),(509,p 0x10a0e690730739664b4a0a94730839468c41862083102),(904,p 0xe73839ce)] ?_
  decide +kernel

theorem step130274 : Forces 17 181 17 [1,3,9,0,14,8,0,10,0,6,15,0,11,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step103067 : Forces 17 181 16 [1,3,9,0,14,8,0,10,0,6,15,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step130269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130270⟩, True.intro⟩, True.intro⟩, step130271⟩, True.intro⟩, step130272⟩, True.intro⟩, True.intro⟩, step130273⟩, True.intro⟩, step130274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103068 : Forces 17 181 16 [1,3,9,0,14,8,0,10,0,6,0,15,11,0,5,2] [] Required := by
  refine priced 9999 [(65,p 0x42839a41cc4272d46cc4a0b94730939478c41862083102),(327,p 0x42839a41cc3a6ad464b4a0a94730839468c41862083102),(196,p 0x42839a41cc366ad464b4a0a94730839468c41852082902),(327,p 0x42839a41cc366ad464b4a0a92730839468c41852082902),(980,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step103069 : Forces 17 181 16 [1,3,9,0,14,8,0,10,0,6,0,0,11,15,5,2] [] Required := by
  refine collision 4 6 13 16 22 ?_
  decide +kernel

theorem step82258 : Forces 17 181 15 [1,3,9,0,14,8,0,10,0,6,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step103063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103064⟩, True.intro⟩, True.intro⟩, step103065⟩, True.intro⟩, step103066⟩, True.intro⟩, step103067⟩, step103068⟩, True.intro⟩, step103069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103070 : Forces 17 181 16 [1,3,9,0,0,8,14,10,0,6,0,0,11,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a05a4e29262678c41862083102),(4,p 0x8507350c26ad464b4a05a4e29262278c41862083102),(12,p 0x8507350ba6ad464b4a0524e25262278c41852082902),(8,p 0x42839a6d9316a2e525025271e58841842082102),(4,p 0x10738cb25ad429291a2108),(2,p 0x41ce325ad62529162108)] ?_
  decide +kernel

theorem step103071 : Forces 17 181 16 [1,3,9,15,0,8,14,10,0,6,0,0,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step130275 : Forces 17 181 17 [1,3,9,0,15,8,14,10,0,6,0,0,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a861356a3262502d2714930949478c41862083102),(4,p 0x2141cd4309ab5192d2816938a49878c41862083102),(12,p 0x2141cd42e9ab5192d2814938949878c41852082902),(8,p 0x10a0e69b64c5a8b94940949c58841842082102),(4,p 0x41ce32c96b50a4a42108),(2,p 0x10738c96b5894a42108)] ?_
  decide +kernel

theorem step130276 : Forces 17 181 17 [1,3,9,16,15,8,14,10,0,6,0,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd4309ab519312816938a4984a4a),(4,p 0x10a0e6a184d5a8c96940b49c524c),(12,p 0x10a0e6a174d5a8c96940a49c4a4c),(8,p 0x850734db262d45ca4a04a4e),(4,p 0x20e71964b5a85252),(2,p 0x839c64b5ac4a52)] ?_
  decide +kernel

theorem step130277 : Forces 17 181 17 [1,3,9,0,15,8,14,10,16,6,0,0,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step130278 : Forces 17 181 17 [1,3,9,0,15,8,14,10,0,6,16,0,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step130279 : Forces 17 181 17 [1,3,9,0,15,8,14,10,0,6,0,16,11,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0e690730e9ab5192d2814938a49878c41862083102),(2,p 0x10a0e690730d9ab5192d2814938a49868c41852082902),(5,p 0xe7385ad6)] ?_
  decide +kernel

theorem step130280 : Forces 17 181 17 [1,3,9,0,15,8,14,10,0,6,0,0,11,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step103072 : Forces 17 181 16 [1,3,9,0,15,8,14,10,0,6,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step130275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130277⟩, True.intro⟩, step130278⟩, step130279⟩, True.intro⟩, step130280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103073 : Forces 17 181 16 [1,3,9,0,0,8,14,10,15,6,0,0,11,0,5,2] [] Required := by
  refine priced 9999 [(104,p 0x10a0e6a16cd5a862d22d682278c41862083102),(729,p 0x10a0e6a16cd5a862d22d682268a41852082902),(417,p 0x850734db262d42d691e58841842082102),(417,p 0xb5ac294a)] ?_
  decide +kernel

theorem step130281 : Forces 17 181 17 [1,3,9,0,0,8,14,10,0,6,15,0,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step130282 : Forces 17 181 17 [1,3,9,16,0,8,14,10,0,6,15,0,11,0,5,2] [] Required := by
  refine priced 9999 [(526,p 0x2141cd426b16358a325a5029271493111ca40c51862883142),(1053,p 0x109ee69b318b18c51529281a2948)] ?_
  decide +kernel

theorem step130283 : Forces 17 181 17 [1,3,9,0,16,8,14,10,0,6,15,0,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step130284 : Forces 17 181 17 [1,3,9,0,0,8,14,10,16,6,15,0,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step156705 : Forces 17 181 18 [1,3,9,0,0,8,14,10,0,6,15,16,11,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step156706 : Forces 17 181 18 [1,3,9,17,0,8,14,10,0,6,15,16,11,0,5,2] [] Required := by
  refine priced 5000 [(263,p 0x850734839839cb325a5029271293111ca40c51862883142),(395,p 0x2141cd2e525025271e2948)] ?_
  decide +kernel

theorem step156707 : Forces 17 181 18 [1,3,9,0,17,8,14,10,0,6,15,16,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x10a0e690730839641ca3662502d2716930a49488e41872083902)] ?_
  decide +kernel

theorem step156708 : Forces 17 181 18 [1,3,9,0,0,8,14,10,17,6,15,16,11,0,5,2] [] Required := by
  refine collision 7 9 11 13 27 ?_
  decide +kernel

theorem step156709 : Forces 17 181 18 [1,3,9,0,0,8,14,10,0,6,15,16,11,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step130285 : Forces 17 181 17 [1,3,9,0,0,8,14,10,0,6,15,16,11,0,5,2] [] Required := by
  refine splitGap ?_ step156705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156706⟩, step156707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130286 : Forces 17 181 17 [1,3,9,0,0,8,14,10,0,6,15,0,11,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step103074 : Forces 17 181 16 [1,3,9,0,0,8,14,10,0,6,15,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step130281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130282⟩, step130283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130284⟩, True.intro⟩, True.intro⟩, step130285⟩, True.intro⟩, step130286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130287 : Forces 17 181 17 [1,3,9,0,0,8,14,10,0,6,0,15,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step130288 : Forces 17 181 17 [1,3,9,16,0,8,14,10,0,6,0,15,11,0,5,2] [] Required := by
  refine priced 10001 [(588,p 0x2141cd20e61d356a325a5029271493111ca40c51862883142),(441,p 0x10a0e699316a2e525025271e2948),(295,p 0x213dcd325ad45494a0314a)] ?_
  decide +kernel

theorem step130289 : Forces 17 181 17 [1,3,9,0,16,8,14,10,0,6,0,15,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step130290 : Forces 17 181 17 [1,3,9,0,0,8,14,10,16,6,0,15,11,0,5,2] [] Required := by
  refine collision 7 9 11 13 26 ?_
  decide +kernel

theorem step130291 : Forces 17 181 17 [1,3,9,0,0,8,14,10,0,6,16,15,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step130292 : Forces 17 181 17 [1,3,9,0,0,8,14,10,0,6,0,15,11,16,5,2] [] Required := by
  refine collision 5 8 12 15 32 ?_
  decide +kernel

theorem step103075 : Forces 17 181 16 [1,3,9,0,0,8,14,10,0,6,0,15,11,0,5,2] [] Required := by
  refine splitGap ?_ step130287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130288⟩, step130289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130290⟩, True.intro⟩, step130291⟩, True.intro⟩, True.intro⟩, step130292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103076 : Forces 17 181 16 [1,3,9,0,0,8,14,10,0,6,0,0,11,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step82259 : Forces 17 181 15 [1,3,9,0,0,8,14,10,0,6,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step103070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103071⟩, step103072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103073⟩, True.intro⟩, step103074⟩, step103075⟩, True.intro⟩, step103076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82260 : Forces 17 181 15 [1,3,9,0,0,8,0,10,14,6,0,0,11,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x8507350b66ad4316916b41528e62268c41862083102),(1,p 0x8507350b66ad4316916b41528e62268c41852082902),(2,p 0x8507350b66ad4316916b41524e62268a41852082902),(2,p 0x42839a6d9316a16b49120e61e58841842082102),(2,p 0xe738c96b58739c294a)] ?_
  decide +kernel

theorem step103077 : Forces 17 181 16 [1,3,9,0,0,8,0,10,0,6,14,0,11,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step103078 : Forces 17 181 16 [1,3,9,15,0,8,0,10,0,6,14,0,11,0,5,2] [] Required := by
  refine priced 10002 [(286,p 0x42839a85062c83146cc4a0b96731120a40e51872883942),(285,p 0x42839a7cd62c6b1464b4a0a92731118a40c51862883142),(572,p 0x850734d98c58c628b94941120e61a2948)] ?_
  decide +kernel

theorem step130293 : Forces 17 181 17 [1,3,9,0,15,8,0,10,0,6,14,0,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step130294 : Forces 17 181 17 [1,3,9,16,15,8,0,10,0,6,14,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step156710 : Forces 17 181 18 [1,3,9,0,15,8,16,10,0,6,14,0,11,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step156711 : Forces 17 181 18 [1,3,9,17,15,8,16,10,0,6,14,0,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step156712 : Forces 17 181 18 [1,3,9,0,15,8,16,10,17,6,14,0,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step156713 : Forces 17 181 18 [1,3,9,0,15,8,16,10,0,6,14,17,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x10a0e690730839641ca3662502d2716930a49488e41872083902)] ?_
  decide +kernel

theorem step156714 : Forces 17 181 18 [1,3,9,0,15,8,16,10,0,6,14,0,11,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step130295 : Forces 17 181 17 [1,3,9,0,15,8,16,10,0,6,14,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step156710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156712⟩, True.intro⟩, True.intro⟩, step156713⟩, True.intro⟩, step156714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130296 : Forces 17 181 17 [1,3,9,0,15,8,0,10,16,6,14,0,11,0,5,2] [] Required := by
  refine priced 10001 [(172,p 0x2141cd428316398a1ac48c620b94730939478c41862083102),(518,p 0x10a0e6a1358b1ac50c624a94730839468c41852082902),(517,p 0x850734d98c58c628890730739458841842082102)] ?_
  decide +kernel

theorem step130297 : Forces 17 181 17 [1,3,9,0,15,8,0,10,0,6,14,16,11,0,5,2] [] Required := by
  refine priced 9998 [(56,p 0x2141cd20e61072c83946cd4a0b96730a39488e41872083902),(226,p 0x2141cd20e61072c7b946cc4a0b94730939478c41862083102),(509,p 0x10a0e690730739664b4a0a94730839468c41862083102),(904,p 0xe73839ce)] ?_
  decide +kernel

theorem step130298 : Forces 17 181 17 [1,3,9,0,15,8,0,10,0,6,14,0,11,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step103079 : Forces 17 181 16 [1,3,9,0,15,8,0,10,0,6,14,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step130293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130294⟩, True.intro⟩, True.intro⟩, step130295⟩, True.intro⟩, step130296⟩, True.intro⟩, True.intro⟩, step130297⟩, True.intro⟩, step130298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130299 : Forces 17 181 17 [1,3,9,0,0,8,15,10,0,6,14,0,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step130300 : Forces 17 181 17 [1,3,9,16,0,8,15,10,0,6,14,0,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step156715 : Forces 17 181 18 [1,3,9,0,16,8,15,10,0,6,14,0,11,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step156716 : Forces 17 181 18 [1,3,9,17,16,8,15,10,0,6,14,0,11,0,5,2] [] Required := by
  refine collision 3 5 5 8 33 ?_
  decide +kernel

theorem step156717 : Forces 17 181 18 [1,3,9,0,16,8,15,10,17,6,14,0,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156718 : Forces 17 181 18 [1,3,9,0,16,8,15,10,0,6,14,17,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x10a0e690730839641ca3662502d2716930a49488e41872083902)] ?_
  decide +kernel

theorem step156719 : Forces 17 181 18 [1,3,9,0,16,8,15,10,0,6,14,0,11,17,5,2] [] Required := by
  refine collision 4 6 13 16 24 ?_
  decide +kernel

theorem step130301 : Forces 17 181 17 [1,3,9,0,16,8,15,10,0,6,14,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step156715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156717⟩, True.intro⟩, True.intro⟩, step156718⟩, True.intro⟩, step156719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130302 : Forces 17 181 17 [1,3,9,0,0,8,15,10,16,6,14,0,11,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x42839a84d62c6b1431892268c41852082902),(666,p 0x2141cd366b16318a1e58841842082102)] ?_
  decide +kernel

theorem step130303 : Forces 17 181 17 [1,3,9,0,0,8,15,10,0,6,14,16,11,0,5,2] [] Required := by
  refine priced 9997 [(194,p 0x2141cd20e61072c83946cd4a05a4e2d262a88e41872083902),(194,p 0x2141cd20e61072c83946cc4a05a4e2d262688e41872083902),(680,p 0x10a0e69729281e58841842082102),(97,p 0xe738294a)] ?_
  decide +kernel

theorem step130304 : Forces 17 181 17 [1,3,9,0,0,8,15,10,0,6,14,0,11,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step103080 : Forces 17 181 16 [1,3,9,0,0,8,15,10,0,6,14,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step130299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130300⟩, step130301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130302⟩, True.intro⟩, True.intro⟩, step130303⟩, True.intro⟩, step130304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103081 : Forces 17 181 16 [1,3,9,0,0,8,0,10,15,6,14,0,11,0,5,2] [] Required := by
  refine priced 25 [(2,p 0x2141cd426b16358a18c49528e62268c41852082902),(1,p 0x10a0e69b318b18c51120e61a58841842082102),(1,p 0x39ce18c60739c294a)] ?_
  decide +kernel

theorem step103082 : Forces 17 181 16 [1,3,9,0,0,8,0,10,0,6,14,15,11,0,5,2] [] Required := by
  refine priced 9999 [(385,p 0x42839a41cc20e590728d98941728e62278c41862083102),(192,p 0x2141cd20e61072cc98941728e62278c41862083102),(192,p 0x2141cd20e60e72cc96941528e62278c41862083102)] ?_
  decide +kernel

theorem step103083 : Forces 17 181 16 [1,3,9,0,0,8,0,10,0,6,14,0,11,15,5,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step82261 : Forces 17 181 15 [1,3,9,0,0,8,0,10,0,6,14,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step103077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103078⟩, step103079⟩, True.intro⟩, step103080⟩, True.intro⟩, step103081⟩, True.intro⟩, True.intro⟩, step103082⟩, True.intro⟩, step103083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103084 : Forces 17 181 16 [1,3,9,0,0,8,0,10,0,6,0,14,11,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a8c98941728e62678c41862083102),(4,p 0x850734839884d5a8c96941728e62278c41862083102),(12,p 0x850734839874d5a8c96941524e62278c41852082902),(8,p 0x42839a64c5a8b94941320e61e58841842082102),(4,p 0x20e7192d6a1494911ce61a2108),(2,p 0x20e70b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step103085 : Forces 17 181 16 [1,3,9,15,0,8,0,10,0,6,0,14,11,0,5,2] [] Required := by
  refine priced 10002 [(667,p 0x42839a41cc366ad464b4a0a94731118a40c51862883142),(666,p 0x42839a64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step103086 : Forces 17 181 16 [1,3,9,0,15,8,0,10,0,6,0,14,11,0,5,2] [] Required := by
  refine priced 9999 [(65,p 0x42839a41cc4272d46cc4a0b94730939478c41862083102),(327,p 0x42839a41cc3a6ad464b4a0a94730839468c41862083102),(196,p 0x42839a41cc366ad464b4a0a94730839468c41852082902),(327,p 0x42839a41cc366ad464b4a0a92730839468c41852082902),(980,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step103087 : Forces 17 181 16 [1,3,9,0,0,8,15,10,0,6,0,14,11,0,5,2] [] Required := by
  refine collision 6 8 11 13 25 ?_
  decide +kernel

theorem step103088 : Forces 17 181 16 [1,3,9,0,0,8,0,10,15,6,0,14,11,0,5,2] [] Required := by
  refine collision 7 9 11 13 25 ?_
  decide +kernel

theorem step103089 : Forces 17 181 16 [1,3,9,0,0,8,0,10,0,6,15,14,11,0,5,2] [] Required := by
  refine priced 9999 [(385,p 0x42839a41cc20e590728d98941728e62278c41862083102),(192,p 0x2141cd20e61072cc98941728e62278c41862083102),(192,p 0x2141cd20e60e72cc96941528e62278c41862083102)] ?_
  decide +kernel

theorem step103090 : Forces 17 181 16 [1,3,9,0,0,8,0,10,0,6,0,14,11,15,5,2] [] Required := by
  refine priced 9998 [(833,p 0x6cd5a8c96941524e62268c41852082902),(417,p 0x64c5a8a94941120e61a48841842082102),(833,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step82262 : Forces 17 181 15 [1,3,9,0,0,8,0,10,0,6,0,14,11,0,5,2] [] Required := by
  refine splitGap ?_ step103084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103085⟩, step103086⟩, True.intro⟩, step103087⟩, True.intro⟩, step103088⟩, True.intro⟩, step103089⟩, True.intro⟩, True.intro⟩, step103090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82263 : Forces 17 181 15 [1,3,9,0,0,8,0,10,0,6,0,0,11,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x1b64c5a8a94941120e61a58841842082102),(1,p 0x192d6b12948739c294a)] ?_
  decide +kernel

theorem step65966 : Forces 17 181 14 [1,3,9,0,0,8,0,10,0,6,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step82256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82257⟩, step82258⟩, True.intro⟩, step82259⟩, True.intro⟩, step82260⟩, True.intro⟩, step82261⟩, step82262⟩, True.intro⟩, step82263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45243 : Forces 17 181 13 [1,3,9,0,0,8,0,10,0,6,0,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step65966
  decide +kernel

theorem step24276 : Forces 17 181 12 [1,3,9,0,0,8,0,10,0,6,0,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step45243
  decide +kernel

theorem step24277 : Forces 17 181 12 [1,3,9,0,0,8,0,10,0,6,0,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step9988 : Forces 17 181 11 [1,3,9,0,0,8,0,0,10,6,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(33,p 0x2186184e5a86ad265728e62278c41862083102),(100,p 0x2186174d5a86ad265528e62278c41862083102),(167,p 0x2186174d5a86ad25d528e62278c41862083102),(300,p 0x218616cd5a862d25d528e62268c41852082902),(200,p 0x218616cd5a862d25d524e61e68a41852082902),(133,p 0x2185b64c5a85ad255320e61e58841842082102),(334,p 0x10b6cae5ad444f1ce61a2108),(300,p 0xfb6cae5ad444f1ce6162108)] ?_
  decide +kernel

theorem step24278 : Forces 17 181 12 [1,3,9,0,0,8,0,0,0,6,10,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b1ac51965728e62678c41862083102),(4,p 0x21861418b1ac5195d728e62278c41862083102),(12,p 0x21861398b1ac5195d524e62278c41852082902),(8,p 0x2185b318b18c51755320e61e58841842082102),(4,p 0x10b6c98c5954511ce61a2108),(2,p 0x10b663184d11ce7162108)] ?_
  decide +kernel

theorem step24279 : Forces 17 181 12 [1,3,9,11,0,8,0,0,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 10002 [(85,p 0x10c30a0c590628db2b9673151ca40e51872883942),(129,p 0x10c30a0c58e628db2b9473111ca40e51862883142),(42,p 0x10c309cc58d628caea9273111ca40c51862883142),(428,p 0x10c309ac58d628caea92731118a40c51852882942),(256,p 0x430b66316318a2eaa241cc3c52902946),(43,p 0x85d6cc62c6314555448398314a),(299,p 0x10b66318551447398294a),(171,p 0xeb6631844739c294a)] ?_
  decide +kernel

theorem step24280 : Forces 17 181 12 [1,3,9,0,11,8,0,0,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 9999 [(286,p 0x10c30a0c590628db6b96730a39488e41872083902),(81,p 0x10c30a0c58e628db2b96730a39488e41872083902),(245,p 0x10c309ac58d628caea92730839468c41862083102),(817,p 0x42d98c61344739c2108),(204,p 0x35ad264210)] ?_
  decide +kernel

theorem step24281 : Forces 17 181 12 [1,3,9,0,0,8,11,0,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(233,p 0x10c30a0c590628db2620e2d062688e41872083902),(77,p 0x10c30a0c58e628db2620e2d062688e41872083902),(155,p 0x10c30a0c58e628db25a0e2d062288e41872083902),(310,p 0x10c2d98c58c628baa4a0e21061e58841842082102),(543,p 0x42d98c6132108162108)] ?_
  decide +kernel

theorem step82264 : Forces 17 181 15 [1,3,9,0,0,8,0,11,0,6,10,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941728e62678c41862083102),(4,p 0x10c30a0c58d628c96941728e62278c41862083102),(12,p 0x10c309cc58d628c96941524e62278c41852082902),(8,p 0x10c2d98c58c628b94941320e61e58841842082102),(4,p 0x216d9318b1494911ce61a2108),(2,p 0x216cc6304a521ce7162108)] ?_
  decide +kernel

theorem step82265 : Forces 17 181 15 [1,3,9,14,0,8,0,11,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 10002 [(667,p 0x86184d62c6b1464b4a0a92731118a40c51862883142),(666,p 0x10c2d98c58c628b94941120e61a2948)] ?_
  decide +kernel

theorem step82266 : Forces 17 181 15 [1,3,9,0,14,8,0,11,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 9996 [(348,p 0x86185062c83146cc4a0b96730a39488e41872083902),(70,p 0x86184e62c6b1464b4a0b94730839478c41862083102),(209,p 0x86184e62c6b1464b4a0a92730839468c41862083102),(488,p 0x85b318c14948739c2108),(174,p 0x85b318c12948739c2108)] ?_
  decide +kernel

theorem step82267 : Forces 17 181 15 [1,3,9,0,0,8,14,11,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 9997 [(119,p 0x86185062c83146cd4a0624e2d262a89041872083902),(119,p 0x86185062c83146cc4a05a4e2d262a89041872083902),(119,p 0x86185062c83146cc4a05a4e2d262a88e41872083902),(714,p 0x2185b318b18c51729281e58841842082102),(119,p 0x10b663182529162108),(120,p 0x366318)] ?_
  decide +kernel

theorem step82268 : Forces 17 181 15 [1,3,9,0,0,8,0,11,14,6,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(571,p 0x86184e62c6b14358918c41728e62268c41862083102),(572,p 0x2185b318b18c51320e61e58841842082102),(286,p 0x10b663181ce7162108)] ?_
  decide +kernel

theorem step82269 : Forces 17 181 15 [1,3,9,0,0,8,0,11,0,6,10,14,0,0,5,2] [] Required := by
  refine priced 10002 [(167,p 0x86141ac20d5906a8d9894172ce62688e41872083902),(389,p 0x86141ac20d58e6a8c98941728e62278c41862083102),(69,p 0x86141ac1cd58d6a8c98941728e62278c41862083102),(125,p 0x2184d6b0b94941120e61a58841842082102),(83,p 0x84d6b4a9294111ce61a48841842082102),(250,p 0x2135ad1494911ce61a2108)] ?_
  decide +kernel

theorem step82270 : Forces 17 181 15 [1,3,9,0,0,8,0,11,0,6,10,0,14,0,5,2] [] Required := by
  refine priced 10004 [(31,p 0x8507350a0c590628d9a94172ce62a88e41872083902),(188,p 0x8507350a0c590628d9894172ce62a88e41872083902),(156,p 0x8507350a0c58e628d98941728e62278c41862083102),(94,p 0x85073509cc58d628c96941524e62268c41862083102),(625,p 0x850734d98c58c628b94941120e61e58841842082102)] ?_
  decide +kernel

theorem step82271 : Forces 17 181 15 [1,3,9,0,0,8,0,11,0,6,10,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a521ce7162108)] ?_
  decide +kernel

theorem step65967 : Forces 17 181 14 [1,3,9,0,0,8,0,11,0,6,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step82264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82265⟩, step82266⟩, True.intro⟩, step82267⟩, True.intro⟩, step82268⟩, True.intro⟩, True.intro⟩, step82269⟩, step82270⟩, step82271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45244 : Forces 17 181 13 [1,3,9,0,0,8,0,11,0,6,10,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step65967
  decide +kernel

theorem step24282 : Forces 17 181 12 [1,3,9,0,0,8,0,11,0,6,10,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step45244
  decide +kernel

theorem step24283 : Forces 17 181 12 [1,3,9,0,0,8,0,0,11,6,10,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x3ad98c6111ce7162108)] ?_
  decide +kernel

theorem step24284 : Forces 17 181 12 [1,3,9,0,0,8,0,0,0,6,10,11,0,0,5,2] [] Required := by
  refine priced 10002 [(179,p 0x10c2835841ab1ed51b6592ce62278e41872083902),(178,p 0x10c2835841ab1cd51b6572ce62278e41862083102),(298,p 0x10c2835841ab1ad5195d728e62278c41862083102),(59,p 0x42d9ad6175511ce61a58841842082102),(119,p 0x109ad6954511ce61a2108),(357,p 0x426b5a4d11ce7162108)] ?_
  decide +kernel

theorem step24285 : Forces 17 181 12 [1,3,9,0,0,8,0,0,0,6,10,0,11,0,5,2] [] Required := by
  refine priced 10000 [(234,p 0x10a0e6a1418b20c51b6572ce62688e41872083902),(29,p 0x10a0e6a1418b20c51b6572ce62678e41862083102),(117,p 0x10a0e6a1358b1ac5195d524e62278c41862083102),(819,p 0x10a0e69b358b18c51755120e61e58841842082102),(88,p 0x1ce71344739c294a),(438,p 0x4c8420294a),(29,p 0x8420294a)] ?_
  decide +kernel

theorem step24286 : Forces 17 181 12 [1,3,9,0,0,8,0,0,0,6,10,0,0,11,5,2] [] Required := by
  refine collision 9 11 13 15 16 ?_
  decide +kernel

theorem step9989 : Forces 17 181 11 [1,3,9,0,0,8,0,0,0,6,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step24278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24279⟩, step24280⟩, True.intro⟩, step24281⟩, step24282⟩, step24283⟩, True.intro⟩, True.intro⟩, step24284⟩, step24285⟩, step24286⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
